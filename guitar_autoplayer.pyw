#!/usr/bin/env python3


import os
import time
import traceback
import threading
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

try:
    import mido
except ImportError:
    mido = None

try:
    import keyboard
except ImportError:
    keyboard = None

try:
    from tkinterdnd2 import TkinterDnD, DND_FILES
    HAS_DND = True
except ImportError:
    HAS_DND = False



BG = "#1e1e2e"
BG_PANEL = "#282838"
FG = "#cdd6f4"
FG_DIM = "#a6adc8"
ACCENT = "#89b4fa"
ACCENT_DARK = "#74a0e0"
GREEN = "#a6e3a1"
RED = "#f38ba8"
LOG_BG = "#11111b"


OPEN_STRING_NOTES = [40, 45, 50, 55, 59, 64]  
NUM_FRETS = 20
MAX_FRET = NUM_FRETS - 1
LOW_NOTE = min(OPEN_STRING_NOTES)
HIGH_NOTE = max(OPEN_STRING_NOTES) + MAX_FRET
MAX_STRINGS = len(OPEN_STRING_NOTES)

CHORD_WINDOW = 0.05  

STRING_KEYS = ["z", "x", "c", "v", "b", "n"]
FRET_KEYS = ["e", "r", "t", "y", "u", "p", "-", "=", "[", "]",
             "f", "g", "h", "j", "k", "l", ";", "'", "m", ","]


def list_tracks(path):
    """Returns [(index, name, note_count), ...] for the track picker UI."""
    mid = mido.MidiFile(path, clip=True)
    info = []
    for i, track in enumerate(mid.tracks):
        name = None
        count = 0
        for msg in track:
            if msg.type == "track_name" and name is None:
                name = msg.name.strip()
            if msg.type == "note_on" and msg.velocity > 0:
                count += 1
        info.append((i, name or f"Track {i}", count))
    return info


def _build_tempo_map(mid):
    events = [(0, 500000)]
    for track in mid.tracks:
        abs_tick = 0
        for msg in track:
            abs_tick += msg.time
            if msg.type == "set_tempo":
                events.append((abs_tick, msg.tempo))
    events.sort(key=lambda e: e[0])
    return events


def _tick_to_seconds(abs_tick, tempo_map, ticks_per_beat):
    seconds = 0.0
    last_tick = 0
    current_tempo = 500000
    for tick, tempo in tempo_map:
        if tick >= abs_tick:
            break
        seconds += (tick - last_tick) / ticks_per_beat * (current_tempo / 1_000_000)
        last_tick = tick
        current_tempo = tempo
    seconds += (abs_tick - last_tick) / ticks_per_beat * (current_tempo / 1_000_000)
    return seconds


def _select_notes_for_chord(notes, max_notes=MAX_STRINGS):
    uniq = sorted(set(notes))
    if len(uniq) <= max_notes:
        return uniq
    selected = []
    lo, hi = 0, len(uniq) - 1
    take_high = True
    while len(selected) < max_notes and lo <= hi:
        if take_high:
            selected.append(uniq[hi]); hi -= 1
        else:
            selected.append(uniq[lo]); lo += 1
        take_high = not take_high
    return selected


def _choose_chord_shift(notes):
    best_shift, best_score = 0, None
    for k in range(-4, 5):
        shift = k * 12
        shifted = [n + shift for n in notes]
        out_of_range = sum(1 for n in shifted if n < LOW_NOTE or n > HIGH_NOTE)
        dist = sum(max(0, LOW_NOTE - n, n - HIGH_NOTE) for n in shifted)
        score = (out_of_range, dist, abs(k))
        if best_score is None or score < best_score:
            best_score, best_shift = score, shift
    return best_shift


def _assign_strings(notes, last_fret_per_string):
    assigned = []
    used_strings = set()

    for n in sorted(notes):
        candidates = [
            (s, n - open_note)
            for s, open_note in enumerate(OPEN_STRING_NOTES)
            if s not in used_strings and 0 <= n - open_note <= MAX_FRET
        ]
        if not candidates:
            for alt in (n - 12, n + 12):
                candidates += [
                    (s, alt - open_note)
                    for s, open_note in enumerate(OPEN_STRING_NOTES)
                    if s not in used_strings and 0 <= alt - open_note <= MAX_FRET
                ]
        if not candidates:
            continue

        def score(c):
            s, fret = c
            last = last_fret_per_string.get(s)
            move = 0 if last is None else abs(fret - last)
            return (move, fret)

        s, fret = min(candidates, key=score)
        used_strings.add(s)
        last_fret_per_string[s] = fret
        assigned.append((s, fret))

    return assigned


def convert_midi(path, transpose=0, selected_tracks=None):
    mid = mido.MidiFile(path, clip=True)
    tempo_map = _build_tempo_map(mid)

    raw = []
    for i, track in enumerate(mid.tracks):
        if selected_tracks is not None and i not in selected_tracks:
            continue
        abs_tick = 0
        for msg in track:
            abs_tick += msg.time
            if msg.type == "note_on" and msg.velocity > 0:
                t = _tick_to_seconds(abs_tick, tempo_map, mid.ticks_per_beat)
                raw.append((round(t, 4), msg.note + transpose))
    raw.sort(key=lambda x: x[0])

    chords = []
    for t, note in raw:
        if chords and (t - chords[-1][0]) <= CHORD_WINDOW:
            chords[-1][1].append(note)
        else:
            chords.append([t, [note]])

    events = []
    last_fret_per_string = {}
    for t, notes in chords:
        picked = _select_notes_for_chord(notes)
        shift = _choose_chord_shift(picked)
        shifted = [n + shift for n in picked]
        for s, fret in _assign_strings(shifted, last_fret_per_string):
            events.append((t, s, fret))

    events.sort(key=lambda e: e[0])
    return events



class GuitarAutoplayerApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Roblox Guitar Autoplayer")
        self.root.configure(bg=BG)
        self.root.minsize(440, 380)

        self.root.update_idletasks()
        screen_h = self.root.winfo_screenheight()
        win_h = min(800, screen_h - 100)
        self.root.geometry(f"520x{win_h}")
        self.root.resizable(True, True)

        self._setup_style()

        self.events = []
        self.loaded_path = None
        self.loaded_filename = None

        self.stop_flag = threading.Event()
        self.pause_flag = threading.Event()
        self.playing = False   # a playback thread is alive (playing or paused)
        self.paused = False
        self.current_index = 0  # next note index to play - lets Pause/Resume and Reset work

        self.speed = tk.DoubleVar(value=1.0)
        self.hold_ms = tk.IntVar(value=40)
        self.transpose = tk.IntVar(value=0)
        self.progress_var = tk.DoubleVar(value=0)
        self.test_string = tk.IntVar(value=1)
        self.test_fret = tk.IntVar(value=0)
        self.track_vars = {}

        self._build_ui()
        self._register_hotkeys()

        if mido is None:
            self._log("Missing package 'mido'. Run: python -m pip install mido", RED)
        if keyboard is None:
            self._log("Missing package 'keyboard'. Run: python -m pip install keyboard", RED)
        if not HAS_DND:
            self._log("Tip: install tkinterdnd2 for real drag-and-drop (Browse still works fine without it).", FG_DIM)

    # -- Styling -------------------------------------------------------

    def _setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass

        style.configure("TFrame", background=BG)
        style.configure("Panel.TLabelframe", background=BG_PANEL, foreground=FG, bordercolor=ACCENT_DARK)
        style.configure("Panel.TLabelframe.Label", background=BG_PANEL, foreground=ACCENT, font=("Segoe UI", 10, "bold"))
        style.configure("TLabel", background=BG, foreground=FG, font=("Segoe UI", 10))
        style.configure("Panel.TLabel", background=BG_PANEL, foreground=FG, font=("Segoe UI", 10))
        style.configure("TCheckbutton", background=BG_PANEL, foreground=FG, font=("Segoe UI", 9))
        style.map("TCheckbutton", background=[("active", BG_PANEL)])

        style.configure("Accent.TButton", background=ACCENT, foreground="#1e1e2e",
                         font=("Segoe UI", 10, "bold"), padding=8, borderwidth=0)
        style.map("Accent.TButton", background=[("active", ACCENT_DARK)])

        style.configure("Secondary.TButton", background=BG_PANEL, foreground=FG,
                         font=("Segoe UI", 9), padding=6, borderwidth=0)
        style.map("Secondary.TButton", background=[("active", "#33334a")])

        style.configure("TScale", background=BG_PANEL)
        style.configure("TSpinbox", fieldbackground=BG_PANEL, background=BG_PANEL, foreground=FG)
        style.configure("green.Horizontal.TProgressbar", troughcolor=BG_PANEL, background=GREEN)



    def _build_scroll_container(self):
        container = tk.Frame(self.root, bg=BG)
        container.pack(fill="both", expand=True)

        canvas = tk.Canvas(container, bg=BG, highlightthickness=0)
        vscroll = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=vscroll.set)
        vscroll.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)

        inner = tk.Frame(canvas, bg=BG)
        inner_id = canvas.create_window((0, 0), window=inner, anchor="nw")

        def on_inner_configure(_e):
            canvas.configure(scrollregion=canvas.bbox("all"))
        inner.bind("<Configure>", on_inner_configure)

        def on_canvas_configure(e):
            canvas.itemconfig(inner_id, width=e.width)
        canvas.bind("<Configure>", on_canvas_configure)

        def on_mousewheel(e):
            delta = -1 * (e.delta // 120) if e.delta else (1 if e.num == 5 else -1)
            canvas.yview_scroll(int(delta), "units")
        canvas.bind_all("<MouseWheel>", on_mousewheel)   # Windows / macOS
        canvas.bind_all("<Button-4>", on_mousewheel)     # Linux
        canvas.bind_all("<Button-5>", on_mousewheel)

        return inner



    def _build_ui(self):
        main = self._build_scroll_container()
        pad = {"padx": 14, "pady": 6}

        header = tk.Label(main, text="Roblox Guitar Autoplayer", bg=BG, fg=ACCENT,
                           font=("Segoe UI", 16, "bold"))
        header.pack(pady=(14, 4))

        sub = tk.Label(main, text="Drop in a MIDI, press Play, go strum.", bg=BG, fg=FG_DIM,
                        font=("Segoe UI", 9))
        sub.pack(pady=(0, 10))

        drop_text = "Drag & drop a .mid file here" if HAS_DND else "No file loaded — use Browse below"
        self.drop_frame = tk.Label(
            main, text=drop_text, bg=BG_PANEL, fg=FG,
            height=4, font=("Segoe UI", 11), relief="flat",
            highlightthickness=2, highlightbackground=ACCENT_DARK, highlightcolor=ACCENT
        )
        self.drop_frame.pack(fill="x", **pad)

        if HAS_DND:
            self.drop_frame.drop_target_register(DND_FILES)
            self.drop_frame.dnd_bind("<<Drop>>", self._on_drop)

        browse_btn = ttk.Button(main, text="Browse for MIDI file", style="Secondary.TButton",
                                 command=self._on_browse)
        browse_btn.pack(**pad)

        self.status_label = tk.Label(main, text="No file loaded", bg=BG, fg=FG_DIM, font=("Segoe UI", 9))
        self.status_label.pack()

        # -- Tracks panel --
        tracks_outer = ttk.Labelframe(main, text="Tracks", style="Panel.TLabelframe")
        tracks_outer.pack(fill="x", **pad)

        track_btn_row = tk.Frame(tracks_outer, bg=BG_PANEL)
        track_btn_row.pack(fill="x", padx=8, pady=(8, 0))
        ttk.Button(track_btn_row, text="All", style="Secondary.TButton",
                   command=lambda: self._set_all_tracks(True)).pack(side="left", padx=(0, 4))
        ttk.Button(track_btn_row, text="None", style="Secondary.TButton",
                   command=lambda: self._set_all_tracks(False)).pack(side="left")

        self.tracks_frame = tk.Frame(tracks_outer, bg=BG_PANEL)
        self.tracks_frame.pack(fill="x", padx=8, pady=8)
        self.tracks_placeholder = tk.Label(self.tracks_frame, text="Load a file to see its tracks",
                                            bg=BG_PANEL, fg=FG_DIM, font=("Segoe UI", 9))
        self.tracks_placeholder.pack(anchor="w", padx=4, pady=4)

      
        opts = ttk.Labelframe(main, text="Settings", style="Panel.TLabelframe")
        opts.pack(fill="x", **pad)
        for i in range(2):
            opts.columnconfigure(i, weight=1)

        ttk.Label(opts, text="Speed", style="Panel.TLabel").grid(row=0, column=0, sticky="w", padx=10, pady=(10, 4))
        ttk.Scale(opts, from_=0.25, to=2.0, variable=self.speed, orient="horizontal").grid(
            row=0, column=1, sticky="ew", padx=10, pady=(10, 4))

        ttk.Label(opts, text="Fret hold (ms)", style="Panel.TLabel").grid(row=1, column=0, sticky="w", padx=10)
        ttk.Scale(opts, from_=10, to=150, variable=self.hold_ms, orient="horizontal").grid(
            row=1, column=1, sticky="ew", padx=10, pady=4)

        ttk.Label(opts, text="Transpose (semitones)", style="Panel.TLabel").grid(
            row=2, column=0, sticky="w", padx=10, pady=(4, 10))
        transpose_scale = ttk.Scale(opts, from_=-24, to=24, variable=self.transpose, orient="horizontal",
                                     command=lambda _e: self._on_transpose_change())
        transpose_scale.grid(row=2, column=1, sticky="ew", padx=10, pady=(4, 10))

        self.transpose_label = tk.Label(opts, text="0", bg=BG_PANEL, fg=FG_DIM, font=("Segoe UI", 8))
        self.transpose_label.grid(row=3, column=1, sticky="e", padx=10, pady=(0, 8))

        # -- Calibration panel --
        calib = ttk.Labelframe(main, text="Calibrate (find the real tuning by ear)", style="Panel.TLabelframe")
        calib.pack(fill="x", **pad)

        ttk.Label(calib, text="String (1-6, bottom to top)", style="Panel.TLabel").grid(
            row=0, column=0, sticky="w", padx=10, pady=(10, 4))
        ttk.Spinbox(calib, from_=1, to=6, textvariable=self.test_string, width=5).grid(
            row=0, column=1, sticky="w", padx=10, pady=(10, 4))

        ttk.Label(calib, text="Fret (0-19)", style="Panel.TLabel").grid(row=1, column=0, sticky="w", padx=10)
        ttk.Spinbox(calib, from_=0, to=19, textvariable=self.test_fret, width=5).grid(
            row=1, column=1, sticky="w", padx=10, pady=4)

        ttk.Button(calib, text="Test note", style="Secondary.TButton", command=self._test_note).grid(
            row=2, column=0, columnspan=2, pady=(4, 10))

        # -- Play / Pause / Reset --
        btn_frame = tk.Frame(main, bg=BG)
        btn_frame.pack(pady=8)
        self.play_pause_btn = ttk.Button(btn_frame, text="▶  Play  (F9)", style="Accent.TButton",
                                          command=self.toggle_play_pause)
        self.play_pause_btn.grid(row=0, column=0, padx=6)
        self.reset_btn = ttk.Button(btn_frame, text="⟲  Reset", style="Secondary.TButton",
                                     command=self.reset_playback)
        self.reset_btn.grid(row=0, column=1, padx=6)

        self.progress = ttk.Progressbar(main, variable=self.progress_var, maximum=100,
                                         style="green.Horizontal.TProgressbar")
        self.progress.pack(fill="x", **pad)

        log_frame = tk.Frame(main, bg=BG)
        log_frame.pack(fill="both", expand=True, **pad)
        self.log_box = tk.Text(log_frame, height=6, state="disabled", bg=LOG_BG, fg=GREEN,
                                font=("Consolas", 9), relief="flat", padx=8, pady=6)
        self.log_box.pack(fill="both", expand=True)

    def _log(self, msg, color=None):
        def append():
            self.log_box.configure(state="normal")
            tag = None
            if color:
                tag = f"c{color}"
                if tag not in self.log_box.tag_names():
                    self.log_box.tag_configure(tag, foreground=color)
            self.log_box.insert("end", msg + "\n", tag)
            self.log_box.see("end")
            self.log_box.configure(state="disabled")
        self.root.after(0, append)


    def _populate_tracks(self, path):
        for widget in self.tracks_frame.winfo_children():
            widget.destroy()
        self.track_vars = {}

        try:
            infos = list_tracks(path)
        except Exception as e:
            self._log(f"Couldn't read track list: {e}", RED)
            return

        for idx, name, count in infos:
            if count == 0:
                continue
            var = tk.BooleanVar(value=True)
            self.track_vars[idx] = var
            cb = ttk.Checkbutton(
                self.tracks_frame, text=f"{name}  ({count} notes)",
                variable=var, command=self._reconvert
            )
            cb.pack(anchor="w", padx=4, pady=2)

    def _set_all_tracks(self, value):
        for var in self.track_vars.values():
            var.set(value)
        self._reconvert()

    def _selected_track_indices(self):
        if not self.track_vars:
            return None
        return {i for i, v in self.track_vars.items() if v.get()}



    def _test_note(self):
        if keyboard is None:
            messagebox.showerror("Missing dependency", "Install keyboard first: python -m pip install keyboard")
            return
        if self.playing:
            self._log("Pause playback first.", RED)
            return
        s = self.test_string.get() - 1
        fret = self.test_fret.get()
        if not (0 <= s <= 5 and 0 <= fret <= MAX_FRET):
            return
        s_key = STRING_KEYS[s]
        f_key = FRET_KEYS[fret]
        self._log(f"Testing string {s+1} ({s_key}) fret {fret} ({f_key}) — listen in-game.")

        def fire():
            keyboard.press(f_key)
            time.sleep(0.01)
            keyboard.press(s_key)
            time.sleep(0.15)
            keyboard.release(s_key)
            keyboard.release(f_key)

        threading.Thread(target=fire, daemon=True).start()

    def _on_transpose_change(self):
        val = self.transpose.get()
        self.transpose_label.config(text=f"{val:+d}")
        if self.loaded_path:
            self._reconvert()

    def _reconvert(self):
        if not self.loaded_path:
            return
        try:
            self.events = convert_midi(
                self.loaded_path,
                transpose=self.transpose.get(),
                selected_tracks=self._selected_track_indices(),
            )
        except Exception as e:
            self._log(f"Reconvert failed: {e}", RED)
            return
        self.status_label.config(text=f"{self.loaded_filename}  •  {len(self.events)} notes")
        self.current_index = 0
        self.progress_var.set(0)

    # -- Loading a file -------------------------------------------------

    def _on_drop(self, event):
        path = event.data.strip("{}")
        self._load_file(path)

    def _on_browse(self):
        path = filedialog.askopenfilename(filetypes=[("MIDI files", "*.mid *.midi")])
        if path:
            self._load_file(path)

    def _load_file(self, path):
        if mido is None:
            messagebox.showerror("Missing dependency", "Install mido first: python -m pip install mido")
            return
        if not path.lower().endswith((".mid", ".midi")):
            messagebox.showerror("Wrong file type", "Please choose a .mid or .midi file.")
            return

        self._populate_tracks(path)

        try:
            events = convert_midi(path, transpose=self.transpose.get(),
                                   selected_tracks=self._selected_track_indices())
        except Exception as e:
            self._log(f"Failed to read {os.path.basename(path)}: {e}", RED)
            messagebox.showerror(
                "Failed to read MIDI",
                f"{e}\n\nThis file may be corrupted or non-standard. Try re-exporting it "
                "from MuseScore or another MIDI editor and load it again."
            )
            return

        self.events = events
        if not self.events:
            self._log("Loaded, but found 0 playable notes in this file.", RED)

        self.loaded_path = path
        self.loaded_filename = os.path.basename(path)
        self.status_label.config(text=f"{self.loaded_filename}  •  {len(self.events)} notes")
        self.drop_frame.config(text=f"Loaded: {self.loaded_filename}")
        self._log(f"Loaded {self.loaded_filename}: {len(self.events)} notes", GREEN)
        self.current_index = 0
        self.progress_var.set(0)



    def _register_hotkeys(self):
        if keyboard is None:
            return
        keyboard.add_hotkey("f9", self.toggle_play_pause)
        keyboard.add_hotkey("esc", self._hotkey_pause)

    def _hotkey_pause(self):
        if self.playing and not self.paused:
            self.toggle_play_pause()

 

    def _sleep_interruptible(self, duration):
        """Sleeps in small steps so Pause takes effect almost immediately
        without losing the remaining wait time, and Stop can interrupt too."""
        remaining = duration
        step = 0.02
        while remaining > 0:
            if self.stop_flag.is_set():
                return False
            if self.pause_flag.is_set():
                while self.pause_flag.is_set():
                    if self.stop_flag.is_set():
                        return False
                    time.sleep(0.05)
                continue
            t = min(step, remaining)
            time.sleep(t)
            remaining -= t
        return True

    def toggle_play_pause(self):
        if not self.events:
            self._log("No MIDI loaded yet.", RED)
            return
        if keyboard is None:
            messagebox.showerror("Missing dependency", "Install keyboard first: python -m pip install keyboard")
            return

        if not self.playing:
            self.playing = True
            self.paused = False
            self.stop_flag.clear()
            self.pause_flag.clear()
            self.play_pause_btn.config(text="⏸  Pause  (F9)")
            threading.Thread(target=self._play_thread, daemon=True).start()
        elif self.paused:
            self.paused = False
            self.pause_flag.clear()
            self.play_pause_btn.config(text="⏸  Pause  (F9)")
            self._log("Resumed.", GREEN)
        else:
            self.paused = True
            self.pause_flag.set()
            self.play_pause_btn.config(text="▶  Resume  (F9)")
            self._log("Paused.", RED)

    def reset_playback(self):
        self.stop_flag.set()
        self.pause_flag.clear()
        self._log("Reset — starting from the beginning.")
        self.root.after(120, self._do_reset_start)

    def _do_reset_start(self):
        self.playing = False
        self.paused = False
        self.stop_flag.clear()
        self.current_index = 0
        self.progress_var.set(0)
        self.toggle_play_pause()

    def _play_thread(self):
        if self.current_index == 0:
            for label in ("3", "2", "1"):
                self._log(f"Starting in {label}...")
                if not self._sleep_interruptible(1.0):
                    self.playing = False
                    self.root.after(0, lambda: self.play_pause_btn.config(text="▶  Play  (F9)"))
                    return
            self._log("Playing! (click into Roblox now if you haven't)", GREEN)
        else:
            self._log("Resuming playback...", GREEN)

        speed_var, hold_var = self.speed, self.hold_ms
        total = len(self.events)
        last_time = self.events[self.current_index - 1][0] if self.current_index > 0 else 0.0
        finished_normally = False

        try:
            i = self.current_index
            while i < total:
                if self.stop_flag.is_set():
                    self._log("Stopped.", RED)
                    break

                speed = max(speed_var.get(), 0.05)
                hold = max(hold_var.get(), 5) / 1000.0

                t, s, fret = self.events[i]
                delta = (t - last_time) / speed
                if delta > 0:
                    if not self._sleep_interruptible(delta):
                        break
                last_time = t

                s_key = STRING_KEYS[s]
                f_key = FRET_KEYS[fret]

                keyboard.press(f_key)
                time.sleep(0.01)
                keyboard.press(s_key)
                time.sleep(hold)
                keyboard.release(s_key)
                keyboard.release(f_key)

                i += 1
                self.current_index = i
                pct = i / total * 100
                self.root.after(0, self.progress_var.set, pct)
            else:
                finished_normally = True
        finally:
            for k in set(STRING_KEYS + FRET_KEYS):
                try:
                    keyboard.release(k)
                except Exception:
                    pass
            self.playing = False
            self.paused = False
            if finished_normally:
                self._log("Finished playing.", GREEN)
                self.current_index = 0
                self.progress_var.set(0)
            self.root.after(0, lambda: self.play_pause_btn.config(text="▶  Play  (F9)"))


def main():
    root = TkinterDnD.Tk() if HAS_DND else tk.Tk()
    GuitarAutoplayerApp(root)
    root.mainloop()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        log_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "error_log.txt")
        with open(log_path, "w") as f:
            f.write(traceback.format_exc())
        try:
            messagebox.showerror("Crashed", f"See {log_path} for details.")
        except Exception:
            pass
