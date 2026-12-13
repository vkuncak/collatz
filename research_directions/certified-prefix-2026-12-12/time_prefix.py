#!/usr/bin/env python3
"""Time an optional native_decide example against existing build artifacts.

Run from the lean directory with the pinned toolchain on PATH and the
PrefixMerge build present. This script never builds the interval proof.
"""
import json
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory


def run(*cmd, timeout=6):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=timeout, check=True).stdout


def trial(args):
    times = []
    for i in range(5):
        text = run("lake", "env", "lean", *args, "CheckPrefixNative.lean")
        assert "native22._native.native_decide.ax" in text
        assert "checked22' does not depend on any axioms" in text
        if i == 0:
            print(text.strip())
        times.append(int(re.search("elapsed ns = ([0-9]+)", text).group(1)))
    print("five measurements (ns)", *times, "median", median(times))


if __name__ == "__main__":
    ir = Path(".lake/build/ir")
    setup = ir/"Collatz/PrefixMerge.setup.json"
    if not setup.exists():
        raise SystemExit("Requires an existing Collatz.PrefixMerge build.")
    modules = [*json.loads(setup.read_text())["importArts"], "Collatz.PrefixMerge"]
    c_files = [str(ir/(name.replace(".", "/")+".c")) for name in sorted(modules)]
    src = Path("../research_directions/certified-prefix-2026-12-12")
    print(run("lean", "--version").strip())
    print(run("g++", "--version").splitlines()[0])
    with TemporaryDirectory() as tmp:
        lib = str(Path(tmp)/"prefix.so")
        exe = str(Path(tmp)/"control")
        print("Cached imports, default evaluator")
        trial([])
        run("leanc", "-O3", "-shared", "-DLEAN_EXPORTING", "-fPIC",
            *c_files, "-o", lib, timeout=10)
        assert " T lp_collatz_Collatz_Prefix_sieve\n" in run("nm", "-D", lib)
        print("Same tactic with compiled checker loaded")
        trial(["--load-dynlib="+lib])
        run("g++", "-O3", "-std=c++17", "-Wall", "-Wextra",
            str(src/"bench_prefix_merge.cpp"), "-o", exe)
        print("C++ control, including checks and counts")
        print(run(exe).strip())
