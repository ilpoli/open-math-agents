"""Reproduce the interval computation with a compiled intervals.cpp."""
from pathlib import Path
import subprocess
import sys

binary = str(Path(sys.argv[1]).resolve())
levels = [5, 100, 1000, 2000, 4000, 8000, 10000, 11000, 20000, 40000, 80000]
levels.extend(range(81000, 113001, 1000))
for inner, outer in zip(levels, levels[1:]):
    subprocess.run([binary, str(inner), str(outer), "12000"], check=True)
