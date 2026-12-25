"""Divide the exact counts by 2^n for the figure of win and loss probabilities in the paper.

Reads data/exact_counts_500.csv and writes data/exact_probabilities_500.csv.
Run with:  python3 code/exact_probabilities.py
"""
import csv
from fractions import Fraction
from pathlib import Path

data = Path(__file__).resolve().parent.parent / "data"
columns = {
    "A>B": "alice_beats_bob",
    "B>A": "bob_beats_alice",
    "B>C": "bob_beats_carol",
    "C>B": "carol_beats_bob",
}

with (
    open(data / "exact_counts_500.csv") as counts,
    open(data / "exact_probabilities_500.csv", "w") as out,
):
    print("n", *columns.values(), sep=",", file=out)
    for row in csv.DictReader(counts):
        n = int(row["n"])
        if n >= 3:
            p = [float(Fraction(int(row[c]), 2**n)) for c in columns]
            print(n, *(f"{x:.6f}" for x in p), sep=",", file=out)
