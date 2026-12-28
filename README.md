# Erdős Problem 591, finite powers: graphs on ω^n without short odd cycles

Problem 591 asks whether every graph on ω^{ω²} without an independent set of the full order type contains a triangle. R. Schipperus (2010) and, independently, C. Darby proved this; the problem is solved. For the finite powers ω^n the same question was answered by E. Specker (1957): yes for n = 2, no for n ≥ 3.

This folder is about longer odd cycles in graphs on ω^n. Erdős and Hajnal (1966) introduced graphs on increasing n-tuples, joined if their entries interlace as a fixed word ("disjoint types of width n"), which avoid short odd cycles if n is large. Erdős and Hajnal had stated the bound n ≥ 2s²+1 without proof (quoted in arXiv:1902.08177, Theorem 2.4). C. Lambie-Hanson (2020) published a proof for n > 2s²+3s+1 and odd cycles of length at most 2s+1, and wrote that this bound is probably not optimal. A submission of December 2026 (qazkru, repository ToskElCalcetin/erdos-lean) proved in Lean that n ≥ (k+1)(k+2)/2 suffices for odd cycles of length at most 2k+1, with another type, and left the least n open.

Added here:

- the exact bound for the types of Lambie-Hanson's theorem: they avoid the odd cycles of length at most 2s+1 if and only if n ≥ s²+s+1;
- a lower bound for all types and for all graphs on ω^n: if a graph on ω^n has no independent set of type ω^n and no odd cycle of length at most 2k+1, then n ≥ k(k−2)/(11⌈2 ln(k+2)⌉). So the least n is k² up to a logarithmic factor;
- the least n for k = 1, …, 6 (3, 6, 10, 15, 21, 27), by computer. The value for k = 6 rests on a SAT solver whose proof was verified by a separate program.

Not settled: whether the logarithm is necessary.

Files:

- `PROOF.md`: statements, proofs, small values, sources.
- `body.md`: short version.
- `NOTES.md`: searches for earlier work, tests, weak points.
- `check.py`: independent checks of the lemmas and of the words in section 6. Run `python3 -I check.py` (a few seconds, standard library only).
- `run_all.sh`: all computations except the exhaustive search for k = 5. Run `sh run_all.sh`; output of our run in `logs/run_all.txt`.
- `sat.py`: writes the statement "some type of width n has the property for k" as a CNF file. `python3 -I sat.py 6 26 f.cnf`, then `cadical f.cnf f.drat` (answer: UNSATISFIABLE), then `drat-trim f.cnf f.drat -t 100000` (answer: VERIFIED). We used [CaDiCaL](https://github.com/arminbiere/cadical) 2.1.3 and [drat-trim](https://github.com/marijnheule/drat-trim) (commit 2e3b2dc). k = 5, n = 20 takes seconds, k = 6, n = 26 minutes. The encoding is by the referee of this text, another instance of the same model.
- `search.c`: the exhaustive search for the small values. Compile with `cc -O3 -o search search.c`. `./search k n PREFIX` goes through all words of width n that begin with PREFIX. The case k = 4, n = 14 takes a few seconds: `for x in a b; do for y in a b; do ./search 4 14 a$x$y; done; done`.

For k = 5, n = 20 `search.c` was run for the 256 prefixes of nine letters that begin with a (27 minutes on 12 processor cores); results in `logs/search_k5_n20.txt`, and `check.py` verifies that the list is complete.

The three theorems do not depend on a computation; only the table of small values does.

## Use of AI

Claude Opus 5.6 (Claude Code) wrote proofs, programs and text at the request of Daniel Seijo. No human mathematician has checked them. There is no Lean formalisation.
