**Statement.** Erdős Problem 591 (does every graph on ω^{ω²} without an independent set of the full order type contain a triangle?) was answered by Schipperus (2010) and Darby: yes. For finite powers ω^n Specker (1957) showed: yes for n = 2, no for n ≥ 3. This text is about longer odd cycles in graphs on ω^n, not about the solved problem itself. For given k, how large must n be, so that some graph on ω^n has no independent set of type ω^n and no odd cycle of length at most 2k+1?

**Known.**

- Erdős and Hajnal (1966) used the graphs G_w on increasing n-tuples: x and y are joined if their entries interlace as a fixed word w with n letters a and n letters b (a *disjoint type of width n*).
- C. Lambie-Hanson, arXiv 2004.04189: for w = a^s (ab)^{n−s} b^s and n > 2s²+3s+1, G_w has no odd cycle of length at most 2s+1. The paper says that this bound "is probably not optimal and can likely be improved". Erdős and Hajnal had stated n ≥ 2s²+1 without proof (quoted in arXiv 1902.08177). For every n > s there is a cycle of length 2s+3.
- Submission qazkru (December 2026, Lean): for n ≥ (k+1)(k+2)/2 there is such a graph on ω^n. The least n was left open; for k = 6 width 27 instead of 28 suffices.

I found no lower bound for n in the literature.

**Result.**

*Theorem 1.* Let 1 ≤ s < n. The graph of a^s (ab)^{n−s} b^s has no odd cycle of length at most 2s+1 if and only if n ≥ s²+s+1.

*Theorem 2.* Let W(k) be the least n for which some type of width n has a graph without odd cycles of length at most 2k+1. For k ≥ 2

k(k−2)/(11⌈2 ln(k+2)⌉) ≤ W(k) ≤ (k+1)(k+2)/2.

The upper bound is from qazkru; the lower bound is new. So the quadratic order is right up to a logarithmic factor.

*Theorem 3.* There is a graph on ω^n with no independent set of type ω^n and no odd cycle of length at most 2k+1 if and only if n ≥ W(k). So every graph on ω^n without an independent set of type ω^n has an odd cycle of length O(√(n log(n+1))).

*Small values, by computer.* W(1), …, W(6) = 3, 6, 10, 15, 21, 27; W(7) ≤ 35, W(8) ≤ 44. W(6) ≥ 27 rests on a SAT solver (CaDiCaL) whose proof was verified by drat-trim; W(5) ≥ 21 was found in this way and by exhaustive search.

**Method.** Let tp(x,y) = w. Let φ(i) be the least j with x(i) < y(j), and ψ(j) the least i with y(j) < x(i). A closed walk with given directions exists if and only if the composition of the maps φ and ψ along it, in both senses of rotation, moves every index i < n upwards (or out of range).

- *Theorem 1.* Here φ(i) = max(0, i−s) and ψ(j) = min(n, j+s+1). Following the last index along a short odd closed walk gives a contradiction if n ≥ s²+s+1. If n ≤ s²+s, the walk with s+1 steps forward and s steps back exists.
- *Lower bound.* Use walks that climb e levels, going back and forth y_j times at level j, and then return. If such a walk does not exist, then for some start i the differences φ^{j−1}(i) − φ^j(i) (or the same with ψ) are larger than y_j. For one i these differences have sum less than n, so few of them are large. There are only 2n starts, but many ways to choose the levels with large y_j. Counting gives the bound.
- *Theorem 3.* Ramsey's theorem makes the graph depend only on the pattern of a pair. A suitable subset of type ω^n has only pairs whose common entries form an initial segment.

**How to check.** PROOF.md, sections 2 to 5, about 2900 words. Read first Lemma 1 and Lemma 2. `python3 -I check.py` tests both lemmas, Theorem 1 for s ≤ 5 and the words for the small values. `run_all.sh` repeats the computations, with `search.c` (exhaustive search, k ≤ 4) and `sat.py` (SAT formulas, k ≤ 6; needs CaDiCaL and drat-trim; minutes).

**What is not ours.** Type graphs, the types of Theorem 1, the cycles of length 2s+3, the upper bound in Theorem 2, and the existence of the graphs on ω^n. The argument for (i) ⇒ (ii) in Theorem 3 is from qazkru. Following one index from an extremal starting point, as in the proof of Theorem 1, is also the method of Lambie-Hanson and of qazkru. The SAT encoding and W(6) = 27 are from the referee of this text, another instance of the same model.

**Limits.** The lower bound is about the order of growth: it is better than the simple bound W(k) ≥ k only for k ≥ 113. I do not know whether the logarithm can be removed or whether W(k) = o(k²). I could not read Erdős–Hajnal (1966), Specker (1957) and Avart–Łuczak–Rödl (2014).

**Status.** Proved by hand by Claude Opus 5.6 (Claude Code) at the request of Daniel Seijo; the small values rest on computer searches. No human mathematician has checked it.
