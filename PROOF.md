# Graphs on ω^n without short odd cycles: how large must n be?

**Who answered what.** Erdős Problem 591 asks whether ω^{ω²} → (ω^{ω²}, 3)². Schipperus (published 2010) and, independently, Darby proved this; the problem is solved. This text is about the finite powers ω^n, where the relation with the triangle is due to Specker (1957): it holds for n = 2 and fails for n ≥ 3. A recent submission (qazkru, repository ToskElCalcetin/erdos-lean, December 2026) proves in Lean, for n ≥ (k+1)(k+2)/2, that some graph on ω^n has no independent set of type ω^n and no odd cycle of length at most 2k+1, and does not determine the least such n. The graphs behind this are the *type graphs* of Erdős and Hajnal (1966); Erdős and Hajnal had stated the bound n ≥ 2s²+1 without proof (quoted in arXiv:1902.08177, Theorem 2.4). C. Lambie-Hanson (arXiv:2004.04189) published a proof that they can avoid short odd cycles, for n > 2s²+3s+1, and wrote that this bound "is probably not optimal and can likely be improved with a more careful analysis".

**What is added here.**

1. The exact bound for the types of Lambie-Hanson's theorem: n ≥ s²+s+1 (Theorem 1).
2. For all types together, and so for all graphs on ω^n: the least n is at least c·k²/log k (Theorems 2 and 3). So the quadratic order cannot be improved by more than a logarithmic factor.
3. The least n for k ≤ 6, by computer (section 6).

## 1. Definitions and statements

A *disjoint type* of width n is a word w with n letters a and n letters b. If x and y are disjoint increasing n-tuples of elements of a linear order, tp(x,y) = w means: list the elements of x ∪ y in increasing order and write a for an element of x and b for an element of y; the result is w. Let G_w be the graph on the set [ℕ]^n of increasing n-tuples of natural numbers in which x and y are joined if tp(x,y) = w or tp(y,x) = w. The entries of x are x(0) < … < x(n−1). (For odd cycles of a given length one can replace ℕ by any linear order with enough elements, in particular by any infinite cardinal.)

For 1 ≤ s < n let t(s,n) = a^s (ab)^{n−s} b^s. This is the type called t^n_s by Lambie-Hanson.

**Theorem 1.** Let 1 ≤ s < n. The graph of t(s,n) has no odd cycle of length at most 2s+1 if and only if n ≥ s²+s+1.

By Proposition 10 of Lambie-Hanson, this graph always has a cycle of length 2s+3. So its shortest odd cycle has length 2s+3 if n ≥ s²+s+1, and is shorter if n ≤ s²+s.

For k ≥ 1 let W(k) be the least n such that for some disjoint type w of width n the graph G_w has no odd cycle of length at most 2k+1.

**Theorem 2.** For all k ≥ 2

k(k−2) / (11·⌈2 ln(k+2)⌉) ≤ W(k) ≤ (k+1)(k+2)/2.

The upper bound is from the submission qazkru. The lower bound is new.

**Theorem 3.** For k, n ≥ 1 the following are equivalent:

- (i) n ≥ W(k);
- (ii) there is a graph on ω^n with no independent set of order type ω^n and no odd cycle of length at most 2k+1.

In the notation of partition relations, (ii) says ω^n ↛ (ω^n, {C_3, C_5, …, C_{2k+1}})².

**Corollary.** There is a constant C such that, for every n ≥ 1, every graph on ω^n without an independent set of type ω^n has an odd cycle of length at most C·√(n·log(n+1)). On the other hand, for every n ≥ 3 there is such a graph in which all odd cycles are longer than 2√(2n) − 3.

*Proof from Theorems 2 and 3.* Let k be the least number with W(k) > n; it exists by Theorem 2. By Theorem 3 the graph has an odd cycle of length at most 2k+1, and W(k−1) ≤ n (if k ≥ 2) gives k ≤ C'·√(n·log(n+1)). For the second part let k be the largest number with (k+1)(k+2)/2 ≤ n. Then (k+3)² > (k+2)(k+3) > 2n, and the odd cycles of the graph have length at least 2k+3 > 2√(2n) − 3. ∎

## 2. Transport maps

Let w be a disjoint type of width n and tp(x,y) = w. For i, j < n put

φ(i) = |{j : y(j) < x(i)}|, ψ(j) = |{i : x(i) < y(j)}|, and φ(n) = ψ(n) = n.

These numbers depend only on w. The least j with x(i) < y(j) is φ(i), and there is no such j if φ(i) = n. The least i with y(j) < x(i) is ψ(j), and there is none if ψ(j) = n. Both maps are nondecreasing from {0,…,n} to itself, and for i, j < n:

- (T1) ψ(φ(i)) ≥ i+1 and φ(ψ(j)) ≥ j+1;
- (T2) if ψ(j) < n, then j < φ(ψ(j)).

(For T1: if φ(i) < n then x(i) < y(φ(i)). For T2: y(j) < x(ψ(j)).)

Let ε = (ε_1,…,ε_L) be a sequence of signs, L ≥ 3. A *closed walk with signs ε* in G_w is a sequence x_0, x_1, …, x_L = x_0 of vertices such that tp(x_{j−1}, x_j) = w if ε_j = +, and tp(x_j, x_{j−1}) = w if ε_j = −. Let f_j = φ if ε_j = + and f_j = ψ if ε_j = −. So the least q with x_{j−1}(p) < x_j(q) is f_j(p). In the other direction let g_j = ψ if ε_j = + and g_j = φ if ε_j = −; the least p with x_j(q) < x_{j−1}(p) is g_j(q). Put

F_ε = f_L ∘ … ∘ f_1 and B_ε = g_1 ∘ … ∘ g_L.

**Lemma 1.** There is a closed walk with signs ε in G_w if and only if F_ε(i) > i and B_ε(i) > i for all i < n.

*Proof.* If x_0, …, x_L is such a walk and q = F_ε(i) < n, then x_0(i) < x_L(q) = x_0(q), so q > i. The same holds for B_ε.

Conversely, suppose that there is no closed walk with signs ε. Consider the directed graph D with vertices (j,i), j ∈ ℤ/L, i < n, with an edge (j,i) → (j,i+1), and between the columns j−1 and j an edge from the smaller to the larger element, for every pair of elements, as prescribed by w and ε_j. If D had no directed cycle, one could number its vertices by different natural numbers increasing along the edges, and the columns would form a closed walk with signs ε. (Here L ≥ 3 is used: two columns are neighbours in only one way.) So D has a directed cycle. Lift it to columns j ∈ ℤ, with period L. It becomes a directed path from some (j,i) to (j+rL, i), r ∈ ℤ, with at least one edge.

*Claim.* Let a directed path lead from (j,i) to (j',i'). If j' > j, then i' ≥ f(i), where f is the composition of the maps f from column j to column j'. If j' < j, the same holds with the maps g. If j' = j, then i' ≥ i, and i' > i if the path has at least one edge.

We use induction on the number of edges. An edge inside a column increases i', and an edge that leads away from column j preserves the claim, because the maps are monotone and give the least possible index. Consider an edge from (j',i') to (j'−1,i'') with j' > j. Let u be the image of i in column j'−1 (u = i if j'−1 = j). By induction i' ≥ f_{j'}(u), so f_{j'}(u) < n, and the element u of column j'−1 is smaller than the element f_{j'}(u) of column j', which is at most the element i' of column j', which is smaller than the element i'' of column j'−1. So i'' > u. This proves the claim for j'−1 > j and for j'−1 = j. The case j' < j is symmetric.

By the claim r ≠ 0. Let r > 0 and let F be the composition of the maps f over one period starting in column j. Then F^r(i) ≤ i. As F is monotone, F(i) ≤ i (if F(i) > i, then F^r(i) ≥ … ≥ F(i) > i). Move the base to column 0: let h be the composition of the maps f from column j to the first column j' ≥ j that is a multiple of L, and u = h(i). Then F_ε(u) = h(F(i)) ≤ h(i) = u. Here u < n, because F(i) < n and n is a fixed point of all the maps. So F_ε(u) ≤ u with u < n. For r < 0 one gets B_ε(u) ≤ u in the same way. ∎

The last step of the proof also shows:

(R) The condition "F_ε(i) ≤ i for some i < n" does not change if ε is rotated cyclically.

*Odd cycles and closed walks.* A closed walk of odd length L contains an odd cycle of length at most L, and if there is an odd cycle of length at most L, L odd, then there is a closed walk of length exactly L (go back and forth along an edge). So G_w has no odd cycle of length at most 2k+1 if and only if it has no closed walk of length 2k+1.

## 3. Proof of Theorem 1

For w = t(s,n) the order of the elements is x(0), …, x(s−1), then x(s), y(0), x(s+1), y(1), …, x(n−1), y(n−1−s), then y(n−s), …, y(n−1). So

φ(i) = max(0, i−s) and ψ(j) = min(n, j+s+1) for i, j < n.

**The condition is sufficient.** Let n ≥ s²+s+1 and suppose that x_0, …, x_L = x_0 is a closed walk of odd length L ≤ 2s+1. Let u be the number of signs + and d the number of signs −. If the walk is run in the opposite direction, the signs are exchanged; so we may assume d < u. Then d ≤ s. Give the value −s to a sign + and the value s+1 to a sign −, and let S_j be the sum of the first j values. Then

S_L = −su + (s+1)d ≤ −s(d+1) + (s+1)d = d − s ≤ 0.

Choose the starting point where the partial sum is largest. Then S_j ≤ 0 for all j ≤ L. Let p_0 = n−1, and p_j = max(0, p_{j−1} − s) if ε_j = +, and p_j = p_{j−1} + s + 1 if ε_j = −. By induction on j

p_j ≤ max( n−1+S_j , max_{j'≤j} (S_j − S_{j'}) ).

Here n−1+S_j ≤ n−1, and S_j − S_{j'} ≤ (s+1)d ≤ s²+s ≤ n−1. So p_j ≤ n−1 for all j. Therefore p_j = f_j(p_{j−1}) in every step, and x_{j−1}(p_{j−1}) < x_j(p_j). It follows that x_0(n−1) < x_L(p_L) ≤ x_L(n−1) = x_0(n−1), a contradiction.

**The condition is necessary.** Let s < n ≤ s²+s, and let ε consist of s+1 signs + followed by s signs −. For i < n we have i < s(s+1), so φ^{s+1}(i) = 0 and F_ε(i) = ψ^s(0) = min(n, s(s+1)) = n > i. For B_ε we apply φ s times and then ψ s+1 times:

B_ε(i) = min(n, max(0, i−s²) + (s+1)²) ≥ min(n, i+2s+1) > i.

By Lemma 1 there is a closed walk of length 2s+1, and so an odd cycle of length at most 2s+1. ∎

**Remark (all lengths).** The same proof gives the odd girth of these graphs: the shortest odd cycle of the graph of t(s,n) has length min(2⌈n/(s+1)⌉+1, 2s+3). This was pointed out by the referee (see "Review" in NOTES.md).

*Proof.* We show for 1 ≤ j ≤ s: there is no odd cycle of length at most 2j+1 if and only if n ≥ j(s+1)+1. Let n ≥ j(s+1)+1 and L ≤ 2j+1. In the first part of the proof we now have d ≤ j ≤ s, so again S_L ≤ d−s ≤ 0, and S_{j''} − S_{j'} ≤ (s+1)d ≤ (s+1)j ≤ n−1. The rest does not change. Now let s < n ≤ j(s+1), and let ε consist of j+1 signs + followed by j signs −. For i < n we have i < j(s+1) ≤ (j+1)s, because j ≤ s. So φ^{j+1}(i) = 0 and F_ε(i) = min(n, j(s+1)) = n > i. Moreover B_ε(i) = min(n, max(0, i−js) + (j+1)(s+1)) ≥ min(n, i+j+s+1) > i. By Lemma 1 there is a closed walk of length 2j+1.

So if ⌈n/(s+1)⌉ ≤ s, this number is the least j ≤ s for which there is an odd cycle of length at most 2j+1. Otherwise there is no odd cycle of length at most 2s+1, and by Proposition 10 of Lambie-Hanson there is one of length 2s+3. ∎

## 4. Proof of Theorem 2, lower bound

**Lemma 2.** Let k ≥ 2 and let w be a type of width n such that G_w has no closed walk of length 2k+1. Let e ≥ 1 and let y_1, …, y_e ≥ 0 be integers with e + y_1 + … + y_e = k−1. Then there is i < n such that

- φ^{j−1}(i) − φ^j(i) ≥ y_j + 1 for all 1 ≤ j ≤ e, or
- ψ^{j−1}(i) − ψ^j(i) ≥ y_{e+1−j} + 1 for all 1 ≤ j ≤ e.

*Proof.* Let E = e+2 and (z_1, …, z_E) = (0, y_1, …, y_e, 0). Let A_z be the sign sequence (+−)^z +, of length 2z+1. Let

ε = A_{z_1} A_{z_2} … A_{z_E} (−)^{E−1}.

Its length is 2(y_1+…+y_e) + 2E − 1 = 2(k−1−e) + 2e + 3 = 2k+1. There is no closed walk with signs ε. By Lemma 1, F_ε(i) ≤ i for some i, or B_ε(i) ≤ i for some i.

*Case 1: F_ε(i) ≤ i.* Follow i through the composition. Let s_0 = i. For l = 1, …, E let p_l = (ψφ)^{z_l}(s_{l−1}) and s_l = φ(p_l). Let r_E = s_E and r_{l−1} = ψ(r_l) for l = E, …, 2. Then r_1 = F_ε(i) ≤ i. All these numbers are less than n, because n is a fixed point of φ and ψ. By (T1), p_l ≥ s_{l−1} + z_l.

(a) r_{l−1} ≥ p_l + 1 for 2 ≤ l ≤ E. Indeed r_l ≥ s_l holds for l = E, and if it holds for l, then r_{l−1} = ψ(r_l) ≥ ψ(s_l) = ψ(φ(p_l)) ≥ p_l + 1 > s_{l−1}.

(b) Let e_m = φ^m(i). Then s_m ≥ e_m for 0 ≤ m ≤ E, by induction: s_m = φ(p_m) ≥ φ(s_{m−1}) ≥ φ(e_{m−1}).

(c) r_m ≤ e_{m−1} for 1 ≤ m ≤ E. For m = 1 this is r_1 ≤ i. For m ≥ 2, r_{m−1} = ψ(r_m) < n, so r_m < φ(r_{m−1}) by (T2), and φ(r_{m−1}) ≤ φ(e_{m−2}) = e_{m−1}.

For 2 ≤ l ≤ E−1 we get e_{l−2} ≥ r_{l−1} ≥ p_l + 1 ≥ s_{l−1} + z_l + 1 ≥ e_{l−1} + z_l + 1. With j = l−1 this is the first alternative.

*Case 2: B_ε(i) ≤ i.* Let ŵ be the word that arises from w by exchanging a and b. Its maps are φ̂ = ψ and ψ̂ = φ. By definition B_ε, formed with w, is F_{ε'}, formed with ŵ, where ε' is ε read backwards. Each A_z is a palindrome, so ε' = (−)^{E−1} A_{z_E} … A_{z_1}. This is a cyclic rotation of A_{z_E} … A_{z_1} (−)^{E−1}. By (R) we can apply Case 1 to ŵ and to the sequence (0, y_e, …, y_1, 0). This gives the second alternative. ∎

**Proof of the lower bound.** Let k ≥ 2, n = W(k), and let w be a type of width n as in the definition of W(k). Lemma 2 with e = 1 and y_1 = k−2 gives n > k−1, so n ≥ k. If 2n ≥ (k+2)², the lower bound is clear; so let 2n < (k+2)². Let

e = ⌈(k−1)/2⌉, Y = ⌊(k−1)/2⌋, m = ⌈2 ln(k+2)⌉.

If m > e, then m > (k−1)/2, and k(k−2)/(11m) ≤ 2k(k−2)/(11(k−1)) < k ≤ n. So let m ≤ e. Let t = ⌊Y/m⌋. For every set S ⊆ {1,…,e} with m elements let y^S be the sequence with y_j = t for j ∈ S and y_j = 0 for j ∉ S, except that Y − mt is added to the entry at min S. Then e + Σ y_j = e + Y = k−1, and Lemma 2 applies to y^S. So for every S there is a pair (φ,i) or (ψ,i) as in the lemma; we say that this pair serves S.

*How many sets can one pair serve?* Let (φ,i) serve at least one set. Then the differences φ^{j−1}(i) − φ^j(i), 1 ≤ j ≤ e, are all positive, and their sum is at most i < n. So fewer than n/(t+1) indices j have a difference of at least t+1. If (φ,i) serves S, then S is contained in the set of these indices. So (φ,i) serves at most C(N,m) sets, with N = ⌊n/(t+1)⌋ and C the binomial coefficient. The same holds for (ψ,i), with S replaced by its mirror image {e+1−j : j ∈ S}.

There are 2n pairs. Hence C(e,m) ≤ 2n·C(N,m). In particular N ≥ m. If N < e, then C(e,m)/C(N,m) ≥ (e/N)^m, and so N ≥ e·(2n)^{−1/m}; if N ≥ e this is clear. As 2n < (k+2)² and m ≥ 2 ln(k+2), we have (2n)^{−1/m} > 1/2.7183. Finally t+1 > Y/m. So

n ≥ (t+1)N > (Y/m)·e/2.7183 ≥ k(k−2)/(4·2.7183·m) ≥ k(k−2)/(11m),

because eY ≥ ((k−1)²−1)/4 = k(k−2)/4. ∎

The bound of Theorem 2 is better than the simple bound W(k) ≥ k only for k ≥ 113; its interest is the order of growth. For large k the proof gives W(k) ≥ (1/(8·2.7183) + o(1))·k²/ln k.

## 5. Proof of Theorem 3

The set [ℕ]^n with the lexicographic order has type ω^n. We identify it with ω^n. For n = 0 it has one element.

**Lemma 3.** Call H ⊆ [ℕ]^n *large* if n = 0 and H ≠ ∅, or if n ≥ 1 and for infinitely many p the set H_p = {z : p⌢z ∈ H} is large (as a set of (n−1)-tuples). A set H of type ω^n is large, and a large set has type ω^n.

*Proof.* If H is large, its type is ω^n by induction: it is a sum of ω many ordinals of which infinitely many are ω^{n−1} and none is larger. Conversely let H not be large, n ≥ 1. By induction only finitely many H_p have type ω^{n−1}, and the others have smaller type. The type of H is a finite sum of ordinals at most ω^{n−1}, followed by a sum of ω many ordinals less than ω^{n−1}, which is at most ω^{n−1}. So it is less than ω^n. ∎

**(i) ⇒ (ii).** Let w be a type of width W = W(k) ≤ n such that G_w has no odd cycle of length at most 2k+1. Join two n-tuples if their first n−W entries are the same and the remaining W-tuples are joined in G_w. The vertices of a cycle have the same first n−W entries, so there is no odd cycle of length at most 2k+1. Let H have type ω^n. By Lemma 3 it is large. Choose the first n−W entries p with H_p large in each step, the same for x and y. Then choose the remaining entries of x and y in the order given by w, each larger than all the entries chosen before and such that the corresponding section of H stays large. This is possible because at each step there are infinitely many candidates. So x, y ∈ H are joined, and H is not independent.

**(ii) ⇒ (i).** Let G be a graph as in (ii) on [ℕ]^n. The *pattern* of a pair (x,y) of different n-tuples is the word that has, for each element of x ∪ y in increasing order, the letter a, b or c if the element is only in x, only in y, or in both. There are finitely many patterns. By Ramsey's theorem, applied once for each pattern, there is an infinite M ⊆ ℕ such that for x, y ∈ [M]^n it depends only on the pattern of (x,y) whether x and y are joined.

Choose pairwise disjoint infinite sets M_σ ⊆ M, one for each increasing sequence σ of fewer than n elements of M. Let H be the set of x ∈ [M]^n with x(i) ∈ M_{(x(0),…,x(i−1))} for all i < n. H is large, so it has type ω^n, and some x, y ∈ H are joined. Let c be the length of the longest common initial segment of x and y. If x(i) = y(j), then the sets M_σ that contain them are the same, so i = j and x, y agree before i, and therefore also at i; so i < c. Hence the pattern of (x,y) is the letter c repeated c times, followed by a disjoint type w' of width n' = n−c ≥ 1. Fix the first c elements of M and let M' be the set of the other elements of M. All pairs of n-tuples in M that begin with these c elements and continue with z, z' ∈ [M']^{n'}, tp(z,z') = w', are joined in G. So G_{w'} is isomorphic to a subgraph of G, and it has no odd cycle of length at most 2k+1. This gives W(k) ≤ n' ≤ n. ∎

## 6. Small values

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| W(k) | 3 | 6 | 10 | 15 | 21 | 27 | ≤ 35 | ≤ 44 |
| (k+1)(k+2)/2 | 3 | 6 | 10 | 15 | 21 | 28 | 36 | 45 |

*Upper bounds.* The words below have the property for the k given. `check.py` verifies this for all of them (Lemma 1 and all sign sequences of length 2k+1), and for k ≤ 6 also without Lemma 1 (acyclicity of the graph D).

- k = 1: aababb
- k = 2: aabaabababbb
- k = 3: aabaababaababababbbb
- k = 4: aabaaababaabaababababbabbbbabb
- k = 5: aabaaababaaababaabababababbabbabababbbbabb
- k = 6: aabaababaaabababaabaababababaabababababbbabbababbbabbb
- k = 7: aabaaaabababaaabaabababaabaabababaabbabbabbabababbabbbababbabbababbabb
- k = 8: aaabaabababaaababababaaabaaabababaabbaabaababaababbabbabbabbabbbaababbbbabbababbababbabb

They were found by a local search. For k ≥ 7 I do not know whether they are shortest. That (k+1)(k+2)/2 is not always the least n was already noted in the submission qazkru, with a word of width 27 for k = 6.

*Lower bounds.* If some type of width n has the property for k, then some type of width n+1 has it: put ab in front of the word; a closed walk for the new word gives a closed walk for the old one if the first entry of each tuple is deleted. So it is enough to exclude the width W(k)−1. This was done in two ways.

- *SAT solver, k = 3, 4, 5, 6 with n = 9, 14, 20, 26.* `sat.py` writes the statement "some type of width n has the property for k" as a propositional formula, with Lemma 1. The solver CaDiCaL finds that it has no model, and the program drat-trim verifies the proof that CaDiCaL writes (output in `logs/run_all.txt`). For k = 6 the formula has 206,708 variables and 5,752,817 clauses. At the widths W(3) = 10 and W(4) = 15 the same program finds models, and `check.py` accepts the words. So W(6) = 27 rests on Lemma 1, on the program `sat.py` and on drat-trim.
- *Exhaustive search, k ≤ 5.* `search.c` goes through all words, up to the exchange of a and b and reversal, which do not change the property. Result: no word for k = 1, n = 2; k = 2, n = 5; k = 3, n = 9; k = 4, n = 14 (all 20,058,300 words that begin with a); k = 5, n = 20 (all 68,923,264,410 words that begin with a, in 256 parts by the first nine letters). For k = 4 and k = 5 a word was skipped if its mirror image (read backwards, with a and b exchanged if necessary so that it begins with a) belongs to an earlier part. The case k = 5 took 27 minutes on 12 processor cores; `logs/search_k5_n20.txt` has the 256 results.

The referee of this text also excluded the widths 2, 5, 9, 14 for k = 1, 2, 3, 4 with a program that does not use Lemma 1 and does not skip mirror images. `check.py` does this for n ≤ 2, n ≤ 5 and n ≤ 8.

The encoding in `sat.py` and the proof of W(6) = 27 are due to this referee, another instance of the same model. I read the encoding against Lemma 1 and ran it again.

## 7. What is not settled

- Whether the factor 1/log k in Theorem 2 can be removed, or whether W(k) = o(k²). The proof uses only the sign sequences of Lemma 2.
- The exact value of W(k) for k ≥ 7.
- Nothing is said about Problem 591 itself, or about the powers ω^{ω^α} with α ≥ 1.

## 8. The most delicate places

1. Lemma 1: the claim about directed paths in the lifted graph, in particular the step back towards the first column.
2. Lemma 2, steps (a)–(c), and in Case 2 the exchange of a and b together with the cyclic rotation.
3. The count: a pair (φ,i) serves only sets inside one fixed set of fewer than n/(t+1) indices.
4. Theorem 3, (ii) ⇒ (i): patterns with common elements. The set H is chosen such that common elements form a common initial segment.

## 9. Sources, and what was read

- C. Lambie-Hanson, D. Uhrik, arXiv:2312.01828. Read: section 2. Theorem 2.4 repeats the bound n ≥ 2s²+1 of Erdős and Hajnal, and the remark after it says that "the precise minimal value for this n will not be important for the results here".
- C. Lambie-Hanson, *Disjoint type graphs with no short odd cycles*, arXiv:2004.04189 (2020). Read completely. The definition of the types, the bound 2s²+3s+1 (Theorem 5) and the cycles of length 2s+3 (Proposition 10) are from there.
- C. Lambie-Hanson, *On the growth rate of chromatic numbers of finite subgraphs*, arXiv:1902.08177. Section 2 read. Its Theorem 2.4 quotes the bound n ≥ 2s²+1 from Erdős and Hajnal.
- P. Erdős, A. Hajnal, *On chromatic number of graphs and set-systems*, Acta Math. Acad. Sci. Hungar. 17 (1966), 61–99. Not read; quoted from the two papers above.
- C. Avart, T. Łuczak, V. Rödl, *On generalized shift graphs*, Fund. Math. 226 (2014), 173–199. Not read; cited after Lambie-Hanson and after M. Riis, *The Generalised Shift Graph*, arXiv:1704.04399 (first sections read).
- Submission qazkru on Problem 591 and the repository ToskElCalcetin/erdos-lean (folder problems/Erdos591/OddCycles), December 2026. The description and the statement of the Lean theorem were read; the Lean proof was not checked here. The upper bound in Theorem 2, the case (i) ⇒ (ii) of Theorem 3 for n ≥ (k+1)(k+2)/2 and a lemma like Lemma 3 are from there.
- E. Specker, *Teilmengen von Mengen mit Relationen*, Comment. Math. Helv. 31 (1957), 302–314. Not read; the theorem is quoted from the submission and from surveys.
- R. Schipperus, *Countable partition ordinals*, Ann. Pure Appl. Logic 161 (2010), 1195–1215. Not read; not used.
- The SAT solver CaDiCaL (A. Biere and others, github.com/arminbiere/cadical) and the proof checker drat-trim (M. Heule and others, github.com/marijnheule/drat-trim), used in section 6.

Proved by hand by Claude Opus 5.6 (Claude Code) at the request of Daniel Seijo, with computer searches for section 6. No human mathematician has checked it.
