"""Writes the statement "some type of width n has the property for k" as a CNF file.

usage: python3 -I sat.py K N FILE.cnf         write the formula
       python3 -I sat.py K N --model OUTPUT   read the word from the output of a
                                              solver that found a model

UNSATISFIABLE means W(K) > N. The formula uses Lemma 1 of PROOF.md:

  A type w has the property for k if and only if for every sign sequence eps of
  length L = 2k+1 there are indices p_0, ..., p_{L-1} with
      x_j(p_j) < x_{j+1}(p_{j+1})   for all j (mod L)
  either for eps or for eps read backwards with all signs exchanged.
  (Such a cycle of inequalities exists if and only if F(i) <= i for some i, where
  F is the composition of the transport maps: take p_0 = i and always the least
  possible next index. For the reversed sequence F is the map B of Lemma 1.)

Variables:
  o[a][b]     x(a) < y(b) in the type; the clauses make o a staircase, and every
              staircase is a type. o[0][0] is true: the word begins with the
              letter a (the exchange of a and b does not change the property).
  ge[j][v]    p_j >= v, for each chain.
One sign sequence is taken from each class under rotation and under the reversal
above; this is allowed by (R) in PROOF.md.

The encoding is by the referee of this text, another instance of the same model.
"""
import sys


def formula(k, n):
    L = 2 * k + 1
    clauses = []
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    o = [[new() for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if b + 1 < n:
                clauses.append((-o[a][b], o[a][b + 1]))
            if a + 1 < n:
                clauses.append((-o[a + 1][b], o[a][b]))
    clauses.append((o[0][0],))

    full = (1 << L) - 1

    def rotate(e):
        return ((e << 1) | (e >> (L - 1))) & full

    def reverse_negate(e):
        return sum(1 << (L - 1 - j) for j in range(L) if not e >> j & 1)

    seen = set()
    classes = []
    for e in range(1 << L):
        if e in seen:
            continue
        classes.append(e)
        f, g = e, reverse_negate(e)
        for _ in range(L):
            seen.add(f)
            seen.add(g)
            f, g = rotate(f), rotate(g)

    def chain(switch, e):
        """if switch is true, there is a cycle p_0, ..., p_{L-1} for the signs e"""
        ge = [[None] + [new() for _ in range(1, n)] for _ in range(L)]
        for j in range(L):
            for v in range(1, n - 1):
                clauses.append((-ge[j][v + 1], ge[j][v]))
        for j in range(L):
            q = (j + 1) % L
            for a in range(n):
                for b in range(n):
                    # p_j >= a and p_q <= b imply x_j(a) < x_q(b)
                    c = [-switch]
                    if a > 0:
                        c.append(-ge[j][a])
                    if b + 1 < n:
                        c.append(ge[q][b + 1])
                    c.append(o[a][b] if e >> j & 1 else -o[b][a])
                    clauses.append(tuple(c))

    for e in classes:
        s, t = new(), new()
        clauses.append((s, t))
        chain(s, e)
        chain(t, reverse_negate(e))
    return count, clauses, len(classes)


def word(n, path):
    """the word that belongs to the variables o in a solver output ('v' lines)"""
    true = set()
    with open(path) as f:
        for line in f:
            if line.startswith('v'):
                true.update(int(t) for t in line.split()[1:] if int(t) > 0)
    # number of a's before the b with index b
    before = [sum(a * n + b + 1 in true for a in range(n)) for b in range(n)]
    out, used = [], 0
    for m in before:
        out.append('a' * (m - used) + 'b')
        used = m
    return ''.join(out) + 'a' * (n - used)


def main():
    if len(sys.argv) == 5 and sys.argv[3] == '--model':
        print(word(int(sys.argv[2]), sys.argv[4]))
        return
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    k, n = int(sys.argv[1]), int(sys.argv[2])
    count, clauses, classes = formula(k, n)
    with open(sys.argv[3], 'w') as f:
        f.write('p cnf %d %d\n' % (count, len(clauses)))
        f.writelines(' '.join(map(str, c)) + ' 0\n' for c in clauses)
    print('k=%d n=%d: %d classes of sign sequences, %d variables, %d clauses'
          % (k, n, classes, count, len(clauses)), flush=True)


if __name__ == '__main__':
    main()
