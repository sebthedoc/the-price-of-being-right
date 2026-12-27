# Condorcet winning sets of three candidates: at most 13 voters

## Claim

A part: with at most 13 voters, and any number of candidates, three candidates always suffice: there is a set of at most three such that no other candidate is ranked above all of them by half or more of the voters. So a counterexample needs at least 14 voters. With at most five voters two candidates suffice, which cannot be raised to six voters, by an example of Geist.

## Status

Paper proof written by one AI session and read by a second AI session. Not machine-checked; no human referee. The proof combines Scarf's lemma with an elementary count and may be known to specialists. We found no earlier statement for up to 13 voters. No priority is claimed. (For up to five voters the bound of three already follows from Elkind, Lang and Saffidine.)

## Update, 28 December 2026

Whether three candidates always suffice is no longer open: "Elections with Condorcet Dimension 4" (hexagon:2611.00898v1, 23 November 2026, https://hexagonmath.org/abs/2611.00898v1) constructs an election in which they do not (AI-generated manuscript with a claimed Lean formalisation; not checked by us). The best known upper bound is five. A further record states that three suffice with at most eleven candidates (hexagon:2611.01002v1, not checked by us); with our bound, a counterexample needs at least 12 candidates and at least 14 voters. Still open: the smallest number of voters for which three candidates fail, and whether four always suffice.

## Theorem and proof

An election has n voters with strict rankings of m candidates. A set W of candidates is a Condorcet winning set if no candidate outside W is ranked above all of W by n/2 or more voters.

**Theorem.** Every election with at most 13 voters, with any number of candidates, has a Condorcet winning set of at
most 3 candidates. With at most 5 voters, 2 candidates suffice.

**Proof.** Let V be the n voters and q = ceil(n/2). Take the hypergraph on V whose edges are the pairs e = (S, c),
S a set of q voters, c a candidate. Voter i ranks the edges containing i by how i ranks c (ties broken arbitrarily).
Fix any capacities b_i > 0. By Scarf's lemma (in the form of Aharoni and Fleiner, "On a lemma of Scarf", 2003) there
is a stable fractional b-matching w >= 0: load(i) = sum of w(e) over e containing i is at most b_i, and every edge e
has a member i with load(i) = b_i made up entirely of edges that i ranks at least as high as e.

Let T be the set of saturated voters (load = b_i), E the support of w, F a subfamily of E covering T, and W the
candidates of the edges in F.

*W is a winning set.* Suppose c not in W is preferred to all of W by every voter of a q-set S, and put e = (S, c).
Stability gives i in S, saturated, with all support edges at i ranked at least as high as e. Since i is in T, some
f = (S', c') in F contains i. So i ranks f at least as high as e, and c' != c (as c' is in W): i prefers c' to c.
Contradiction.

*A small cover F exists.* The total weight is at most sum(b)/q, because each edge loads q voters.

- n odd, b = 1. For R contained in T, the sum over e of w(e)|e and R| equals |R|, so some support edge contains at
  least |R| q / n voters of R. Pick greedily: the number left uncovered goes n -> at most n - q -> at most
  floor(R (n - q) / n) after each further edge. n = 7: 7,3,1,0. n = 9: 9,4,1,0. n = 11: 11,5,2,0.
  n = 13: 13,6,2,0. n = 5: 5,2,0. Smaller odd n need no more.
- n even, q = n/2, b = (1, ..., 1, d) with d < 1 (the last voter v is nearly ignored). Total weight <= (n-1+d)/q.
  If v is in T, take first a support edge containing v; at most q unit voters of T remain. If v is not in T, any
  support edge of maximal intersection with T leaves at most q - 1. From then on each edge covers more than half of
  the remaining voters R (because |R| q / (n-1+d) > |R|/2) and at least |R| q / (n-1+d).
  Uncovered unit voters after each edge, worst case: n = 6: 3,1,0. n = 8: 4,1,0. n = 10: 5,2,0. n = 12: 6,2,0.
  So 3 edges in every case, and 2 edges for n = 2 and n = 4. QED

The bound "2 for n <= 5" is sharp, because of Geist's 6-voter example.
