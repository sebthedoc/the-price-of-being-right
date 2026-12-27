# Dynamic item prices for paving rank buyers with disjoint bases

Research note, 27 December 2026. Partial result: the general gross-substitutes question remains open. Paper proof written by one AI session and read by a second AI session, with computer tests on small cases. Not machine-checked; no human referee. No priority is claimed.

For two buyers this is already covered by D. Ireland, Prices for two matroid buyers (December 2026 preprint, https://github.com/dylanireland/matroid-prices-paving): two buyers, one matroid paving or co-paving, the other arbitrary, any paving rank, also without disjoint bases. We found no earlier proof for three or more buyers; the search was not exhaustive.

## Statement

Let buyer i value S at a positive buyer-specific constant times its rank in a paving matroid M_i of rank r_i >= 2 on the goods. Paving means every set of size less than r_i is independent. Suppose the matroids admit pairwise disjoint bases, one per buyer. Then dynamic nonnegative item prices attain optimal welfare for every order and tie-breaking. Ranks may differ and the number of buyers is arbitrary.

We can keep just the union E of disjoint bases, pricing surplus goods above every marginal value throughout. Write n for the number of buyers. It suffices to find a single ordering of E such that for each possible first buyer its greedy basis leaves disjoint bases for the others. Indeed, post strictly increasing prices in that order between zero and the smallest buyer multiplier. Positive prices exclude dependent bundles, augmentation forces full rank, and matroid greedy with distinct prices selects the unique cheapest basis. Restriction after a sale preserves paving and the original ranks of the remaining buyers by the extension property. Recurse, handling a single buyer directly.

## A Hall invariant for the shared prefix

Assume n >= 2 and |E| = sum r_i. Let P_t be the first t items chosen and E_t its complement. Put

    b_j = max_{i != j} (r_i - 1)
    F_j(t) = E_{min(t,b_j)}.

For each j offer as possible sets all C_j = F_j(t) minus H, where H ranges over hyperplanes of M_j. Maintain the following invariant for every proper subset J and every selection of one possible set per member. For J equal to all buyers, require it only for selections in which at least one buyer uses the global complement E minus H instead of F_j(t) minus H. Such a designated global choice stays fixed in the next step. Global choices are also allowed in proper subsets, since enlarging sets preserves the inequality.

    |union_{j in J} C_j| >= |J|.                              (1)

At zero the disjoint bases witness this, since every basis meets every hyperplane complement. Call an equality a tight system and its union a tight set. Different hyperplanes intersect in at most r_j - 2 elements by paving. Hence two choices from different hyperplanes for j have union of size at least

    |F_j(t)| - r_j + 2 >= 2n - 1,                              (2)

since at most r_i - 1 goods have been removed for some i distinct from j, and the other n - 2 ranks are at least two. For a shrinking buyer (t < b_j) this bound improves to 2n.

Two useful consequences follow.

* Within local tight systems of size at most n - 1, each buyer has only one possible participating choice, by (2). The union of all their tight sets has size at most n. In fact whenever choices agree on shared buyers, adjoining a system on J to systems covering K adds at most |J minus K| goods, by (1) on the shared buyers.
* For t < max_i (r_i - 1), we can append a good from E_t preserving (1) and avoiding every tight set of size at most n - 1.

To prove the second assertion, consider all proper local tight systems and only those full tight systems that could lose a good from their union in the next step. Call these the protected systems. Avoiding their unions suffices since a single step removes at most one good from any union. There are at least 2(n - 1) + 2 goods in E_t.

For each shrinking j, its participating hyperplanes agree across protected systems. Indeed disagreement would require two disjoint size-n unions by the strengthened (2). Every shrinking buyer would then have different hyperplanes in the two systems and its choices would fill both unions. Neither system could designate a shrinking buyer as global, since a fixed choice filling the union prevents any loss. At most one buyer h is frozen at this step, since only a unique largest rank can have t >= b_h. Both systems would have to designate h as global. But two distinct global choices for h have union size at least |E| - r_h + 2 >= 2n, so these too would fill the respective unions, a contradiction.

If a frozen h has different hyperplanes in two protected systems of sizes a and b, at least a + b - n - 1 shrinking buyers are shared. Their shared local choices imply intersection of size at least a + b - n - 1 by (1). Thus the union has size at most n + 1, contradicting (2) for n >= 3.

To implement avoidance, use only the local parts of the protected unions. Any good outside these local parts is fixed by a designated global choice. With agreement of hyperplanes the local parts together have size at most n: if a full system occurs it contains every participating local choice, and otherwise apply the proper-system bound above. For n = 2 with frozen h, the sole shrinking buyer has at most one participating local choice of size at most two, and h has at most one local singleton by (2). Avoid the shrinking choice and this singleton, at most three goods. This protects all possible losses and all proper local tight sets. This proves the prefix assertion.

## What can block a completion?

For buyer i the first r_i - 1 goods are independent. At time u = r_i - 1 let H_i be their closure, a hyperplane. Its next greedy purchase is the first good in A_i = E minus H_i. For each j distinct from i we have F_j(u) = E_u. Let T_i be the union of all local tight sets at u on subsets of buyers excluding i.

Any x in A_i outside T_i is safe. Indeed, if E_u minus x cannot be partitioned into bases of the others, the matroid union theorem gives a subset X thereof with sum of their ranks on X strictly less than |X|. (Partition into independent sets suffices by total cardinality.) No individual rank on X can equal |X|. By paving each deficient buyer j has rank exactly r_j - 1 on X, and X is contained in its closure hyperplane. Writing J for these deficient buyers, we have

    |X| > |E_u| - 1 - |J|,    hence    |E_u minus X| <= |J|.

The J local complements are contained in E_u minus X and by (1) their union fills it. Thus x belongs to T_i, a contradiction.

Apply the prefix assertion until t = max_i (r_i - 1). Every proper local tight system remains unchanged once tight, since its choices can only shrink and no good of its union is appended. Thus the original T_i systems persist, and every buyer already completed chose safely.

## Ordering the tail

Consider the still unfinished buyers I. Their A_i avoid the entire prefix and any tail items already placed. Keep T_i as defined at u, and let T be their union over I. If some A_i has a good outside T, append it. Every buyer completing now is safe. Otherwise all A_i lie in T, which has size at most n by the proper-system bound. Work with the invariant at the end of the prefix, unchanged throughout this tail argument.

Let J be the buyers participating in the systems defining T. Each has a consistent local choice C_j across these systems. For i in I intersect J this choice equals A_i: both lie in T, so (2) forces the same hyperplane, and A_i avoids the prefix. For i in I outside J use A_i as its choice. These sets for J union I have distinct representatives by Hall's theorem and (1), since every unfinished buyer uses a global choice and I is nonempty. Every constituent tight system defining T_i uses up its entire union in this matching, with representatives of buyers other than i.

There is a representative of an unfinished buyer safe for every unfinished buyer who would take it. To see this, draw an arc from i to k among unfinished buyers if i's representative lies in A_k intersect T_k. An arc forces i into a constituent tight system for k, excluding k. In the directed graph on all matched buyers with edges from a buyer to owners of representatives in its choice, that system is closed under outgoing edges. Thus k reaches i but i cannot reach k. Each drawn arc strictly reverses reachability between distinct strongly connected components, so the drawn graph is acyclic. Append the representative of a sink. It is still available and completes at least that sink safely. Repeat with fewer unfinished buyers, then append unused goods arbitrarily. This proves the statement.

## Scope and checks

The proof needs the rank lower bound in (2) and the existence of disjoint bases at initialization. It does not settle general matroid ranks, general weighted ranks, or gross substitutes. No priority is claimed.

The distinction between local and global choices matters. For three identical rank-two matroids with two parallel classes of size three, deleting any item destroys the all-local full Hall inequality for one class. The global version survives. The accompanying single-process check (`python3 check.py`) tests existence of the first prefix step over all triples of loopless rank-two matroids on six goods up to relabeling the first partition and swapping the last two buyers, allowing repetitions. Of 205030 rows, 204728 passed initial Hall and all these admitted the step. This only tests the first step, not the general proof.

## Literature

* D. Ireland, Prices for two matroid buyers (December 2026 preprint, https://github.com/dylanireland/matroid-prices-paving): the two-buyer case, under weaker assumptions.
* [Cohen-Addad et al., v2](https://arxiv.org/pdf/1511.05646v2), p. 3 and the dynamic item pricing definition, ask whether GS suffices for optimal welfare. Prices are reset before the next buyer arrives. [Berger, Eden and Feldman, v3](https://arxiv.org/pdf/2002.06863v3), p. 6 and Definition 2.1, repeat the question and require nonnegative item prices with every demand of every possible next buyer extendible to an optimum. Induction uses this condition anew after a sale. Their Theorem 1.2 covers up to three multi-demand buyers and Theorem 3.5 characterizes legal allocations in their multi-demand setting.
* [Pashkovich and Xie](https://arxiv.org/pdf/2201.12869), Sections 2 and 7 to 9, already state the four-player, at-most-two-optima and tri-demand cases (Theorems 7.7, 8.9, 9.25). Observe their market assumptions including full allocation and positive assigned values. Top-k additive values are different from general budget-capped additive values.
* [Bérczi et al.](https://arxiv.org/abs/2007.08759), Conjecture 1 and Theorems 1 and 2, treats two matroids, including a restricted partition case and the case where both are strongly base orderable. The search through 2026-12-27 found no resolution of the full GS question or matching general paving theorem. This was a targeted search, not an exhaustive bibliography.
