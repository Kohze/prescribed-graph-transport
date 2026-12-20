# Review notes

This is an internal, AI-assisted review record and a guide to independent evaluation.

## Questions for a referee

1. **Can one discard all but one clique even if the row contains many hits?** The proof of Lemma 4 uses expected lost moment. A union bound over all pairs would give an unnecessary degree restriction. The neighborhoods of two high-mass vertices must have a large intersection on every retained outcome. For each vertex, the possible conflicting nonneighbors then number at most D divided by the overlap fraction. The indicator of such a conflict is independent of the mark at that vertex. The pruned variables themselves may have lost the original dependency graph.
2. **Does exact covariance require a separate reserve law?** Lemma 5 uses vertex slack only on subsequences with allocations bounded away from zero. Then a positive proportion of the vertices have enough slack to add independent bounded noise. On subsequences where the normalized coefficient vanishes, only the upper bound and nonemptiness are needed.
3. **Can many tiny shares of an event spoil the expansion?** The lower construction bounds the total probability over all cliques, and separately the cost at every vertex, using the number of other activated cliques. Within one activated clique, the sum of omitted shares has size bounded by a constant times the cutoff even when individual shares differ widely. For q greater than one the cutoff is one and the displacement grows on a logarithmic scale. For q equal to one the cutoff tends to zero.
4. **Do the two analytic inputs have the same centering?** They do not. Equation (8) uses the centered tail. Equation (10) uses the uncentered tail. The lower proof takes z fixed before approaching the supremum for q equal to p. A uniform assertion for arbitrarily large z is unnecessary.
5. **How is the finite grid justified for large p?** The covariance tolerance includes an extra 1/n to cover rounding independently of the moment scale. Feasibility imposes joint marginal factorizations for all graph-separated sets. Pairwise independence alone would change the problem.
6. **Does the semidefinite bound capture every law?** The scalar gap on a five-cycle rules this out. The proof rounds to signs and bounds the change in three correlations. No independence of centered signs is used. The semidefinite approximation becomes sharp for diffuse covariance. The fixed-dimension transport limit must be taken separately.

## Check coverage

CliqueSelection.lean verifies common_mass, large_overlap, survive_clique, pair_count and few_candidates for the finite selection argument. It also verifies sign_triangle, scalar_tangent, gap_pos and lag_gap. The last result assumes the correlation estimates and derives the stated positive lower bound. The code does not derive these estimates from random variables, prove the limiting selection loss, or establish the transport expansions. The checker uses warnings as errors, compares the named statements with the audit list, checks reported axioms and runs leanchecker on the compiled module.

verify.py uses exact arithmetic. It checks matching feasible vertex weights and clique prices on a star, a cycle, their strong product, complete graphs and graphs with a matching removed. It enumerates the sign configurations on a pentagon and rational instances of the scalar inequality. It also examines every labelled graph on five vertices with ternary mark vectors and several thresholds. These controls can expose finite bugs but cannot certify limits or priority.

## Status

Independent specialist review of equations (8) and (10) in their source preprints is the main remaining validation need for the transport consequences. The additive approximation also leaves the correct smaller scale open for sequences on which the leading coefficient vanishes.
