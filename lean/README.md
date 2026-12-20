# Conditional negative correlation for incomplete blocks

## Main statement

[Goldman.goldman](Goldman/Finish.lean) states Goldman's Conjecture 1, equation (5), for every complex matrix `Z` with `Zᴴ * Z = 1`, with `1 < p < N` and `2 ≤ n`. The theorem returns the positivity of both conditioning probabilities and the inequality between the two ratios.

* `Fin N` numbers the ground set from zero. The first `k` blocks have indices `i` with `i.val < k`.
* [Goldman.prob](Goldman/Law.lean) sums the squared complex norms of the determinants of the selected rows, in increasing order, over exactly the `p`-element samples satisfying the event. `Goldman.prob_univ` proves normalization.
* `Goldman.D A S` means that `A` is not contained in `S`. [Goldman.C](Goldman/Finish.lean) requires this for each of the first `k` blocks. Blocks are pairwise disjoint and need not exhaust the ground set. The target block may be empty. Positivity of the full conditioning event is the only probability assumption.
* `Goldman.goldman_family` compares any two nested families of conditioning blocks.

## Reproduction

Use Lean `v4.33.1` and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The dependency revisions are recorded in [lake-manifest.json](lake-manifest.json). In a fresh checkout with Elan installed, run the commands below from this directory. Fetching the mathlib cache is optional.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Goldman
lake env lean Audit.lean
sha256sum -c SHA256SUMS
```

[Audit.lean](Audit.lean) prints the key definitions, the theorem types and the axioms of the exported theorems. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Proof guide

In [Basic](Goldman/Basic.lean), `q J T K` is the signed sum of principal minors with the points in `T` forced into every minor and the blocks of `J` treated by inclusion–exclusion. The paper's unforced polynomial is `q J ∅`. The real part in `md` lets the definition apply to arbitrary complex matrices. All principal minors of a Hermitian matrix are real. `Dom` records positivity for every subfamily. The theorems supply the positive definiteness or semidefiniteness of the matrix separately.

1. [Binet](Goldman/Binet.lean), [Weighted](Goldman/Weighted.lean) and [Projector](Goldman/Projector.lean) prove the projection law's inclusion identity. The proof scales the rows indexed by a fixed set, clears inverse powers of a scalar and evaluates at zero. [Law](Goldman/Law.lean) identifies the signed sums with event probabilities.
2. [Minor](Goldman/Minor.lean) proves that a rank-one update is affine in its coefficient. Thus the unit finite difference `delta` and its mixed difference give exactly the coefficients used for the logarithmic derivatives `g` and `lam` in the paper. [Family](Goldman/Family.lean) supplies the deletion identity for one conditioning block.
3. [Pivot](Goldman/Pivot.lean) and [QPivot](Goldman/QPivot.lean) eliminate one forced point by a Schur complement. The ambient dimension stays fixed by restoring a unit diagonal entry at the eliminated index. [Lift](Goldman/Lift.lean) proves the one-coordinate version of Lemma 3 for a nonzero real pivot of either sign. Its auxiliary files use nonzero complex rescalings of the two test vectors and real shears to prove the required two-dimensional inequality.
4. [PinBasic](Goldman/PinBasic.lean), [Negative](Goldman/Negative.lean), [Mix](Goldman/Mix.lean) and [Pins](Goldman/Pins.lean) prove the release estimate of Lemma 4 and telescope it over a forced set. On the negative branch the proof eliminates the other forced points first. The final negative pivot induces a positive rank-one update on the support of the conditioning blocks.
5. [Main](Goldman/Main.lean) proves `Goldman.good`, the logarithmic derivative ordering and Rayleigh inequalities of Theorem 2. The induction needs only the domain property for a single pivot. [Down](Goldman/Down.lean) deduces the full downward closure statement separately.
6. [Bound](Goldman/Bound.lean) compares ratios by induction on the outside set. [Limit](Goldman/Limit.lean) passes the cross-multiplied conclusion to singular positive semidefinite matrices. This order avoids taking ratios at vanishing intermediate events.
7. [Finish](Goldman/Finish.lean) specializes the comparison to the projection law and takes complements. [General](Goldman/General.lean) proves Theorem 1 for any nonnegative, normalized, finitely additive law on subsets satisfying the principal-minor inclusion identity. The projection theorem also has a direct proof independent of this last generalization.
