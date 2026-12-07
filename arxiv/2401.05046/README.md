# The Twisted Conjugacy Growth of Virtually Abelian Groups (`arXiv:2401.05046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the paper *The twisted conjugacy growth of virtually abelian groups* by Karel Dekimpe and Maarten Lathouwers (`arXiv:2401.05046`).

## Formalization Notes

Paper: Karel Dekimpe, Maarten Lathouwers, *The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`, Journal of Algebra, DOI `10.1016/j.jalgebra.2025.03.025`).

### 1. Statement Discrepancy in Lemma 1.6 (Converse for $k = 0$)

- **Source location**: `main.tex` (`arXiv:2401.05046`), Section 1.2, Lemma 1.6 (`\label{lem:asymptotics growth independent}`, lines 233–255).
- **Description**: The second part of Lemma 1.6 states without side condition that for any non-decreasing function $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ and any $k \in \mathbb{N}$ (note $0 \in \mathbb{N}$ throughout the paper), if $f \sim (r \mapsto r^k)$, then $f(r) = \Theta(r^k)$ as $r \to \infty$. The proof writes for $r \ge b'$:
  $$\frac{\left(\frac{r - b'}{c'}\right)^k - b'}{c'} \le f(r) \le c(cr + b)^k + b$$
  and claims at line 250 that the left-hand side is $\Theta(r^k)$ as $r \to \infty$. When $k = 0$ and $b' \ge 1$, the left-hand side simplifies to the non-positive constant $(1 - b')/c' \le 0$, which is not $\Theta(1)$. Indeed, the identically zero function $f \equiv 0 : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is non-decreasing and satisfies $f \sim (r \mapsto r^0)$ (with $b = c = b' = c' = 1$), yet $f(r) \neq \Theta(1)$ since $c_1 \cdot 1 \le 0$ fails for all $c_1 > 0$.
- **Lean counterexample**: [`zero_quasiEquiv_pow_zero_and_not_bigTheta`](Papers/arxiv_2401_05046/Basic.lean) proves `(∀ r ≥ 0, 0 ≤ f r) ∧ MonotoneOn f (Set.Ici 0) ∧ QuasiEquiv f (fun r ↦ r ^ (0 : ℕ)) ∧ ¬ BigTheta f (fun r ↦ r ^ (0 : ℕ))` for `f := fun _ ↦ 0`.
- **Formalized statement**: [`bigTheta_pow_of_quasiEquiv`](Papers/arxiv_2401_05046/Basic.lean) proves the sharp converse under the side condition `0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀` (which holds automatically in all group-growth applications of the paper since every ball contains the identity element, so $f(r) \ge 1$).

## Source & Attribution

- **Title**: *The twisted conjugacy growth of virtually abelian groups*
- **Author(s)**: Karel Dekimpe, Maarten Lathouwers
- **Copyright**: Copyright © 2025 Karel Dekimpe, Maarten Lathouwers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05046 (`arXiv:2401.05046v1`;main.tex`); DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025; Journal of Algebra (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable theorem, proposition, lemma, and corollary in `main.tex` (Sections 1–6 and Introduction Theorems A–E) is formalized in Lean 4 with zero `sorry` and strictly the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two routine formalization side conditions are recorded explicitly:
- **Lemma 1.6 converse (`k = 0`)**: As detailed in `## Formalization Notes`, the converse in Lemma 1.6 fails for `k = 0` and `f ≡ 0` (`zero_quasiEquiv_pow_zero_and_not_bigTheta`) and holds sharply under `0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀` (`bigTheta_pow_of_quasiEquiv`), which is always satisfied by group-growth functions since balls contain the identity.
- **Positive-rank condition on log-ratio growth limits**: The log-ratio limit formulas `hasTwistedConjGrowth_freeAbelian` (Section 2) and `hasTwistedConjGrowth_virtuallyAbelian` (Section 3) make explicit the standing infinite-group assumption `0 < n` and `0 < abelianRank N` (proved equivalent to `Infinite G` in `infinite_iff_zero_lt_abelianRank`), because `log β_G^S(r)` is identically `0` when the group is finite.

The concrete semidirect product example $\mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$ of Section 6 (all three endomorphisms) is formalized in [`Examples.lean`](Papers/arxiv_2401_05046/Examples.lean).

## Section-to-Module Mapping

- **Introduction (Theorems A–E)** — [`Papers/arxiv_2401_05046.lean`](Papers/arxiv_2401_05046/Umbrella.lean):
  - `theoremA_twistedConjGrowth_freeAbelian`, `theoremB_twistedConjGrowth_virtuallyAbelian`, `theoremC_twistedConjClassGrowth_virtuallyAbelian`, `theoremD_quotientGrowth_virtuallyAbelian`, `theoremE_twistedConjClassGrowth_quotientAbelian_id`.
- **Section 1 (`Basic.lean`)** — [`Papers/arxiv_2401_05046/Basic.lean`](Papers/arxiv_2401_05046/Basic.lean):
  - Subsection 1.1 (Definitions 1.1–1.2, Remark 1.3): Reidemeister number/spectrum (`reidemeisterNumber`, `reidemeisterSpectrum`), word length and Cayley balls (`cayleyGraph`, `wordDist`, `wordLen`, `closedBall`, `wordGrowthFn`), twisted conjugacy growth (`twistedConjGrowthNat`, `twistedConjGrowthFn`, `HasTwistedConjGrowth`).
  - Subsection 1.2: asymptotic comparison (Definitions 1.4–1.5: `QuasiDom`, `QuasiEquiv`, `BigTheta`, `BigThetaNat`), Lemma 1.6 (`quasiEquiv_of_bigTheta`, `bigTheta_pow_of_quasiEquiv`, `zero_quasiEquiv_pow_zero_and_not_bigTheta`), Remark 1.7 (`quasiEquiv_two_rpow_three_rpow`, `not_bigTheta_two_rpow_three_rpow`), Lemma 1.8 (`vSet`, `vCard`, `vCard_quasiEquiv_of_generating`, `vCard_bigTheta_pow_of_generating`), Corollary 1.9 (`wordGrowthFn_quasiEquiv`, `twistedConjGrowthFn_quasiEquiv`), Corollary 1.10 (`hasTwistedConjGrowth_of_bigTheta`, `twistedConjGrowth_independent_of_generating`).
- **Section 2 (`FreeAbelian.lean`)** — [`Papers/arxiv_2401_05046/FreeAbelian.lean`](Papers/arxiv_2401_05046/FreeAbelian.lean):
  - Lemma 2.1 (`matrixCosetSet`, `matrixCosetCard`, `matrixCosetCard_bigTheta`), Theorem 2.2 (`twistedConjGrowthFn_freeAbelian_bigTheta`, `endRank_twistedConjGrowthFn_freeAbelian_bigTheta`, `hasTwistedConjGrowth_freeAbelian`, `endRank_hasTwistedConjGrowth_freeAbelian`).
- **Section 3 (`VirtuallyAbelianCosets.lean`, `VirtuallyAbelian.lean`)** — [`VirtuallyAbelianCosets.lean`](Papers/arxiv_2401_05046/VirtuallyAbelianCosets.lean), [`VirtuallyAbelian.lean`](Papers/arxiv_2401_05046/VirtuallyAbelian.lean):
  - Lemma 3.1 (`layerASet`, `layerACard`, `layerACard_bigTheta`), Lemma 3.2 (`rightMulMap`, `rightMulMap_isQuasiIsometry`, `rightMulMap_ball_sandwich`), Remark 3.3 (`exists_fullyCharacteristic_finiteIndex_torsionFree_abelian`), Notation 3.4 (`abelianRank`, `restrictEndo`, `twistedEndo`, `langEndRank`, `minLangEndRank`, `eSet`, `phiTwisted`), Lemma 3.5 (`isTwistedConj_rightMulMap_iff`), Remark 3.6 (`isTwistedConj_rightMulMap_of_commLangHom`), Theorem 3.7 (`twistedEndo_commute_conjNormal`, `layer_twistedConjGrowth_bigTheta`, `twistedConjGrowthFn_virtuallyAbelian_bigTheta`, `wordGrowthFn_virtuallyAbelian_bigTheta`, `infinite_iff_zero_lt_abelianRank`, `hasTwistedConjGrowth_virtuallyAbelian`).
- **Section 4 (`ClassGrowth.lean`)** — [`Papers/arxiv_2401_05046/ClassGrowth.lean`](Papers/arxiv_2401_05046/ClassGrowth.lean):
  - Subset growth (`subsetGrowthNat`, `subsetGrowthFn`, `twistedConjClassGrowthFn`), Theorem 4.1 (`maxClassLangEndRank`, `twistedConjClassGrowth_virtuallyAbelian`).
- **Section 5 (`LatticeIndex.lean`, `QuotientGrowth.lean`)** — [`LatticeIndex.lean`](Papers/arxiv_2401_05046/LatticeIndex.lean), [`QuotientGrowth.lean`](Papers/arxiv_2401_05046/QuotientGrowth.lean):
  - Quotient setup (`powNormalSubgroup`, `quotientEndo`, `quotientTwistedConjGrowthFn`) and isolator finiteness (`addIsolator`, `finite_quotient_isolator`), Lemma 5.1 (`isTwistedConj_quotient_rightMulMap_iff`), Lemma 5.2 (`le_card_isolator_quotient_mul_of_mem_zpowers_mul_pow`), Theorem 5.3 (`bigThetaNat_index_subgroup_sup_pow`), Theorem 5.4 (`quotientTwistedConjGrowthFn_bigTheta`), Corollary 5.5 (`twistedConjGrowthFn_quasiEquiv_quotientGrowth`).
- **Section 6 (`Examples.lean`)** — [`Papers/arxiv_2401_05046/Examples.lean`](Papers/arxiv_2401_05046/Examples.lean):
  - Lemma 6.1 (`isTwistedConj_rightMulMap_iff_of_quotientAbelian_id`), Theorem 6.2 (`twistedConjClassGrowth_of_quotientAbelian_id`), Example 6.3 (`DihedralZ2`, `dihedralZ2Normal`, `dihedralZ2Gen`, `example63_negId_growth`, `example63_id_growth`, `example63_refl_growth`).
