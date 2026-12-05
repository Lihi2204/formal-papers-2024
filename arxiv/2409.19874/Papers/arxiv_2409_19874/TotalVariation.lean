module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.ConvergenceTheorem
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.PseudoMinorization

/-!
# Total Variation Specialization (`arXiv:2409.19874`, Section 4.1)

Formalizes Section 4.1 (`Connection to Total Variation Results`) of
Takashi Kamihigashi and John Stachurski, *Quantitative convergence rates for stochastically
monotone Markov chains* (`arXiv:2409.19874`), under standard Lean axioms.

When the ambient order is the identity order `∀ x y : X, x ≤ y ↔ x = y`:
* Every bounded measurable function is monotone (`ibℬ = bℬ`), so every Markov kernel is
  stochastically monotone and `kolmogorovMetric μ ν` coincides with `tvDist μ ν / 2`.
* Under small-set Doeblin minorization `IsSmallSetDoeblinMinorized Q C hatEps ν`
  (`\eqref{eq:mc}`),
  the split coupling `splitCouplingMeasure (Q x) (Q x') ν hatEps` built from the residual
  measures `doeblinResidualMeasure` couples `Q x` and `Q x'` with diagonal/order-graph mass at
  least `hatEps`, showing `hatEps ≤ partialStochDom (Q x) (Q x')` and
  `hatEps ≤ smallSetOrderMixEps Q C` (`\hat ε ≤ ε`).
* Consequently, Theorem 3.1 (`kolmogorovMetric_iterLeftMarkovOp_le`) specializes to a quantitative
  total-variation convergence bound in terms of `(1 - hatEps) ^ j`.

## Main declarations

* `Papers.arxiv_2409_19874.isIncreasingBoundedBorel_iff_of_le_iff_eq`: `ibℬ = bℬ`.
* `Papers.arxiv_2409_19874.isStochasticallyMonotoneKernel_of_le_iff_eq`: automatic stochastic
  monotonicity of kernels under the identity order.
* `Papers.arxiv_2409_19874.kolmogorovMetric_eq_tvDist_div_two`: identification
  `kolmogorovMetric μ ν = tvDist μ ν / 2`.
* `Papers.arxiv_2409_19874.isCoupling_splitCouplingMeasure_of_doeblin`,
  `Papers.arxiv_2409_19874.doeblinMinorization_le_partialStochDom`,
  `Papers.arxiv_2409_19874.doeblinMinorization_le_smallSetOrderMixEps`: split-coupling
  construction and comparison `hatEps ≤ α(Q x, Q x')` and `hatEps ≤ ε`.
* `Papers.arxiv_2409_19874.tvDist_div_two_iterLeftMarkovOp_le_of_doeblin`,
  `Papers.arxiv_2409_19874.tvDist_div_two_iterLeftMarkovOp_le_of_doeblin_ennreal`:
  total-variation specialization of Theorem 3.1 under Doeblin minorization and geometric drift.

## Source correspondence

* `ocb2.tex` Section 4.1 (`Connection to Total Variation Results`, lines 728–768, `\eqref{eq:mc}`).

## Formalization Notes

None for Section 4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section TotalVariationSpecialization

/-- Under the identity order `∀ x y : X, x ≤ y ↔ x = y`, every function is monotone, so
`IsIncreasingBoundedBorel h` reduces to being bounded and measurable (`ibℬ = bℬ`). -/
theorem isIncreasingBoundedBorel_iff_of_le_iff_eq {X : Type*} [MeasurableSpace X] [Preorder X]
    (heq : ∀ x y : X, x ≤ y ↔ x = y) {h : X → ℝ} :
    IsIncreasingBoundedBorel h ↔ Measurable h ∧ ∃ C : ℝ, ∀ x : X, |h x| ≤ C := by
  have hmono : Monotone h := fun x y hxy ↦ by rw [(heq x y).mp hxy]
  rw [isIncreasingBoundedBorel_iff]
  exact ⟨fun ⟨_, hm, hb⟩ ↦ ⟨hm, hb⟩, fun ⟨hm, hb⟩ ↦ ⟨hmono, hm, hb⟩⟩

/-- Under the identity order `∀ x y : X, x ≤ y ↔ x = y`, every transition kernel `Q` is
stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_of_le_iff_eq {X : Type*} [MeasurableSpace X] [Preorder X]
    (heq : ∀ x y : X, x ≤ y ↔ x = y) {Q : Kernel X X} :
    IsStochasticallyMonotoneKernel Q :=
  ProbabilityTheory.isStochasticallyMonotoneKernel_of_le_iff_eq heq

/-- Under the identity order `∀ x y : X, x ≤ y ↔ x = y`, `kolmogorovMetric μ ν` coincides with
`tvDist μ ν / 2` for finite equal-mass measures `μ` and `ν`. -/
theorem kolmogorovMetric_eq_tvDist_div_two {X : Type*} [MeasurableSpace X] [Preorder X]
    (heq : ∀ x y : X, x ≤ y ↔ x = y) {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    kolmogorovMetric μ ν = tvDist μ ν / 2 :=
  ProbabilityTheory.kolmogorovDist_eq_tvDist_div_two_of_le_iff_eq hmass heq

/-- Under small-set Doeblin minorization `hmin : IsSmallSetDoeblinMinorized Q C hatEps ν` and
`x, x' ∈ C`, the split coupling `splitCouplingMeasure (Q x) (Q x') ν hatEps` built from `ν` and
`doeblinResidualMeasure` is a coupling of `Q x` and `Q x'`. -/
theorem isCoupling_splitCouplingMeasure_of_doeblin {X : Type*} [MeasurableSpace X]
    {Q : Kernel X X} [IsMarkovKernel Q] {C : Set X} {hatEps : ℝ} {ν : Measure X}
    (hmin : IsSmallSetDoeblinMinorized Q C hatEps ν) {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) :
    TauCeti.IsCoupling (splitCouplingMeasure (Q x) (Q x') ν hatEps) (Q x) (Q x') := by
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  exact isCoupling_splitCouplingMeasure hmin.eps_nonneg (hmin.eps_le_one ⟨x, hx⟩)
    (hmin.smul_le hx) (hmin.smul_le hx')

/-- Under the identity order `∀ a b : X, a ≤ b ↔ a = b` and small-set Doeblin minorization
`hmin : IsSmallSetDoeblinMinorized Q C hatEps ν`, the split coupling of `Q x` and `Q x'`
(`x, x' ∈ C`) assigns real mass at least `hatEps` to `orderGraph X`. -/
theorem le_measureReal_orderGraph_splitCouplingMeasure_of_doeblin {X : Type*} [MeasurableSpace X]
    [Preorder X] (heq : ∀ a b : X, a ≤ b ↔ a = b) {Q : Kernel X X} [IsMarkovKernel Q]
    {C : Set X} {hatEps : ℝ} {ν : Measure X} (hmin : IsSmallSetDoeblinMinorized Q C hatEps ν)
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) :
    hatEps ≤ (splitCouplingMeasure (Q x) (Q x') ν hatEps).real (orderGraph X) := by
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have hcoup := isCoupling_splitCouplingMeasure_of_doeblin hmin hx hx'
  have : IsProbabilityMeasure (splitCouplingMeasure (Q x) (Q x') ν hatEps) :=
    hcoup.isProbabilityMeasure
  have hdiag : orderGraph X = diagonal X := by
    ext ⟨a, b⟩
    exact heq a b
  have hpre : (fun z : X ↦ (z, z)) ⁻¹' diagonal X = univ := by
    ext z
    simp
  have hν_diag : (1 : ℝ≥0∞) ≤ ν.diagonalCoupling (diagonal X) := by
    calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
      _ = ν ((fun z : X ↦ (z, z)) ⁻¹' diagonal X) := by rw [hpre]
      _ ≤ (ν.map (fun z : X ↦ (z, z))) (diagonal X) :=
          Measure.le_map_apply ν.measurePreserving_diagonal.measurable.aemeasurable (diagonal X)
      _ = ν.diagonalCoupling (diagonal X) := by rw [ν.measurePreserving_diagonal.map_eq]
  have hmass : ENNReal.ofReal hatEps ≤
      (splitCouplingMeasure (Q x) (Q x') ν hatEps) (orderGraph X) := by
    rw [splitCouplingMeasure_def, hdiag, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    calc ENNReal.ofReal hatEps = ENNReal.ofReal hatEps * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal hatEps * ν.diagonalCoupling (diagonal X) :=
          mul_le_mul_right hν_diag _
      _ ≤ ENNReal.ofReal hatEps * ν.diagonalCoupling (diagonal X) +
            (ENNReal.ofReal (1 - hatEps) •
              (doeblinResidualMeasure (Q x) ν hatEps).prod
                (doeblinResidualMeasure (Q x') ν hatEps)) (diagonal X) := le_self_add
  have htr := ENNReal.toReal_mono
    (measure_ne_top (splitCouplingMeasure (Q x) (Q x') ν hatEps) (orderGraph X)) hmass
  rwa [ENNReal.toReal_ofReal hmin.eps_nonneg, ← measureReal_def] at htr

/-- Under the identity order `∀ a b : X, a ≤ b ↔ a = b` and small-set Doeblin minorization
`IsSmallSetDoeblinMinorized Q C hatEps ν`, `hatEps ≤ partialStochDom (Q x) (Q x')` for all
`x, x' ∈ C`. -/
theorem doeblinMinorization_le_partialStochDom {X : Type*} [MeasurableSpace X] [Preorder X]
    (heq : ∀ a b : X, a ≤ b ↔ a = b) {Q : Kernel X X} [IsMarkovKernel Q]
    {C : Set X} {hatEps : ℝ} {ν : Measure X} (hmin : IsSmallSetDoeblinMinorized Q C hatEps ν)
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) :
    hatEps ≤ partialStochDom (Q x) (Q x') :=
  (le_measureReal_orderGraph_splitCouplingMeasure_of_doeblin heq hmin hx hx').trans
    (measureReal_orderGraph_le_partialStochDom
      (isCoupling_splitCouplingMeasure_of_doeblin hmin hx hx'))

/-- Under the identity order `∀ a b : X, a ≤ b ↔ a = b` and small-set Doeblin minorization
`IsSmallSetDoeblinMinorized Q C hatEps ν` on a nonempty small set `C`,
`hatEps ≤ smallSetOrderMixEps Q C` (`\hat ε ≤ ε`). -/
theorem doeblinMinorization_le_smallSetOrderMixEps {X : Type*} [MeasurableSpace X] [Preorder X]
    (heq : ∀ a b : X, a ≤ b ↔ a = b) {Q : Kernel X X} [IsMarkovKernel Q]
    {C : Set X} {hatEps : ℝ} {ν : Measure X} (hmin : IsSmallSetDoeblinMinorized Q C hatEps ν)
    (hC : C.Nonempty) :
    hatEps ≤ smallSetOrderMixEps Q C :=
  le_smallSetOrderMixEps Q C (hmin.eps_le_one hC) fun _ hp ↦
    doeblinMinorization_le_partialStochDom heq hmin hp.1 hp.2

/-- **Total variation specialization of Theorem 3.1**: under the identity order
`∀ a b : X, a ≤ b ↔ a = b`, geometric drift (`1 ≤ d`) with nonempty small set
`C = driftSmallSet V d`, and small-set Doeblin minorization `(hatEps, ν)` on `C`,
`tvDist (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t) / 2 ≤
  (1 - hatEps) ^ j + driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ'`. -/
theorem tvDist_div_two_iterLeftMarkovOp_le_of_doeblin {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (heq : ∀ a b : X, a ≤ b ↔ a = b) (Q : Kernel X X) [IsMarkovKernel Q]
    {V : X → ℝ} {lam beta d hatEps : ℝ} {ν : Measure X}
    (hV : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d)
    (hmin : IsSmallSetDoeblinMinorized Q (driftSmallSet V d) hatEps ν)
    (hC : (driftSmallSet V d).Nonempty)
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (j t : ℕ) :
    tvDist (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t) / 2 ≤
      (1 - hatEps) ^ j + driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  have hQ : IsStochasticallyMonotoneKernel Q := isStochasticallyMonotoneKernel_of_le_iff_eq heq
  have hkm :
      kolmogorovMetric (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t) ≤
        (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j +
          driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' :=
    kolmogorovMetric_iterLeftMarkovOp_le Q hQ hV hd μ μ' hμ hμ' j t
  have heps : hatEps ≤ smallSetOrderMixEps Q (driftSmallSet V d) :=
    doeblinMinorization_le_smallSetOrderMixEps heq hmin hC
  have hpow :
      (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j ≤ (1 - hatEps) ^ j :=
    pow_le_pow_left₀ (one_sub_smallSetOrderMixEps_nonneg Q (driftSmallSet V d))
      (sub_le_sub_left heps 1) j
  rw [← kolmogorovMetric_eq_tvDist_div_two heq (by simp)]
  linarith

/-- Extended-nonnegative **total variation specialization of Theorem 3.1**: valid for all
probability measures `μ` and `μ'` without integrability hypotheses on `V`. -/
theorem tvDist_div_two_iterLeftMarkovOp_le_of_doeblin_ennreal {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (heq : ∀ a b : X, a ≤ b ↔ a = b) (Q : Kernel X X) [IsMarkovKernel Q]
    {V : X → ℝ} {lam beta d hatEps : ℝ} {ν : Measure X}
    (hV : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d)
    (hmin : IsSmallSetDoeblinMinorized Q (driftSmallSet V d) hatEps ν)
    (hC : (driftSmallSet V d).Nonempty)
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (j t : ℕ) :
    ENNReal.ofReal (tvDist (iterLeftMarkovOp μ Q t) (iterLeftMarkovOp μ' Q t) / 2) ≤
      ENNReal.ofReal ((1 - hatEps) ^ j) +
        ENNReal.ofReal (driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1)) *
          ennrealDriftH V μ μ' := by
  have hQ : IsStochasticallyMonotoneKernel Q := isStochasticallyMonotoneKernel_of_le_iff_eq heq
  have hkm := kolmogorovMetric_iterLeftMarkovOp_le_ennreal Q hQ hV hd μ μ' j t
  have heps : hatEps ≤ smallSetOrderMixEps Q (driftSmallSet V d) :=
    doeblinMinorization_le_smallSetOrderMixEps heq hmin hC
  have hpow :
      (1 - smallSetOrderMixEps Q (driftSmallSet V d)) ^ j ≤ (1 - hatEps) ^ j :=
    pow_le_pow_left₀ (one_sub_smallSetOrderMixEps_nonneg Q (driftSmallSet V d))
      (sub_le_sub_left heps 1) j
  rw [← kolmogorovMetric_eq_tvDist_div_two heq (by simp)]
  exact hkm.trans (add_le_add (ENNReal.ofReal_le_ofReal hpow) le_rfl)

end TotalVariationSpecialization

end Papers.arxiv_2409_19874
