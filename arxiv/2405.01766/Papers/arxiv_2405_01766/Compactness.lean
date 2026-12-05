module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross, "Linear
   equations and multiplicative polynomial equations in infinitely many variables",
   arXiv:2405.01766, https://arxiv.org/abs/2405.01766, DOI:
   https://doi.org/10.1080/00927872.2024.2438729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01766.Defs

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Linear Equations and Multiplicative Polynomials in Infinitely Many Variables: Compactness

This module formalizes Section 4 (and the resulting compactness proofs of Theorems 1–5) of
Melvyn B. Nathanson and David A. Ross, *Linear equations and multiplicative polynomial equations
in infinitely many variables* (`arxiv-2405.01766`).

## Main declarations

* `lp.Omega`, `lp.closedBall_zero_real`, `lp.omega_real_coe_mem_Icc`: the product space
  `Ω = ∏_{j=1}^∞ B_M` of coordinatewise closed `M`-balls in `𝕜` (equal to `∏_{j=1}^∞ [-M, M]`
  when `𝕜 = ℝ`).
* `lp.closedBallOmega`, `lp.toClosedBallOmega`, `lp.ofClosedBallOmega`: the norm-`M` closed ball
  `X_{q, M}` of `ℓ^q(ℕ+, 𝕜)` embedded in `Ω` together with its coordinate-preserving round-trip
  maps.
* `lp.isClosed_closedBallOmega`, `lp.isCompact_closedBallOmega`,
  `lp.isCompact_closedBallOmega_of_pos`: closedness and compactness of `X_{q, M}` in the product
  topology on `Ω`.
* `lp.powPairing_ofClosedBallOmega`, `lp.continuous_powPairing_closedBallOmega_of_nonneg`,
  `lp.continuous_powPairing_closedBallOmega`: product-topology continuity of
  `y ↦ (a, y^d) = ∑' j, a_j y_j^d` on `X_{q, M}` for `1 ≤ d < q` and `a ∈ ℓ^{q/(q-d)}`.
* `continuous_multPolyEval_closedBallOmega`: continuity of multiplicative polynomial evaluation
  `multPolyEval a` on `X_{q, M}` for `1 ≤ D < q`.
* `exists_exact_solution_multPoly_of_approx`: existence of an exact norm-bounded `ℓ^q` solution of
  an infinite system of multiplicative polynomial equations from norm-bounded `ε`-approximate
  solutions on all finite subsystems.
* `exists_exact_solution_multPoly_of_finite`: the exact-finite-subsystems specialization for
  infinite systems of multiplicative polynomial equations.
* `lp.exists_linear_solution_of_approx`: the degree-`1` specialization to infinite systems of
  linear equations for conjugate pairs `(p, q)`.
* `lp.abian_eslami`: the Abian–Eslami theorem deducing a norm-bounded `ℓ^q` solution of countably
  many linear equations from norm-bounded solutions of all finite subsystems for `1 < p, q` with
  `1 / p + 1 / q = 1`.
* `exists_exact_solution_multPoly_of_coord_bound`: coordinatewise-bounded refinement `‖x_j‖ ≤ m_j`
  for a nonnegative sequence `m ∈ ℓ^q(ℕ+, ℝ)`.

## Source correspondence

* Section 1, lines 273–285, `\label{MP:theorem:Abian-Eslami}`: `lp.abian_eslami`.
* Section 1, lines 363–384, `\label{MP:theorem:linear-approx}`:
  `lp.exists_linear_solution_of_approx`.
* Section 3, lines 633–660, `\label{MP:theorem:multiplicative}`:
  `exists_exact_solution_multPoly_of_finite`.
* Section 4, lines 683–723, `\label{MP:theorem:multiplicative-approx}`:
  `exists_exact_solution_multPoly_of_approx`.
* Section 4, lines 731–796, `\label{MP:lemma:compact}`: `lp.Omega`, `lp.closedBall_zero_real`,
  `lp.closedBallOmega`, `lp.isClosed_closedBallOmega`, `lp.isCompact_closedBallOmega`.
* Section 4, lines 799–925, `\label{MP:lemma:continuous-product}`:
  `lp.continuous_powPairing_closedBallOmega`, `continuous_multPolyEval_closedBallOmega`.
* Section 4, lines 975–1030, `\label{MP:theorem:multiplicative-approx-m}`:
  `exists_exact_solution_multPoly_of_coord_bound`.

## Implementation notes

* Defining `lp.ofClosedBallOmega` directly on the underlying coordinate sequence `j ↦ (y.1 j : 𝕜)`
  via `Memℓp` transport makes `(lp.ofClosedBallOmega y) j = (y.1 j : 𝕜)` a definitional equality,
  avoiding `Classical.choose` rewrites in coordinate calculations.
* Lemma 2 is proved uniformly across finite `q > d` and `q = ∞` using `lp.hasSum_single` on the
  finite exponent `p = ENNReal.multConjExp q d < ∞` together with Hölder's inequality for
  `lp.pairing`, giving uniform convergence of the finite partial sums on `X_{q, M}`. In the proof
  of Lemma 2 (lines 830, 837, 899, and 913–918 of `main.tex`), the paper writes `3M` and `ỹ - x̃`
  in place of `3 M^d` and `ỹ^d - x̃^d` (which lies in `ℓ^{q/d}` with norm at most `2 M^d`); our
  proof uses the exact bound `‖(∑_{j ∈ F} single_j (a_j)) - a‖_p * M^d` via `lp.norm_pow`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01766

/-! ### Product space `Ω`, embedded norm ball `X_{q, M}`, and Lemma 1 -/

namespace lp

/-- The infinite product space `Ω = ∏_{j ∈ ℕ+} B_M(0)` of sequences in `𝕜` bounded coordinatewise
in norm by `M`, equipped with the Tychonoff product topology. -/
abbrev Omega (𝕜 : Type*) [RCLike 𝕜] (M : ℝ) : Type _ :=
  ℕ+ → Metric.closedBall (0 : 𝕜) M

/-- Over `ℝ`, the closed ball `Metric.closedBall (0 : ℝ) M` coincides with `Set.Icc (-M) M`. -/
@[simp]
theorem closedBall_zero_real (M : ℝ) :
    Metric.closedBall (0 : ℝ) M = Set.Icc (-M) M := by
  simp [Real.closedBall_eq_Icc]

/-- Every coordinate of `y : lp.Omega ℝ M` lies in the closed interval `[-M, M]`. -/
theorem omega_real_coe_mem_Icc {M : ℝ} (y : lp.Omega ℝ M) (j : ℕ+) :
    (y j : ℝ) ∈ Set.Icc (-M) M := by
  simpa using (y j).2

private lemma compactSpace_omega (𝕜 : Type*) [RCLike 𝕜] (M : ℝ) :
    CompactSpace (lp.Omega 𝕜 M) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (Metric.closedBall (0 : 𝕜) M) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) M)
  exact Pi.compactSpace

/-- The closed `ℓ^q` ball `X_{q, M} = {x ∈ ℓ^q(ℕ+, 𝕜) : ‖x‖_q ≤ M}` viewed as a subset of the
product space `lp.Omega 𝕜 M`. -/
def closedBallOmega (𝕜 : Type*) [RCLike 𝕜] (q : ℝ≥0∞) (M : ℝ) : Set (lp.Omega 𝕜 M) :=
  {y | ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖x‖ ≤ M ∧ ∀ j : ℕ+, x j = (y j : 𝕜)}

/-- Definitional unfolding of `lp.closedBallOmega`. -/
theorem closedBallOmega_def (𝕜 : Type*) [RCLike 𝕜] (q : ℝ≥0∞) (M : ℝ) :
    lp.closedBallOmega 𝕜 q M =
      {y | ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖x‖ ≤ M ∧ ∀ j : ℕ+, x j = (y j : 𝕜)} := by
  rfl

@[simp, grind =]
theorem mem_closedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} {M : ℝ} {y : lp.Omega 𝕜 M} :
    y ∈ lp.closedBallOmega 𝕜 q M ↔
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q, ‖x‖ ≤ M ∧ ∀ j : ℕ+, x j = (y j : 𝕜) := by
  rfl

/-- Canonical embedding of `x ∈ ℓ^q(ℕ+, 𝕜)` with `1 ≤ q` and `‖x‖ ≤ M` into
`lp.closedBallOmega 𝕜 q M`. -/
def toClosedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q) {M : ℝ}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (hx : ‖x‖ ≤ M) : lp.closedBallOmega 𝕜 q M :=
  ⟨fun j ↦ ⟨x j, mem_closedBall_zero_iff.mpr
      ((lp.norm_apply_le_norm (zero_lt_one.trans_le hq).ne' x j).trans hx)⟩,
    ⟨x, hx, fun _ ↦ rfl⟩⟩

/-- Canonical extraction of the underlying `ℓ^q(ℕ+, 𝕜)` sequence from
`y : lp.closedBallOmega 𝕜 q M`. -/
def ofClosedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} {M : ℝ}
    (y : lp.closedBallOmega 𝕜 q M) : lp (α := ℕ+) (fun _ ↦ 𝕜) q :=
  ⟨fun j ↦ (y.1 j : 𝕜), by
    obtain ⟨x, _, hxy⟩ := y.2
    exact funext hxy ▸ lp.memℓp x⟩

@[simp, grind =]
theorem ofClosedBallOmega_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} {M : ℝ}
    (y : lp.closedBallOmega 𝕜 q M) (j : ℕ+) :
    (lp.ofClosedBallOmega y) j = (y.1 j : 𝕜) := by
  rfl

@[simp, grind =]
theorem coe_toClosedBallOmega_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q) {M : ℝ}
    (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (hx : ‖x‖ ≤ M) (j : ℕ+) :
    (((lp.toClosedBallOmega hq x hx).1 j : 𝕜)) = x j := by
  rfl

/-- The `ℓ^q` sequence extracted by `lp.ofClosedBallOmega` has norm at most `M`. -/
theorem norm_ofClosedBallOmega_le {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} {M : ℝ}
    (y : lp.closedBallOmega 𝕜 q M) :
    ‖lp.ofClosedBallOmega y‖ ≤ M := by
  obtain ⟨x, hx, hxy⟩ := y.2
  have heq : lp.ofClosedBallOmega y = x := by
    ext j
    exact (hxy j).symm
  rwa [heq]

@[simp, grind =]
theorem ofClosedBallOmega_toClosedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q) (hx : ‖x‖ ≤ M) :
    lp.ofClosedBallOmega (lp.toClosedBallOmega hq x hx) = x := by
  ext j
  rfl

@[simp, grind =]
theorem toClosedBallOmega_ofClosedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (y : lp.closedBallOmega 𝕜 q M) :
    lp.toClosedBallOmega hq (lp.ofClosedBallOmega y) (lp.norm_ofClosedBallOmega_le y) = y := by
  exact Subtype.ext <| funext fun _ ↦ Subtype.ext rfl

/-- Finite-exponent closedness of `lp.closedBallOmega`: for `1 ≤ q < ∞` and `0 ≤ M`,
`lp.closedBallOmega 𝕜 q M` is closed in the product topology on `lp.Omega 𝕜 M`. -/
theorem isClosed_closedBallOmega_of_ne_top (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq_top : q ≠ ∞) {M : ℝ} (hM : 0 ≤ M) :
    IsClosed (lp.closedBallOmega 𝕜 q M) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have hchar : lp.closedBallOmega 𝕜 q M =
      ⋂ F : Finset ℕ+, {y : lp.Omega 𝕜 M | ∑ j ∈ F, ‖(y j : 𝕜)‖ ^ q.toReal ≤ M ^ q.toReal} := by
    ext y
    simp only [mem_closedBallOmega, Set.mem_iInter, Set.mem_ofPred]
    constructor
    · rintro ⟨x, hx, hxy⟩ F
      have hfun : ∑ j ∈ F, ‖(y j : 𝕜)‖ ^ q.toReal = ∑ j ∈ F, ‖x j‖ ^ q.toReal :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hxy j]
      rw [hfun]
      exact (lp.sum_rpow_le_norm_rpow hq_pos x F).trans
        (Real.rpow_le_rpow (lp.norm_nonneg' x) hx hq_pos.le)
    · intro hsum
      let x : lp (α := ℕ+) (fun _ ↦ 𝕜) q := ⟨fun j ↦ (y j : 𝕜), memℓp_gen' hsum⟩
      exact ⟨x, lp.norm_le_of_forall_sum_le hq_pos hM hsum, fun _ ↦ rfl⟩
  rw [hchar]
  refine isClosed_iInter fun F ↦ isClosed_le ?_ continuous_const
  refine continuous_finsetSum F fun j _ ↦ ?_
  exact ((continuous_subtype_val.comp (continuous_apply j)).norm).rpow_const
    fun _ ↦ Or.inr hq_pos.le

/-- Finite-exponent compactness of `lp.closedBallOmega`: for `1 ≤ q < ∞` and `0 ≤ M`,
`lp.closedBallOmega 𝕜 q M` is compact in `lp.Omega 𝕜 M`. -/
theorem isCompact_closedBallOmega_of_ne_top (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq_top : q ≠ ∞) {M : ℝ} (hM : 0 ≤ M) :
    IsCompact (lp.closedBallOmega 𝕜 q M) :=
  have := compactSpace_omega 𝕜 M
  (isClosed_closedBallOmega_of_ne_top 𝕜 hq hq_top hM).isCompact

/-- For `1 ≤ q ≤ ∞` and `0 ≤ M`, `lp.closedBallOmega 𝕜 q M` is a closed subset of the product space
`lp.Omega 𝕜 M`. -/
theorem isClosed_closedBallOmega (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : 0 ≤ M) :
    IsClosed (lp.closedBallOmega 𝕜 q M) := by
  obtain rfl | hq_top := eq_or_ne q ∞
  · have huniv : lp.closedBallOmega 𝕜 ∞ M = Set.univ := by
      ext y
      simp only [mem_closedBallOmega, Set.mem_univ, iff_true]
      have hmem : Memℓp (fun j : ℕ+ ↦ (y j : 𝕜)) ∞ :=
        memℓp_infty ⟨M, by rintro _ ⟨j, rfl⟩; exact mem_closedBall_zero_iff.mp (y j).2⟩
      let x : lp (α := ℕ+) (fun _ ↦ 𝕜) ∞ := ⟨fun j ↦ (y j : 𝕜), hmem⟩
      exact ⟨x, lp.norm_le_of_forall_le hM fun j ↦ mem_closedBall_zero_iff.mp (y j).2, fun _ ↦ rfl⟩
    rw [huniv]
    exact isClosed_univ
  · exact isClosed_closedBallOmega_of_ne_top 𝕜 hq hq_top hM

/-- For `1 ≤ q ≤ ∞` and `0 ≤ M`, `lp.closedBallOmega 𝕜 q M` is a compact subset of `lp.Omega 𝕜 M`
in the product topology. -/
theorem isCompact_closedBallOmega (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : 0 ≤ M) :
    IsCompact (lp.closedBallOmega 𝕜 q M) :=
  have := compactSpace_omega 𝕜 M
  (isClosed_closedBallOmega 𝕜 hq hM).isCompact

/-- For `1 ≤ q ≤ ∞` and `0 < M`, `lp.closedBallOmega 𝕜 q M` is a compact subset of `lp.Omega 𝕜 M`
in the product topology. -/
theorem isCompact_closedBallOmega_of_pos (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {M : ℝ} (hM : 0 < M) :
    IsCompact (lp.closedBallOmega 𝕜 q M) :=
  isCompact_closedBallOmega 𝕜 hq hM.le

/-! ### Product-topology continuity of power and linear pairings on `X_{q, M}` -/

/-- Coordinate series expansion of `lp.powPairing` evaluated on `lp.closedBallOmega 𝕜 q M`. -/
theorem powPairing_ofClosedBallOmega {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {q : ℝ≥0∞} {M : ℝ}
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d))
    (y : lp.closedBallOmega 𝕜 q M) :
    lp.powPairing a (lp.ofClosedBallOmega y) = ∑' j : ℕ+, a j * (y.1 j : 𝕜) ^ d := by
  rw [lp.powPairing_def]
  rfl

private lemma continuous_coord_closedBallOmega {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} {M : ℝ}
    (j : ℕ+) :
    Continuous (fun y : lp.closedBallOmega 𝕜 q M ↦ (y.1 j : 𝕜)) :=
  continuous_subtype_val.comp
    ((continuous_apply j : Continuous fun z : lp.Omega 𝕜 M ↦ z j).comp continuous_subtype_val)

/-- For `1 ≤ d`, `d < q ≤ ∞`, `a ∈ ℓ^{multConjExp q d}`, and `0 ≤ M`,
`y ↦ lp.powPairing a (lp.ofClosedBallOmega y)` is continuous on `lp.closedBallOmega 𝕜 q M` with
respect to the subspace product topology. -/
theorem continuous_powPairing_closedBallOmega_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {q : ℝ≥0∞} (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d)) {M : ℝ} (hM : 0 ≤ M) :
    Continuous (fun y : lp.closedBallOmega 𝕜 q M ↦ lp.powPairing a (lp.ofClosedBallOmega y)) := by
  let p := ENNReal.multConjExp q d
  have : Fact (1 ≤ p) := ⟨ENNReal.one_le_multConjExp hd hdq⟩
  have hp_ne_top : p ≠ ∞ := ENNReal.multConjExp_ne_top hd hdq
  have hpq : ENNReal.IsConjugatePair p (q / d) := ENNReal.isConjugatePair_multConjExp hd hdq
  let F : Finset ℕ+ → lp.closedBallOmega 𝕜 q M → 𝕜 :=
    fun s y ↦ ∑ j ∈ s, a j * (y.1 j : 𝕜) ^ d
  have hF_cont : ∀ s : Finset ℕ+, Continuous (F s) := fun s ↦
    continuous_finsetSum s fun j _ ↦
      continuous_const.mul ((continuous_coord_closedBallOmega j).pow d)
  have hunif : TendstoUniformly F
      (fun y : lp.closedBallOmega 𝕜 q M ↦ lp.powPairing a (lp.ofClosedBallOmega y)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let C : ℝ := M ^ d + 1
    have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (pow_nonneg hM d) zero_lt_one
    have hsum := Metric.tendsto_nhds.mp (lp.hasSum_single hp_ne_top a) (ε / C) (div_pos hε hC_pos)
    filter_upwards [hsum] with s hs y
    let x := lp.ofClosedBallOmega y
    have hFs_eq : F s y = lp.pairing (∑ j ∈ s, lp.single p j (a j)) (lp.pow x d hd hdq) := by
      rw [lp.pairing_sum_left hpq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lp.pairing_single_left, lp.pow_apply, ofClosedBallOmega_apply]
    rw [dist_comm, dist_eq_norm, hFs_eq, lp.powPairing_eq_pairing hd hdq a x,
      ← lp.pairing_sub_left hpq]
    rw [dist_eq_norm] at hs
    calc
      ‖lp.pairing ((∑ j ∈ s, lp.single p j (a j)) - a) (lp.pow x d hd hdq)‖
          ≤ ‖(∑ j ∈ s, lp.single p j (a j)) - a‖ * ‖lp.pow x d hd hdq‖ :=
        lp.norm_pairing_le hpq _ _
      _ = ‖(∑ j ∈ s, lp.single p j (a j)) - a‖ * ‖x‖ ^ d := by rw [lp.norm_pow]
      _ ≤ ‖(∑ j ∈ s, lp.single p j (a j)) - a‖ * M ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (lp.norm_nonneg' x) (norm_ofClosedBallOmega_le y) d) (norm_nonneg _)
      _ ≤ ‖(∑ j ∈ s, lp.single p j (a j)) - a‖ * C :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hs hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  exact hunif.continuous (Eventually.of_forall hF_cont).frequently

/-- For `1 ≤ d`, `d < q ≤ ∞`, `a ∈ ℓ^{multConjExp q d}`, and `0 < M`, the power-pairing function
`y ↦ lp.powPairing a (lp.ofClosedBallOmega y)` is continuous on `lp.closedBallOmega 𝕜 q M` with
respect to the subspace topology induced by `lp.Omega 𝕜 M`. -/
theorem continuous_powPairing_closedBallOmega {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {q : ℝ≥0∞}
    (hd : 1 ≤ d) (hdq : (d : ℝ≥0∞) < q)
    (a : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q d)) {M : ℝ} (hM : 0 < M) :
    Continuous (fun y : lp.closedBallOmega 𝕜 q M ↦ lp.powPairing a (lp.ofClosedBallOmega y)) :=
  continuous_powPairing_closedBallOmega_of_nonneg hd hdq a hM.le

private lemma eq_multConjExp_one_of_isConjugatePair {p q : ℝ≥0∞}
    (hpq : ENNReal.IsConjugatePair p q) :
    p = ENNReal.multConjExp q 1 := by
  have : q.HolderConjugate p := hpq.holderConjugate.symm
  rw [ENNReal.multConjExp_def, Nat.cast_one, div_one,
    ENNReal.HolderConjugate.conjExponent_eq (p := q) (q := p)]

private lemma continuous_pairing_closedBallOmega_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    (hpq : ENNReal.IsConjugatePair p q) (a : lp (α := ℕ+) (fun _ ↦ 𝕜) p) {M : ℝ} (hM : 0 ≤ M) :
    Continuous (fun y : lp.closedBallOmega 𝕜 q M ↦ lp.pairing a (lp.ofClosedBallOmega y)) := by
  have hp_eq := eq_multConjExp_one_of_isConjugatePair hpq
  let a₁ : lp (α := ℕ+) (fun _ ↦ 𝕜) (ENNReal.multConjExp q 1) :=
    ⟨fun j ↦ a j, hp_eq ▸ lp.memℓp a⟩
  have hfun : (fun y : lp.closedBallOmega 𝕜 q M ↦ lp.pairing a (lp.ofClosedBallOmega y)) =
      fun y ↦ lp.powPairing a₁ (lp.ofClosedBallOmega y) := by
    ext y
    rw [lp.pairing_def, lp.powPairing_def]
    exact tsum_congr fun j ↦ by simp [a₁]
  rw [hfun]
  exact continuous_powPairing_closedBallOmega_of_nonneg le_rfl
    (by simpa using hpq.one_lt_right) a₁ hM

end lp

/-! ### Continuity of multiplicative polynomials and compactness existence theorems -/

/-- For `1 ≤ D < q` and `0 ≤ M`, multiplicative polynomial evaluation
`y ↦ multPolyEval a (lp.ofClosedBallOmega y)` is continuous on `lp.closedBallOmega 𝕜 q M`. -/
theorem continuous_multPolyEval_closedBallOmega {𝕜 : Type*} [RCLike 𝕜] {D : ℕ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q) (a : MultPolyCoeffs 𝕜 D q) {M : ℝ} (hM : 0 ≤ M) :
    Continuous (fun y : lp.closedBallOmega 𝕜 q M ↦ multPolyEval a (lp.ofClosedBallOmega y)) := by
  have hfun : (fun y : lp.closedBallOmega 𝕜 q M ↦ multPolyEval a (lp.ofClosedBallOmega y)) =
      fun y ↦ ∑ k ∈ Finset.Icc 1 D, ∑ Δ ∈ (multDegTuples D k).attach,
        ∏ r : Fin k, lp.powPairing (a ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩)
          (lp.ofClosedBallOmega y) := by
    ext y
    rw [multPolyEval_eq_multPolyFactored hD hDq, multPolyFactored_def]
  rw [hfun]
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun Δ _ ↦
    continuous_finsetProd _ fun r _ ↦ ?_
  have hr := Finset.mem_Icc.mp (mem_Icc_of_mem_multDegTuples Δ.2 r)
  exact lp.continuous_powPairing_closedBallOmega_of_nonneg hr.1
    ((Nat.cast_le.mpr hr.2).trans_lt hDq) (a ⟨(Δ.1 r : ℕ), mem_Icc_of_mem_multDegTuples Δ.2 r⟩) hM

private lemma exists_exact_on_closed_sub_closedBallOmega {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    [Infinite I] {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : I → MultPolyCoeffs 𝕜 D q) (b : I → 𝕜) {M : ℝ} (hM : 0 ≤ M)
    {K : Set (lp.closedBallOmega 𝕜 q M)} (hK : IsClosed K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ S : Finset I,
      ∃ y ∈ K, ∀ i ∈ S, ‖multPolyEval (a i) (lp.ofClosedBallOmega y) - b i‖ ≤ ε) :
    ∃ y ∈ K, ∀ i : I, multPolyEval (a i) (lp.ofClosedBallOmega y) = b i := by
  have hq1 : 1 ≤ q := (Nat.one_le_cast.mpr hD).trans hDq.le
  have : CompactSpace (lp.closedBallOmega 𝕜 q M) :=
    isCompact_iff_compactSpace.mp (lp.isCompact_closedBallOmega 𝕜 hq1 hM)
  let i₀ : I := Infinite.natEmbedding I 0
  let p₀ : {S : Finset I // S.Nonempty} × {ε : ℝ // 0 < ε} :=
    ⟨⟨{i₀}, Finset.singleton_nonempty i₀⟩, ⟨1, zero_lt_one⟩⟩
  have : Nonempty ({S : Finset I // S.Nonempty} × {ε : ℝ // 0 < ε}) := ⟨p₀⟩
  let F : ({S : Finset I // S.Nonempty} × {ε : ℝ // 0 < ε}) → Set (lp.closedBallOmega 𝕜 q M) :=
    fun p ↦ K ∩ ⋂ i ∈ p.1.1,
      {y | ‖multPolyEval (a i) (lp.ofClosedBallOmega y) - b i‖ ≤ p.2.1}
  have hF_closed : ∀ p, IsClosed (F p) := fun p ↦
    hK.inter <| isClosed_biInter fun i _ ↦ isClosed_le
      (((continuous_multPolyEval_closedBallOmega hD hDq (a i) hM).sub continuous_const).norm)
      continuous_const
  have hF_compact : ∀ p, IsCompact (F p) := fun p ↦ (hF_closed p).isCompact
  have hF_nonempty : ∀ p, (F p).Nonempty := fun p ↦ by
    obtain ⟨y, hyK, hyS⟩ := happrox p.2.1 p.2.2 p.1.1
    exact ⟨y, hyK, Set.mem_iInter₂.mpr fun i hi ↦ hyS i hi⟩
  have hF_dir : Directed (· ⊇ ·) F := by
    classical
    intro p₁ p₂
    refine ⟨⟨⟨p₁.1.1 ∪ p₂.1.1, p₁.1.2.mono Finset.subset_union_left⟩,
      ⟨min p₁.2.1 p₂.2.1, lt_min p₁.2.2 p₂.2.2⟩⟩, ?_, ?_⟩
    · rintro y ⟨hyK, hy⟩
      refine ⟨hyK, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_ofPred.mpr ?_⟩
      exact (Set.mem_ofPred.mp (Set.mem_iInter₂.mp hy i (Finset.mem_union_left _ hi))).trans
        (min_le_left _ _)
    · rintro y ⟨hyK, hy⟩
      refine ⟨hyK, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_ofPred.mpr ?_⟩
      exact (Set.mem_ofPred.mp (Set.mem_iInter₂.mp hy i (Finset.mem_union_right _ hi))).trans
        (min_le_right _ _)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hF_dir hF_nonempty hF_compact hF_closed
  refine ⟨y, (Set.mem_iInter.mp hy p₀).1, fun i ↦ ?_⟩
  have hle : ∀ ε : ℝ, 0 < ε → ‖multPolyEval (a i) (lp.ofClosedBallOmega y) - b i‖ ≤ ε := by
    intro ε hε
    have hp := (Set.mem_iInter.mp hy ⟨⟨{i}, Finset.singleton_nonempty i⟩, ⟨ε, hε⟩⟩).2
    exact Set.mem_iInter₂.mp hp i (Finset.mem_singleton_self i)
  have hzero : ‖multPolyEval (a i) (lp.ofClosedBallOmega y) - b i‖ ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle ε hε
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- If `1 ≤ D < q ≤ ∞`, `I` is infinite, `M > 0`, and for every `ε > 0` and finite `S ⊆ I` the
multiplicative polynomial system has an `ε`-approximate solution in `ℓ^q(ℕ+, 𝕜)` of norm at most
`M`, then the full infinite system has an exact solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`. -/
theorem exists_exact_solution_multPoly_of_approx {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    [Infinite I] {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : I → MultPolyCoeffs 𝕜 D q) {M : ℝ} (hM : 0 < M) (b : I → 𝕜)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ S : Finset I,
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
        ‖x‖ ≤ M ∧ ∀ i ∈ S, ‖multPolyEval (a i) x - b i‖ ≤ ε) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
      ‖x‖ ≤ M ∧ ∀ i : I, multPolyEval (a i) x = b i := by
  have hq1 : 1 ≤ q := (Nat.one_le_cast.mpr hD).trans hDq.le
  obtain ⟨y, -, hy⟩ := exists_exact_on_closed_sub_closedBallOmega hD hDq a b hM.le
    (K := Set.univ) isClosed_univ fun ε hε S ↦ by
      obtain ⟨x, hxM, hxS⟩ := happrox ε hε S
      refine ⟨lp.toClosedBallOmega hq1 x hxM, Set.mem_univ _, fun i hi ↦ ?_⟩
      simpa using hxS i hi
  exact ⟨lp.ofClosedBallOmega y, lp.norm_ofClosedBallOmega_le y, hy⟩

/-- If `1 ≤ D < q ≤ ∞`, `I` is infinite, `M > 0`, and every finite subsystem
`{P_i(x) = b_i : i ∈ S}` has an exact solution in `ℓ^q(ℕ+, 𝕜)` of norm at most `M`, then the
infinite system `{P_i(x) = b_i : i ∈ I}` has an exact solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`. -/
theorem exists_exact_solution_multPoly_of_finite {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    [Infinite I] {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : I → MultPolyCoeffs 𝕜 D q) {M : ℝ} (hM : 0 < M) (b : I → 𝕜)
    (hfin : ∀ S : Finset I,
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
        ‖x‖ ≤ M ∧ ∀ i ∈ S, multPolyEval (a i) x = b i) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
      ‖x‖ ≤ M ∧ ∀ i : I, multPolyEval (a i) x = b i := by
  refine exists_exact_solution_multPoly_of_approx hD hDq a hM b fun ε hε S ↦ ?_
  obtain ⟨x, hxM, hxS⟩ := hfin S
  refine ⟨x, hxM, fun i hi ↦ ?_⟩
  rw [hxS i hi, sub_self, norm_zero]
  exact hε.le

namespace lp

/-- For a conjugate pair `(p, q)`, infinite index set `I`, and `M > 0`, if every finite subsystem
of linear equations admits an `ε`-approximate solution in `ℓ^q(ℕ+, 𝕜)` of norm at most `M` for all
`ε > 0`, then the infinite linear system has an exact solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M`. -/
theorem exists_linear_solution_of_approx {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    [Infinite I] {p q : ℝ≥0∞} (hpq : ENNReal.IsConjugatePair p q)
    (a : I → lp (α := ℕ+) (fun _ ↦ 𝕜) p) {M : ℝ} (hM : 0 < M) (b : I → 𝕜)
    (happrox : ∀ (S : Finset I) (ε : ℝ), 0 < ε →
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
        ‖x‖ ≤ M ∧ ∀ i ∈ S, ‖lp.pairing (a i) x - b i‖ ≤ ε) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
      ‖x‖ ≤ M ∧ ∀ i : I, lp.pairing (a i) x = b i := by
  have hq1 : 1 < q := hpq.one_lt_right
  let a' : I → MultPolyCoeffs 𝕜 1 q := fun i d ↦
    ⟨fun j ↦ a i j, by
      have hd1 : (d : ℕ) = 1 := le_antisymm (Finset.mem_Icc.mp d.2).2 (Finset.mem_Icc.mp d.2).1
      have hp_eq : p = ENNReal.multConjExp q d := by
        rw [hd1]
        exact eq_multConjExp_one_of_isConjugatePair hpq
      exact hp_eq ▸ lp.memℓp (a i)⟩
  have heval : ∀ (i : I) (x : lp (α := ℕ+) (fun _ ↦ 𝕜) q),
      multPolyEval (a' i) x = lp.pairing (a i) x := by
    intro i x
    rw [multPolyEval_one hq1 (a' i) x, lp.pairing_def]
  obtain ⟨x, hxM, hx⟩ := exists_exact_solution_multPoly_of_approx le_rfl (by simpa using hq1) a'
    hM b fun ε hε S ↦ by
      obtain ⟨x, hxM, hxS⟩ := happrox S ε hε
      refine ⟨x, hxM, fun i hi ↦ ?_⟩
      rw [heval i x]
      exact hxS i hi
  exact ⟨x, hxM, fun i ↦ (heval i x).symm.trans (hx i)⟩

/-- Abian–Eslami theorem: let `(p, q)` be a Hölder conjugate pair with `1 < p` and `1 < q`, let
`a_i ∈ ℓ^p(ℕ+, 𝕜)` for `i ∈ ℕ+`, and let `M > 0`. If every finite subset `S ⊆ ℕ+` of the linear
equations `(a_i, x) = b_i` has a solution `x_S ∈ ℓ^q` with `‖x_S‖ ≤ M`, then there exists
`x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x‖ ≤ M` solving `(a_i, x) = b_i` for all `i ∈ ℕ+`. -/
theorem abian_eslami {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hp : 1 < p) (hq : 1 < q)
    (a : ℕ+ → lp (α := ℕ+) (fun _ ↦ 𝕜) p) {M : ℝ} (hM : 0 < M) (b : ℕ+ → 𝕜)
    (hfin : ∀ S : Finset ℕ+,
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
        ‖x‖ ≤ M ∧ ∀ i ∈ S, lp.pairing (a i) x = b i) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
      ‖x‖ ≤ M ∧ ∀ i : ℕ+, lp.pairing (a i) x = b i := by
  have hp_ne_top : p ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mpr hq).ne
  have hq_ne_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hpq_pair : ENNReal.IsConjugatePair p q :=
    (ENNReal.isConjugatePair_def p q).mpr ⟨hpq, hp_ne_top⟩
  have : CompactSpace (lp.closedBallOmega 𝕜 q M) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBallOmega_of_ne_top 𝕜 hq.le hq_ne_top hM.le)
  let t : ℕ+ → Set (lp.closedBallOmega 𝕜 q M) :=
    fun i ↦ {y | lp.pairing (a i) (lp.ofClosedBallOmega y) = b i}
  have ht_closed : ∀ i : ℕ+, IsClosed (t i) := fun i ↦
    isClosed_eq (continuous_pairing_closedBallOmega_of_nonneg hpq_pair (a i) hM.le)
      continuous_const
  have h_inter : (Set.univ ∩ ⋂ i : ℕ+, t i).Nonempty := by
    refine isCompact_univ.inter_iInter_nonempty t ht_closed fun S ↦ ?_
    obtain ⟨x, hxM, hxS⟩ := hfin S
    refine ⟨lp.toClosedBallOmega hq.le x hxM, Set.mem_univ _, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    simpa [t] using hxS i hi
  obtain ⟨y, -, hy⟩ := h_inter
  exact ⟨lp.ofClosedBallOmega y, lp.norm_ofClosedBallOmega_le y, fun i ↦ Set.mem_iInter.mp hy i⟩

end lp

/-- If `1 ≤ D < q ≤ ∞`, `I` is infinite, `m ∈ ℓ^q(ℕ+, ℝ)` satisfies `0 ≤ m_j` for all `j ∈ ℕ+`,
and for every `ε > 0` and finite `S ⊆ I` the finite system `{|P_i(x) - b_i| ≤ ε : i ∈ S}` has a
solution `x ∈ ℓ^q(ℕ+, 𝕜)` with `‖x_j‖ ≤ m_j` for all `j ∈ ℕ+`, then the infinite system
`{P_i(x) = b_i : i ∈ I}` has an exact solution `x ∈ ℓ^q(ℕ+, 𝕜)` satisfying `‖x_j‖ ≤ m_j` for all
`j ∈ ℕ+`. -/
theorem exists_exact_solution_multPoly_of_coord_bound {𝕜 : Type*} [RCLike 𝕜] {I : Type*}
    [Infinite I] {D : ℕ} {q : ℝ≥0∞} (hD : 1 ≤ D) (hDq : (D : ℝ≥0∞) < q)
    (a : I → MultPolyCoeffs 𝕜 D q) (b : I → 𝕜)
    (m : lp (α := ℕ+) (fun _ ↦ ℝ) q) (hm : ∀ j : ℕ+, 0 ≤ m j)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ S : Finset I,
      ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
        (∀ j : ℕ+, ‖x j‖ ≤ m j) ∧ ∀ i ∈ S, ‖multPolyEval (a i) x - b i‖ ≤ ε) :
    ∃ x : lp (α := ℕ+) (fun _ ↦ 𝕜) q,
      (∀ j : ℕ+, ‖x j‖ ≤ m j) ∧ ∀ i : I, multPolyEval (a i) x = b i := by
  have hq1 : 1 ≤ q := (Nat.one_le_cast.mpr hD).trans hDq.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let M : ℝ := ‖m‖
  have hM : 0 ≤ M := lp.norm_nonneg' m
  let K : Set (lp.closedBallOmega 𝕜 q M) := {y | ∀ j : ℕ+, ‖(y.1 j : 𝕜)‖ ≤ m j}
  have hK_eq : K = ⋂ j : ℕ+, {y : lp.closedBallOmega 𝕜 q M | ‖(y.1 j : 𝕜)‖ ≤ m j} := by
    ext y
    simp [K]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact isClosed_iInter fun j ↦
      isClosed_le (lp.continuous_coord_closedBallOmega j).norm continuous_const
  obtain ⟨y, hyK, hy⟩ := exists_exact_on_closed_sub_closedBallOmega hD hDq a b hM hK_closed
    fun ε hε S ↦ by
      obtain ⟨x, hxm, hxS⟩ := happrox ε hε S
      have hxM : ‖x‖ ≤ M :=
        lp.norm_mono hq0 fun j ↦ (hxm j).trans_eq (Real.norm_of_nonneg (hm j)).symm
      refine ⟨lp.toClosedBallOmega hq1 x hxM, fun j ↦ hxm j, fun i hi ↦ ?_⟩
      simpa using hxS i hi
  exact ⟨lp.ofClosedBallOmega y, hyK, hy⟩

end Papers.arxiv_2405_01766

end
