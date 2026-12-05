module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06352.Background

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3: Approximate Reachability via Local HJB Viscosity Supersolutions and Subsolutions

This module formalizes Section 3 (`text/approximate_reachability.tex`) and Appendix Lemmas 3–4
(`text/appendices.tex:2-28`) of Vincent Liu, Chris Manzie, and Peter M. Dower,
*A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for Linear
Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».IsClassZ`: Definition 5 (`class Z`), requiring every root of `z` to
  admit points of strictly negative value in every open ball around it.
* `Papers.«arxiv-2401.06352».closure_strictSublevel_eq`: Lemma 3(a) (`cl {x | z x < 0} =
  {x | z x ≤ 0}` for continuous `IsClassZ z`).
* `Papers.«arxiv-2401.06352».not_interior_nonStrictSublevel_eq_of_isClassZ`: counterexample showing
  Lemma 3(b) (`int {x | z x ≤ 0} = {x | z x < 0}`) fails under `IsClassZ z` alone on
  `z x = -‖x‖ ^ 2`.
* `Papers.«arxiv-2401.06352».interior_nonStrictSublevel_eq`: sharp repair of Lemma 3(b) under the
  dual zero-regularity condition `IsClassZ (fun x ↦ -z x)`.
* `Papers.«arxiv-2401.06352».isClassZ_controlMayerValue`: Lemma 4 (propagation of class `Z` from
  terminal data `g` to `Dynamics.controlMayerValue f U T g t`).
* `Papers.«arxiv-2401.06352».truncAboveZero`,
  `Papers.«arxiv-2401.06352».isBackwardHJBViscositySupersolOn_truncAboveZero`: Lemma 5 (global
  viscosity supersolution extension of local zero-sublevel supersolutions via `min (v t x) 0`).
* `Papers.«arxiv-2401.06352».underApprox_brs_subset`,
  `Papers.«arxiv-2401.06352».forall_not_mem_pos_iff_sublevel_subset`,
  `Papers.«arxiv-2401.06352».recursive_feasibility_underApprox`: Theorem 3, Remark 2, and
  Corollary 1 (under-approximations of backwards reachable sets and recursive feasibility).
* `Papers.«arxiv-2401.06352».truncBelowZero`,
  `Papers.«arxiv-2401.06352».isBackwardHJBViscositySubsolOn_truncBelowZero`: Lemma 6 (global
  viscosity subsolution extension of local zero-superlevel subsolutions via `max (v t x) 0`).
* `Papers.«arxiv-2401.06352».brs_subset_overApprox`,
  `Papers.«arxiv-2401.06352».recursive_infeasibility_overApprox`: Theorem 4 and Corollary 2
  (over-approximations of backwards reachable sets under Assumption 1 alone, and recursive
  infeasibility).
* `Papers.«arxiv-2401.06352».isBackwardHJBViscositySupersolOn_iInf`,
  `Papers.«arxiv-2401.06352».isBackwardHJBViscositySubsolOn_iSup`: Lemma 7 (finite minimum of
  `C¹` PDI supersolutions and finite maximum of `C¹` PDI subsolutions).

## Source correspondence

- `def: approx reach: zero regular continuous function`: `IsClassZ`.
- `lemma: approx reach: closure and interior of sublevel sets`
  (`eq: approx reach: closure of strict sublevel set`,
  `eq: approx reach: interior of non-strict sublevel set`, `text/appendices.tex:2-10`):
  `closure_strictSublevel_eq`, `not_interior_nonStrictSublevel_eq_of_isClassZ`,
  `interior_nonStrictSublevel_eq`, `closure_and_interior_sublevel_of_isClassZ`.
- `lemma: approx reach: value function satisfies attached sublevel set`
  (`text/appendices.tex:13-28`): `isClassZ_controlMayerValue`.
- `eq: approx reach: global extension supersolution truncated value function`,
  `lemma: approx reach: global extension for local supersolutions`:
  `truncAboveZero`, `isBackwardHJBViscositySupersolOn_truncAboveZero`.
- `theorem: approx reach: HJB equation for under-approximate BRS`, Remark 2,
  `corollary: approx reach: recursive feasibility for under-approximate BRS`:
  `underApprox_brs_subset`, `forall_not_mem_pos_iff_sublevel_subset`,
  `recursive_feasibility_underApprox`.
- `eq: approx reach: global extension subsolution truncated value function`,
  `lemma: approx reach: global extension for local subsolutions`:
  `truncBelowZero`, `isBackwardHJBViscositySubsolOn_truncBelowZero`.
- `theorem: approx reach: HJB equation for over-approximate BRS`,
  `corollary: approx reach: recursive infeasibility for over-approximate BRS`:
  `brs_subset_overApprox`, `recursive_infeasibility_overApprox`.
- `lemma: approx reach: min and max function over supersolutions and subsolutions`:
  `isBackwardHJBViscositySupersolOn_iInf`, `isBackwardHJBViscositySubsolOn_iSup`.

## Formalization notes

In `text/approximate_reachability.tex:27-35` (Lemma 3,
`eq: approx reach: interior of non-strict sublevel set`) and its appendix proof
(`text/appendices.tex:5-10`), `int {x | z x ≤ 0} = {x | z x < 0}` is claimed solely under
`Continuous z` and `IsClassZ z`. On `EuclideanSpace ℝ (Fin 1)`, the smooth function
`z x = -‖x‖ ^ 2` satisfies `IsClassZ z`, yet `{x | z x ≤ 0} = Set.univ` has interior `Set.univ`
containing `0`, whereas `z 0 = 0` (`not_interior_nonStrictSublevel_eq_of_isClassZ`). The sharp
condition ensuring `int {x | z x ≤ 0} = {x | z x < 0}` is `IsClassZ (fun x ↦ -z x)`
(`interior_nonStrictSublevel_eq`). This discrepancy does not affect Theorem 3, Corollary 1, or any
downstream Section 4–5 result (Corollary 3 is proved directly in `LTVUnderApprox.lean` using the
nonvanishing PMP adjoint trajectory).
-/

public section

namespace Papers.arxiv_2401_06352

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace Topology

/-! ### 3.1. Class `Z` Regularity and Sublevel Topology (Definition 5, Lemmas 3–4) -/

section ClassZ

/-- **Definition 5** (`def: approx reach: zero regular continuous function`): a function
`z : E → ℝ` belongs to class `Z` if for every `x_bar` with `z x_bar = 0` and every `r > 0`, there
exists `x_lt ∈ Metric.ball x_bar r` with `z x_lt < 0`. -/
def IsClassZ {E : Type*} [PseudoMetricSpace E] (z : E → ℝ) : Prop :=
  ∀ x_bar : E, z x_bar = 0 → ∀ r > 0, ∃ x_lt ∈ Metric.ball x_bar r, z x_lt < 0

/-- Unfolded predicate characterization of `IsClassZ`. -/
theorem isClassZ_def {E : Type*} [PseudoMetricSpace E] (z : E → ℝ) :
    IsClassZ z = (∀ x_bar : E, z x_bar = 0 → ∀ r > 0, ∃ x_lt ∈ Metric.ball x_bar r, z x_lt < 0) :=
  by rfl

@[simp, grind =]
theorem isClassZ_iff {E : Type*} [PseudoMetricSpace E] {z : E → ℝ} :
    IsClassZ z ↔ ∀ x_bar : E, z x_bar = 0 → ∀ r > 0, ∃ x_lt ∈ Metric.ball x_bar r, z x_lt < 0 :=
  by rfl

/-- **Lemma 3(a)** (`eq: approx reach: closure of strict sublevel set`): if `z` is continuous and
belongs to class `Z`, then `closure {x | z x < 0} = {x | z x ≤ 0}`. -/
theorem closure_strictSublevel_eq {E : Type*} [PseudoMetricSpace E] {z : E → ℝ}
    (hz : Continuous z) (hzZ : IsClassZ z) :
    closure {x | z x < 0} = {x | z x ≤ 0} := by
  apply Subset.antisymm
  · have hclosed : IsClosed {x | z x ≤ 0} := isClosed_Iic.preimage hz
    exact closure_minimal (fun _ hx ↦ by change z _ ≤ 0; exact le_of_lt hx) hclosed
  · intro x hx
    change z x ≤ 0 at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy_ball, hy_lt⟩ := hzZ x heq ε hε
      exact ⟨y, hy_lt, by simpa only [dist_comm] using Metric.mem_ball.mp hy_ball⟩

/-- Counterexample to **Lemma 3(b)** (`eq: approx reach: interior of non-strict sublevel set`):
on `EuclideanSpace ℝ (Fin 1)`, the continuous class-`Z` function `z x = -‖x‖ ^ 2` satisfies
`interior {x | z x ≤ 0} ≠ {x | z x < 0}`. -/
theorem not_interior_nonStrictSublevel_eq_of_isClassZ :
    let z : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -‖x‖ ^ 2
    Continuous z ∧ IsClassZ z ∧ interior {x | z x ≤ 0} ≠ {x | z x < 0} := by
  dsimp only
  set z : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -‖x‖ ^ 2
  have hz_cont : Continuous z := (continuous_norm.pow 2).neg
  have hzZ : IsClassZ z := by
    intro x_bar hx r hr
    have hx0 : x_bar = 0 := by
      have hsq : ‖x_bar‖ ^ 2 = 0 := by
        dsimp only [z] at hx
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    subst hx0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
    refine ⟨(r / 2) • e₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · dsimp only [z]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith
  have huniv : {x | z x ≤ 0} = Set.univ := by
    ext x
    simp [z]
  refine ⟨hz_cont, hzZ, ?_⟩
  intro heq
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior {x | z x ≤ 0} := by
    rw [huniv, interior_univ]
    trivial
  rw [heq] at h0_mem
  simp at h0_mem

/-- Sharp repair of **Lemma 3(b)**: if `z` is continuous and `-z` belongs to class `Z` (every
root of `z` admits points of strictly positive value in every open ball around it), then
`interior {x | z x ≤ 0} = {x | z x < 0}`. -/
theorem interior_nonStrictSublevel_eq {E : Type*} [PseudoMetricSpace E] {z : E → ℝ}
    (hz : Continuous z) (hnegZ : IsClassZ (fun x ↦ -z x)) :
    interior {x | z x ≤ 0} = {x | z x < 0} := by
  apply Subset.antisymm
  · intro x hx
    have hle : z x ≤ 0 := interior_subset hx
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨y, hy_ball, hy_neg⟩ := hnegZ x (by linarith) r hr
      have hy_le : z y ≤ 0 := interior_subset (hball hy_ball)
      linarith
  · have hopen : IsOpen {x | z x < 0} := isOpen_Iio.preimage hz
    exact interior_maximal (fun _ hx ↦ by change z _ ≤ 0; exact le_of_lt hx) hopen

/-- Combined sublevel closure and interior identities under two-sided zero-regularity
`IsClassZ z` and `IsClassZ (fun x ↦ -z x)`. -/
theorem closure_and_interior_sublevel_of_isClassZ {E : Type*} [PseudoMetricSpace E] {z : E → ℝ}
    (hz : Continuous z) (hzZ : IsClassZ z) (hnegZ : IsClassZ (fun x ↦ -z x)) :
    closure {x | z x < 0} = {x | z x ≤ 0} ∧ interior {x | z x ≤ 0} = {x | z x < 0} :=
  ⟨closure_strictSublevel_eq hz hzZ, interior_nonStrictSublevel_eq hz hnegZ⟩

/-- **Lemma 4** (`lemma: approx reach: value function satisfies attached sublevel set`,
`text/appendices.tex:13-28`): under Assumptions 1 and 2, if `g` is continuous and of class `Z`,
then `x ↦ Dynamics.controlMayerValue f U T g t x` is of class `Z` for every `t ∈ [0, T]`. -/
theorem isClassZ_controlMayerValue
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : Dynamics.HasConvexVelocitySetOn f U 0 T)
    {g : H → ℝ} (hg : Continuous g) (hgZ : IsClassZ g) :
    ∀ t ∈ Icc 0 T, IsClassZ (Dynamics.controlMayerValue f U T g t) := by
  intro t ht x₀ hv₀ r hr
  have hf_tT : Dynamics.IsControlFlowFieldOn f U t T Lf := hf.mono ht.1 ht.2 le_rfl
  have hconv_tT : Dynamics.HasConvexVelocitySetOn f U t T := hconv.mono ht.1 le_rfl
  obtain ⟨u_star, hu_star, hu_min⟩ :=
    Dynamics.exists_optimalControl_mayer hf_tT hU_comp hU_ne hconv_tT x₀ hg
  have hbdd : BddBelow
      ((fun u ↦ g (Dynamics.controlFlow f T t x₀ u)) ''
        {u : ℝ → U₀ | Dynamics.IsAdmissibleControlOn U t T u}) :=
    Dynamics.bddBelow_image_controlMayer hf hU_comp hg ht x₀
  have hv_opt : g (Dynamics.controlFlow f T t x₀ u_star) =
      Dynamics.controlMayerValue f U T g t x₀ := by
    apply le_antisymm
    · rw [Dynamics.le_controlMayerValue_iff hU_ne hbdd]
      intro u hu
      exact hu_min u hu
    · exact Dynamics.controlMayerValue_le hbdd hu_star
  let xT : H := Dynamics.controlFlow f T t x₀ u_star
  have hxT_zero : g xT = 0 := hv_opt.trans hv₀
  have hC_pos : 0 < Real.exp (Lf * |t - T|) + 1 := by positivity
  let r_bar : ℝ := r / (Real.exp (Lf * |t - T|) + 1)
  have hr_bar : 0 < r_bar := div_pos hr hC_pos
  obtain ⟨x_bar, hx_bar_ball, hx_bar_lt⟩ := hgZ xT hxT_zero r_bar hr_bar
  let x_tilde : H := Dynamics.controlFlow f t T x_bar u_star
  refine ⟨x_tilde, ?_, ?_⟩
  · have hx₀_eq : Dynamics.controlFlow f t T xT u_star = x₀ :=
      Dynamics.controlFlow_cancel_right hf_tT hU_comp hu_star
        (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) x₀
    have hgr := Dynamics.norm_controlFlow_sub_le hf_tT hU_comp hu_star
      (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) x_bar xT
    rw [hx₀_eq] at hgr
    have hdist : ‖x_bar - xT‖ < r_bar := by simpa [Metric.mem_ball, dist_eq_norm] using hx_bar_ball
    have hexp_lt : Real.exp (Lf * |t - T|) * ‖x_bar - xT‖ < r := by
      have h1 : Real.exp (Lf * |t - T|) * ‖x_bar - xT‖ ≤
          Real.exp (Lf * |t - T|) * r_bar :=
        mul_le_mul_of_nonneg_left hdist.le (Real.exp_pos _).le
      have h2 : Real.exp (Lf * |t - T|) * r_bar < (Real.exp (Lf * |t - T|) + 1) * r_bar := by
        nlinarith [hr_bar]
      have h3 : (Real.exp (Lf * |t - T|) + 1) * r_bar = r := by
        dsimp only [r_bar]
        field_simp [hC_pos.ne']
      linarith
    rw [Metric.mem_ball, dist_eq_norm]
    exact hgr.trans_lt hexp_lt
  · have hbdd_tilde : BddBelow
        ((fun u ↦ g (Dynamics.controlFlow f T t x_tilde u)) ''
          {u : ℝ → U₀ | Dynamics.IsAdmissibleControlOn U t T u}) :=
      Dynamics.bddBelow_image_controlMayer hf hU_comp hg ht x_tilde
    have hle := Dynamics.controlMayerValue_le hbdd_tilde hu_star
    have hret : Dynamics.controlFlow f T t x_tilde u_star = x_bar :=
      Dynamics.controlFlow_cancel_right hf_tT hU_comp hu_star
        (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2) x_bar
    rw [hret] at hle
    exact hle.trans_lt hx_bar_lt

end ClassZ

/-! ### 3.2. Global Extension Lemmas and Reachable-Set Bounds
    (Lemmas 5–6, Theorems 3–4, Corollaries 1–2) -/

section TruncationAndReachability

private lemma mayerHamiltonian_zero {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℝ → H → U₀ → H) (U : Set U₀) (t : ℝ) (x : H) :
    Dynamics.mayerHamiltonian f U t x 0 = 0 := by
  rw [Dynamics.mayerHamiltonian_apply]
  have himg : (fun u ↦ ⟪-(0 : H), f t x u⟫_ℝ) '' U ⊆ {(0 : ℝ)} := by
    rintro _ ⟨u, _, rfl⟩
    simp
  rcases Set.subset_singleton_iff_eq.mp himg with hempty | hsingle
  · rw [hempty, Real.sSup_empty]
  · rw [hsingle, csSup_singleton]

private lemma isOpen_sublevel_Ioo {H : Type*} [TopologicalSpace H]
    {v : ℝ → H → ℝ} {T : ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioo 0 T ×ˢ Set.univ)) :
    IsOpen {p : ℝ × H | p ∈ Ioo 0 T ×ˢ Set.univ ∧ v p.1 p.2 < 0} := by
  let S : Set (ℝ × H) := Ioo 0 T ×ˢ Set.univ
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hv_open : Continuous (S.domRestrict (Function.uncurry v)) :=
    continuousOn_iff_continuous_domRestrict.mp hv_cont
  have hpre : IsOpen {p : S | S.domRestrict (Function.uncurry v) p < 0} :=
    isOpen_Iio.preimage hv_open
  rw [hS_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen] at hpre
  convert hpre using 1
  ext ⟨t, x⟩
  simp [S, Function.uncurry]
  tauto

private lemma isOpen_superlevel_Ioo {H : Type*} [TopologicalSpace H]
    {v : ℝ → H → ℝ} {T : ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioo 0 T ×ˢ Set.univ)) :
    IsOpen {p : ℝ × H | p ∈ Ioo 0 T ×ˢ Set.univ ∧ 0 < v p.1 p.2} := by
  let S : Set (ℝ × H) := Ioo 0 T ×ˢ Set.univ
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hv_open : Continuous (S.domRestrict (Function.uncurry v)) :=
    continuousOn_iff_continuous_domRestrict.mp hv_cont
  have hpre : IsOpen {p : S | 0 < S.domRestrict (Function.uncurry v) p} :=
    isOpen_Ioi.preimage hv_open
  rw [hS_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen] at hpre
  convert hpre using 1
  ext ⟨t, x⟩
  simp [S, Function.uncurry]
  tauto

/-- Upper truncation at zero `min (v t x) 0` (equation (15) in
`text/approximate_reachability.tex`). -/
def truncAboveZero {H : Type*} (v : ℝ → H → ℝ) (t : ℝ) (x : H) : ℝ :=
  min (v t x) 0

/-- Function-level unfolding of `truncAboveZero`. -/
theorem truncAboveZero_def {H : Type*} (v : ℝ → H → ℝ) :
    truncAboveZero v = fun t x ↦ min (v t x) 0 := by rfl

@[simp, grind =]
theorem truncAboveZero_apply {H : Type*} (v : ℝ → H → ℝ) (t : ℝ) (x : H) :
    truncAboveZero v t x = min (v t x) 0 := by rfl

/-- **Lemma 5** (`lemma: approx reach: global extension for local supersolutions`): if
`v_bar` is continuous on `[0, T] × Set.univ` and is a viscosity supersolution of the backward
HJB PDE on its strict zero sublevel `{p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0}`, then
`truncAboveZero v_bar` is continuous on `[0, T] × Set.univ`, satisfies
`truncAboveZero v_bar T x = min (v_bar T x) 0`, and is a global viscosity supersolution on
`Ioo 0 T ×ˢ Set.univ`. -/
theorem isBackwardHJBViscositySupersolOn_truncAboveZero
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T : ℝ} {v_bar : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_bar) (Icc 0 T ×ˢ Set.univ))
    (hv_super : Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0} v_bar) :
    ContinuousOn (Function.uncurry (truncAboveZero v_bar)) (Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : H, truncAboveZero v_bar T x = min (v_bar T x) 0) ∧
      Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
        (Ioo 0 T ×ˢ Set.univ) (truncAboveZero v_bar) := by
  have htrunc_cont : ContinuousOn (Function.uncurry (truncAboveZero v_bar))
      (Icc 0 T ×ˢ Set.univ) := by
    have heq : Function.uncurry (truncAboveZero v_bar) =
        fun p : ℝ × H ↦ Function.uncurry v_bar p ⊓ (0 : ℝ) := by
      ext ⟨t, x⟩
      exact truncAboveZero_apply v_bar t x
    rw [heq]
    exact hv_cont.inf continuousOn_const
  refine ⟨htrunc_cont, fun _ ↦ truncAboveZero_apply _ _ _, ?_⟩
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)) := isOpen_Ioo.prod isOpen_univ
  have hv_Ioo : ContinuousOn (Function.uncurry v_bar) (Ioo 0 T ×ˢ Set.univ) :=
    hv_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  let Ω₀ : Set (ℝ × H) := {p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_sublevel_Ioo hv_Ioo
  rw [Dynamics.isBackwardHJBViscositySupersolOn_iff]
  intro ξ hξ_c1 ⟨t₀, x₀⟩ hp₀ hmin
  by_cases hneg : v_bar t₀ x₀ < 0
  · have hp₀_Ω₀ : (t₀, x₀) ∈ Ω₀ := ⟨hp₀, hneg⟩
    have hΩ₀_sub : Ω₀ ⊆ Ioo 0 T ×ˢ Set.univ := fun _ h ↦ h.1
    have hmin_eq : IsLocalMinOn (fun q : ℝ × H ↦ v_bar q.1 q.2 - ξ q) Ω₀ (t₀, x₀) := by
      have hnhds : Ω₀ ∈ 𝓝 (t₀, x₀) := hΩ₀_open.mem_nhds hp₀_Ω₀
      have hmin_nhds : IsLocalMin (fun q : ℝ × H ↦ truncAboveZero v_bar q.1 q.2 - ξ q)
          (t₀, x₀) :=
        hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hp₀)).ge
      have hmin_v : IsLocalMin (fun q : ℝ × H ↦ v_bar q.1 q.2 - ξ q) (t₀, x₀) := by
        filter_upwards [hmin_nhds, hnhds] with q hq hqΩ
        have hq0 : truncAboveZero v_bar q.1 q.2 = v_bar q.1 q.2 := min_eq_left hqΩ.2.le
        have h00 : truncAboveZero v_bar t₀ x₀ = v_bar t₀ x₀ := min_eq_left hneg.le
        simpa only [hq0, h00] using hq
      exact hmin_v.filter_mono nhdsWithin_le_nhds
    exact (Dynamics.isBackwardHJBViscositySupersolOn_iff.mp hv_super) ξ
      (hξ_c1.mono hΩ₀_sub) (t₀, x₀) hp₀_Ω₀ hmin_eq
  · push Not at hneg
    have hzero : truncAboveZero v_bar t₀ x₀ = 0 := min_eq_right hneg
    let p : WithLp 2 (ℝ × H) :=
      WithLp.toLp 2 (deriv (fun τ ↦ ξ (τ, x₀)) t₀, gradient (fun x ↦ ξ (t₀, x)) x₀)
    have hp_sub : p ∈ spacetimeFrechetSubdiff (truncAboveZero v_bar) t₀ x₀ :=
      (mem_spacetimeFrechetSubdiff_iff_exists_contDiff hopen hp₀ p).mpr
        ⟨ξ, hξ_c1, rfl, hmin⟩
    have h0_sup : (0 : WithLp 2 (ℝ × H)) ∈
        spacetimeFrechetSuperdiff (truncAboveZero v_bar) t₀ x₀ := by
      rw [mem_spacetimeFrechetSuperdiff_iff_exists_contDiff hopen hp₀ 0]
      refine ⟨fun _ ↦ (0 : ℝ), contDiffOn_const, ?_, ?_⟩
      · apply WithLp.ofLp_injective
        ext <;> simp
      · exact Eventually.of_forall fun q ↦ by
          change truncAboveZero v_bar q.1 q.2 - (0 : ℝ) ≤ truncAboveZero v_bar t₀ x₀ - (0 : ℝ)
          rw [hzero, truncAboveZero_apply]
          linarith [min_le_right (v_bar q.1 q.2) 0]
    have hp_zero := eq_of_mem_spacetimeFrechetSubdiff_of_mem_spacetimeFrechetSuperdiff hp_sub h0_sup
    have ht_zero : deriv (fun τ ↦ ξ (τ, x₀)) t₀ = 0 := by
      simpa [p] using congrArg (fun z ↦ (WithLp.ofLp z).1) hp_zero
    have hx_zero : gradient (fun x ↦ ξ (t₀, x)) x₀ = 0 := by
      simpa [p] using congrArg (fun z ↦ (WithLp.ofLp z).2) hp_zero
    rw [ht_zero, hx_zero, mayerHamiltonian_zero]
    norm_num

/-- **Theorem 3** (`theorem: approx reach: HJB equation for under-approximate BRS`): under
Assumptions 1 and 2, if `v_bar` is continuous on `[0, T] × Set.univ`, is a viscosity supersolution
on `{p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0}`, satisfies `v_bar T x = g_bar x` with
`∀ x ∉ X, 0 < g_bar x`, and `IsClassZ (v_bar t)` for all `t ∈ [0, T]`, then for every closed
terminal set `X`, `{x | v_bar t x ≤ 0} ⊆ Dynamics.backwardReachableSet f U t T X` for all
`t ∈ [0, T]`. -/
theorem underApprox_brs_subset
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : Dynamics.HasConvexVelocitySetOn f U 0 T)
    {g_bar : H → ℝ} {X : Set H} (hX : IsClosed X)
    {v_bar : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_bar) (Icc 0 T ×ˢ Set.univ))
    (hv_super : Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0} v_bar)
    (hv_term : ∀ x : H, v_bar T x = g_bar x)
    (hvZ : ∀ t ∈ Icc 0 T, IsClassZ (v_bar t))
    (hg_bar_pos : ∀ x ∉ X, 0 < g_bar x) :
    ∀ t ∈ Icc 0 T, {x | v_bar t x ≤ 0} ⊆ Dynamics.backwardReachableSet f U t T X := by
  obtain ⟨hv_trunc_cont, hv_trunc_term, hv_trunc_super⟩ :=
    isBackwardHJBViscositySupersolOn_truncAboveZero hv_cont hv_super
  let g_bar_trunc : H → ℝ := fun x ↦ min (g_bar x) 0
  have hg_bar_cont : Continuous g_bar := by
    have hcont_slice : Continuous fun x : H ↦ Function.uncurry v_bar (T, x) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨right_mem_Icc.mpr hf.le, mem_univ x⟩
    simpa only [Function.uncurry, hv_term] using hcont_slice
  have hg_trunc_cont : Continuous g_bar_trunc := hg_bar_cont.min continuous_const
  let v_tilde : ℝ → H → ℝ := Dynamics.controlMayerValue f U T g_bar_trunc
  have hv_tilde_cont : ContinuousOn (Function.uncurry v_tilde) (Icc 0 T ×ˢ Set.univ) :=
    Dynamics.continuousOn_controlMayerValue hf hU_comp hU_ne hg_trunc_cont
  have hv_tilde_sol : Dynamics.IsBackwardHJBViscositySolOn (Dynamics.mayerHamiltonian f U)
      (Ioo 0 T ×ˢ Set.univ) v_tilde :=
    Dynamics.isBackwardHJBViscositySolOn_controlMayerValue hf hU_comp hU_ne hg_trunc_cont
  have hcomp : ∀ t ∈ Icc 0 T, ∀ x : H, v_tilde t x ≤ truncAboveZero v_bar t x := by
    refine Dynamics.controlMayer_hjb_comparison hf hU_comp hU_ne hv_trunc_cont hv_tilde_cont
      hv_trunc_super (Dynamics.isBackwardHJBViscositySolOn_iff.mp hv_tilde_sol).2 fun x ↦ ?_
    dsimp only [v_tilde]
    rw [hv_trunc_term, Dynamics.controlMayerValue_terminal f hU_ne T g_bar_trunc x, hv_term]
  intro t ht
  have hstrict_sub : {x | v_bar t x < 0} ⊆ Dynamics.backwardReachableSet f U t T X := by
    intro x hx
    have hδ_pos : 0 < -truncAboveZero v_bar t x := by
      have hlt : v_bar t x < 0 := hx
      rw [truncAboveZero_apply, min_eq_left hlt.le]
      linarith
    have hvt_le : v_tilde t x ≤ truncAboveZero v_bar t x := hcomp t ht x
    have hne_adm :
        ((fun u ↦ g_bar_trunc (Dynamics.controlFlow f T t x u)) ''
          {u : ℝ → U₀ | Dynamics.IsAdmissibleControlOn U t T u}).Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hU_ne
      exact ⟨_, ⟨fun _ ↦ u₀, Dynamics.isAdmissibleControlOn_const t T hu₀, rfl⟩⟩
    have hlt_inf : v_tilde t x < v_tilde t x + (-truncAboveZero v_bar t x) / 2 := by linarith
    change Dynamics.controlMayerValue f U T g_bar_trunc t x <
      v_tilde t x + (-truncAboveZero v_bar t x) / 2 at hlt_inf
    rw [Dynamics.controlMayerValue_apply] at hlt_inf
    obtain ⟨_, ⟨u_tilde, hu_tilde, rfl⟩, hu_lt⟩ := (csInf_lt_iff
      (Dynamics.bddBelow_image_controlMayer hf hU_comp hg_trunc_cont ht x) hne_adm).mp hlt_inf
    have hmin_neg : g_bar_trunc (Dynamics.controlFlow f T t x u_tilde) < 0 := by linarith
    have hg_neg : g_bar (Dynamics.controlFlow f T t x u_tilde) < 0 :=
      (min_lt_iff.mp hmin_neg).resolve_right (lt_irrefl 0)
    have hxT_mem : Dynamics.controlFlow f T t x u_tilde ∈ X := by
      by_contra hnot
      linarith [hg_bar_pos _ hnot]
    exact Dynamics.mem_backwardReachableSet_iff.mpr ⟨u_tilde, hu_tilde, hxT_mem⟩
  have hvt_cont : Continuous (v_bar t) := by
    have hcont_slice : Continuous fun x : H ↦ Function.uncurry v_bar (t, x) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩
    simpa only [Function.uncurry] using hcont_slice
  rw [← closure_strictSublevel_eq hvt_cont (hvZ t ht)]
  have hbrs_closed : IsClosed (Dynamics.backwardReachableSet f U t T X) :=
    Dynamics.isClosed_backwardReachableSet (hf.mono ht.1 ht.2 le_rfl) hU_comp hU_ne
      (hconv.mono ht.1 le_rfl) hX
  exact closure_minimal hstrict_sub hbrs_closed

/-- **Remark 2** (`text/approximate_reachability.tex:103-104`): `g_bar x > 0` for all `x ∉ X` is
equivalent to `{x | g_bar x ≤ 0} ⊆ X`. -/
theorem forall_not_mem_pos_iff_sublevel_subset {E : Type*} {g_bar : E → ℝ} {X : Set E} :
    (∀ x ∉ X, 0 < g_bar x) ↔ {x | g_bar x ≤ 0} ⊆ X := by
  constructor
  · intro h x hx
    change g_bar x ≤ 0 at hx
    by_contra hnot
    linarith [h x hnot]
  · intro h x hnot
    by_contra hle
    exact hnot (h (not_lt.mp hle))

/-- **Corollary 1** (`corollary: approx reach: recursive feasibility for under-approximate BRS`):
under the assumptions of Theorem 3, for any `t₁, t₂ ∈ [0, T]` with `t₁ ≤ t₂` and any `x_bar` with
`v_bar t₁ x_bar ≤ 0`, there exists `u_bar` admissible on `[t₁, t₂]` steering `x_bar` to
`{x | v_bar t₂ x ≤ 0}` at time `t₂`. -/
theorem recursive_feasibility_underApprox
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : Dynamics.HasConvexVelocitySetOn f U 0 T)
    {v_bar : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_bar) (Icc 0 T ×ˢ Set.univ))
    (hv_super : Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | v_bar p.1 p.2 < 0} v_bar)
    (hvZ : ∀ t ∈ Icc 0 T, IsClassZ (v_bar t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    {x_bar : H} (hx_bar : v_bar t₁ x_bar ≤ 0) :
    ∃ u_bar : ℝ → U₀, Dynamics.IsAdmissibleControlOn U t₁ t₂ u_bar ∧
      v_bar t₂ (Dynamics.controlFlow f t₂ t₁ x_bar u_bar) ≤ 0 := by
  have hvt₂_cont : Continuous (v_bar t₂) := by
    have hcont_slice : Continuous fun x : H ↦ Function.uncurry v_bar (t₂, x) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht₂, mem_univ x⟩
    simpa only [Function.uncurry] using hcont_slice
  let X' : Set H := {x | v_bar t₂ x ≤ 0}
  have hX'_closed : IsClosed X' := isClosed_Iic.preimage hvt₂_cont
  have hv_super_t₂ : Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 t₂ ×ˢ Set.univ | v_bar p.1 p.2 < 0} v_bar := by
    have hIoo_sub : Ioo (0 : ℝ) t₂ ×ˢ (Set.univ : Set H) ⊆ Ioo 0 T ×ˢ Set.univ :=
      prod_mono (Ioo_subset_Ioo_right ht₂.2) Subset.rfl
    have hv_Ioo_t₂ : ContinuousOn (Function.uncurry v_bar) (Ioo 0 t₂ ×ˢ Set.univ) :=
      hv_cont.mono (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₂.2)) Subset.rfl)
    have hΩ' : IsOpen {p ∈ Ioo 0 t₂ ×ˢ Set.univ | v_bar p.1 p.2 < 0} :=
      isOpen_sublevel_Ioo hv_Ioo_t₂
    refine hv_super.mono hΩ' fun p hp ↦ ?_
    rw [mem_sep_iff] at hp ⊢
    exact ⟨hIoo_sub hp.1, hp.2⟩
  have hsub := underApprox_brs_subset (T := t₂) (hf.mono le_rfl ht₂.1 ht₂.2) hU_comp hU_ne
    (hconv.mono le_rfl ht₂.2) hX'_closed
    (hv_cont.mono (prod_mono (Icc_subset_Icc_right ht₂.2) Subset.rfl))
    hv_super_t₂ (fun _ ↦ rfl) (fun t ht ↦ hvZ t ⟨ht.1, ht.2.trans ht₂.2⟩)
    (fun _ hx ↦ not_le.mp hx) t₁ ⟨ht₁.1, ht₁₂⟩ hx_bar
  exact Dynamics.mem_backwardReachableSet_iff.mp hsub

/-- Lower truncation at zero `max (v t x) 0` (equation (20) in
`text/approximate_reachability.tex`). -/
def truncBelowZero {H : Type*} (v : ℝ → H → ℝ) (t : ℝ) (x : H) : ℝ :=
  max (v t x) 0

/-- Function-level unfolding of `truncBelowZero`. -/
theorem truncBelowZero_def {H : Type*} (v : ℝ → H → ℝ) :
    truncBelowZero v = fun t x ↦ max (v t x) 0 := by rfl

@[simp, grind =]
theorem truncBelowZero_apply {H : Type*} (v : ℝ → H → ℝ) (t : ℝ) (x : H) :
    truncBelowZero v t x = max (v t x) 0 := by rfl

/-- **Lemma 6** (`lemma: approx reach: global extension for local subsolutions`): if `v_under` is
continuous on `[0, T] × Set.univ` and is a viscosity subsolution of the backward HJB PDE on its
strict zero superlevel `{p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2}`, then
`truncBelowZero v_under` is continuous on `[0, T] × Set.univ`, satisfies
`truncBelowZero v_under T x = max (v_under T x) 0`, and is a global viscosity subsolution on
`Ioo 0 T ×ˢ Set.univ`. -/
theorem isBackwardHJBViscositySubsolOn_truncBelowZero
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T : ℝ} {v_under : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_under) (Icc 0 T ×ˢ Set.univ))
    (hv_sub : Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2} v_under) :
    ContinuousOn (Function.uncurry (truncBelowZero v_under)) (Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : H, truncBelowZero v_under T x = max (v_under T x) 0) ∧
      Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
        (Ioo 0 T ×ˢ Set.univ) (truncBelowZero v_under) := by
  have htrunc_cont : ContinuousOn (Function.uncurry (truncBelowZero v_under))
      (Icc 0 T ×ˢ Set.univ) := by
    have heq : Function.uncurry (truncBelowZero v_under) =
        fun p : ℝ × H ↦ Function.uncurry v_under p ⊔ (0 : ℝ) := by
      ext ⟨t, x⟩
      exact truncBelowZero_apply v_under t x
    rw [heq]
    exact hv_cont.sup continuousOn_const
  refine ⟨htrunc_cont, fun _ ↦ truncBelowZero_apply _ _ _, ?_⟩
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)) := isOpen_Ioo.prod isOpen_univ
  have hv_Ioo : ContinuousOn (Function.uncurry v_under) (Ioo 0 T ×ˢ Set.univ) :=
    hv_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  let Ω₀ : Set (ℝ × H) := {p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_superlevel_Ioo hv_Ioo
  rw [Dynamics.isBackwardHJBViscositySubsolOn_iff]
  intro ξ hξ_c1 ⟨t₀, x₀⟩ hp₀ hmax
  by_cases hpos : 0 < v_under t₀ x₀
  · have hp₀_Ω₀ : (t₀, x₀) ∈ Ω₀ := ⟨hp₀, hpos⟩
    have hΩ₀_sub : Ω₀ ⊆ Ioo 0 T ×ˢ Set.univ := fun _ h ↦ h.1
    have hmax_eq : IsLocalMaxOn (fun q : ℝ × H ↦ v_under q.1 q.2 - ξ q) Ω₀ (t₀, x₀) := by
      have hnhds : Ω₀ ∈ 𝓝 (t₀, x₀) := hΩ₀_open.mem_nhds hp₀_Ω₀
      have hmax_nhds : IsLocalMax (fun q : ℝ × H ↦ truncBelowZero v_under q.1 q.2 - ξ q)
          (t₀, x₀) :=
        hmax.filter_mono (nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hp₀)).ge
      have hmax_v : IsLocalMax (fun q : ℝ × H ↦ v_under q.1 q.2 - ξ q) (t₀, x₀) := by
        filter_upwards [hmax_nhds, hnhds] with q hq hqΩ
        have hq0 : truncBelowZero v_under q.1 q.2 = v_under q.1 q.2 := max_eq_left hqΩ.2.le
        have h00 : truncBelowZero v_under t₀ x₀ = v_under t₀ x₀ := max_eq_left hpos.le
        simpa only [hq0, h00] using hq
      exact hmax_v.filter_mono nhdsWithin_le_nhds
    exact (Dynamics.isBackwardHJBViscositySubsolOn_iff.mp hv_sub) ξ
      (hξ_c1.mono hΩ₀_sub) (t₀, x₀) hp₀_Ω₀ hmax_eq
  · push Not at hpos
    have hzero : truncBelowZero v_under t₀ x₀ = 0 := max_eq_right hpos
    let p : WithLp 2 (ℝ × H) :=
      WithLp.toLp 2 (deriv (fun τ ↦ ξ (τ, x₀)) t₀, gradient (fun x ↦ ξ (t₀, x)) x₀)
    have hp_sup : p ∈ spacetimeFrechetSuperdiff (truncBelowZero v_under) t₀ x₀ :=
      (mem_spacetimeFrechetSuperdiff_iff_exists_contDiff hopen hp₀ p).mpr
        ⟨ξ, hξ_c1, rfl, hmax⟩
    have h0_sub : (0 : WithLp 2 (ℝ × H)) ∈
        spacetimeFrechetSubdiff (truncBelowZero v_under) t₀ x₀ := by
      rw [mem_spacetimeFrechetSubdiff_iff_exists_contDiff hopen hp₀ 0]
      refine ⟨fun _ ↦ (0 : ℝ), contDiffOn_const, ?_, ?_⟩
      · apply WithLp.ofLp_injective
        ext <;> simp
      · exact Eventually.of_forall fun q ↦ by
          change truncBelowZero v_under t₀ x₀ - (0 : ℝ) ≤ truncBelowZero v_under q.1 q.2 - (0 : ℝ)
          rw [hzero, truncBelowZero_apply]
          linarith [le_max_right (v_under q.1 q.2) 0]
    have hp_zero := eq_of_mem_spacetimeFrechetSubdiff_of_mem_spacetimeFrechetSuperdiff h0_sub hp_sup
    have ht_zero : deriv (fun τ ↦ ξ (τ, x₀)) t₀ = 0 := by
      simpa [p] using congrArg (fun z ↦ (WithLp.ofLp z).1) hp_zero.symm
    have hx_zero : gradient (fun x ↦ ξ (t₀, x)) x₀ = 0 := by
      simpa [p] using congrArg (fun z ↦ (WithLp.ofLp z).2) hp_zero.symm
    rw [ht_zero, hx_zero, mayerHamiltonian_zero]
    norm_num

/-- **Theorem 4** (`theorem: approx reach: HJB equation for over-approximate BRS`): under
Assumption 1 alone (no velocity convexity or class-`Z` hypothesis needed), if `v_under` is
continuous on `[0, T] × Set.univ`, is a viscosity subsolution on
`{p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2}`, and satisfies `v_under T x = g_under x` with
`∀ x ∈ X, g_under x ≤ 0`, then `Dynamics.backwardReachableSet f U t T X ⊆ {x | v_under t x ≤ 0}`
for all `t ∈ [0, T]`. -/
theorem brs_subset_overApprox
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {g_under : H → ℝ} {X : Set H}
    {v_under : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_under) (Icc 0 T ×ˢ Set.univ))
    (hv_sub : Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2} v_under)
    (hv_term : ∀ x : H, v_under T x = g_under x)
    (hg_under_nonpos : ∀ x ∈ X, g_under x ≤ 0) :
    ∀ t ∈ Icc 0 T, Dynamics.backwardReachableSet f U t T X ⊆ {x | v_under t x ≤ 0} := by
  obtain ⟨hv_trunc_cont, hv_trunc_term, hv_trunc_sub⟩ :=
    isBackwardHJBViscositySubsolOn_truncBelowZero hv_cont hv_sub
  let g_under_trunc : H → ℝ := fun x ↦ max (g_under x) 0
  have hg_under_cont : Continuous g_under := by
    have hcont_slice : Continuous fun x : H ↦ Function.uncurry v_under (T, x) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨right_mem_Icc.mpr hf.le, mem_univ x⟩
    simpa only [Function.uncurry, hv_term] using hcont_slice
  have hg_trunc_cont : Continuous g_under_trunc := hg_under_cont.max continuous_const
  let v_hat : ℝ → H → ℝ := Dynamics.controlMayerValue f U T g_under_trunc
  have hv_hat_cont : ContinuousOn (Function.uncurry v_hat) (Icc 0 T ×ˢ Set.univ) :=
    Dynamics.continuousOn_controlMayerValue hf hU_comp hU_ne hg_trunc_cont
  have hv_hat_sol : Dynamics.IsBackwardHJBViscositySolOn (Dynamics.mayerHamiltonian f U)
      (Ioo 0 T ×ˢ Set.univ) v_hat :=
    Dynamics.isBackwardHJBViscositySolOn_controlMayerValue hf hU_comp hU_ne hg_trunc_cont
  have hcomp : ∀ t ∈ Icc 0 T, ∀ x : H, truncBelowZero v_under t x ≤ v_hat t x := by
    refine Dynamics.controlMayer_hjb_comparison hf hU_comp hU_ne hv_hat_cont hv_trunc_cont
      (Dynamics.isBackwardHJBViscositySolOn_iff.mp hv_hat_sol).1 hv_trunc_sub fun x ↦ ?_
    dsimp only [v_hat]
    rw [hv_trunc_term, Dynamics.controlMayerValue_terminal f hU_ne T g_under_trunc x, hv_term]
  intro t ht x hx_brs
  by_contra hx_not
  have hpos : 0 < v_under t x := not_le.mp hx_not
  have hδ_pos : 0 < truncBelowZero v_under t x := by
    rwa [truncBelowZero_apply, max_eq_left hpos.le]
  have hle_hat : truncBelowZero v_under t x ≤ v_hat t x := hcomp t ht x
  obtain ⟨u_hat, hu_hat, hxT_mem⟩ := Dynamics.mem_backwardReachableSet_iff.mp hx_brs
  have hbdd := Dynamics.bddBelow_image_controlMayer hf hU_comp hg_trunc_cont ht x
  have hhat_le : v_hat t x ≤ g_under_trunc (Dynamics.controlFlow f T t x u_hat) :=
    Dynamics.controlMayerValue_le hbdd hu_hat
  have hmax_pos : 0 < max (g_under (Dynamics.controlFlow f T t x u_hat)) 0 :=
    hδ_pos.trans_le (hle_hat.trans hhat_le)
  have hg_pos : 0 < g_under (Dynamics.controlFlow f T t x u_hat) := by
    rcases le_total (g_under (Dynamics.controlFlow f T t x u_hat)) 0 with hle0 | hge0
    · rw [max_eq_right hle0] at hmax_pos
      exact absurd hmax_pos (lt_irrefl 0)
    · exact hδ_pos.trans_le ((hle_hat.trans hhat_le).trans_eq (max_eq_left hge0))
  linarith [hg_under_nonpos _ hxT_mem]

/-- **Corollary 2** (`corollary: approx reach: recursive infeasibility for over-approximate BRS`):
under the assumptions of Theorem 4, for any `t₁, t₂ ∈ [0, T]` with `t₁ ≤ t₂`, any `x_bar` outside
`{x | v_under t₁ x ≤ 0}`, and any admissible control `u` on `[t₁, t₂]`, the steered state at `t₂`
remains outside `{x | v_under t₂ x ≤ 0}`. -/
theorem recursive_infeasibility_overApprox
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {v_under : ℝ → H → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v_under) (Icc 0 T ×ˢ Set.univ))
    (hv_sub : Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under p.1 p.2} v_under)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    {x_bar : H} (hx_bar : x_bar ∉ {x | v_under t₁ x ≤ 0})
    {u : ℝ → U₀} (hu : Dynamics.IsAdmissibleControlOn U t₁ t₂ u) :
    Dynamics.controlFlow f t₂ t₁ x_bar u ∉ {x | v_under t₂ x ≤ 0} := by
  have hv_sub_t₂ : Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
      {p ∈ Ioo 0 t₂ ×ˢ Set.univ | 0 < v_under p.1 p.2} v_under := by
    have hIoo_sub : Ioo (0 : ℝ) t₂ ×ˢ (Set.univ : Set H) ⊆ Ioo 0 T ×ˢ Set.univ :=
      prod_mono (Ioo_subset_Ioo_right ht₂.2) Subset.rfl
    have hv_Ioo_t₂ : ContinuousOn (Function.uncurry v_under) (Ioo 0 t₂ ×ˢ Set.univ) :=
      hv_cont.mono (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₂.2)) Subset.rfl)
    have hΩ' : IsOpen {p ∈ Ioo 0 t₂ ×ˢ Set.univ | 0 < v_under p.1 p.2} :=
      isOpen_superlevel_Ioo hv_Ioo_t₂
    refine hv_sub.mono hΩ' fun p hp ↦ ?_
    rw [mem_sep_iff] at hp ⊢
    exact ⟨hIoo_sub hp.1, hp.2⟩
  have hsup := brs_subset_overApprox (T := t₂) (X := {x | v_under t₂ x ≤ 0})
    (hf.mono le_rfl ht₂.1 ht₂.2) hU_comp hU_ne
    (hv_cont.mono (prod_mono (Icc_subset_Icc_right ht₂.2) Subset.rfl))
    hv_sub_t₂ (fun _ ↦ rfl) (fun _ hx ↦ hx) t₁ ⟨ht₁.1, ht₁₂⟩
  intro hmem
  exact hx_bar (hsup (Dynamics.mem_backwardReachableSet_iff.mpr ⟨u, hu, hmem⟩))

end TruncationAndReachability

/-! ### 3.3. Generating Viscosity Supersolutions and Subsolutions (Lemma 7) -/

section MinMaxViscosity

/-- Continuity of finite pointwise infima over `Fin n_q`. -/
theorem continuousOn_iInf_fin {α : Type*} [TopologicalSpace α] {n_q : ℕ} [NeZero n_q]
    {f : Fin n_q → α → ℝ} {s : Set α} (hf : ∀ i : Fin n_q, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ⨅ i : Fin n_q, f i x) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n_q)
  induction m with
  | zero =>
    have heq : (fun x ↦ ⨅ i : Fin 1, f i x) = f 0 := by
      ext x
      exact ciInf_unique
    rw [heq]
    exact hf 0
  | succ k ih =>
    have hsplit : (fun x ↦ ⨅ i : Fin (k + 2), f i x) =
        fun x ↦ f 0 x ⊓ (⨅ j : Fin (k + 1), f j.succ x) := by
      ext x
      apply le_antisymm
      · refine le_inf (ciInf_le (Set.finite_range fun i : Fin (k + 2) ↦ f i x).bddBelow 0) ?_
        exact le_ciInf fun j ↦
          ciInf_le (Set.finite_range fun i : Fin (k + 2) ↦ f i x).bddBelow j.succ
      · refine le_ciInf fun i ↦ Fin.cases (inf_le_left) (fun j ↦ ?_) i
        exact inf_le_right.trans
          (ciInf_le (Set.finite_range fun j : Fin (k + 1) ↦ f j.succ x).bddBelow j)
    rw [hsplit]
    exact (hf 0).inf (ih fun j ↦ hf j.succ)

/-- Continuity of finite pointwise suprema over `Fin n_q`. -/
theorem continuousOn_iSup_fin {α : Type*} [TopologicalSpace α] {n_q : ℕ} [NeZero n_q]
    {f : Fin n_q → α → ℝ} {s : Set α} (hf : ∀ i : Fin n_q, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ⨆ i : Fin n_q, f i x) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n_q)
  induction m with
  | zero =>
    have heq : (fun x ↦ ⨆ i : Fin 1, f i x) = f 0 := by
      ext x
      exact ciSup_unique
    rw [heq]
    exact hf 0
  | succ k ih =>
    have hsplit : (fun x ↦ ⨆ i : Fin (k + 2), f i x) =
        fun x ↦ f 0 x ⊔ (⨆ j : Fin (k + 1), f j.succ x) := by
      ext x
      apply le_antisymm
      · refine ciSup_le fun i ↦ Fin.cases (le_sup_left) (fun j ↦ ?_) i
        exact (le_ciSup (Set.finite_range fun j : Fin (k + 1) ↦ f j.succ x).bddAbove j).trans
          le_sup_right
      · refine sup_le (le_ciSup (Set.finite_range fun i : Fin (k + 2) ↦ f i x).bddAbove 0) ?_
        exact ciSup_le fun j ↦
          le_ciSup (Set.finite_range fun i : Fin (k + 2) ↦ f i x).bddAbove j.succ
    rw [hsplit]
    exact (hf 0).sup (ih fun j ↦ hf j.succ)

private lemma deriv_gradient_eq_of_fderiv_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {v ξ : ℝ × H → ℝ} {Ω₁ Ω₂ : Set (ℝ × H)} {p : ℝ × H}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hp₁ : p ∈ Ω₁) (hp₂ : p ∈ Ω₂)
    (hv : ContDiffOn ℝ 1 v Ω₁) (hξ : ContDiffOn ℝ 1 ξ Ω₂)
    (heq : fderiv ℝ v p = fderiv ℝ ξ p) :
    deriv (fun τ ↦ ξ (τ, p.2)) p.1 = deriv (fun τ ↦ v (τ, p.2)) p.1 ∧
      gradient (fun x ↦ ξ (p.1, x)) p.2 = gradient (fun x ↦ v (p.1, x)) p.2 := by
  have hv_at : HasFDerivAt v (fderiv ℝ v p) p :=
    ((hv.contDiffAt (hΩ₁.mem_nhds hp₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    ((hξ.contDiffAt (hΩ₂.mem_nhds hp₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hline_t : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) ((1 : ℝ), (0 : H)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have ht_v : deriv (fun τ ↦ v (τ, p.2)) p.1 = fderiv ℝ v p (1, 0) :=
    (hv_at.comp_hasDerivAt p.1 hline_t).deriv
  have ht_ξ : deriv (fun τ ↦ ξ (τ, p.2)) p.1 = fderiv ℝ ξ p (1, 0) :=
    (hξ_at.comp_hasDerivAt p.1 hline_t).deriv
  have hline_x : HasFDerivAt (fun x : H ↦ (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ H) p.2 := by
    have h1 : HasFDerivAt (fun _ : H ↦ p.1) (0 : H →L[ℝ] ℝ) p.2 := hasFDerivAt_const p.1 p.2
    have h2 : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) p.2 := hasFDerivAt_id p.2
    convert h1.prodMk h2 using 1
    ext x <;> simp
  have hx_v : gradient (fun x ↦ v (p.1, x)) p.2 = (InnerProductSpace.toDual ℝ H).symm
      ((fderiv ℝ v p).comp (ContinuousLinearMap.inr ℝ ℝ H)) := by
    have hf := (hv_at.comp p.2 hline_x).fderiv
    simp only [gradient]
    congr 1
  have hx_ξ : gradient (fun x ↦ ξ (p.1, x)) p.2 = (InnerProductSpace.toDual ℝ H).symm
      ((fderiv ℝ ξ p).comp (ContinuousLinearMap.inr ℝ ℝ H)) := by
    have hf := (hξ_at.comp p.2 hline_x).fderiv
    simp only [gradient]
    congr 1
  exact ⟨by rw [ht_ξ, ← heq, ← ht_v], by rw [hx_ξ, ← heq, ← hx_v]⟩

/-- **Lemma 7 (minimum part)**
(`lemma: approx reach: min and max function over supersolutions and subsolutions`): the pointwise
minimum `v_m t x = ⨅ i : Fin n_q, v_bar i t x` of a nonempty finite family of `C¹` functions
satisfying the backward HJB PDI `0 ≤ hjbResidual Hfun (v_bar i)` on their strict zero sublevels
is a viscosity supersolution on `{p ∈ Ioo 0 T ×ˢ Set.univ | v_m p.1 p.2 < 0}`. -/
theorem isBackwardHJBViscositySupersolOn_iInf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Hfun : ℝ → H → H → ℝ) {T : ℝ} {n_q : ℕ} [NeZero n_q]
    {v_bar : Fin n_q → ℝ → H → ℝ}
    (hv_c1 : ∀ i : Fin n_q, ContDiffOn ℝ 1 (Function.uncurry (v_bar i)) (Ioo 0 T ×ˢ Set.univ))
    (hv_pdi : ∀ i : Fin n_q, ∀ p ∈ Ioo 0 T ×ˢ Set.univ,
      v_bar i p.1 p.2 < 0 → 0 ≤ Dynamics.hjbResidual Hfun (v_bar i) p.1 p.2) :
    Dynamics.IsBackwardHJBViscositySupersolOn Hfun
      {p ∈ Ioo 0 T ×ˢ Set.univ | (⨅ i : Fin n_q, v_bar i p.1 p.2) < 0}
      (fun t x ↦ ⨅ i : Fin n_q, v_bar i t x) := by
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)) := isOpen_Ioo.prod isOpen_univ
  have hm_cont : ContinuousOn (Function.uncurry fun t x ↦ ⨅ i : Fin n_q, v_bar i t x)
      (Ioo 0 T ×ˢ Set.univ) :=
    continuousOn_iInf_fin fun i ↦ (hv_c1 i).continuousOn
  have hΩm_open : IsOpen {p : ℝ × H | p ∈ Ioo 0 T ×ˢ Set.univ ∧
      (⨅ i : Fin n_q, v_bar i p.1 p.2) < 0} :=
    isOpen_sublevel_Ioo (v := fun t x ↦ ⨅ i : Fin n_q, v_bar i t x) hm_cont
  rw [Dynamics.isBackwardHJBViscositySupersolOn_iff]
  intro ξ hξ_c1 ⟨t₀, x₀⟩ hp₀ hmin
  obtain ⟨n_hat, hn_hat⟩ :=
    exists_eq_ciInf_of_finite (f := fun i : Fin n_q ↦ v_bar i t₀ x₀)
  have hloc_m : IsLocalMin (fun q : ℝ × H ↦ (⨅ i : Fin n_q, v_bar i q.1 q.2) - ξ q) (t₀, x₀) :=
    hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hΩm_open.mem_nhds hp₀)).ge
  have hloc_hat : IsLocalMin (fun q : ℝ × H ↦ Function.uncurry (v_bar n_hat) q - ξ q) (t₀, x₀) := by
    filter_upwards [hloc_m] with q hq
    have hle := ciInf_le (Set.finite_range fun i : Fin n_q ↦ v_bar i q.1 q.2).bddBelow n_hat
    change (⨅ i : Fin n_q, v_bar i t₀ x₀) - ξ (t₀, x₀) ≤
        (⨅ i : Fin n_q, v_bar i q.1 q.2) - ξ q at hq
    dsimp only [Function.uncurry]
    linarith
  have hv_at : HasFDerivAt (Function.uncurry (v_bar n_hat))
      (fderiv ℝ (Function.uncurry (v_bar n_hat)) (t₀, x₀)) (t₀, x₀) :=
    (((hv_c1 n_hat).contDiffAt (hopen.mem_nhds hp₀.1)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ (t₀, x₀)) (t₀, x₀) :=
    ((hξ_c1.contDiffAt (hΩm_open.mem_nhds hp₀)).differentiableAt one_ne_zero).hasFDerivAt
  have heq : fderiv ℝ (Function.uncurry (v_bar n_hat)) (t₀, x₀) = fderiv ℝ ξ (t₀, x₀) :=
    sub_eq_zero.mp (hloc_hat.hasFDerivAt_eq_zero (hv_at.sub hξ_at))
  obtain ⟨ht_eq, hs_eq⟩ := deriv_gradient_eq_of_fderiv_eq hopen hΩm_open hp₀.1 hp₀
    (hv_c1 n_hat) hξ_c1 heq
  dsimp only [Function.uncurry] at ht_eq hs_eq
  have hpde := hv_pdi n_hat (t₀, x₀) hp₀.1 (hn_hat ▸ hp₀.2)
  rw [Dynamics.hjbResidual_apply] at hpde
  dsimp only at ht_eq hs_eq hpde
  rwa [ht_eq, hs_eq]

/-- **Lemma 7 (maximum part)**
(`lemma: approx reach: min and max function over supersolutions and subsolutions`): the pointwise
maximum `v_M t x = ⨆ i : Fin n_q, v_under i t x` of a nonempty finite family of `C¹` functions
satisfying the backward HJB PDI `hjbResidual Hfun (v_under i) ≤ 0` on their strict zero
superlevels is a viscosity subsolution on `{p ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_M p.1 p.2}`. -/
theorem isBackwardHJBViscositySubsolOn_iSup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Hfun : ℝ → H → H → ℝ) {T : ℝ} {n_q : ℕ} [NeZero n_q]
    {v_under : Fin n_q → ℝ → H → ℝ}
    (hv_c1 : ∀ i : Fin n_q, ContDiffOn ℝ 1 (Function.uncurry (v_under i)) (Ioo 0 T ×ˢ Set.univ))
    (hv_pdi : ∀ i : Fin n_q, ∀ p ∈ Ioo 0 T ×ˢ Set.univ,
      0 < v_under i p.1 p.2 → Dynamics.hjbResidual Hfun (v_under i) p.1 p.2 ≤ 0) :
    Dynamics.IsBackwardHJBViscositySubsolOn Hfun
      {p ∈ Ioo 0 T ×ˢ Set.univ | 0 < (⨆ i : Fin n_q, v_under i p.1 p.2)}
      (fun t x ↦ ⨆ i : Fin n_q, v_under i t x) := by
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)) := isOpen_Ioo.prod isOpen_univ
  have hM_cont : ContinuousOn (Function.uncurry fun t x ↦ ⨆ i : Fin n_q, v_under i t x)
      (Ioo 0 T ×ˢ Set.univ) :=
    continuousOn_iSup_fin fun i ↦ (hv_c1 i).continuousOn
  have hΩM_open : IsOpen {p : ℝ × H | p ∈ Ioo 0 T ×ˢ Set.univ ∧
      0 < (⨆ i : Fin n_q, v_under i p.1 p.2)} :=
    isOpen_superlevel_Ioo (v := fun t x ↦ ⨆ i : Fin n_q, v_under i t x) hM_cont
  rw [Dynamics.isBackwardHJBViscositySubsolOn_iff]
  intro ξ hξ_c1 ⟨t₀, x₀⟩ hp₀ hmax
  obtain ⟨n_hat, hn_hat⟩ :=
    exists_eq_ciSup_of_finite (f := fun i : Fin n_q ↦ v_under i t₀ x₀)
  have hloc_M : IsLocalMax (fun q : ℝ × H ↦ (⨆ i : Fin n_q, v_under i q.1 q.2) - ξ q) (t₀, x₀) :=
    hmax.filter_mono (nhdsWithin_eq_nhds.mpr (hΩM_open.mem_nhds hp₀)).ge
  have hloc_hat : IsLocalMax (fun q : ℝ × H ↦ Function.uncurry (v_under n_hat) q - ξ q)
      (t₀, x₀) := by
    filter_upwards [hloc_M] with q hq
    have hge := le_ciSup (Set.finite_range fun i : Fin n_q ↦ v_under i q.1 q.2).bddAbove n_hat
    change (⨆ i : Fin n_q, v_under i q.1 q.2) - ξ q ≤
        (⨆ i : Fin n_q, v_under i t₀ x₀) - ξ (t₀, x₀) at hq
    dsimp only [Function.uncurry]
    linarith
  have hv_at : HasFDerivAt (Function.uncurry (v_under n_hat))
      (fderiv ℝ (Function.uncurry (v_under n_hat)) (t₀, x₀)) (t₀, x₀) :=
    (((hv_c1 n_hat).contDiffAt (hopen.mem_nhds hp₀.1)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ (t₀, x₀)) (t₀, x₀) :=
    ((hξ_c1.contDiffAt (hΩM_open.mem_nhds hp₀)).differentiableAt one_ne_zero).hasFDerivAt
  have heq : fderiv ℝ (Function.uncurry (v_under n_hat)) (t₀, x₀) = fderiv ℝ ξ (t₀, x₀) :=
    sub_eq_zero.mp (hloc_hat.hasFDerivAt_eq_zero (hv_at.sub hξ_at))
  obtain ⟨ht_eq, hs_eq⟩ := deriv_gradient_eq_of_fderiv_eq hopen hΩM_open hp₀.1 hp₀
    (hv_c1 n_hat) hξ_c1 heq
  dsimp only [Function.uncurry] at ht_eq hs_eq
  have hpde := hv_pdi n_hat (t₀, x₀) hp₀.1 (hn_hat ▸ hp₀.2)
  rw [Dynamics.hjbResidual_apply] at hpde
  dsimp only at ht_eq hs_eq hpde
  rwa [ht_eq, hs_eq]

end MinMaxViscosity

end Papers.arxiv_2401_06352
