module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roland Becker, Stéphane P. A. Bordas, Franz
   Chouly, Pascal Omnes, "A short perspective on a posteriori error control and adaptive
   discretizations", arXiv:2407.07768, https://arxiv.org/abs/2407.07768, DOI:
   https://doi.org/10.1016/bs.aams.2024.03.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GoalWeightedResidual
public import Papers.arxiv_2407_07768.PetrovGalerkin

/-!
# Error Estimators, Reliability, Effectivity Index, and Asymptotic Exactness

Formalization of Section 2.3 ("Error estimators and error control") of Becker–Bordas–Chouly–Omnes
(`arXiv:2407.07768`):

* Dual-norm residual error estimator `dualResidualEstimator` (`\eqref{dualnorm}`), bridged to
  `ContinuousLinearMap.weakResidual`.
* Two-sided Lax–Milgram residual–error equivalence: for any coercive continuous bilinear form `B`,
  `dualResidualEstimator` is reliable (`C = 1 / α`) and globally efficient (`c = ‖B‖`), and
  gives an exact constant-free guaranteed upper bound (`C = 1`, `eff = 1`) for the Hilbert inner
  product.
* Estimator reliability (`\eqref{upperbound}`), exact guaranteed upper bound
  (`1`-reliability, `\eqref{guaranteedupperbound}`), effectivity index `effectivityIndex`
  (`\eqref{efficiency}`), the lower bound `eff ≥ 1 / C` from reliability, equivalence between
  bounded effectivity `eff ≤ c` and the lower bound `η ≤ c ε` (`\eqref{lowerbound}`), and
  asymptotic exactness (`\eqref{assymptotiexact}`).

## Main declarations

* `Papers.arxiv_2407_07768.dualResidualEstimator`
* `Papers.arxiv_2407_07768.dualResidualEstimator_eq_norm_weakResidual`
* `Papers.arxiv_2407_07768.discretizationError_le_inv_coercivity_mul_dualResidualEstimator`
* `Papers.arxiv_2407_07768.dualResidualEstimator_le_opNorm_mul_discretizationError`
* `Papers.arxiv_2407_07768.dualResidualEstimator_toDual_eq_discretizationError`
* `Papers.arxiv_2407_07768.IsReliableEstimator`
* `Papers.arxiv_2407_07768.IsGuaranteedUpperBound`
* `Papers.arxiv_2407_07768.effectivityIndex`
* `Papers.arxiv_2407_07768.inv_le_effectivityIndex_of_reliable`
* `Papers.arxiv_2407_07768.effectivityIndex_le_iff_le_mul_discretizationError`
* `Papers.arxiv_2407_07768.IsAsymptoticallyExact`
* `Papers.arxiv_2407_07768.isAsymptoticallyExact_of_dualResidualEstimator_toDual`

## Source correspondence

* `ch1arXiv.tex` (Section 2.3):
  * `\eqref{dualnorm}`: `dualResidualEstimator`, `dualResidualEstimator_eq_norm_weakResidual`
  * `\eqref{upperbound}`: `IsReliableEstimator`
  * `\eqref{guaranteedupperbound}`: `IsGuaranteedUpperBound`
  * `\eqref{efficiency}`: `effectivityIndex`, `inv_le_effectivityIndex_of_reliable`
  * `\eqref{lowerbound}`: `effectivityIndex_le_iff_le_mul_discretizationError`,
    `forall_effectivityIndex_le_iff_lowerBound`
  * `\eqref{assymptotiexact}`: `IsAsymptoticallyExact`,
    `tendsto_estimator_zero_of_isAsymptoticallyExact`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07768

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Dual-Norm Residual Error Estimator and Coercive Equivalence -/

section DualNormEstimator

variable {V W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Dual-norm residual error estimator `η_N(u_N) = ‖L_G(·) - a_G(u_N; ·)‖_⋆`, evaluated in the
operator norm on `StrongDual ℝ W`. -/
noncomputable def dualResidualEstimator (a_G : V → StrongDual ℝ W) (L_G : StrongDual ℝ W)
    (u_N : V) : ℝ :=
  ‖L_G - a_G u_N‖

/-- Definitional unfolding of `dualResidualEstimator`. -/
theorem dualResidualEstimator_def (a_G : V → StrongDual ℝ W) (L_G : StrongDual ℝ W)
    (u_N : V) :
    dualResidualEstimator a_G L_G u_N = ‖L_G - a_G u_N‖ := rfl

/-- Nonnegativity of `dualResidualEstimator`. -/
theorem dualResidualEstimator_nonneg (a_G : V → StrongDual ℝ W) (L_G : StrongDual ℝ W)
    (u_N : V) :
    0 ≤ dualResidualEstimator a_G L_G u_N := norm_nonneg _

section BilinearResidual

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a continuous bilinear form `B : V →L[ℝ] W →L[ℝ] ℝ`, `dualResidualEstimator` coincides with
the dual norm of `ContinuousLinearMap.weakResidual B L_G u_N`. -/
@[simp, grind =]
theorem dualResidualEstimator_eq_norm_weakResidual (B : V →L[ℝ] W →L[ℝ] ℝ)
    (L_G : StrongDual ℝ W) (u_N : V) :
    dualResidualEstimator (fun x ↦ B x) L_G u_N = ‖ContinuousLinearMap.weakResidual B L_G u_N‖ := by
  rw [dualResidualEstimator_def, ContinuousLinearMap.weakResidual_def]

/-- At an exact solution `u` satisfying `B u v = L v` for all `v : W`, the dual-norm residual
vanishes. -/
theorem dualResidualEstimator_eq_zero_of_isWeakProblemSolution (B : V →L[ℝ] W →L[ℝ] ℝ)
    (L : StrongDual ℝ W) {u : V} (hu : IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u) :
    dualResidualEstimator (fun x ↦ B x) L u = 0 := by
  rw [dualResidualEstimator_def]
  have h : L - B u = 0 := sub_eq_zero.mpr (ContinuousLinearMap.ext fun v ↦ (hu v).symm)
  rw [h, norm_zero]

/-- **Global efficiency of the dual-norm residual estimator**: if `u` solves `B u = L` and
`|B x y| ≤ M * ‖x‖ * ‖y‖`, then `‖L - B u_N‖_⋆ ≤ M * ε_N(u, u_N)`. -/
theorem dualResidualEstimator_le_mul_discretizationError_of_bound (B : V →L[ℝ] W →L[ℝ] ℝ)
    (L : StrongDual ℝ W) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x : V, ∀ y : W, |B x y| ≤ M * ‖x‖ * ‖y‖) {u : V}
    (hu : IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u) (u_N : V) :
    dualResidualEstimator (fun x ↦ B x) L u_N ≤ M * discretizationError u u_N := by
  rw [dualResidualEstimator_def, discretizationError_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun v ↦ ?_
  have hres : (L - B u_N) v = B (u - u_N) v := by
    have hv : L v = B u v := (hu v).symm
    rw [sub_apply, hv, map_sub, sub_apply]
  rw [hres, Real.norm_eq_abs]
  exact hbdd (u - u_N) v

/-- **Global efficiency of the dual-norm residual estimator** in terms of `‖B‖`:
`‖L - B u_N‖_⋆ ≤ ‖B‖ * ε_N(u, u_N)`. -/
theorem dualResidualEstimator_le_opNorm_mul_discretizationError (B : V →L[ℝ] W →L[ℝ] ℝ)
    (L : StrongDual ℝ W) {u : V}
    (hu : IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u) (u_N : V) :
    dualResidualEstimator (fun x ↦ B x) L u_N ≤ ‖B‖ * discretizationError u u_N :=
  dualResidualEstimator_le_mul_discretizationError_of_bound B L (norm_nonneg B)
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ x y) hu u_N

/-- **Reliability of the dual-norm residual estimator**: if `B` is coercive with constant `α > 0`
(`α * ‖v‖ ^ 2 ≤ B v v`) and `u` solves `B u = L`, then
`ε_N(u, u_N) ≤ (1 / α) * ‖L - B u_N‖_⋆`, with constant `1 / α` independent of `u_N` and `N`. -/
theorem discretizationError_le_inv_coercivity_mul_dualResidualEstimator {B : V →L[ℝ] V →L[ℝ] ℝ}
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (L : StrongDual ℝ V) {u : V}
    (hu : IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u) (u_N : V) :
    discretizationError u u_N ≤ (1 / α) * dualResidualEstimator (fun x ↦ B x) L u_N := by
  rw [discretizationError_def, dualResidualEstimator_def]
  set e : V := u - u_N
  rcases eq_or_lt_of_le (norm_nonneg e) with he0 | hepos
  · rw [← he0]; exact mul_nonneg (one_div_nonneg.mpr hα.le) (norm_nonneg _)
  · have hres : B e e = (L - B u_N) e := by
      have he : L e = B u e := (hu e).symm
      rw [sub_apply, he, ← sub_apply, ← map_sub B u u_N]
    have h1 : α * ‖e‖ * ‖e‖ ≤ ‖L - B u_N‖ * ‖e‖ := by
      calc α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ B e e := hcoer e
        _ = (L - B u_N) e := hres
        _ ≤ |(L - B u_N) e| := le_abs_self _
        _ ≤ ‖L - B u_N‖ * ‖e‖ := (L - B u_N).le_opNorm e
    have h2 : α * ‖e‖ ≤ ‖L - B u_N‖ := le_of_mul_le_mul_right h1 hepos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
    exact h2

/-- **Constant-free exactness for the inner-product Riesz operator**: when `B` is induced by
`InnerProductSpace.toDual ℝ V`, `dualResidualEstimator` applied to `InnerProductSpace.toDual ℝ H`
equals the exact discretization error `ε_N(u, u_N)`. -/
theorem dualResidualEstimator_toDual_eq_discretizationError
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : StrongDual ℝ H) {u : H}
    (hu : ∀ v : H, ⟪u, v⟫_ℝ = L v) (u_N : H) :
    dualResidualEstimator (fun x : H ↦ (InnerProductSpace.toDual ℝ H x : StrongDual ℝ H)) L u_N =
      discretizationError u u_N := by
  rw [dualResidualEstimator_def, discretizationError_def]
  have hL : L = InnerProductSpace.toDual ℝ H u := by
    ext v; exact (hu v).symm
  rw [hL, ← map_sub, (InnerProductSpace.toDual ℝ H).norm_map]

end BilinearResidual

end DualNormEstimator

/-! ### 2. Reliability, Guaranteed Upper Bounds, and Effectivity Index -/

section ReliabilityAndEffectivity

/-- Reliability of an estimator family `η : ℕ → V → ℝ` on admissible solutions `sol : Set V` and
discrete subspaces `V_seq : ℕ → Submodule ℝ V`: there exists `C > 0` independent of `N` and `u_N`
such that `ε_N(u, u_N) ≤ C * η N u_N` for all `N`, `u ∈ sol`, `u_N ∈ V_seq N`. -/
def IsReliableEstimator (V : Type*) [SeminormedAddCommGroup V] [Module ℝ V]
    (sol : Set V) (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N, discretizationError u u_N ≤ C * η N u_N

/-- Definitional unfolding of `IsReliableEstimator`. -/
theorem isReliableEstimator_def {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V] (sol : Set V)
    (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) (C : ℝ) :
    IsReliableEstimator V sol V_seq η C =
      (0 < C ∧ ∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N, discretizationError u u_N ≤ C * η N u_N) := rfl

/-- Characterization of `IsReliableEstimator`. -/
@[simp, grind =]
theorem isReliableEstimator_iff {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V] (sol : Set V)
    (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) (C : ℝ) :
    IsReliableEstimator V sol V_seq η C ↔
      0 < C ∧ ∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N, discretizationError u u_N ≤ C * η N u_N :=
  Iff.rfl

/-- Exact guaranteed upper bound: reliability with constant `C = 1`, i.e., `ε_N(u, u_N) ≤ η_N`. -/
def IsGuaranteedUpperBound (V : Type*) [SeminormedAddCommGroup V] [Module ℝ V]
    (sol : Set V) (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) : Prop :=
  IsReliableEstimator V sol V_seq η 1

/-- Definitional unfolding of `IsGuaranteedUpperBound`. -/
theorem isGuaranteedUpperBound_def {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
    (sol : Set V) (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) :
    IsGuaranteedUpperBound V sol V_seq η = IsReliableEstimator V sol V_seq η 1 := rfl

/-- Characterization of `IsGuaranteedUpperBound`. -/
@[simp, grind =]
theorem isGuaranteedUpperBound_iff {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
    (sol : Set V) (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) :
    IsGuaranteedUpperBound V sol V_seq η ↔
      ∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N, discretizationError u u_N ≤ η N u_N := by
  simp [IsGuaranteedUpperBound, isReliableEstimator_iff]

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The **effectivity index** `eff := η_N(u_N) / ε_N(u, u_N)`. Callers guard against `ε_N = 0`
via `0 < discretizationError u u_N` (or `u ≠ u_N` on a normed space). -/
noncomputable def effectivityIndex (η : ℝ) (u u_N : V) : ℝ :=
  η / discretizationError u u_N

/-- Definitional unfolding of `effectivityIndex`. -/
theorem effectivityIndex_def (η : ℝ) (u u_N : V) :
    effectivityIndex η u u_N = η / discretizationError u u_N := rfl

/-- Nonnegativity of `effectivityIndex` whenever `0 ≤ η`. -/
theorem effectivityIndex_nonneg {η : ℝ} (hη : 0 ≤ η) (u u_N : V) :
    0 ≤ effectivityIndex η u u_N :=
  div_nonneg hη (discretizationError_nonneg u u_N)

/-- Reliability `ε_N ≤ C * η` (`0 < C`) implies `1 / C ≤ eff` whenever `0 < ε_N`. -/
theorem inv_le_effectivityIndex_of_reliable {η C : ℝ} {u u_N : V}
    (hC : 0 < C) (herr : 0 < discretizationError u u_N)
    (hrel : discretizationError u u_N ≤ C * η) :
    1 / C ≤ effectivityIndex η u u_N := by
  rw [effectivityIndex_def, one_div, le_div_iff₀ herr, inv_mul_eq_div, div_le_iff₀ hC]
  linarith

/-- A guaranteed upper bound `ε_N ≤ η` implies `1 ≤ eff` whenever `0 < ε_N`. -/
theorem one_le_effectivityIndex_of_guaranteedUpperBound {η : ℝ} {u u_N : V}
    (herr : 0 < discretizationError u u_N) (hrel : discretizationError u u_N ≤ η) :
    1 ≤ effectivityIndex η u u_N := by
  simpa using inv_le_effectivityIndex_of_reliable one_pos herr (by simpa using hrel)

/-- Equivalence between an upper bound on the effectivity index (`eff ≤ c`) and the lower bound
`η ≤ c * ε_N`, assuming `0 < ε_N`. -/
theorem effectivityIndex_le_iff_le_mul_discretizationError {η c : ℝ} {u u_N : V}
    (herr : 0 < discretizationError u u_N) :
    effectivityIndex η u u_N ≤ c ↔ η ≤ c * discretizationError u u_N := by
  rw [effectivityIndex_def, div_le_iff₀ herr]

/-- Uniform equivalence across a sequence of subspaces `V_seq` between bounded effectivity
(`eff ≤ c`) and the lower bound `η_N(u_N) ≤ c * ε_N(u, u_N)` on nonzero-error pairs. -/
theorem forall_effectivityIndex_le_iff_lowerBound [Module ℝ V] (sol : Set V)
    (V_seq : ℕ → Submodule ℝ V) (η : ℕ → V → ℝ) (c : ℝ) :
    (∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N,
      0 < discretizationError u u_N → effectivityIndex (η N u_N) u u_N ≤ c) ↔
      (∀ N : ℕ, ∀ u ∈ sol, ∀ u_N ∈ V_seq N,
        0 < discretizationError u u_N → η N u_N ≤ c * discretizationError u u_N) :=
  ⟨fun h N u hu u_N huN herr ↦
      (effectivityIndex_le_iff_le_mul_discretizationError herr).mp (h N u hu u_N huN herr),
    fun h N u hu u_N huN herr ↦
      (effectivityIndex_le_iff_le_mul_discretizationError herr).mpr (h N u hu u_N huN herr)⟩

/-- For a coercive continuous bilinear form `B`, the dual-norm residual estimator satisfies
`IsReliableEstimator` on `{u}` with constant `1 / α` (for any subspace sequence `V_seq`). -/
theorem isReliableEstimator_dualResidualEstimator [NormedSpace ℝ V] (V_seq : ℕ → Submodule ℝ V)
    {B : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (L : StrongDual ℝ V) {u : V}
    (hu : IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u) :
    IsReliableEstimator V {u} V_seq (fun _ u_N ↦ dualResidualEstimator (fun x ↦ B x) L u_N)
      (1 / α) :=
  ⟨one_div_pos.mpr hα, fun _ _ hu_mem u_N _ ↦ by
    rw [Set.mem_singleton_iff] at hu_mem
    subst hu_mem
    exact discretizationError_le_inv_coercivity_mul_dualResidualEstimator hα hcoer L hu u_N⟩

/-- For the inner-product Riesz map on a Hilbert space `H`, `dualResidualEstimator` is a
constant-free guaranteed upper bound (`C = 1`) and has exact unit effectivity whenever `u ≠ u_N`. -/
theorem isGuaranteedUpperBound_dualResidualEstimator_toDual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V_seq : ℕ → Submodule ℝ H) (L : StrongDual ℝ H) {u : H}
    (hu : ∀ v : H, ⟪u, v⟫_ℝ = L v) :
    IsGuaranteedUpperBound H {u} V_seq
      (fun _ u_N ↦ dualResidualEstimator
        (fun x : H ↦ (InnerProductSpace.toDual ℝ H x : StrongDual ℝ H)) L u_N) :=
  ⟨one_pos, fun _ _ hu_mem u_N _ ↦ by
    rw [Set.mem_singleton_iff] at hu_mem
    subst hu_mem
    dsimp only
    rw [one_mul, dualResidualEstimator_toDual_eq_discretizationError L hu u_N]⟩

/-! ### 3. Asymptotic Exactness -/

/-- Asymptotic exactness of an estimator sequence along `(uSeq N)`:
`lim_{N → ∞} eff_N = 1`. -/
def IsAsymptoticallyExact (u : V) (uSeq : ℕ → V) (η : ℕ → V → ℝ) : Prop :=
  Tendsto (fun N ↦ effectivityIndex (η N (uSeq N)) u (uSeq N)) atTop (nhds 1)

/-- Definitional unfolding of `IsAsymptoticallyExact`. -/
theorem isAsymptoticallyExact_def (u : V) (uSeq : ℕ → V) (η : ℕ → V → ℝ) :
    IsAsymptoticallyExact u uSeq η =
      Tendsto (fun N ↦ effectivityIndex (η N (uSeq N)) u (uSeq N)) atTop (nhds 1) := rfl

/-- Characterization of `IsAsymptoticallyExact`. -/
@[simp, grind =]
theorem isAsymptoticallyExact_iff (u : V) (uSeq : ℕ → V) (η : ℕ → V → ℝ) :
    IsAsymptoticallyExact u uSeq η ↔
      Tendsto (fun N ↦ effectivityIndex (η N (uSeq N)) u (uSeq N)) atTop (nhds 1) := Iff.rfl

/-- If an estimator is asymptotically exact and the discretization error converges to `0`
(remaining nonzero eventually), then the estimator sequence also converges to `0`. -/
theorem tendsto_estimator_zero_of_isAsymptoticallyExact {u : V} {uSeq : ℕ → V}
    {η : ℕ → V → ℝ} (hexact : IsAsymptoticallyExact u uSeq η)
    (hconv : Tendsto (fun N ↦ discretizationError u (uSeq N)) atTop (nhds 0))
    (hne : ∀ᶠ N in atTop, discretizationError u (uSeq N) ≠ 0) :
    Tendsto (fun N ↦ η N (uSeq N)) atTop (nhds 0) := by
  have hprod : Tendsto (fun N ↦ effectivityIndex (η N (uSeq N)) u (uSeq N) *
      discretizationError u (uSeq N)) atTop (nhds (1 * 0)) :=
    hexact.mul hconv
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hne] with N hN
  rw [effectivityIndex_def, div_mul_cancel₀ _ hN]

/-- The inner-product dual residual estimator is asymptotically exact on any sequence `(uSeq N)`
with eventually nonzero discretization error. -/
theorem isAsymptoticallyExact_of_dualResidualEstimator_toDual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : StrongDual ℝ H) {u : H} (hu : ∀ v : H, ⟪u, v⟫_ℝ = L v)
    {uSeq : ℕ → H} (hne : ∀ᶠ N in atTop, u ≠ uSeq N) :
    IsAsymptoticallyExact u uSeq
      (fun _ u_N ↦ dualResidualEstimator
        (fun x : H ↦ (InnerProductSpace.toDual ℝ H x : StrongDual ℝ H)) L u_N) := by
  rw [isAsymptoticallyExact_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hne] with N hN
  rw [effectivityIndex_def, dualResidualEstimator_toDual_eq_discretizationError L hu (uSeq N)]
  exact (div_self ((discretizationError_pos_iff u (uSeq N)).mpr hN).ne').symm

end ReliabilityAndEffectivity

end Papers.arxiv_2407_07768
