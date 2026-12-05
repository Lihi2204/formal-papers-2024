module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Vasilyeva, "Implicit-Explicit schemes
   for decoupling multicontinuum problems in porous media", arXiv:2404.16576 (v1),
   https://arxiv.org/abs/2404.16576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Coupled Implicit Time-Stepping Schemes for Semidiscrete Multicontinuum Evolution

Formalizes Section 3 ("Implicit approximation by time (coupled scheme)") of Maria Vasilyeva,
*Implicit-Explicit schemes for decoupling multicontinuum problems in porous media*,
`arXiv:2404.16576v1`, on arbitrary real Hilbert spaces `V` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_16576.opSeminorm`, `opSeminorm_sq_of_nonneg`: operator-weighted energy
  functional `√⟪u, S u⟫_ℝ` associated with `S : V →L[ℝ] V`.
* `Papers.arxiv_2404_16576.inner_apply_add_sub_of_isSelfAdjoint`,
  `Papers.arxiv_2404_16576.ringInverse_nonneg_of_isStrictlyPositive`,
  `Papers.arxiv_2404_16576.mul_ringInverse_of_isStrictlyPositive`,
  `Papers.arxiv_2404_16576.ringInverse_mul_of_isStrictlyPositive`,
  `Papers.arxiv_2404_16576.inner_le_eps_opSeminorm_sq_add_dual`,
  `Papers.arxiv_2404_16576.inner_diffQuot_le_eps_opSeminorm_sq_add_dual`: self-adjoint
  polarization, `Ring.inverse M` positivity/inversion, and `ε`-weighted `M` / `M⁻¹` Cauchy bound.
* `Papers.arxiv_2404_16576.uniformTimeNode`, `IsCoupledMultistepStep`,
  `IsTwoLevelConsistentWeights`, `IsThreeLevelConsistentWeights`: uniform temporal grid, general
  multistep coupled scheme, and Taylor order-consistency constraints for `s = 1, 2`.
* `Papers.arxiv_2404_16576.IsTwoLevelImplicitStep`, `existsUnique_twoLevelImplicitStep`,
  `two_level_implicit_stability`, `two_level_implicit_stability_steps`,
  `exists_forward_euler_instability`, `exists_two_level_instability_of_lt_half`: two-level `θ`
  scheme, unique solvability, unconditional stability for `θ ≥ 1 / 2`, and sharpness witnesses.
* `Papers.arxiv_2404_16576.IsThreeLevelImplicitStep`, `implicitThreeLevelS`,
  `existsUnique_threeLevelImplicitStep`, `three_level_implicit_energy_identity`,
  `three_level_implicit_stability`, `three_level_implicit_stability_steps`: three-level `(μ, σ)`
  scheme, stability operator `S^{Im}`, unique solvability, exact energy identity, and stability.
* `Papers.arxiv_2404_16576.IsSymmetricThreeLevelStep`, `IsLeapFrogStep`,
  `IsVabishchevichThreeLevelStep`, `vabishchevich_three_level_stability`,
  `IsCrankNicolsonFamilyStep`, `IsCrankNicolsonStep`, `crank_nicolson_three_level_stability`,
  `IsBdf2FamilyStep`, `IsBdf2Step`, `bdf2_stability`: named three-level specializations.

## Source correspondence

* Section 3, uniform grid and `\eqref{mm3}` (lines 443–455): `uniformTimeNode`,
  `IsCoupledMultistepStep`.
* Subsection 3.1, order constraints and `\eqref{mm4}` (lines 461–468):
  `IsTwoLevelConsistentWeights`, `twoLevelWeightA`, `twoLevelWeightC`,
  `isTwoLevelConsistentWeights_and_norm_iff`, `isCoupledMultistepStep_one_iff`,
  `IsTwoLevelImplicitStep`, `IsForwardEulerStep`, `IsBackwardEulerStep`,
  `existsUnique_twoLevelImplicitStep`.
* Subsection 3.1, Theorem 1 (`\label{t:t1}`, `\eqref{t1}`) and `\eqref{csh}` (lines 471–511):
  `opSeminorm`, `inner_apply_add_sub_of_isSelfAdjoint`, `inner_le_eps_opSeminorm_sq_add_dual`,
  `inner_diffQuot_le_eps_opSeminorm_sq_add_dual`, `two_level_implicit_stability`,
  `two_level_implicit_stability_steps`, `exists_forward_euler_instability`,
  `exists_two_level_instability_of_lt_half`.
* Subsection 3.2, order constraints and `\eqref{mm5}` (lines 517–530):
  `IsThreeLevelConsistentWeights`, `threeLevelWeightA`, `threeLevelWeightC`,
  `isThreeLevelConsistentWeights_and_norm_iff`, `isCoupledMultistepStep_two_iff`,
  `isCoupledMultistepStep_two_succ_iff`, `IsThreeLevelImplicitStep`,
  `existsUnique_threeLevelImplicitStep`.
* Subsection 3.2, Theorem 2 (`\label{t:t2}`, `\eqref{t2}`, lines 532–667):
  `implicitThreeLevelS`, `implicitThreeLevelS_nonneg`, `three_level_implicit_energy_identity`,
  `three_level_implicit_stability`, `implicitThreeLevelEnergy`,
  `three_level_implicit_stability_steps`.
* Subsection 3.2, named specializations (lines 673–707): `IsSymmetricThreeLevelStep`,
  `IsLeapFrogStep`, `IsVabishchevichThreeLevelStep`, `vabishchevichThreeLevelS`,
  `existsUnique_vabishchevichThreeLevelStep`, `vabishchevich_three_level_stability`,
  `vabishchevich_three_level_stability_of_lt`, `IsCrankNicolsonFamilyStep`,
  `IsCrankNicolsonStep`, `crank_nicolson_family_stability`, `crank_nicolson_three_level_stability`,
  `IsBdf2FamilyStep`, `IsBdf2Step`, `bdf2_family_stability`, `bdf2_stability`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_16576

/-! ### 1. Operator Seminorm, Dual Mass Norm, and Weighted Cauchy Inequality -/

section OperatorSeminorm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic-form energy functional `√⟪u, S u⟫_ℝ` induced by `S : V →L[ℝ] V`. -/
def opSeminorm (S : V →L[ℝ] V) (u : V) : ℝ := √⟪u, S u⟫_ℝ

theorem opSeminorm_def (S : V →L[ℝ] V) (u : V) : opSeminorm S u = √⟪u, S u⟫_ℝ := by rfl

/-- Over `ℝ`, `opSeminorm S u` coincides with `√⟪S u, u⟫_ℝ`. -/
theorem opSeminorm_eq_sqrt_inner_left (S : V →L[ℝ] V) (u : V) :
    opSeminorm S u = √⟪S u, u⟫_ℝ := by rw [opSeminorm_def, real_inner_comm]

@[simp, grind =]
theorem opSeminorm_zero_right (S : V →L[ℝ] V) : opSeminorm S 0 = 0 := by simp [opSeminorm_def]
@[simp, grind =]
theorem opSeminorm_zero_left (u : V) : opSeminorm (0 : V →L[ℝ] V) u = 0 := by simp [opSeminorm_def]

@[simp, grind =]
theorem opSeminorm_one (u : V) : opSeminorm (1 : V →L[ℝ] V) u = ‖u‖ := by
  rw [opSeminorm_def, one_apply_eq_self, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]

/-- `opSeminorm S u` is always nonnegative. -/
theorem opSeminorm_nonneg (S : V →L[ℝ] V) (u : V) : 0 ≤ opSeminorm S u := Real.sqrt_nonneg _

@[simp, grind =]
theorem opSeminorm_neg (S : V →L[ℝ] V) (u : V) : opSeminorm S (-u) = opSeminorm S u := by
  simp [opSeminorm_def]

/-- `opSeminorm S` is positively homogeneous of degree `1` under real scalar multiplication. -/
theorem opSeminorm_smul (S : V →L[ℝ] V) (c : ℝ) (u : V) :
    opSeminorm S (c • u) = |c| * opSeminorm S u := by
  rw [opSeminorm_def, opSeminorm_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- For `0 ≤ S`, the quadratic form `⟪u, S u⟫_ℝ` is nonnegative at every vector `u : V`. -/
theorem inner_self_nonneg_of_nonneg {S : V →L[ℝ] V} (hS : 0 ≤ S) (u : V) : 0 ≤ ⟪u, S u⟫_ℝ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).inner_nonneg_right u

/-- For `0 ≤ S`, squaring `opSeminorm S u` recovers `⟪u, S u⟫_ℝ` without square-root truncation. -/
@[simp, grind =]
theorem opSeminorm_sq_of_nonneg {S : V →L[ℝ] V} (hS : 0 ≤ S) (u : V) :
    opSeminorm S u ^ 2 = ⟪u, S u⟫_ℝ :=
  Real.sq_sqrt (inner_self_nonneg_of_nonneg hS u)

/-- Scaling `0 ≤ S` by `0 ≤ c` scales `opSeminorm S u ^ 2` by `c`. -/
theorem opSeminorm_smul_left_sq_of_nonneg {S : V →L[ℝ] V} (hS : 0 ≤ S) {c : ℝ} (hc : 0 ≤ c)
    (u : V) : opSeminorm (c • S) u ^ 2 = c * opSeminorm S u ^ 2 := by
  rw [opSeminorm_sq_of_nonneg (smul_nonneg hc hS), opSeminorm_sq_of_nonneg hS,
    _root_.smul_apply, real_inner_smul_right]

/-- Right inverse law `M * Ring.inverse M = 1` for a strictly positive operator `M`. -/
theorem mul_ringInverse_of_isStrictlyPositive {M : V →L[ℝ] V} (hM : IsStrictlyPositive M) :
    M * Ring.inverse M = 1 := by obtain ⟨u, rfl⟩ := hM.isUnit; simp

/-- Left inverse law `Ring.inverse M * M = 1` for a strictly positive operator `M`. -/
theorem ringInverse_mul_of_isStrictlyPositive {M : V →L[ℝ] V} (hM : IsStrictlyPositive M) :
    Ring.inverse M * M = 1 := by obtain ⟨u, rfl⟩ := hM.isUnit; simp

private lemma apply_ringInverse_of_isStrictlyPositive {M : V →L[ℝ] V}
    (hM : IsStrictlyPositive M) (x : V) : M (Ring.inverse M x) = x := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using
    DFunLike.congr_fun (mul_ringInverse_of_isStrictlyPositive hM) x

/-- Primal-dual energy identity for `Ring.inverse M F`. -/
theorem opSeminorm_ringInverse_apply_eq {M : V →L[ℝ] V} (hM : IsStrictlyPositive M) (F : V) :
    opSeminorm M (Ring.inverse M F) = opSeminorm (Ring.inverse M) F := by
  rw [opSeminorm_def, opSeminorm_def, apply_ringInverse_of_isStrictlyPositive hM F, real_inner_comm]

private lemma existsUnique_apply_eq_of_isUnit {L : V →L[ℝ] V} (hL : IsUnit L) (y : V) :
    ∃! x : V, L x = y := by
  obtain ⟨u, rfl⟩ := hL
  refine ⟨(↑u⁻¹ : V →L[ℝ] V) y, ?_, fun x hx ↦ ?_⟩
  · simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv y
  · have h1 := congrArg (fun w : V ↦ (↑u⁻¹ : V →L[ℝ] V) w) hx
    have h2 : (↑u⁻¹ : V →L[ℝ] V) ((u : V →L[ℝ] V) x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.inv_mul x
    exact h2.symm.trans h1

end OperatorSeminorm

section DualNormAndWeightedCauchy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Polarization identity `⟪u - v, S (u + v)⟫_ℝ = ⟪u, S u⟫_ℝ - ⟪v, S v⟫_ℝ` for self-adjoint `S`. -/
theorem inner_apply_add_sub_of_isSelfAdjoint {S : V →L[ℝ] V} (hS : IsSelfAdjoint S) (u v : V) :
    ⟪u - v, S (u + v)⟫_ℝ = ⟪u, S u⟫_ℝ - ⟪v, S v⟫_ℝ := by
  have hsym : ⟪u, S v⟫_ℝ = ⟪v, S u⟫_ℝ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v).symm.trans
      (real_inner_comm v (S u))
  rw [map_add, inner_sub_left, inner_add_right, inner_add_right, hsym]; ring

/-- Companion polarization `⟪u + v, S (u - v)⟫_ℝ = ⟪u, S u⟫_ℝ - ⟪v, S v⟫_ℝ` for self-adjoint `S`. -/
theorem inner_add_apply_sub_right_of_isSelfAdjoint {S : V →L[ℝ] V} (hS : IsSelfAdjoint S)
    (u v : V) : ⟪u + v, S (u - v)⟫_ℝ = ⟪u, S u⟫_ℝ - ⟪v, S v⟫_ℝ := by
  have hsym : ⟪u, S v⟫_ℝ = ⟪v, S u⟫_ℝ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v).symm.trans
      (real_inner_comm v (S u))
  rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, hsym]; ring

/-- Left-applied polarization `⟪S (u + v), u - v⟫_ℝ = ⟪S u, u⟫_ℝ - ⟪S v, v⟫_ℝ`. -/
theorem inner_add_apply_sub_of_isSelfAdjoint {S : V →L[ℝ] V} (hS : IsSelfAdjoint S) (u v : V) :
    ⟪S (u + v), u - v⟫_ℝ = ⟪S u, u⟫_ℝ - ⟪S v, v⟫_ℝ := by
  rw [real_inner_comm, inner_apply_add_sub_of_isSelfAdjoint hS u v,
    real_inner_comm u (S u), real_inner_comm v (S v)]

/-- If `M : V →L[ℝ] V` is strictly positive, `Ring.inverse M` is positive semidefinite. -/
theorem ringInverse_nonneg_of_isStrictlyPositive {M : V →L[ℝ] V} (hM : IsStrictlyPositive M) :
    0 ≤ Ring.inverse M := (ContinuousLinearMap.IsStrictlyPositive.ringInverse hM).nonneg

/-- Weighted Cauchy–Young inequality with respect to a strictly positive operator `M` and its
inverse `Ring.inverse M`: for `ε > 0` and `F, v : V`,
`⟪F, v⟫_ℝ ≤ ε * opSeminorm M v ^ 2 + (1 / (4 * ε)) * opSeminorm (Ring.inverse M) F ^ 2`. -/
theorem inner_le_eps_opSeminorm_sq_add_dual {M : V →L[ℝ] V} (hM : IsStrictlyPositive M)
    {ε : ℝ} (hε : 0 < ε) (F v : V) :
    ⟪F, v⟫_ℝ ≤ ε * opSeminorm M v ^ 2 + (1 / (4 * ε)) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hMpos : M.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hM.nonneg
  have hMinv : 0 ≤ Ring.inverse M := ringInverse_nonneg_of_isStrictlyPositive hM
  set z : V := Ring.inverse M F
  have hMz : M z = F := apply_ringInverse_of_isStrictlyPositive hM F
  have hw := hMpos.inner_nonneg_right (v - (1 / (2 * ε)) • z)
  have hzv : ⟪z, M v⟫_ℝ = ⟪F, v⟫_ℝ := by rw [← hMpos.inner_left_eq_inner_right z v, hMz]
  rw [map_sub, map_smul, hMz, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hzv, real_inner_comm F v, real_inner_comm F z] at hw
  rw [opSeminorm_sq_of_nonneg hM.nonneg v, opSeminorm_sq_of_nonneg hMinv F]
  have hε_mul := mul_nonneg hε.le hw
  have hident : ε * (⟪v, M v⟫_ℝ - 1 / (2 * ε) * ⟪F, v⟫_ℝ -
      (1 / (2 * ε) * ⟪F, v⟫_ℝ - 1 / (2 * ε) * (1 / (2 * ε) * ⟪F, z⟫_ℝ))) =
      ε * ⟪v, M v⟫_ℝ - ⟪F, v⟫_ℝ + (1 / (4 * ε)) * ⟪F, z⟫_ℝ := by
    have := hε.ne'; field_simp; ring
  linarith

/-- Specialization of `inner_le_eps_opSeminorm_sq_add_dual` to `(1 / τ) • (u_next - u_curr)`. -/
theorem inner_diffQuot_le_eps_opSeminorm_sq_add_dual {M : V →L[ℝ] V} (hM : IsStrictlyPositive M)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) (F u_curr u_next : V) :
    ⟪F, (1 / τ) • (u_next - u_curr)⟫_ℝ ≤
      ε * opSeminorm M ((1 / τ) • (u_next - u_curr)) ^ 2 +
        (1 / (4 * ε)) * opSeminorm (Ring.inverse M) F ^ 2 :=
  inner_le_eps_opSeminorm_sq_add_dual hM hε F ((1 / τ) • (u_next - u_curr))

private lemma isStrictlyPositive_add_of_nonneg {P Q : V →L[ℝ] V}
    (hP : IsStrictlyPositive P) (hQ : 0 ≤ Q) : IsStrictlyPositive (P + Q) := by
  obtain ⟨hPsa, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hP
  have hQpos : Q.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hQ
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hPsa.add hQpos.isSelfAdjoint, c, hc, fun x ↦ ?_⟩
  have hQx : 0 ≤ ⟪x, Q x⟫_ℝ := hQpos.inner_nonneg_right x
  have hPx : c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ := hcoer x
  change c * ‖x‖ ^ 2 ≤ ⟪x, (P + Q) x⟫_ℝ; rw [_root_.add_apply, inner_add_right]; linarith

private lemma isSelfAdjoint_smul_real {S : V →L[ℝ] V} (hS : IsSelfAdjoint S) (c : ℝ) :
    IsSelfAdjoint (c • S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hS ⊢; exact hS.smul rfl

end DualNormAndWeightedCauchy

/-! ### 2. General Linear Multistep Coupled Scheme and Order Constraints -/

section MultistepAndOrderConstraints

/-- Uniform temporal grid node `t_n = n τ` for step size `τ` and index `n : ℕ`. -/
def uniformTimeNode (τ : ℝ) (n : ℕ) : ℝ := n * τ
theorem uniformTimeNode_def (τ : ℝ) (n : ℕ) : uniformTimeNode τ n = n * τ := by rfl
@[simp, grind =]
theorem uniformTimeNode_zero (τ : ℝ) : uniformTimeNode τ 0 = 0 := by simp [uniformTimeNode_def]

@[simp, grind =]
theorem uniformTimeNode_succ (τ : ℝ) (n : ℕ) :
    uniformTimeNode τ (n + 1) = uniformTimeNode τ n + τ := by
  rw [uniformTimeNode_def, uniformTimeNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- For positive step size `τ > 0`, `uniformTimeNode τ` is strictly increasing. -/
theorem uniformTimeNode_strictMono {τ : ℝ} (hτ : 0 < τ) : StrictMono (uniformTimeNode τ) :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hτ

/-- Two-level (`s = 1`) Taylor order-consistency constraints `a₀ + a₁ = 0` and `a₀ = c₀ + c₁`. -/
def IsTwoLevelConsistentWeights (a c : Fin 2 → ℝ) : Prop := a 0 + a 1 = 0 ∧ a 0 = c 0 + c 1
theorem isTwoLevelConsistentWeights_def (a c : Fin 2 → ℝ) :
    IsTwoLevelConsistentWeights a c ↔ a 0 + a 1 = 0 ∧ a 0 = c 0 + c 1 := by rfl

/-- Canonical normalized two-level mass difference weights `![1, -1]`. -/
def twoLevelWeightA : Fin 2 → ℝ := ![1, -1]
/-- Definitional formula for `twoLevelWeightA`. -/
theorem twoLevelWeightA_def : twoLevelWeightA = ![1, -1] := by rfl

/-- Canonical two-level `θ`-scheme stiffness weights `![θ, 1 - θ]`. -/
def twoLevelWeightC (θ : ℝ) : Fin 2 → ℝ := ![θ, 1 - θ]
/-- Definitional formula for `twoLevelWeightC`. -/
theorem twoLevelWeightC_def (θ : ℝ) : twoLevelWeightC θ = ![θ, 1 - θ] := by rfl

/-- `twoLevelWeightA` and `twoLevelWeightC θ` satisfy `IsTwoLevelConsistentWeights`. -/
theorem isTwoLevelConsistentWeights_twoLevelWeight (θ : ℝ) :
    IsTwoLevelConsistentWeights twoLevelWeightA (twoLevelWeightC θ) := by
  simp [isTwoLevelConsistentWeights_def, twoLevelWeightA, twoLevelWeightC]

/-- Normalized (`a 0 = 1`) solutions of `IsTwoLevelConsistentWeights` are uniquely parameterized by
`θ = c 0`. -/
theorem isTwoLevelConsistentWeights_and_norm_iff {a c : Fin 2 → ℝ} :
    (IsTwoLevelConsistentWeights a c ∧ a 0 = 1) ↔
      ∃ θ : ℝ, a = twoLevelWeightA ∧ c = twoLevelWeightC θ := by
  constructor
  · rintro ⟨⟨ha, hc⟩, ha0⟩
    refine ⟨c 0, funext fun | 0 => ha0 | 1 => ?_, funext fun | 0 => rfl | 1 => ?_⟩
    · simp only [twoLevelWeightA, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · simp only [twoLevelWeightC, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · rintro ⟨θ, rfl, rfl⟩; exact ⟨isTwoLevelConsistentWeights_twoLevelWeight θ, rfl⟩

/-- Three-level (`s = 2`) Taylor order-consistency constraints
`a₀ + a₁ + a₂ = 0`, `a₀ - a₂ = c₀ + c₁ + c₂`, and `(a₀ + a₂) / 2 = c₀ - c₂`. -/
def IsThreeLevelConsistentWeights (a c : Fin 3 → ℝ) : Prop :=
  a 0 + a 1 + a 2 = 0 ∧ a 0 - a 2 = c 0 + c 1 + c 2 ∧ (a 0 + a 2) / 2 = c 0 - c 2

theorem isThreeLevelConsistentWeights_def (a c : Fin 3 → ℝ) :
    IsThreeLevelConsistentWeights a c ↔
      a 0 + a 1 + a 2 = 0 ∧ a 0 - a 2 = c 0 + c 1 + c 2 ∧ (a 0 + a 2) / 2 = c 0 - c 2 := by rfl

/-- Canonical normalized three-level mass difference weights `![μ, 1 - 2 * μ, μ - 1]`. -/
def threeLevelWeightA (μ : ℝ) : Fin 3 → ℝ := ![μ, 1 - 2 * μ, μ - 1]
/-- Definitional formula for `threeLevelWeightA`. -/
theorem threeLevelWeightA_def (μ : ℝ) : threeLevelWeightA μ = ![μ, 1 - 2 * μ, μ - 1] := by rfl

/-- Canonical three-level `(μ, σ)` stiffness weights `![μ - 1 / 2 + σ, 3 / 2 - μ - 2 * σ, σ]`. -/
def threeLevelWeightC (μ σ : ℝ) : Fin 3 → ℝ := ![μ - 1 / 2 + σ, 3 / 2 - μ - 2 * σ, σ]
/-- Definitional formula for `threeLevelWeightC`. -/
theorem threeLevelWeightC_def (μ σ : ℝ) :
    threeLevelWeightC μ σ = ![μ - 1 / 2 + σ, 3 / 2 - μ - 2 * σ, σ] := by rfl

/-- `threeLevelWeightA μ` and `threeLevelWeightC μ σ` satisfy `IsThreeLevelConsistentWeights`. -/
theorem isThreeLevelConsistentWeights_threeLevelWeight (μ σ : ℝ) :
    IsThreeLevelConsistentWeights (threeLevelWeightA μ) (threeLevelWeightC μ σ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [threeLevelWeightA, threeLevelWeightC, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring)

/-- Normalized (`a 0 - a 2 = 1`) solutions of `IsThreeLevelConsistentWeights` are uniquely
parameterized by `μ = a 0` and `σ = c 2`. -/
theorem isThreeLevelConsistentWeights_and_norm_iff {a c : Fin 3 → ℝ} :
    (IsThreeLevelConsistentWeights a c ∧ a 0 - a 2 = 1) ↔
      ∃ μ σ : ℝ, a = threeLevelWeightA μ ∧ c = threeLevelWeightC μ σ := by
  constructor
  · rintro ⟨⟨ha_sum, hc_sum, hc_diff⟩, hnorm⟩
    refine ⟨a 0, c 2, funext fun | 0 => rfl | 1 => ?_ | 2 => ?_,
      funext fun | 0 => ?_ | 1 => ?_ | 2 => rfl⟩
    · simp only [threeLevelWeightA, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    · simp only [threeLevelWeightA, Matrix.cons_val]; linarith
    · simp only [threeLevelWeightC, Matrix.cons_val_zero]; linarith
    · simp only [threeLevelWeightC, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · rintro ⟨μ, σ, rfl, rfl⟩
    refine ⟨isThreeLevelConsistentWeights_threeLevelWeight μ σ, ?_⟩
    simp only [threeLevelWeightA, Matrix.cons_val_zero, Matrix.cons_val]; ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- General `(s + 1)`-level linear multistep coupled time discretization
`(1 / τ) • M (∑_{i=0}^s a_i • u(n + 1 - i)) + A (∑_{i=0}^s c_i • u(n + 1 - i)) = F`. -/
def IsCoupledMultistepStep (M A : V →L[ℝ] V) (τ : ℝ) (s : ℕ)
    (a c : Fin (s + 1) → ℝ) (F : V) (u : ℕ → V) (n : ℕ) : Prop :=
  (1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
    A (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) = F

theorem isCoupledMultistepStep_def (M A : V →L[ℝ] V) (τ : ℝ) (s : ℕ)
    (a c : Fin (s + 1) → ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsCoupledMultistepStep M A τ s a c F u n =
      ((1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
        A (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) = F) := by rfl

@[simp, grind =]
theorem isCoupledMultistepStep_iff (M A : V →L[ℝ] V) (τ : ℝ) (s : ℕ)
    (a c : Fin (s + 1) → ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsCoupledMultistepStep M A τ s a c F u n ↔
      (1 / τ) • M (∑ i : Fin (s + 1), a i • u (n + 1 - i.val)) +
        A (∑ i : Fin (s + 1), c i • u (n + 1 - i.val)) = F := by rfl

end MultistepAndOrderConstraints

/-! ### 3. Two-Level Implicit Coupled Scheme and Unconditional Stability -/

section TwoLevelImplicitScheme
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Single step of the two-level weighted (`θ`) coupled implicit scheme
`M ((1 / τ) • (u_next - u_curr)) + A (θ • u_next + (1 - θ) • u_curr) = F`. -/
def IsTwoLevelImplicitStep (M A : V →L[ℝ] V) (τ θ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A (θ • u_next + (1 - θ) • u_curr) = F

theorem isTwoLevelImplicitStep_def (M A : V →L[ℝ] V) (τ θ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ θ F u_curr u_next =
      (M ((1 / τ) • (u_next - u_curr)) + A (θ • u_next + (1 - θ) • u_curr) = F) := by rfl

@[simp, grind =]
theorem isTwoLevelImplicitStep_iff (M A : V →L[ℝ] V) (τ θ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ θ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A (θ • u_next + (1 - θ) • u_curr) = F := by rfl

/-- For `s = 1` with `twoLevelWeightA` and `twoLevelWeightC θ`, `IsCoupledMultistepStep` is
equivalent to `IsTwoLevelImplicitStep`. -/
theorem isCoupledMultistepStep_one_iff (M A : V →L[ℝ] V) (τ θ : ℝ) (F : V) (u : ℕ → V) (n : ℕ) :
    IsCoupledMultistepStep M A τ 1 twoLevelWeightA (twoLevelWeightC θ) F u n ↔
      IsTwoLevelImplicitStep M A τ θ F (u n) (u (n + 1)) := by
  rw [isCoupledMultistepStep_iff, isTwoLevelImplicitStep_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.add_sub_cancel, twoLevelWeightA,
    twoLevelWeightC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg, map_smul]

/-- Forward Euler step (`θ = 0`): `M ((1 / τ) • (u_next - u_curr)) + A u_curr = F`. -/
def IsForwardEulerStep (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A u_curr = F

theorem isForwardEulerStep_def (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsForwardEulerStep M A τ F u_curr u_next =
      (M ((1 / τ) • (u_next - u_curr)) + A u_curr = F) := by rfl

@[simp, grind =]
theorem isForwardEulerStep_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsForwardEulerStep M A τ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A u_curr = F := by rfl

/-- At `θ = 0`, `IsTwoLevelImplicitStep` specializes to `IsForwardEulerStep`. -/
theorem isTwoLevelImplicitStep_zero_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ 0 F u_curr u_next ↔
      IsForwardEulerStep M A τ F u_curr u_next := by
  simp [isTwoLevelImplicitStep_iff, isForwardEulerStep_iff]

/-- Backward Euler (`Im1`, `θ = 1`) step: `M ((1 / τ) • (u_next - u_curr)) + A u_next = F`. -/
def IsBackwardEulerStep (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A u_next = F

theorem isBackwardEulerStep_def (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsBackwardEulerStep M A τ F u_curr u_next =
      (M ((1 / τ) • (u_next - u_curr)) + A u_next = F) := by rfl

@[simp, grind =]
theorem isBackwardEulerStep_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsBackwardEulerStep M A τ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) + A u_next = F := by rfl

/-- At `θ = 1`, `IsTwoLevelImplicitStep` specializes to `IsBackwardEulerStep`. -/
theorem isTwoLevelImplicitStep_one_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ 1 F u_curr u_next ↔
      IsBackwardEulerStep M A τ F u_curr u_next := by
  simp [isTwoLevelImplicitStep_iff, isBackwardEulerStep_iff]

/-- Operator-pencil form `(M + (τ * θ) • A) ((1 / τ) • (u_next - u_curr)) + A u_curr = F`. -/
theorem isTwoLevelImplicitStep_iff_pencil {M A : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (θ : ℝ)
    (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ θ F u_curr u_next ↔
      (M + (τ * θ) • A) ((1 / τ) • (u_next - u_curr)) + A u_curr = F := by
  rw [isTwoLevelImplicitStep_iff]
  suffices h : M ((1 / τ) • (u_next - u_curr)) + A (θ • u_next + (1 - θ) • u_curr) =
      (M + (τ * θ) • A) ((1 / τ) • (u_next - u_curr)) + A u_curr by rw [h]
  refine ext_inner_left ℝ fun w ↦ ?_
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_sub, map_smul,
    inner_add_right, inner_sub_right, real_inner_smul_right]; field_simp; ring

/-- Linear isolation `(M + (τ * θ) • A) u_next = τ • F + (M - (τ * (1 - θ)) • A) u_curr`. -/
theorem isTwoLevelImplicitStep_iff_linear_eq {M A : V →L[ℝ] V} {τ : ℝ} (hτ : τ ≠ 0) (θ : ℝ)
    (F u_curr u_next : V) :
    IsTwoLevelImplicitStep M A τ θ F u_curr u_next ↔
      (M + (τ * θ) • A) u_next = τ • F + (M - (τ * (1 - θ)) • A) u_curr := by
  rw [isTwoLevelImplicitStep_iff]
  constructor <;> intro h <;> refine ext_inner_left ℝ fun w ↦ ?_ <;>
    have hw := congrArg (fun z : V ↦ ⟪w, z⟫_ℝ) h <;>
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, map_add, map_sub, map_smul,
      inner_add_right, inner_sub_right, real_inner_smul_right] at hw ⊢
  · linear_combination (norm := skip) τ * hw; field_simp; ring
  · linear_combination (norm := skip) (1 / τ) * hw; field_simp; ring

end TwoLevelImplicitScheme

section TwoLevelStability
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Unique solvability of each step of `IsTwoLevelImplicitStep` for `0 < τ`, `IsStrictlyPositive M`,
`0 ≤ A`, and `0 ≤ θ`. -/
theorem existsUnique_twoLevelImplicitStep {M A : V →L[ℝ] V} {τ θ : ℝ}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (F u_curr : V) :
    ∃! u_next : V, IsTwoLevelImplicitStep M A τ θ F u_curr u_next := by
  have hL := isStrictlyPositive_add_of_nonneg hM (smul_nonneg (mul_nonneg hτ.le hθ) hA)
  simp_rw [isTwoLevelImplicitStep_iff_linear_eq hτ.ne' θ F u_curr]
  exact existsUnique_apply_eq_of_isUnit hL.isUnit _

/-- Unconditional energy stability of the two-level coupled implicit `θ`-scheme (`θ ≥ 1 / 2`). -/
theorem two_level_implicit_stability
    {M A : V →L[ℝ] V} {τ θ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hθ : 1 / 2 ≤ θ)
    (hstep : IsTwoLevelImplicitStep M A τ θ F u_curr u_next) :
    opSeminorm A u_next ^ 2 ≤
      opSeminorm A u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  set v : V := (1 / τ) • (u_next - u_curr)
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hF_eq : F = M v + (τ * (θ - 1 / 2)) • A v + (1 / 2 : ℝ) • A (u_next + u_curr) := by
    rw [← hstep]; refine ext_inner_left ℝ fun w ↦ ?_; dsimp only [v]
    simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
      real_inner_smul_right]; field_simp; ring
  have hinner_eq : ⟪F, v⟫_ℝ = ⟪v, M v⟫_ℝ + (τ * (θ - 1 / 2)) * ⟪v, A v⟫_ℝ +
      (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) := by
    rw [real_inner_comm]
    conv_lhs => rw [hF_eq]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hv_last : (1 / 2 : ℝ) * ⟪v, A (u_next + u_curr)⟫_ℝ =
        (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) := by
      dsimp only [v]
      rw [real_inner_smul_left, inner_apply_add_sub_of_isSelfAdjoint hApos.isSelfAdjoint]; ring
    rw [hv_last]
  have hcauchy := inner_le_eps_opSeminorm_sq_add_dual hM zero_lt_one F v
  rw [one_mul, mul_one, opSeminorm_sq_of_nonneg hM.nonneg v] at hcauchy
  have hdiss : 0 ≤ (τ * (θ - 1 / 2)) * ⟪v, A v⟫_ℝ :=
    mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr hθ)) (hApos.inner_nonneg_right v)
  have hstep_ineq : (1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ) ≤
      (1 / 4) * opSeminorm (Ring.inverse M) F ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep_ineq (by positivity : 0 ≤ 2 * τ)
  have h1 : (2 * τ) * ((1 / (2 * τ)) * (⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ)) =
      ⟪u_next, A u_next⟫_ℝ - ⟪u_curr, A u_curr⟫_ℝ := by field_simp
  have h2 : (2 * τ) * ((1 / 4) * opSeminorm (Ring.inverse M) F ^ 2) =
      (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by ring
  rw [h1, h2, ← opSeminorm_sq_of_nonneg hA u_next, ← opSeminorm_sq_of_nonneg hA u_curr] at hmul
  linarith

/-- Specialization of `two_level_implicit_stability` to Backward Euler (`Im1`, `θ = 1`). -/
theorem backward_euler_stability {M A : V →L[ℝ] V} {τ : ℝ} {F u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hstep : IsBackwardEulerStep M A τ F u_curr u_next) :
    opSeminorm A u_next ^ 2 ≤
      opSeminorm A u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 :=
  two_level_implicit_stability hτ hM hA (by norm_num)
    ((isTwoLevelImplicitStep_one_iff M A τ F u_curr u_next).mpr hstep)

/-- Iterated `N`-step energy bound for `IsTwoLevelImplicitStep` with `1 / 2 ≤ θ`. -/
theorem two_level_implicit_stability_steps {M A : V →L[ℝ] V} {τ θ : ℝ} {F : V} {u : ℕ → V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hθ : 1 / 2 ≤ θ)
    (N : ℕ) (hsteps : ∀ k < N, IsTwoLevelImplicitStep M A τ θ F (u k) (u (k + 1))) :
    opSeminorm A (u N) ^ 2 ≤
      opSeminorm A (u 0) ^ 2 + (N * τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
    have hlast := two_level_implicit_stability hτ hM hA hθ (hsteps n (Nat.lt_succ_self n))
    push_cast; linarith

/-- Hypothesis-sharpness witness on `V = ℝ`: Forward Euler (`θ = 0 < 1 / 2`) with `M = 1`, `A = 1`,
`F = 0`, `τ = 3`, `u_curr = 1` gives `u_next = -2` with `(-2)^2 = 4 > 1`. -/
theorem exists_forward_euler_instability :
    let M : ℝ →L[ℝ] ℝ := 1; let A : ℝ →L[ℝ] ℝ := 1; let τ : ℝ := 3; let θ : ℝ := 0
    let F : ℝ := 0; let u_curr : ℝ := 1; let u_next : ℝ := -2
    0 < τ ∧ IsStrictlyPositive M ∧ 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 / 2 ∧
      IsTwoLevelImplicitStep M A τ θ F u_curr u_next ∧
      opSeminorm A u_curr ^ 2 + (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 <
        opSeminorm A u_next ^ 2 := by
  have h1 : (0 : ℝ →L[ℝ] ℝ) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  refine ⟨by norm_num, isUnit_one.isStrictlyPositive h1, h1, le_rfl, by norm_num, ?_, ?_⟩
  · rw [isTwoLevelImplicitStep_iff]; simp only [one_apply_eq_self, smul_eq_mul]; norm_num
  · simp only [opSeminorm_one, opSeminorm_zero_right, Real.norm_eq_abs, sq_abs]; norm_num

/-- Sharpness of `1 / 2 ≤ θ` across the entire interval `0 ≤ θ < 1 / 2` on `V = ℝ`. -/
theorem exists_two_level_instability_of_lt_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    ∃ (τ u_next : ℝ), 0 < τ ∧
      IsTwoLevelImplicitStep (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ) τ θ 0 1 u_next ∧
      opSeminorm (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) ^ 2 < opSeminorm (1 : ℝ →L[ℝ] ℝ) u_next ^ 2 := by
  have hden1 : 0 < 1 - 2 * θ := by linarith
  have hden2 : 0 < 1 + θ := by linarith
  refine ⟨3 / (1 - 2 * θ), (θ - 2) / (1 + θ), div_pos (by norm_num) hden1, ?_, ?_⟩
  · rw [isTwoLevelImplicitStep_iff]; simp only [one_apply_eq_self, smul_eq_mul, mul_one]
    have := hden1.ne'; have := hden2.ne'; field_simp; ring
  · simp only [opSeminorm_one, Real.norm_eq_abs, sq_abs, one_pow]
    rw [div_pow, lt_div_iff₀ (pow_pos hden2 2)]; nlinarith

end TwoLevelStability

/-! ### 4. Three-Level Implicit Coupled Scheme and Named Specializations -/

section ThreeLevelDefsAndEquivalences
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Single step of the three-level `(μ, σ)` coupled implicit scheme
`M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +`
`A ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) = F`. -/
def IsThreeLevelImplicitStep (M A : V →L[ℝ] V) (τ μ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
    A ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) = F

theorem isThreeLevelImplicitStep_def (M A : V →L[ℝ] V) (τ μ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next =
      (M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
        A ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) = F) := by rfl

@[simp, grind =]
theorem isThreeLevelImplicitStep_iff (M A : V →L[ℝ] V) (τ μ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next ↔
      M (μ • ((1 / τ) • (u_next - u_curr)) + (1 - μ) • ((1 / τ) • (u_curr - u_prev))) +
        A ((σ + μ - 1 / 2) • u_next - (2 * σ + μ - 3 / 2) • u_curr + σ • u_prev) = F := by rfl

/-- At step `n + 1`, `IsCoupledMultistepStep` for `s = 2` with `threeLevelWeightA μ` and
`threeLevelWeightC μ σ` is equivalent to `IsThreeLevelImplicitStep`. -/
theorem isCoupledMultistepStep_two_succ_iff (M A : V →L[ℝ] V) (τ μ σ : ℝ) (F : V)
    (u : ℕ → V) (n : ℕ) :
    IsCoupledMultistepStep M A τ 2 (threeLevelWeightA μ) (threeLevelWeightC μ σ) F u (n + 1) ↔
      IsThreeLevelImplicitStep M A τ μ σ F (u n) (u (n + 1)) (u (n + 2)) := by
  rw [isCoupledMultistepStep_iff, isThreeLevelImplicitStep_iff, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have h0 : n + 1 + 1 - (0 : Fin 3).val = n + 2 := rfl
  have h1 : n + 1 + 1 - (1 : Fin 3).val = n + 1 := by omega
  have h2 : n + 1 + 1 - (2 : Fin 3).val = n := by omega
  rw [h0, h1, h2]
  simp only [threeLevelWeightA, threeLevelWeightC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  suffices h : (1 / τ) • M (μ • u (n + 2) + (1 - 2 * μ) • u (n + 1) + (μ - 1) • u n) +
      A ((μ - 1 / 2 + σ) • u (n + 2) + (3 / 2 - μ - 2 * σ) • u (n + 1) + σ • u n) =
      M (μ • ((1 / τ) • (u (n + 2) - u (n + 1))) + (1 - μ) • ((1 / τ) • (u (n + 1) - u n))) +
        A ((σ + μ - 1 / 2) • u (n + 2) - (2 * σ + μ - 3 / 2) • u (n + 1) + σ • u n) by rw [h]
  refine ext_inner_left ℝ fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

/-- For `1 ≤ n`, `IsCoupledMultistepStep` for `s = 2` with `threeLevelWeightA μ` and
`threeLevelWeightC μ σ` is equivalent to `IsThreeLevelImplicitStep` on `(u (n - 1), u n, u (n+1))`.
-/
theorem isCoupledMultistepStep_two_iff (M A : V →L[ℝ] V) (τ μ σ : ℝ) (F : V)
    (u : ℕ → V) {n : ℕ} (hn : 1 ≤ n) :
    IsCoupledMultistepStep M A τ 2 (threeLevelWeightA μ) (threeLevelWeightC μ σ) F u n ↔
      IsThreeLevelImplicitStep M A τ μ σ F (u (n - 1)) (u n) (u (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using isCoupledMultistepStep_two_succ_iff M A τ μ σ F u m

/-- Dissipative three-level stability operator
`S^{Im} = ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A`. -/
def implicitThreeLevelS (M A : V →L[ℝ] V) (τ μ σ : ℝ) : V →L[ℝ] V :=
  ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A

theorem implicitThreeLevelS_def (M A : V →L[ℝ] V) (τ μ σ : ℝ) :
    implicitThreeLevelS M A τ μ σ = ((1 / τ) * (μ - 1 / 2)) • M + (σ + (μ - 1) / 2) • A := by rfl

@[simp, grind =]
theorem implicitThreeLevelS_apply (M A : V →L[ℝ] V) (τ μ σ : ℝ) (v : V) :
    implicitThreeLevelS M A τ μ σ v =
      ((1 / τ) * (μ - 1 / 2)) • M v + (σ + (μ - 1) / 2) • A v := by rfl

/-- Under `0 < τ`, `0 ≤ M`, `0 ≤ A`, `1 / 2 ≤ μ`, and `(1 - μ) / 2 ≤ σ`,
`implicitThreeLevelS M A τ μ σ` is positive semidefinite. -/
theorem implicitThreeLevelS_nonneg {M A : V →L[ℝ] V} {τ μ σ : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (hA : 0 ≤ A) (hμ : 1 / 2 ≤ μ) (hσ : (1 - μ) / 2 ≤ σ) :
    0 ≤ implicitThreeLevelS M A τ μ σ := by
  rw [implicitThreeLevelS_def]
  exact add_nonneg
    (smul_nonneg (mul_nonneg (one_div_nonneg.mpr hτ.le) (sub_nonneg.mpr hμ)) hM)
    (smul_nonneg (by linarith) hA)

/-- Discrete Lyapunov energy functional on two consecutive levels `(u_prev, u_curr)`. -/
def implicitThreeLevelEnergy (M A : V →L[ℝ] V) (τ μ σ : ℝ) (u_prev u_curr : V) : ℝ :=
  (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
    opSeminorm (implicitThreeLevelS M A τ μ σ) (u_curr - u_prev) ^ 2

theorem implicitThreeLevelEnergy_def (M A : V →L[ℝ] V) (τ μ σ : ℝ) (u_prev u_curr : V) :
    implicitThreeLevelEnergy M A τ μ σ u_prev u_curr =
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm (implicitThreeLevelS M A τ μ σ) (u_curr - u_prev) ^ 2 := by rfl

/-- `implicitThreeLevelEnergy` is always nonnegative. -/
theorem implicitThreeLevelEnergy_nonneg (M A : V →L[ℝ] V) (τ μ σ : ℝ) (u_prev u_curr : V) :
    0 ≤ implicitThreeLevelEnergy M A τ μ σ u_prev u_curr := by
  rw [implicitThreeLevelEnergy_def]; positivity

/-- Linear isolation of `u_next` in `IsThreeLevelImplicitStep`. -/
theorem isThreeLevelImplicitStep_iff_linear_eq (M A : V →L[ℝ] V) (τ μ σ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next ↔
      ((μ / τ) • M + (σ + μ - 1 / 2) • A) u_next =
        F + M ((μ / τ) • u_curr - ((1 - μ) / τ) • (u_curr - u_prev)) +
          A ((2 * σ + μ - 3 / 2) • u_curr - σ • u_prev) := by
  rw [isThreeLevelImplicitStep_iff]
  constructor <;> intro h <;> refine ext_inner_left ℝ fun w ↦ ?_ <;>
    have hw := congrArg (fun z : V ↦ ⟪w, z⟫_ℝ) h <;>
    simp only [_root_.add_apply, _root_.smul_apply, map_add, map_sub, map_smul,
      inner_add_right, inner_sub_right, real_inner_smul_right] at hw ⊢ <;>
    linear_combination hw

/-- Symmetric three-level implicit family (`μ = 1 / 2`):
`M ((1 / (2 * τ)) • (u_next - u_prev)) + A (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) = F`.
-/
def IsSymmetricThreeLevelStep (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) +
    A (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) = F

theorem isSymmetricThreeLevelStep_def (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsSymmetricThreeLevelStep M A τ σ F u_prev u_curr u_next =
      (M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) = F) := by rfl

@[simp, grind =]
theorem isSymmetricThreeLevelStep_iff (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsSymmetricThreeLevelStep M A τ σ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) = F := by rfl

/-- At `μ = 1 / 2`, `IsThreeLevelImplicitStep` specializes to `IsSymmetricThreeLevelStep`. -/
theorem isThreeLevelImplicitStep_half_iff (M A : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ (1 / 2) σ F u_prev u_curr u_next ↔
      IsSymmetricThreeLevelStep M A τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImplicitStep_iff, isSymmetricThreeLevelStep_iff]
  suffices h : M ((1 / 2 : ℝ) • ((1 / τ) • (u_next - u_curr)) +
      (1 - 1 / 2 : ℝ) • ((1 / τ) • (u_curr - u_prev))) +
      A ((σ + 1 / 2 - 1 / 2) • u_next - (2 * σ + 1 / 2 - 3 / 2) • u_curr + σ • u_prev) =
      M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A (σ • u_next + (1 - 2 * σ) • u_curr + σ • u_prev) by rw [h]
  refine ext_inner_left ℝ fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

/-- At `μ = 1 / 2`, `implicitThreeLevelS` simplifies to `(σ - 1 / 4) • A`. -/
@[grind =]
theorem implicitThreeLevelS_half (M A : V →L[ℝ] V) (τ σ : ℝ) :
    implicitThreeLevelS M A τ (1 / 2) σ = (σ - 1 / 4) • A := by
  rw [implicitThreeLevelS_def]
  rw [show (1 / τ) * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring,
    show σ + ((1 / 2 : ℝ) - 1) / 2 = σ - 1 / 4 by ring, zero_smul, zero_add]

/-- Leap Frog (`LF`) three-level step (`μ = 1 / 2`, `σ = 0`):
`M ((1 / (2 * τ)) • (u_next - u_prev)) + A u_curr = F`. -/
def IsLeapFrogStep (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) + A u_curr = F

theorem isLeapFrogStep_def (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsLeapFrogStep M A τ F u_prev u_curr u_next =
      (M ((1 / (2 * τ)) • (u_next - u_prev)) + A u_curr = F) := by rfl

@[simp, grind =]
theorem isLeapFrogStep_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsLeapFrogStep M A τ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • (u_next - u_prev)) + A u_curr = F := by rfl

/-- At `σ = 0`, `IsSymmetricThreeLevelStep` specializes to `IsLeapFrogStep`. -/
theorem isSymmetricThreeLevelStep_zero_iff (M A : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsSymmetricThreeLevelStep M A τ 0 F u_prev u_curr u_next ↔
      IsLeapFrogStep M A τ F u_prev u_curr u_next := by
  simp [isSymmetricThreeLevelStep_iff, isLeapFrogStep_iff]

/-- At `(μ, σ) = (1 / 2, 0)`, `IsThreeLevelImplicitStep` specializes to `IsLeapFrogStep`. -/
theorem isThreeLevelImplicitStep_half_zero_iff (M A : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ (1 / 2) 0 F u_prev u_curr u_next ↔
      IsLeapFrogStep M A τ F u_prev u_curr u_next :=
  (isThreeLevelImplicitStep_half_iff M A τ 0 F u_prev u_curr u_next).trans
    (isSymmetricThreeLevelStep_zero_iff M A τ F u_prev u_curr u_next)

/-- Vabishchevich's two-weight three-level scheme with asymmetric stiffness weights `(σ₁, σ₂)`:
`M ((1 / (2 * τ)) • (u_next - u_prev)) +`
`A (σ₁ • u_next + (1 - σ₁ - σ₂) • u_curr + σ₂ • u_prev) = F`. -/
def IsVabishchevichThreeLevelStep (M A : V →L[ℝ] V) (τ σ₁ σ₂ : ℝ)
    (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • (u_next - u_prev)) +
    A (σ₁ • u_next + (1 - σ₁ - σ₂) • u_curr + σ₂ • u_prev) = F

theorem isVabishchevichThreeLevelStep_def (M A : V →L[ℝ] V) (τ σ₁ σ₂ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next =
      (M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A (σ₁ • u_next + (1 - σ₁ - σ₂) • u_curr + σ₂ • u_prev) = F) := by rfl

@[simp, grind =]
theorem isVabishchevichThreeLevelStep_iff (M A : V →L[ℝ] V) (τ σ₁ σ₂ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • (u_next - u_prev)) +
        A (σ₁ • u_next + (1 - σ₁ - σ₂) • u_curr + σ₂ • u_prev) = F := by rfl

/-- For equal weights `σ₁ = σ₂ = σ`, `IsVabishchevichThreeLevelStep` reduces to
`IsSymmetricThreeLevelStep`. -/
theorem isVabishchevichThreeLevelStep_same_iff (M A : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsVabishchevichThreeLevelStep M A τ σ σ F u_prev u_curr u_next ↔
      IsSymmetricThreeLevelStep M A τ σ F u_prev u_curr u_next := by
  rw [isVabishchevichThreeLevelStep_iff, isSymmetricThreeLevelStep_iff,
    show (1 - σ - σ : ℝ) = 1 - 2 * σ by ring]

/-- Difference-energy operator `((2 * (σ₁ + σ₂) - 1) / 4) • A` for Vabishchevich's scheme. -/
def vabishchevichThreeLevelS (A : V →L[ℝ] V) (σ₁ σ₂ : ℝ) : V →L[ℝ] V :=
  ((2 * (σ₁ + σ₂) - 1) / 4) • A

theorem vabishchevichThreeLevelS_def (A : V →L[ℝ] V) (σ₁ σ₂ : ℝ) :
    vabishchevichThreeLevelS A σ₁ σ₂ = ((2 * (σ₁ + σ₂) - 1) / 4) • A := by rfl

@[simp, grind =]
theorem vabishchevichThreeLevelS_apply (A : V →L[ℝ] V) (σ₁ σ₂ : ℝ) (v : V) :
    vabishchevichThreeLevelS A σ₁ σ₂ v = ((2 * (σ₁ + σ₂) - 1) / 4) • A v := by rfl

/-- For equal weights `σ₁ = σ₂ = σ`, `vabishchevichThreeLevelS` equals `implicitThreeLevelS`. -/
theorem vabishchevichThreeLevelS_same (M A : V →L[ℝ] V) (τ σ : ℝ) :
    vabishchevichThreeLevelS A σ σ = implicitThreeLevelS M A τ (1 / 2) σ := by
  rw [vabishchevichThreeLevelS_def, implicitThreeLevelS_half]; congr 1; ring

/-- For `0 ≤ A` and `1 / 2 ≤ σ₁ + σ₂`, `vabishchevichThreeLevelS A σ₁ σ₂` is positive semidefinite.
-/
theorem vabishchevichThreeLevelS_nonneg {A : V →L[ℝ] V} {σ₁ σ₂ : ℝ}
    (hA : 0 ≤ A) (hσ : 1 / 2 ≤ σ₁ + σ₂) : 0 ≤ vabishchevichThreeLevelS A σ₁ σ₂ := by
  rw [vabishchevichThreeLevelS_def]; exact smul_nonneg (by linarith) hA

/-- Crank–Nicolson three-level family (`μ = 1`):
`M ((1 / τ) • (u_next - u_curr)) +`
`A ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr + σ • u_prev) = F`. -/
def IsCrankNicolsonFamilyStep (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) +
    A ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr + σ • u_prev) = F

theorem isCrankNicolsonFamilyStep_def (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsCrankNicolsonFamilyStep M A τ σ F u_prev u_curr u_next =
      (M ((1 / τ) • (u_next - u_curr)) +
        A ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr + σ • u_prev) = F) := by rfl

@[simp, grind =]
theorem isCrankNicolsonFamilyStep_iff (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsCrankNicolsonFamilyStep M A τ σ F u_prev u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) +
        A ((σ + 1 / 2) • u_next - (2 * σ - 1 / 2) • u_curr + σ • u_prev) = F := by rfl

/-- At `μ = 1`, `IsThreeLevelImplicitStep` specializes to `IsCrankNicolsonFamilyStep`. -/
theorem isThreeLevelImplicitStep_one_iff (M A : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ 1 σ F u_prev u_curr u_next ↔
      IsCrankNicolsonFamilyStep M A τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImplicitStep_iff, isCrankNicolsonFamilyStep_iff]
  simp only [one_smul, sub_self, zero_smul, add_zero,
    show (σ + 1 - 1 / 2 : ℝ) = σ + 1 / 2 by ring,
    show (2 * σ + 1 - 3 / 2 : ℝ) = 2 * σ - 1 / 2 by ring]

@[simp, grind =]
theorem implicitThreeLevelS_one (M A : V →L[ℝ] V) (τ σ : ℝ) :
    implicitThreeLevelS M A τ 1 σ = (1 / (2 * τ)) • M + σ • A := by
  rw [implicitThreeLevelS_def, show (1 / τ) * ((1 : ℝ) - 1 / 2) = 1 / (2 * τ) by ring,
    show σ + ((1 : ℝ) - 1) / 2 = σ by ring]

/-- Crank–Nicolson (`Im2-CN`) step (`(μ, σ) = (1, 0)`):
`M ((1 / τ) • (u_next - u_curr)) + A ((1 / 2) • u_next + (1 / 2) • u_curr) = F`. -/
def IsCrankNicolsonStep (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) : Prop :=
  M ((1 / τ) • (u_next - u_curr)) + A ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_curr) = F

theorem isCrankNicolsonStep_def (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsCrankNicolsonStep M A τ F u_curr u_next =
      (M ((1 / τ) • (u_next - u_curr)) +
        A ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_curr) = F) := by rfl

@[simp, grind =]
theorem isCrankNicolsonStep_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsCrankNicolsonStep M A τ F u_curr u_next ↔
      M ((1 / τ) • (u_next - u_curr)) +
        A ((1 / 2 : ℝ) • u_next + (1 / 2 : ℝ) • u_curr) = F := by rfl

/-- At `σ = 0`, `IsCrankNicolsonFamilyStep` specializes to `IsCrankNicolsonStep`. -/
theorem isCrankNicolsonFamilyStep_zero_iff (M A : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsCrankNicolsonFamilyStep M A τ 0 F u_prev u_curr u_next ↔
      IsCrankNicolsonStep M A τ F u_curr u_next := by
  rw [isCrankNicolsonFamilyStep_iff, isCrankNicolsonStep_iff,
    show (0 + 1 / 2 : ℝ) = 1 / 2 by ring, zero_smul, add_zero,
    sub_eq_add_neg (a := (1 / 2 : ℝ) • u_next), ← neg_smul,
    show -(2 * (0 : ℝ) - 1 / 2) = 1 / 2 by ring]

/-- At `(μ, σ) = (1, 0)`, `IsThreeLevelImplicitStep` specializes to `IsCrankNicolsonStep`. -/
theorem isThreeLevelImplicitStep_one_zero_iff (M A : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ 1 0 F u_prev u_curr u_next ↔
      IsCrankNicolsonStep M A τ F u_curr u_next :=
  (isThreeLevelImplicitStep_one_iff M A τ 0 F u_prev u_curr u_next).trans
    (isCrankNicolsonFamilyStep_zero_iff M A τ F u_prev u_curr u_next)

/-- `IsCrankNicolsonStep` coincides with `IsTwoLevelImplicitStep` at `θ = 1 / 2`. -/
theorem isCrankNicolsonStep_iff_twoLevel (M A : V →L[ℝ] V) (τ : ℝ) (F u_curr u_next : V) :
    IsCrankNicolsonStep M A τ F u_curr u_next ↔
      IsTwoLevelImplicitStep M A τ (1 / 2) F u_curr u_next := by
  rw [isCrankNicolsonStep_iff, isTwoLevelImplicitStep_iff, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring]

/-- Second-order Backward Differentiation Formula (`BDF2`) three-level family (`μ = 3 / 2`):
`M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +`
`A ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) = F`. -/
def IsBdf2FamilyStep (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
    A ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) = F

theorem isBdf2FamilyStep_def (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsBdf2FamilyStep M A τ σ F u_prev u_curr u_next =
      (M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
        A ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) = F) := by rfl

@[simp, grind =]
theorem isBdf2FamilyStep_iff (M A : V →L[ℝ] V) (τ σ : ℝ) (F u_prev u_curr u_next : V) :
    IsBdf2FamilyStep M A τ σ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
        A ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) = F := by rfl

/-- At `μ = 3 / 2`, `IsThreeLevelImplicitStep` specializes to `IsBdf2FamilyStep`. -/
theorem isThreeLevelImplicitStep_threeHalves_iff (M A : V →L[ℝ] V) (τ σ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ (3 / 2) σ F u_prev u_curr u_next ↔
      IsBdf2FamilyStep M A τ σ F u_prev u_curr u_next := by
  rw [isThreeLevelImplicitStep_iff, isBdf2FamilyStep_iff]
  suffices h : M ((3 / 2 : ℝ) • ((1 / τ) • (u_next - u_curr)) +
      (1 - 3 / 2 : ℝ) • ((1 / τ) • (u_curr - u_prev))) +
      A ((σ + 3 / 2 - 1 / 2) • u_next - (2 * σ + 3 / 2 - 3 / 2) • u_curr + σ • u_prev) =
      M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) +
        A ((σ + 1) • u_next - (2 * σ) • u_curr + σ • u_prev) by rw [h]
  refine ext_inner_left ℝ fun w ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

@[simp, grind =]
theorem implicitThreeLevelS_threeHalves (M A : V →L[ℝ] V) (τ σ : ℝ) :
    implicitThreeLevelS M A τ (3 / 2) σ = (1 / τ) • M + (σ + 1 / 4) • A := by
  rw [implicitThreeLevelS_def, show (1 / τ) * ((3 / 2 : ℝ) - 1 / 2) = 1 / τ by ring,
    show σ + ((3 / 2 : ℝ) - 1) / 2 = σ + 1 / 4 by ring]

/-- Second-order Backward Differentiation Formula (`Im2-BDF` / `BDF2`, `(μ, σ) = (3 / 2, 0)`):
`M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A u_next = F`. -/
def IsBdf2Step (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) : Prop :=
  M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A u_next = F

theorem isBdf2Step_def (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsBdf2Step M A τ F u_prev u_curr u_next =
      (M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A u_next = F) := by rfl

@[simp, grind =]
theorem isBdf2Step_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsBdf2Step M A τ F u_prev u_curr u_next ↔
      M ((1 / (2 * τ)) • ((3 : ℝ) • u_next - (4 : ℝ) • u_curr + u_prev)) + A u_next = F := by rfl

/-- At `σ = 0`, `IsBdf2FamilyStep` specializes to `IsBdf2Step`. -/
theorem isBdf2FamilyStep_zero_iff (M A : V →L[ℝ] V) (τ : ℝ) (F u_prev u_curr u_next : V) :
    IsBdf2FamilyStep M A τ 0 F u_prev u_curr u_next ↔ IsBdf2Step M A τ F u_prev u_curr u_next := by
  simp [isBdf2FamilyStep_iff, isBdf2Step_iff]

/-- At `(μ, σ) = (3 / 2, 0)`, `IsThreeLevelImplicitStep` specializes to `IsBdf2Step`. -/
theorem isThreeLevelImplicitStep_threeHalves_zero_iff (M A : V →L[ℝ] V) (τ : ℝ)
    (F u_prev u_curr u_next : V) :
    IsThreeLevelImplicitStep M A τ (3 / 2) 0 F u_prev u_curr u_next ↔
      IsBdf2Step M A τ F u_prev u_curr u_next :=
  (isThreeLevelImplicitStep_threeHalves_iff M A τ 0 F u_prev u_curr u_next).trans
    (isBdf2FamilyStep_zero_iff M A τ F u_prev u_curr u_next)

end ThreeLevelDefsAndEquivalences

/-! ### 5. Three-Level Solvability and Unconditional Stability Theorems -/

section ThreeLevelStability
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Unique solvability of each step of the three-level implicit `(μ, σ)`-scheme whenever `0 < τ`,
`M` is strictly positive, `0 ≤ A`, `1 / 2 ≤ μ`, and `(1 - μ) / 2 ≤ σ`. -/
theorem existsUnique_threeLevelImplicitStep {M A : V →L[ℝ] V} {τ μ σ : ℝ}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hμ : 1 / 2 ≤ μ) (hσ : (1 - μ) / 2 ≤ σ) (F u_prev u_curr : V) :
    ∃! u_next : V, IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next := by
  have hL : IsStrictlyPositive ((μ / τ) • M + (σ + μ - 1 / 2) • A) :=
    isStrictlyPositive_add_of_nonneg (hM.smul (div_pos (by linarith) hτ))
      (smul_nonneg (by linarith) hA)
  simp_rw [isThreeLevelImplicitStep_iff_linear_eq M A τ μ σ F u_prev u_curr]
  exact existsUnique_apply_eq_of_isUnit hL.isUnit _

/-- Exact quadratic energy identity for `IsThreeLevelImplicitStep` when `M` and `A` are
self-adjoint. -/
theorem three_level_implicit_energy_identity
    {M A : V →L[ℝ] V} {τ μ σ : ℝ} {F u_prev u_curr u_next : V}
    (hMsa : IsSelfAdjoint M) (hAsa : IsSelfAdjoint A)
    (hstep : IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next) :
    (1 / 2) * ⟪u_next - u_prev, ((1 / τ) • M + (μ - 1 / 2) • A) (u_next - u_prev)⟫_ℝ +
      (⟪u_next - u_curr, implicitThreeLevelS M A τ μ σ (u_next - u_curr)⟫_ℝ +
        (1 / 4) * ⟪u_next + u_curr, A (u_next + u_curr)⟫_ℝ) -
      (⟪u_curr - u_prev, implicitThreeLevelS M A τ μ σ (u_curr - u_prev)⟫_ℝ +
        (1 / 4) * ⟪u_curr + u_prev, A (u_curr + u_prev)⟫_ℝ) =
      ⟪F, u_next - u_prev⟫_ℝ := by
  set w_next : V := u_next - u_curr
  set w_curr : V := u_curr - u_prev
  have hw_sum : w_next + w_curr = u_next - u_prev := by dsimp only [w_next, w_curr]; abel
  have hSsa : IsSelfAdjoint (implicitThreeLevelS M A τ μ σ) := by
    rw [implicitThreeLevelS_def]
    exact (isSelfAdjoint_smul_real hMsa _).add (isSelfAdjoint_smul_real hAsa _)
  have hF_decomp : F =
      (1 / 2 : ℝ) • (((1 / τ) • M + (μ - 1 / 2) • A) (w_next + w_curr)) +
        implicitThreeLevelS M A τ μ σ (w_next - w_curr) +
        (1 / 4 : ℝ) • A ((u_next + u_curr) + (u_curr + u_prev)) := by
    rw [← hstep]; refine ext_inner_left ℝ fun z ↦ ?_; dsimp only [w_next, w_curr]
    simp only [implicitThreeLevelS_apply, _root_.add_apply, _root_.smul_apply, map_add, map_sub,
      map_smul, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have hpol_S := inner_add_apply_sub_right_of_isSelfAdjoint hSsa w_next w_curr
  have hsum_diff : (u_next + u_curr) - (u_curr + u_prev) = w_next + w_curr := by
    dsimp only [w_next, w_curr]; abel
  have hpol_A : ⟪w_next + w_curr, A ((u_next + u_curr) + (u_curr + u_prev))⟫_ℝ =
      ⟪u_next + u_curr, A (u_next + u_curr)⟫_ℝ - ⟪u_curr + u_prev, A (u_curr + u_prev)⟫_ℝ := by
    rw [← hsum_diff]; exact inner_apply_add_sub_of_isSelfAdjoint hAsa _ _
  calc (1 / 2) * ⟪u_next - u_prev, ((1 / τ) • M + (μ - 1 / 2) • A) (u_next - u_prev)⟫_ℝ +
        (⟪w_next, implicitThreeLevelS M A τ μ σ w_next⟫_ℝ +
          (1 / 4) * ⟪u_next + u_curr, A (u_next + u_curr)⟫_ℝ) -
        (⟪w_curr, implicitThreeLevelS M A τ μ σ w_curr⟫_ℝ +
          (1 / 4) * ⟪u_curr + u_prev, A (u_curr + u_prev)⟫_ℝ)
      = (1 / 2) * ⟪w_next + w_curr, ((1 / τ) • M + (μ - 1 / 2) • A) (w_next + w_curr)⟫_ℝ +
          ⟪w_next + w_curr, implicitThreeLevelS M A τ μ σ (w_next - w_curr)⟫_ℝ +
          (1 / 4) * ⟪w_next + w_curr, A ((u_next + u_curr) + (u_curr + u_prev))⟫_ℝ := by
        rw [← hw_sum, hpol_S, hpol_A]; ring
    _ = ⟪w_next + w_curr, F⟫_ℝ := by
        conv_rhs => rw [hF_decomp]
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    _ = ⟪F, u_next - u_prev⟫_ℝ := by rw [hw_sum, real_inner_comm]

/-- Unconditional energy stability of the three-level coupled implicit `(μ, σ)`-scheme for
`0 < τ`, `IsStrictlyPositive M`, `0 ≤ A`, `1 / 2 ≤ μ`, and `(1 - μ) / 2 ≤ σ`. -/
theorem three_level_implicit_stability
    {M A : V →L[ℝ] V} {τ μ σ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hμ : 1 / 2 ≤ μ) (hσ : (1 - μ) / 2 ≤ σ)
    (hstep : IsThreeLevelImplicitStep M A τ μ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm (implicitThreeLevelS M A τ μ σ) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm (implicitThreeLevelS M A τ μ σ) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hMpos : M.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hM.nonneg
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hS0 : 0 ≤ implicitThreeLevelS M A τ μ σ :=
    implicitThreeLevelS_nonneg hτ hM.nonneg hA hμ hσ
  have hid := three_level_implicit_energy_identity hMpos.isSelfAdjoint hApos.isSelfAdjoint hstep
  have hlead : (1 / 2) * ⟪u_next - u_prev,
        ((1 / τ) • M + (μ - 1 / 2) • A) (u_next - u_prev)⟫_ℝ =
      (1 / (2 * τ)) * opSeminorm M (u_next - u_prev) ^ 2 +
        ((1 / 2) * (μ - 1 / 2)) * ⟪u_next - u_prev, A (u_next - u_prev)⟫_ℝ := by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, opSeminorm_sq_of_nonneg hM.nonneg]; ring
  have hdiss : 0 ≤ ((1 / 2) * (μ - 1 / 2)) * ⟪u_next - u_prev, A (u_next - u_prev)⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hμ))
      (hApos.inner_nonneg_right (u_next - u_prev))
  have hcauchy := inner_le_eps_opSeminorm_sq_add_dual hM (by positivity : 0 < 1 / (2 * τ))
    F (u_next - u_prev)
  have hdual_coeff : 1 / (4 * (1 / (2 * τ))) = τ / 2 := by have := hτ.ne'; field_simp; ring
  rw [hdual_coeff] at hcauchy
  rw [hlead, ← opSeminorm_sq_of_nonneg hS0 (u_next - u_curr),
    ← opSeminorm_sq_of_nonneg hS0 (u_curr - u_prev),
    ← opSeminorm_sq_of_nonneg hA (u_next + u_curr),
    ← opSeminorm_sq_of_nonneg hA (u_curr + u_prev)] at hid
  linarith

/-- Iterated `N`-step telescoping stability bound for `IsThreeLevelImplicitStep`. -/
theorem three_level_implicit_stability_steps {M A : V →L[ℝ] V} {τ μ σ : ℝ} {F : V} {u : ℕ → V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hμ : 1 / 2 ≤ μ) (hσ : (1 - μ) / 2 ≤ σ) (N : ℕ)
    (hsteps : ∀ k < N, IsThreeLevelImplicitStep M A τ μ σ F (u k) (u (k + 1)) (u (k + 2))) :
    (1 / 4) * opSeminorm A (u (N + 1) + u N) ^ 2 +
        opSeminorm (implicitThreeLevelS M A τ μ σ) (u (N + 1) - u N) ^ 2 ≤
      (1 / 4) * opSeminorm A (u 1 + u 0) ^ 2 +
        opSeminorm (implicitThreeLevelS M A τ μ σ) (u 1 - u 0) ^ 2 +
        (N * τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
    have hlast := three_level_implicit_stability hτ hM hA hμ hσ (hsteps n (Nat.lt_succ_self n))
    push_cast; linarith

/-- Unique step solvability of Vabishchevich's two-weight three-level scheme whenever `0 < τ`,
`M` is strictly positive, `0 ≤ A`, `σ₂ ≤ σ₁`, and `1 / 2 ≤ σ₁ + σ₂`. -/
theorem existsUnique_vabishchevichThreeLevelStep {M A : V →L[ℝ] V} {τ σ₁ σ₂ : ℝ}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hσ_order : σ₂ ≤ σ₁) (hσ_sum : 1 / 2 ≤ σ₁ + σ₂) (F u_prev u_curr : V) :
    ∃! u_next : V, IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next := by
  have hL : IsStrictlyPositive ((1 / (2 * τ)) • M + σ₁ • A) :=
    isStrictlyPositive_add_of_nonneg (hM.smul (by positivity)) (smul_nonneg (by linarith) hA)
  have heq (u_next : V) :
      IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next ↔
        ((1 / (2 * τ)) • M + σ₁ • A) u_next =
          F + (1 / (2 * τ)) • M u_prev - A ((1 - σ₁ - σ₂) • u_curr + σ₂ • u_prev) := by
    rw [isVabishchevichThreeLevelStep_iff]
    constructor <;> intro h <;> refine ext_inner_left ℝ fun w ↦ ?_ <;>
      have hw := congrArg (fun z : V ↦ ⟪w, z⟫_ℝ) h <;>
      simp only [_root_.add_apply, _root_.smul_apply, map_add, map_sub, map_smul,
        inner_add_right, inner_sub_right, real_inner_smul_right] at hw ⊢ <;>
      linarith
  simp_rw [heq]; exact existsUnique_apply_eq_of_isUnit hL.isUnit _

/-- Unconditional energy stability of Vabishchevich's two-weight three-level scheme for
`0 < τ`, strictly positive `M`, `0 ≤ A`, `σ₂ ≤ σ₁`, and `1 / 2 ≤ σ₁ + σ₂`. -/
theorem vabishchevich_three_level_stability
    {M A : V →L[ℝ] V} {τ σ₁ σ₂ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hσ_order : σ₂ ≤ σ₁) (hσ_sum : 1 / 2 ≤ σ₁ + σ₂)
    (hstep : IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hS0 : 0 ≤ vabishchevichThreeLevelS A σ₁ σ₂ := vabishchevichThreeLevelS_nonneg hA hσ_sum
  set w_next : V := u_next - u_curr
  set w_curr : V := u_curr - u_prev
  have hF_decomp : F =
      (1 / (2 * τ)) • M (w_next + w_curr) + ((σ₁ - σ₂) / 2) • A (w_next + w_curr) +
        vabishchevichThreeLevelS A σ₁ σ₂ (w_next - w_curr) +
        (1 / 4 : ℝ) • A ((u_next + u_curr) + (u_curr + u_prev)) := by
    rw [← hstep]; refine ext_inner_left ℝ fun z ↦ ?_; dsimp only [w_next, w_curr]
    simp only [vabishchevichThreeLevelS_apply, map_add, map_sub, map_smul, inner_add_right,
      inner_sub_right, real_inner_smul_right]; ring
  have hSsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hpol_S : ⟪w_next + w_curr, vabishchevichThreeLevelS A σ₁ σ₂ (w_next - w_curr)⟫_ℝ =
      opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) w_next ^ 2 -
        opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) w_curr ^ 2 := by
    rw [inner_add_apply_sub_right_of_isSelfAdjoint hSsa w_next w_curr,
      opSeminorm_sq_of_nonneg hS0 w_next, opSeminorm_sq_of_nonneg hS0 w_curr]
  have hsum_diff : (u_next + u_curr) - (u_curr + u_prev) = w_next + w_curr := by
    dsimp only [w_next, w_curr]; abel
  have hpol_A : ⟪w_next + w_curr, A ((u_next + u_curr) + (u_curr + u_prev))⟫_ℝ =
      opSeminorm A (u_next + u_curr) ^ 2 - opSeminorm A (u_curr + u_prev) ^ 2 := by
    rw [← hsum_diff, inner_apply_add_sub_of_isSelfAdjoint hApos.isSelfAdjoint,
      opSeminorm_sq_of_nonneg hA, opSeminorm_sq_of_nonneg hA]
  have hid : ⟪F, w_next + w_curr⟫_ℝ =
      (1 / (2 * τ)) * opSeminorm M (w_next + w_curr) ^ 2 +
        ((σ₁ - σ₂) / 2) * ⟪w_next + w_curr, A (w_next + w_curr)⟫_ℝ +
        (opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) w_next ^ 2 -
          opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) w_curr ^ 2) +
        (1 / 4) * (opSeminorm A (u_next + u_curr) ^ 2 - opSeminorm A (u_curr + u_prev) ^ 2) := by
    rw [real_inner_comm]
    conv_lhs => rw [hF_decomp]
    rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, opSeminorm_sq_of_nonneg hM.nonneg,
      hpol_S, hpol_A]
  have hdiss : 0 ≤ ((σ₁ - σ₂) / 2) * ⟪w_next + w_curr, A (w_next + w_curr)⟫_ℝ :=
    mul_nonneg (by linarith) (hApos.inner_nonneg_right (w_next + w_curr))
  have hcauchy := inner_le_eps_opSeminorm_sq_add_dual hM (by positivity : 0 < 1 / (2 * τ))
    F (w_next + w_curr)
  have hdual_coeff : 1 / (4 * (1 / (2 * τ))) = τ / 2 := by have := hτ.ne'; field_simp; ring
  rw [hdual_coeff] at hcauchy
  linarith

/-- Strict-weight corollary of `vabishchevich_three_level_stability` (`1 / 2 < σ₁ + σ₂`). -/
theorem vabishchevich_three_level_stability_of_lt
    {M A : V →L[ℝ] V} {τ σ₁ σ₂ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hσ_order : σ₂ ≤ σ₁) (hσ_sum : 1 / 2 < σ₁ + σ₂)
    (hstep : IsVabishchevichThreeLevelStep M A τ σ₁ σ₂ F u_prev u_curr u_next) :
    0 < (2 * (σ₁ + σ₂) - 1) / 4 ∧
      (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
          opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) (u_next - u_curr) ^ 2 ≤
        (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
          opSeminorm (vabishchevichThreeLevelS A σ₁ σ₂) (u_curr - u_prev) ^ 2 +
          (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 :=
  ⟨by linarith, vabishchevich_three_level_stability hτ hM hA hσ_order hσ_sum.le hstep⟩

/-- Unconditional stability of the Symmetric three-level family (`μ = 1 / 2`, `1 / 4 ≤ σ`),
derived directly from `three_level_implicit_stability`. -/
theorem symmetric_three_level_stability {M A : V →L[ℝ] V} {τ σ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hσ : 1 / 4 ≤ σ)
    (hstep : IsSymmetricThreeLevelStep M A τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((σ - 1 / 4) • A) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm ((σ - 1 / 4) • A) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [implicitThreeLevelS_half] using three_level_implicit_stability hτ hM hA
    (le_refl (1 / 2 : ℝ)) (by linarith)
    ((isThreeLevelImplicitStep_half_iff M A τ σ F u_prev u_curr u_next).mpr hstep)

/-- Unconditional stability of the Crank–Nicolson family (`μ = 1`, `0 ≤ σ`), derived directly from
`three_level_implicit_stability`. -/
theorem crank_nicolson_family_stability {M A : V →L[ℝ] V} {τ σ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hσ : 0 ≤ σ)
    (hstep : IsCrankNicolsonFamilyStep M A τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M + σ • A) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M + σ • A) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [implicitThreeLevelS_one] using three_level_implicit_stability hτ hM hA
    (by norm_num) (by linarith)
    ((isThreeLevelImplicitStep_one_iff M A τ σ F u_prev u_curr u_next).mpr hstep)

/-- Unconditional three-level energy stability of `Im2-CN` (`(μ, σ) = (1, 0)`), derived directly
from `three_level_implicit_stability`. -/
theorem crank_nicolson_three_level_stability {M A : V →L[ℝ] V} {τ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hstep : IsCrankNicolsonStep M A τ F u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / (2 * τ)) • M) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [zero_smul, add_zero] using crank_nicolson_family_stability hτ hM hA le_rfl
    ((isCrankNicolsonFamilyStep_zero_iff M A τ F u_prev u_curr u_next).mpr hstep)

/-- Unconditional stability of the `BDF2` family (`μ = 3 / 2`, `-1 / 4 ≤ σ`), derived directly
from `three_level_implicit_stability`. -/
theorem bdf2_family_stability {M A : V →L[ℝ] V} {τ σ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A) (hσ : -1 / 4 ≤ σ)
    (hstep : IsBdf2FamilyStep M A τ σ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / τ) • M + (σ + 1 / 4) • A) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / τ) • M + (σ + 1 / 4) • A) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [implicitThreeLevelS_threeHalves] using three_level_implicit_stability hτ hM hA
    (by norm_num) (by linarith)
    ((isThreeLevelImplicitStep_threeHalves_iff M A τ σ F u_prev u_curr u_next).mpr hstep)

/-- Unconditional energy stability of `Im2-BDF` (`BDF2`, `(μ, σ) = (3 / 2, 0)`), derived directly
from `three_level_implicit_stability`. -/
theorem bdf2_stability {M A : V →L[ℝ] V} {τ : ℝ} {F u_prev u_curr u_next : V}
    (hτ : 0 < τ) (hM : IsStrictlyPositive M) (hA : 0 ≤ A)
    (hstep : IsBdf2Step M A τ F u_prev u_curr u_next) :
    (1 / 4) * opSeminorm A (u_next + u_curr) ^ 2 +
        opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A) (u_next - u_curr) ^ 2 ≤
      (1 / 4) * opSeminorm A (u_curr + u_prev) ^ 2 +
        opSeminorm ((1 / τ) • M + (1 / 4 : ℝ) • A) (u_curr - u_prev) ^ 2 +
        (τ / 2) * opSeminorm (Ring.inverse M) F ^ 2 := by
  simpa only [zero_add] using bdf2_family_stability hτ hM hA (by norm_num)
    ((isBdf2FamilyStep_zero_iff M A τ F u_prev u_curr u_next).mpr hstep)

end ThreeLevelStability

end Papers.arxiv_2404_16576
