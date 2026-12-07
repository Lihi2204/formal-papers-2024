module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323v3, https://arxiv.org/abs/2404.09323v3. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_09323.WeightedSVD
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Linear PDE Data Assimilation Schemes, Mass Matrix, and Snapshot Bridge

Formalization of Section 3 and the finite-element/mass-matrix foundations of Section 4.2.1 of
Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323v3`), on
`TauCeti.W1p volume Ω 2` (`H^1(Ω)`), `TauCeti.w1p0Submodule volume Ω 2` (`H^1_0(Ω)`), and
`DomainL2 Ω` (`L^2(Ω)`).

## Main declarations

* `Papers.arxiv_2404_09323.LinearPDE.DomainL2`, `poincare_h1_one`, `poincare_w1p0_ball`,
  `poincare_w1p0_ball_sharp`, `linearIndependent_value_basis`, `l2MassMatrix`,
  `l2MassMatrix_apply_eq_setIntegral`, `posDef_l2MassMatrix`, `feExpand`, `feCoords`,
  `inner_value_feExpand_eq`, `norm_value_feExpand_eq`, `norm_value_sub_feExpand_eq`.
* `Papers.arxiv_2404_09323.LinearPDE.discreteGeneralAssimilationCost`,
  `discreteAssimilationCost`, `IsLinearForwardTrajectory`, `garding_coercive_flip`,
  `IsLinearAdjointTrajectory`, `discreteLinearGrad`, `discreteLinearGrad_sub_eq`,
  `norm_discreteLinearGrad_sub_eq`.
* `Papers.arxiv_2404_09323.LinearPDE.scaledSnapshotMatrix`,
  `sq_hilbertSchmidtNorm_scaledSnapshotMatrix`, `sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub`.
* Abstract Hilbert backward-Euler forward/adjoint engines (`AbsFwd`, `AbsAdj`,
  `abstract_adjoint_weak_sub`, `abstract_pre_gronwall`, `abstract_spacetime_gronwall`,
  `abstract_existsUnique_forward`, `abstract_existsUnique_adjoint`,
  `abstract_forward_step1_ne_zero`).

## Source correspondence

From `sn-article.tex`: eq. (20) (`discreteGeneralAssimilationCost`, `discreteAssimilationCost`);
eqs. (21) and (22) (`IsLinearForwardTrajectory`); eqs. (23) and (79) (`IsLinearAdjointTrajectory`);
eq. (24) (`discreteLinearGrad`, `discreteLinearGrad_sub_eq`, `norm_discreteLinearGrad_sub_eq`);
Section 4.2 & 4.2.1 Remarks (`poincare_h1_one`, `poincare_w1p0_ball`, `poincare_w1p0_ball_sharp`,
`garding_coercive_flip`, `l2MassMatrix`, `l2MassMatrix_apply_eq_setIntegral`, `posDef_l2MassMatrix`,
`sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub`).

## Formalization notes: None.
-/

public section
noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.LinearPDE

/-- The Hilbert space `L^2(Ω)` on an open domain `Ω ⊆ ℝ^d` with restricted Lebesgue measure. -/
abbrev DomainL2 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

section AbstractEngines

private lemma fin_sum_sub_succ {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (a j.castSucc - a j.succ) = a 0 - a (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; have hih := ih (fun k ↦ a k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hih; rw [hih, Fin.succ_last]; ring

private lemma existsUnique_posDef_bilin_dual {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hB : ∀ w : W, w ≠ 0 → 0 < B w w) (ℓ : W →ₗ[ℝ] ℝ) : ∃! w : W, ∀ v : W, B w v = ℓ v := by
  let e : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W := (Module.finBasis ℝ W).toDualEquiv.symm
  have hB_inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hw0
    have hpos := hB w hw0; rw [LinearMap.mem_ker] at hw; rw [hw, LinearMap.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  have hL_surj : Function.Surjective (e.toLinearMap.comp B) :=
    LinearMap.injective_iff_surjective.mp (e.injective.comp hB_inj)
  have hB_bij : Function.Bijective B :=
    ⟨hB_inj, fun ψ ↦ let ⟨w, hw⟩ := hL_surj (e ψ); ⟨w, e.injective hw⟩⟩
  obtain ⟨w, hw, huniq⟩ := hB_bij.existsUnique ℓ
  exact ⟨w, fun v ↦ congrArg (fun φ : W →ₗ[ℝ] ℝ ↦ φ v) hw,
    fun w' hw' ↦ huniq w' (LinearMap.ext hw')⟩

section AbstractHilbert
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_self_eq_half_sq (a b : H) :
    2 * ⟪a - b, a⟫_ℝ = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have hns : ‖b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
    conv_lhs => rw [show b = a - (a - b) by abel]
    simpa only [sq] using norm_sub_sq_real a (a - b)
  rw [real_inner_comm] at hns; linarith

private lemma gram_inner_sum_eq {m : ℕ} {ψ : Fin m → H} {hM : (gramMatrix ψ).PosDef}
    (c c' : Fin m → ℝ) : ⟪∑ i : Fin m, c i • ψ i, ∑ j : Fin m, c' j • ψ j⟫_ℝ =
      ⟪WeightedEuclidean.ofVec (hM := hM) c, WeightedEuclidean.ofVec (hM := hM) c'⟫_ℝ := by
  rw [WeightedEuclidean.inner_def, sum_inner]
  dsimp only [WeightedEuclidean.toVec_ofVec, dotProduct, Matrix.mulVec]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, gramMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Abstract backward-Euler forward trajectory predicate over a Hilbert space `H` and subspace
`V_h ≤ V` linked by `val : V →ₗ[ℝ] H`. -/
@[expose]
def AbsFwd {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H) (τ : ℝ) (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (f : Fin n → V_h →ₗ[ℝ] ℝ) (u₀ : V_h) (u : Fin (n + 1) → V_h) : Prop :=
  u 0 = u₀ ∧ ∀ (j : Fin n) (v : V_h),
    ⟪val (u j.succ : V) - val (u j.castSucc : V), val (v : V)⟫_ℝ / τ + A (u j.succ : V) (v : V) =
      f j v

/-- Abstract backward-Euler adjoint trajectory predicate over a Hilbert space `H` and subspace
`V_h ≤ V` linked by `val : V →ₗ[ℝ] H`. -/
@[expose]
def AbsAdj {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H) (τ : ℝ)
    (AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (uHat : Fin n → H) (uFwd : Fin n → V_h)
    (uStar : Fin (n + 1) → V_h) : Prop :=
  uStar (Fin.last n) = 0 ∧ ∀ (j : Fin n) (v : V_h),
    -⟪val (uStar j.succ : V) - val (uStar j.castSucc : V), val (v : V)⟫_ℝ / τ +
      AStar (uStar j.castSucc : V) (v : V) = ⟪uHat j - val (uFwd j : V), val (v : V)⟫_ℝ

/-- Abstract weak adjoint error equation obtained by subtracting two `AbsAdj` trajectories. -/
theorem abstract_adjoint_weak_sub {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ : ℝ} {AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {uHat : Fin n → H}
    {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : AbsAdj val τ AStar uHat uFwd uStar)
    (huStarR : AbsAdj val τ AStar uHat uFwdR uStarR) :
    uStarR (Fin.last n) - uStar (Fin.last n) = 0 ∧ ∀ (j : Fin n) (v : V_h),
      -⟪val ((uStarR j.succ - uStar j.succ : V_h) : V) -
          val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V), val (v : V)⟫_ℝ / τ +
        AStar ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) (v : V) =
        ⟪val (uFwd j : V) - val (uFwdR j : V), val (v : V)⟫_ℝ := by
  refine ⟨by rw [huStarR.1, huStar.1, sub_zero], fun j v ↦ ?_⟩
  have hsub := congrArg₂ (· - ·) (huStarR.2 j v) (huStar.2 j v)
  simp only [Submodule.coe_sub, map_sub, LinearMap.sub_apply]
  have hvec : (val (uStarR j.succ : V) - val (uStar j.succ : V)) -
      (val (uStarR j.castSucc : V) - val (uStar j.castSucc : V)) =
      (val (uStarR j.succ : V) - val (uStarR j.castSucc : V)) -
      (val (uStar j.succ : V) - val (uStar j.castSucc : V)) := by abel
  have hrhs : (uHat j - val (uFwdR j : V)) - (uHat j - val (uFwd j : V)) =
      val (uFwd j : V) - val (uFwdR j : V) := by abel
  rw [hvec, inner_sub_left (_ - _) (_ - _), ← hrhs, inner_sub_left (_ - _) (_ - _), ← hsub]; ring

private lemma abstract_single_step_bound {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ C₁ C₂ C_P : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂) {AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖val v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖val v‖ ≤ C_P * ‖v‖)
    {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (hweak_all : ∀ (j : Fin n) (v : V_h),
      -⟪val ((uStarR j.succ - uStar j.succ : V_h) : V) -
          val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V), val (v : V)⟫_ℝ / τ +
        AStar ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) (v : V) =
        ⟪val (uFwd j : V) - val (uFwdR j : V), val (v : V)⟫_ℝ) (j : Fin n) :
    let ej : V_h := uStarR j.castSucc - uStar j.castSucc
    let ej1 : V_h := uStarR j.succ - uStar j.succ
    ‖val (ej : V)‖ ^ 2 - ‖val (ej1 : V)‖ ^ 2 +
      (C₂ * τ * ‖(ej : V)‖ ^ 2 + ‖val (ej : V) - val (ej1 : V)‖ ^ 2) ≤
      2 * C₁ * τ * ‖val (ej : V)‖ ^ 2 +
        (C_P ^ 2 / C₂) * (τ * ‖val (uFwd j : V) - val (uFwdR j : V)‖ ^ 2) := by
  intro ej ej1; have hweak := hweak_all j ej
  have hneg : -⟪val (ej1 : V) - val (ej : V), val (ej : V)⟫_ℝ =
      ⟪val (ej : V) - val (ej1 : V), val (ej : V)⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  change -⟪val (ej1 : V) - val (ej : V), val (ej : V)⟫_ℝ / τ + AStar (ej : V) (ej : V) =
      ⟪val (uFwd j : V) - val (uFwdR j : V), val (ej : V)⟫_ℝ at hweak
  rw [hneg] at hweak
  have hmul : 2 * ⟪val (ej : V) - val (ej1 : V), val (ej : V)⟫_ℝ +
      2 * τ * AStar (ej : V) (ej : V) =
      2 * τ * ⟪val (uFwd j : V) - val (uFwdR j : V), val (ej : V)⟫_ℝ := by
    have hc : 2 * τ * (⟪val (ej : V) - val (ej1 : V), val (ej : V)⟫_ℝ / τ +
        AStar (ej : V) (ej : V)) =
        2 * ⟪val (ej : V) - val (ej1 : V), val (ej : V)⟫_ℝ + 2 * τ * AStar (ej : V) (ej : V) := by
      field_simp [hτ.ne']
    exact hc.symm.trans (congrArg (fun r : ℝ ↦ 2 * τ * r) hweak)
  rw [inner_sub_self_eq_half_sq] at hmul
  have hcoer := mul_le_mul_of_nonneg_left (hCoercive (ej : V) ej.2) (by positivity : 0 ≤ 2 * τ)
  have hcs : ⟪val (uFwd j : V) - val (uFwdR j : V), val (ej : V)⟫_ℝ ≤
      ‖val (uFwd j : V) - val (uFwdR j : V)‖ * (C_P * ‖(ej : V)‖) :=
    (real_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_left (hPoincare (ej : V) ej.2) (norm_nonneg _)
  set dNorm := ‖val (uFwd j : V) - val (uFwdR j : V)‖; set eNorm := ‖(ej : V)‖
  have hyoung : 2 * dNorm * (C_P * eNorm) ≤ C₂ * eNorm ^ 2 + (C_P ^ 2 / C₂) * dNorm ^ 2 := by
    refine sub_nonneg.mp ?_
    convert div_nonneg (sq_nonneg (C₂ * eNorm - C_P * dNorm)) hC₂.le using 1
    field_simp [hC₂.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * τ),
    mul_le_mul_of_nonneg_left hyoung hτ.le]

/-- Abstract summed pre-Grönwall backward-Euler adjoint error inequality. -/
theorem abstract_pre_gronwall {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ C₁ C₂ C_P : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂) {AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖val v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖val v‖ ≤ C_P * ‖v‖) {uHat : Fin n → H}
    {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : AbsAdj val τ AStar uHat uFwd uStar)
    (huStarR : AbsAdj val τ AStar uHat uFwdR uStarR) :
    ‖val ((uStarR 0 - uStar 0 : V_h) : V)‖ ^ 2 +
      C₂ * τ * ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : V)‖ ^ 2 +
      ∑ j : Fin n, ‖val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) -
        val ((uStarR j.succ - uStar j.succ : V_h) : V)‖ ^ 2 ≤
      2 * C₁ * τ * ∑ j : Fin n, ‖val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V)‖ ^ 2 +
        (C_P ^ 2 / C₂) * ∑ j : Fin n, τ * ‖val (uFwd j : V) - val (uFwdR j : V)‖ ^ 2 := by
  have hweak := abstract_adjoint_weak_sub val huStar huStarR
  let a : Fin (n + 1) → ℝ := fun k ↦ ‖val ((uStarR k - uStar k : V_h) : V)‖ ^ 2
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    abstract_single_step_bound val hτ hC₂ hCoercive hPoincare hweak.2 j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htel := fin_sum_sub_succ a
  rw [show a (Fin.last n) = 0 by dsimp only [a]; rw [hweak.1]; simp, sub_zero] at htel
  dsimp only [a] at htel; rw [← Finset.mul_sum]; linarith

/-- Abstract space-time discrete Grönwall stability bound for `AbsAdj`. -/
theorem abstract_spacetime_gronwall {n : ℕ} {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ C₁ C₂ C_P : ℝ} (hτ : 0 < τ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hStep : 0 < 1 - 2 * C₁ * τ) {AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖val v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖val v‖ ≤ C_P * ‖v‖) {uHat : Fin n → H}
    {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : AbsAdj val τ AStar uHat uFwd uStar)
    (huStarR : AbsAdj val τ AStar uHat uFwdR uStarR) :
    let C₃ := 2 * C₁ / (1 - 2 * C₁ * τ)
    let T := (n : ℝ) * τ
    ‖val ((uStarR 0 - uStar 0 : V_h) : V)‖ ^ 2 +
      C₂ * τ * ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : V)‖ ^ 2 +
      ∑ j : Fin n, ‖val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) -
        val ((uStarR j.succ - uStar j.succ : V_h) : V)‖ ^ 2 ≤
      (Real.exp (C₃ * T) * C_P ^ 2 / C₂) *
        ∑ j : Fin n, τ * ‖val (uFwd j : V) - val (uFwdR j : V)‖ ^ 2 := by
  intro C₃ T; have hweak := abstract_adjoint_weak_sub val huStar huStarR
  let α := 2 * C₁ * τ; let lam := 1 + C₃ * τ
  have hC₃_nn : 0 ≤ C₃ := div_nonneg (mul_nonneg zero_le_two hC₁) hStep.le
  have hlam_ge : 1 ≤ lam := by dsimp only [lam]; nlinarith [mul_nonneg hC₃_nn hτ.le]
  have hlam_pos : 0 < lam := by linarith
  have hlam_inv : lam * (1 - α) = 1 := by dsimp only [lam, C₃, α]; field_simp [hStep.ne']; ring
  let a : Fin (n + 1) → ℝ := fun k ↦ ‖val ((uStarR k - uStar k : V_h) : V)‖ ^ 2
  let b : Fin n → ℝ := fun j ↦ C₂ * τ * ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : V)‖ ^ 2 +
    ‖val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) -
      val ((uStarR j.succ - uStar j.succ : V_h) : V)‖ ^ 2
  let g : Fin n → ℝ := fun j ↦ (C_P ^ 2 / C₂) * (τ * ‖val (uFwd j : V) - val (uFwdR j : V)‖ ^ 2)
  have hb_nn (j : Fin n) : 0 ≤ b j := by dsimp only [b]; positivity
  have hg_nn (j : Fin n) : 0 ≤ g j := by dsimp only [g]; positivity
  let w : Fin (n + 1) → ℝ := fun k ↦ lam ^ (k : ℕ) * a k
  have hstep_w (j : Fin n) : (w j.castSucc - w j.succ) + b j ≤ lam ^ n * g j := by
    have hraw := abstract_single_step_bound val hτ hC₂ hCoercive hPoincare hweak.2 j
    change a j.castSucc - a j.succ + b j ≤ α * a j.castSucc + g j at hraw
    have hmul_lam := mul_le_mul_of_nonneg_left
      (by linarith : (1 - α) * a j.castSucc + b j ≤ a j.succ + g j) hlam_pos.le
    have hlam_step : a j.castSucc + lam * b j ≤ lam * a j.succ + lam * g j := by
      rw [show lam * ((1 - α) * a j.castSucc + b j) =
        (lam * (1 - α)) * a j.castSucc + lam * b j by ring, hlam_inv, one_mul] at hmul_lam
      linarith
    have hpow_ge : 1 ≤ lam ^ (j : ℕ) := one_le_pow₀ hlam_ge
    have hb_le : b j ≤ lam ^ (j : ℕ) * (lam * b j) := by
      have : 1 ≤ lam ^ (j : ℕ) * lam := by nlinarith
      nlinarith [hb_nn j]
    have hmul_pow := mul_le_mul_of_nonneg_left hlam_step (by linarith : 0 ≤ lam ^ (j : ℕ))
    have hg_pow : lam ^ (j : ℕ) * (lam * g j) ≤ lam ^ n * g j :=
      (by rw [pow_succ]; ring : lam ^ (j : ℕ) * (lam * g j) = lam ^ ((j : ℕ) + 1) * g j).trans_le <|
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam_ge j.2) (hg_nn j)
    have hw_cast : w j.castSucc = lam ^ (j : ℕ) * a j.castSucc := rfl
    have hw_succ : w j.succ = lam ^ (j : ℕ) * (lam * a j.succ) := by
      dsimp only [w]; rw [Fin.val_succ, pow_succ]; ring
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep_w j
  rw [Finset.sum_add_distrib, fin_sum_sub_succ w, show w 0 = a 0 by simp [w],
    show w (Fin.last n) = 0 by dsimp only [w, a]; rw [hweak.1]; simp, sub_zero,
    ← Finset.mul_sum] at hsum
  have hexp : lam ^ n ≤ Real.exp (C₃ * T) :=
    (pow_le_pow_left₀ hlam_pos.le
      (by dsimp only [lam]; linarith [Real.add_one_le_exp (C₃ * τ)]) n).trans_eq
      ((Real.exp_nat_mul (C₃ * τ) n).symm.trans (by dsimp only [T]; ring_nf))
  have hfinal := hsum.trans
    (mul_le_mul_of_nonneg_right hexp (Finset.sum_nonneg fun j _ ↦ hg_nn j))
  have hsum_b : ∑ j : Fin n, b j =
      C₂ * τ * ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : V)‖ ^ 2 +
      ∑ j : Fin n, ‖val ((uStarR j.castSucc - uStar j.castSucc : V_h) : V) -
        val ((uStarR j.succ - uStar j.succ : V_h) : V)‖ ^ 2 := by
    dsimp only [b]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_g : Real.exp (C₃ * T) * ∑ j : Fin n, g j =
      (Real.exp (C₃ * T) * C_P ^ 2 / C₂) *
        ∑ j : Fin n, τ * ‖val (uFwd j : V) - val (uFwdR j : V)‖ ^ 2 := by
    dsimp only [g]; rw [← Finset.mul_sum]; ring
  rw [hsum_b, hsum_g] at hfinal; dsimp only [a] at hfinal; linarith

private def abstractStepBilin {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H) (τ : ℝ)
    (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w v ↦ ⟪val (w : V), val (v : V)⟫_ℝ / τ + M (w : V) (v : V))
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left,
      LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul_of_tower, map_smul, real_inner_smul_left,
      LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul_of_tower, map_smul, real_inner_smul_right,
      smul_eq_mul]; ring)

private lemma abstractStepBilin_pos {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ C₁ C₂ : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂) (hStep : 0 < 1 - 2 * C₁ * τ)
    {M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ M v v + C₁ * ‖val v‖ ^ 2)
    (w : V_h) (hw : w ≠ 0) : 0 < abstractStepBilin val τ M w w := by
  rw [abstractStepBilin, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]
  have hcoer := hCoercive (w : V) w.2
  have hnorm_pos : 0 < ‖(w : V)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hw))
  have hval_nn : 0 ≤ ((1 - C₁ * τ) / τ) * ‖val (w : V)‖ ^ 2 :=
    mul_nonneg (div_nonneg (by by_cases hct : 0 ≤ C₁ * τ <;> linarith) hτ.le) (sq_nonneg _)
  have hid : ‖val (w : V)‖ ^ 2 / τ - C₁ * ‖val (w : V)‖ ^ 2 =
      ((1 - C₁ * τ) / τ) * ‖val (w : V)‖ ^ 2 := by field_simp [hτ.ne']
  nlinarith

/-- Unconditional existence and uniqueness of `AbsFwd` on finite-dimensional `V_h`. -/
theorem abstract_existsUnique_forward {n : ℕ} {V_h : Submodule ℝ V}
    [FiniteDimensional ℝ V_h] (val : V →ₗ[ℝ] H) {τ C₁ C₂ : ℝ} (hτ : 0 < τ)
    (hC₂ : 0 < C₂) (hStep : 0 < 1 - 2 * C₁ * τ) {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ A v v + C₁ * ‖val v‖ ^ 2)
    (f : Fin n → V_h →ₗ[ℝ] ℝ) (u₀ : V_h) : ∃! u : Fin (n + 1) → V_h, AbsFwd val τ A f u₀ u := by
  induction n generalizing u₀ with
  | zero =>
    refine ⟨fun _ ↦ u₀, ⟨rfl, fun j ↦ Fin.elim0 j⟩, fun u hu ↦ ?_⟩
    funext i; rw [Fin.eq_zero i, hu.1]
  | succ n ih =>
    let rhs : V_h →ₗ[ℝ] ℝ := f 0 + τ⁻¹ • (innerSL ℝ (val (u₀ : V))).toLinearMap.comp
      (val.comp V_h.subtype)
    obtain ⟨u₁, hu₁, hu₁_uniq⟩ :=
      existsUnique_posDef_bilin_dual (abstractStepBilin_pos val hτ hC₂ hStep hCoercive) rhs
    obtain ⟨uTail, huTail, huTail_uniq⟩ := ih (Fin.tail f) u₁
    have hstep_iff (w : V_h) :
        (∀ v : V_h, ⟪val (w : V) - val (u₀ : V), val (v : V)⟫_ℝ / τ + A (w : V) (v : V) = f 0 v) ↔
          ∀ v : V_h, abstractStepBilin val τ A w v = rhs v :=
      forall_congr' fun _ ↦ by
        simp only [abstractStepBilin, LinearMap.mk₂_apply, rhs, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, Submodule.coe_subtype, smul_eq_mul, inner_sub_left,
          div_eq_inv_mul]; constructor <;> intro h <;> linarith
    refine ⟨Fin.cons u₀ uTail, ⟨rfl, fun j v ↦ ?_⟩, fun u hu ↦ ?_⟩
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ← huTail.1] using
          (hstep_iff u₁).mpr hu₁ v
      · simpa only [Fin.cons_succ, Fin.castSucc_succ, Fin.tail] using huTail.2 k v
    · have hu1_eq : u 1 = u₁ := hu₁_uniq _ <| (hstep_iff (u 1)).mp fun v ↦ by
        simpa only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hu.1] using hu.2 0 v
      have htail_eq : Fin.tail u = uTail := huTail_uniq _ ⟨by simpa [Fin.tail] using hu1_eq,
        fun k v ↦ by simpa only [Fin.tail, Fin.castSucc_succ] using hu.2 k.succ v⟩
      funext i; refine Fin.cases hu.1 (fun k ↦ ?_) i
      simpa only [Fin.cons_succ, Fin.tail] using congrFun htail_eq k

/-- Unconditional existence and uniqueness of `AbsAdj` on finite-dimensional `V_h`. -/
theorem abstract_existsUnique_adjoint {n : ℕ} {V_h : Submodule ℝ V}
    [FiniteDimensional ℝ V_h] (val : V →ₗ[ℝ] H) {τ C₁ C₂ : ℝ} (hτ : 0 < τ)
    (hC₂ : 0 < C₂) (hStep : 0 < 1 - 2 * C₁ * τ) {AStar : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖val v‖ ^ 2)
    (uHat : Fin n → H) (uFwd : Fin n → V_h) :
    ∃! uStar : Fin (n + 1) → V_h, AbsAdj val τ AStar uHat uFwd uStar := by
  induction n with
  | zero =>
    refine ⟨0, ⟨rfl, fun j ↦ Fin.elim0 j⟩, fun uStar huStar ↦ ?_⟩
    funext i; rw [Fin.eq_zero i]; exact huStar.1
  | succ n ih =>
    obtain ⟨uTail, huTail, huTail_uniq⟩ := ih (Fin.tail uHat) (Fin.tail uFwd)
    let rhs : V_h →ₗ[ℝ] ℝ := ((innerSL ℝ (uHat 0 - val (uFwd 0 : V))).toLinearMap +
      τ⁻¹ • (innerSL ℝ (val (uTail 0 : V))).toLinearMap).comp (val.comp V_h.subtype)
    obtain ⟨w₀, hw₀, hw₀_uniq⟩ :=
      existsUnique_posDef_bilin_dual (abstractStepBilin_pos val hτ hC₂ hStep hCoercive) rhs
    have hstep_iff (w : V_h) :
        (∀ v : V_h, -⟪val (uTail 0 : V) - val (w : V), val (v : V)⟫_ℝ / τ +
            AStar (w : V) (v : V) = ⟪uHat 0 - val (uFwd 0 : V), val (v : V)⟫_ℝ) ↔
          ∀ v : V_h, abstractStepBilin val τ AStar w v = rhs v :=
      forall_congr' fun _ ↦ by
        simp only [abstractStepBilin, LinearMap.mk₂_apply, rhs, LinearMap.comp_apply,
          LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, Submodule.coe_subtype, smul_eq_mul, inner_sub_left, neg_sub,
          div_eq_inv_mul]; constructor <;> intro h <;> linarith
    refine ⟨Fin.cons w₀ uTail, ⟨by rw [← Fin.succ_last, Fin.cons_succ, huTail.1],
      fun j v ↦ ?_⟩, fun uStar huStar ↦ ?_⟩
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero] using
          (hstep_iff w₀).mpr hw₀ v
      · simpa only [Fin.cons_succ, Fin.castSucc_succ, Fin.tail] using huTail.2 k v
    · have htail_eq : Fin.tail uStar = uTail := huTail_uniq _
        ⟨by simpa only [Fin.tail, Fin.succ_last] using huStar.1,
          fun k v ↦ by simpa only [Fin.tail, Fin.castSucc_succ] using huStar.2 k.succ v⟩
      have hu1 : uStar 1 = uTail 0 := congrFun htail_eq 0
      have hw0_eq : uStar 0 = w₀ := hw₀_uniq _ <| (hstep_iff (uStar 0)).mp fun v ↦ by
        simpa only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hu1] using huStar.2 0 v
      funext i; refine Fin.cases hw0_eq (fun k ↦ ?_) i
      simpa only [Fin.cons_succ, Fin.tail] using congrFun htail_eq k

/-- Non-vanishing of step 1 for an unforced backward-Euler forward trajectory with
`val (u₀ : V) ≠ 0`. -/
theorem abstract_forward_step1_ne_zero {V_h : Submodule ℝ V} (val : V →ₗ[ℝ] H)
    {τ : ℝ} (hτ : 0 < τ) {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {u₀ : V_h} (hu₀ : val (u₀ : V) ≠ 0)
    {uFwd : Fin 3 → V_h} (huFwd : AbsFwd val τ A 0 u₀ uFwd) : uFwd 1 ≠ 0 := by
  intro hu1; have hstep := huFwd.2 0 u₀
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, huFwd.1, hu1, Submodule.coe_zero, map_zero,
    zero_sub, inner_neg_left, LinearMap.zero_apply, add_zero, Pi.zero_apply,
    real_inner_self_eq_norm_sq, neg_div] at hstep
  have hsq : ‖val (u₀ : V)‖ ^ 2 = 0 := by
    have := congrArg (· * τ) hstep; field_simp [hτ.ne'] at this; linarith
  exact hu₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
end AbstractHilbert

section W1pLinearity
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V_h : Submodule ℝ (W1p volume Ω 2)}

/-- The linear evaluation map `W1p.value : H^1(Ω) →ₗ[ℝ] L^2(Ω)`. -/
@[expose]
def w1pValueLM (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →ₗ[ℝ] DomainL2 Ω where
  toFun := W1p.value
  map_add' u v := by simp only [← W1p.valueL_apply]; exact (W1p.valueL (Omega := Ω)).map_add u v
  map_smul' c u := by
    simp only [← W1p.valueL_apply, RingHom.id_apply]; exact (W1p.valueL (Omega := Ω)).map_smul c u

theorem w1p_value_zero : W1p.value (0 : W1p volume Ω 2) = 0 := (w1pValueLM Ω).map_zero

theorem w1p_value_add (u v : W1p volume Ω 2) :
    W1p.value (u + v) = W1p.value u + W1p.value v := (w1pValueLM Ω).map_add u v

theorem w1p_value_smul (c : ℝ) (u : W1p volume Ω 2) :
    W1p.value (c • u) = c • W1p.value u := (w1pValueLM Ω).map_smul c u

theorem w1p_gradient_smul (c : ℝ) (u : W1p volume Ω 2) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  simp only [← W1p.gradientL_apply]; exact (W1p.gradientL (mu := volume) (Omega := Ω)).map_smul c u

theorem vh_value_sub (u v : V_h) : W1p.value ((u - v : V_h) : W1p volume Ω 2) =
    W1p.value (u : W1p volume Ω 2) - W1p.value (v : W1p volume Ω 2) :=
  (w1pValueLM Ω).map_sub (u : W1p volume Ω 2) (v : W1p volume Ω 2)

theorem vh_value_sum {ι : Type*} (s : Finset ι) (g : ι → V_h) :
    W1p.value ((∑ i ∈ s, g i : V_h) : W1p volume Ω 2) =
      ∑ i ∈ s, W1p.value (g i : W1p volume Ω 2) := map_sum ((w1pValueLM Ω).comp V_h.subtype) g s
end W1pLinearity
end AbstractEngines

/-! ### Section 1: Sobolev Poincaré Inequalities and Finite Element Mass Matrix -/

section MassMatrix
variable {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On `H^1(Ω) = W^{1,2}(Ω)` with the graph norm, `‖W1p.value v‖ ≤ 1 * ‖v‖`. -/
theorem poincare_h1_one (v : W1p volume Ω 2) : ‖W1p.value v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]; exact W1p.norm_value_le v

/-- On `H^1_0(Ω)` over `Ω ⊆ B(c, R)` in `ℝ^{d + 1}` (`0 ≤ R`), `‖v‖_{L^2} ≤ 2 R ‖∇v‖_{L^2}` and
`‖v‖_{L^2} ≤ 2 R ‖v‖_{H^1}`. -/
theorem poincare_w1p0_ball {Ω' : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω' : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.ball c R)
    {v : W1p volume Ω' 2} (hv : v ∈ w1p0Submodule volume Ω' 2) :
    ‖W1p.value v‖ ≤ 2 * R * ‖W1p.gradient v‖ ∧ ‖W1p.value v‖ ≤ 2 * R * ‖v‖ := by
  have hgrad := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hv
  exact ⟨hgrad, hgrad.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le v) (by positivity))⟩

/-- Sharp graph-norm Poincaré inequality on `H^1_0(Ω)` for `Ω ⊆ B(c, R)` in `ℝ^{d + 1}` (`0 < R`):
`‖W1p.value v‖ ≤ (2 * R / √(1 + (2 * R)^2)) * ‖v‖`. -/
theorem poincare_w1p0_ball_sharp {Ω' : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω' : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.ball c R)
    {v : W1p volume Ω' 2} (hv : v ∈ w1p0Submodule volume Ω' 2) :
    ‖W1p.value v‖ ≤ (2 * R / Real.sqrt (1 + (2 * R) ^ 2)) * ‖v‖ := by
  have hgrad := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hv
  have hden : 0 < 1 + (2 * R) ^ 2 := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg v))
  have hsq : ‖W1p.value v‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans_eq (by ring)
  rw [mul_pow, div_pow, Real.sq_sqrt hden.le, div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v]

variable {V_h : Submodule ℝ (W1p volume Ω 2)}

/-- For any `ℝ`-basis `φ` of `V_h ≤ W1p volume Ω 2`, `W1p.value (φ i)` is linearly independent. -/
theorem linearIndependent_value_basis (φ : Module.Basis (Fin m) ℝ V_h) :
    LinearIndependent ℝ (fun i ↦ W1p.value ((φ i : V_h) : W1p volume Ω 2)) :=
  φ.linearIndependent.map' ((w1pValueLM Ω).comp V_h.subtype)
    (LinearMap.ker_eq_bot.mpr fun _ _ huv ↦ Subtype.ext (W1p.ext_value huv))

/-- Finite element `L^2(Ω)` mass matrix `M_{ij} = ⟪φ_i, φ_j⟫_{L^2(Ω)}` of `φ`. -/
@[expose] def l2MassMatrix (φ : Module.Basis (Fin m) ℝ V_h) : Matrix (Fin m) (Fin m) ℝ :=
  gramMatrix (fun i ↦ W1p.value ((φ i : V_h) : W1p volume Ω 2))

theorem l2MassMatrix_def (φ : Module.Basis (Fin m) ℝ V_h) :
    l2MassMatrix φ = gramMatrix (fun i ↦ W1p.value ((φ i : V_h) : W1p volume Ω 2)) := rfl

@[simp, grind =] theorem l2MassMatrix_apply (φ : Module.Basis (Fin m) ℝ V_h) (i j : Fin m) :
    l2MassMatrix φ i j =
      ⟪W1p.value ((φ i : V_h) : W1p volume Ω 2), W1p.value ((φ j : V_h) : W1p volume Ω 2)⟫_ℝ := by
  rw [l2MassMatrix_def, gramMatrix_apply]

/-- Integral formula for the finite element mass matrix: `M_{ij} = ∫_{x ∈ Ω} φ_j(x) φ_i(x)`. -/
theorem l2MassMatrix_apply_eq_setIntegral (φ : Module.Basis (Fin m) ℝ V_h) (i j : Fin m) :
    l2MassMatrix φ i j = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value ((φ j : V_h) : W1p volume Ω 2) x * W1p.value ((φ i : V_h) : W1p volume Ω 2) x := by
  rw [l2MassMatrix_apply, W1p.inner_value_eq_setIntegral]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ mul_comm _ _

/-- The `L^2(Ω)` mass matrix of any finite element basis `φ` is symmetric positive definite. -/
theorem posDef_l2MassMatrix (φ : Module.Basis (Fin m) ℝ V_h) : (l2MassMatrix φ).PosDef := by
  rw [l2MassMatrix_def]; exact posDef_gramMatrix (linearIndependent_value_basis φ)

/-- Finite element expansion `c ↦ ∑ i, c i • φ i` mapping coordinate vectors into `V_h`. -/
@[expose]
def feExpand (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) : V_h := ∑ i : Fin m, c i • φ i

theorem feExpand_def (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) :
    feExpand φ c = ∑ i : Fin m, c i • φ i := rfl

@[simp] theorem feExpand_zero (φ : Module.Basis (Fin m) ℝ V_h) : feExpand φ 0 = 0 := by
  simp [feExpand_def]

@[simp] theorem feExpand_add (φ : Module.Basis (Fin m) ℝ V_h) (c c' : Fin m → ℝ) :
    feExpand φ (c + c') = feExpand φ c + feExpand φ c' := by
  simp [feExpand_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem feExpand_sub (φ : Module.Basis (Fin m) ℝ V_h) (c c' : Fin m → ℝ) :
    feExpand φ (c - c') = feExpand φ c - feExpand φ c' := by
  simp [feExpand_def, sub_smul, Finset.sum_sub_distrib]

@[simp] theorem feExpand_smul (φ : Module.Basis (Fin m) ℝ V_h) (a : ℝ) (c : Fin m → ℝ) :
    feExpand φ (a • c) = a • feExpand φ c := by simp [feExpand_def, smul_smul, Finset.smul_sum]

/-- Coordinate vector representation `v ↦ φ.equivFun v` of `v : V_h` in the basis `φ`. -/
@[expose] def feCoords (φ : Module.Basis (Fin m) ℝ V_h) (v : V_h) : Fin m → ℝ := φ.equivFun v

theorem feCoords_def (φ : Module.Basis (Fin m) ℝ V_h) (v : V_h) : feCoords φ v = φ.equivFun v := rfl

@[simp, grind =] theorem feCoords_apply (φ : Module.Basis (Fin m) ℝ V_h) (v : V_h) (i : Fin m) :
    feCoords φ v i = φ.repr v i := rfl

@[simp] theorem feExpand_feCoords (φ : Module.Basis (Fin m) ℝ V_h) (v : V_h) :
    feExpand φ (feCoords φ v) = v := by rw [feExpand_def, feCoords_def]; exact φ.sum_equivFun v

@[simp] theorem feCoords_feExpand (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) :
    feCoords φ (feExpand φ c) = c := by
  rw [feCoords_def, feExpand_def, ← φ.equivFun_symm_apply]; exact φ.equivFun.apply_symm_apply c

/-- The `L^2(Ω)` inner product of two FE expansions equals their `l2MassMatrix`-weighted inner
product. -/
theorem inner_value_feExpand_eq (φ : Module.Basis (Fin m) ℝ V_h) (c c' : Fin m → ℝ) :
    ⟪W1p.value (feExpand φ c : W1p volume Ω 2), W1p.value (feExpand φ c' : W1p volume Ω 2)⟫_ℝ =
      ⟪WeightedEuclidean.ofVec (hM := posDef_l2MassMatrix φ) c,
        WeightedEuclidean.ofVec (hM := posDef_l2MassMatrix φ) c'⟫_ℝ := by
  have hval (z : Fin m → ℝ) : W1p.value (feExpand φ z : W1p volume Ω 2) =
      ∑ i : Fin m, z i • W1p.value ((φ i : V_h) : W1p volume Ω 2) := by
    rw [feExpand_def, vh_value_sum]
    exact Finset.sum_congr rfl fun i _ ↦ w1p_value_smul (z i) (φ i : W1p volume Ω 2)
  rw [hval c, hval c']
  exact gram_inner_sum_eq (ψ := fun i ↦ W1p.value ((φ i : V_h) : W1p volume Ω 2)) c c'

/-- The `L^2(Ω)` norm of an FE expansion equals the `l2MassMatrix`-weighted norm of its vector. -/
theorem norm_value_feExpand_eq (φ : Module.Basis (Fin m) ℝ V_h) (c : Fin m → ℝ) :
    ‖W1p.value (feExpand φ c : W1p volume Ω 2)‖ =
      ‖WeightedEuclidean.ofVec (hM := posDef_l2MassMatrix φ) c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_value_feExpand_eq]

/-- The `L^2(Ω)` distance between two FE expansions equals the `l2MassMatrix`-weighted norm of
`c - c'`. -/
theorem norm_value_sub_feExpand_eq (φ : Module.Basis (Fin m) ℝ V_h) (c c' : Fin m → ℝ) :
    ‖W1p.value (feExpand φ c : W1p volume Ω 2) - W1p.value (feExpand φ c' : W1p volume Ω 2)‖ =
      ‖WeightedEuclidean.ofVec (hM := posDef_l2MassMatrix φ) (c - c')‖ := by
  rw [← vh_value_sub, ← feExpand_sub, norm_value_feExpand_eq]
end MassMatrix

/-! ### Section 2: Discrete Data Assimilation Cost, Forward & Adjoint Schemes, and Gradient -/

section Schemes

/-- General discrete PDE-constrained data assimilation cost functional
`(1 / 2) * τ * ∑ j, ‖uHat j - obsOp j (u j)‖^2 + (γ / 2) * ‖u₀‖^2`. -/
@[expose] def discreteGeneralAssimilationCost {n : ℕ} {V H_obs U_init : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H_obs] [NormedSpace ℝ H_obs] [SeminormedAddCommGroup U_init]
    (τ γ : ℝ) (obsOp : Fin n → V →L[ℝ] H_obs) (uHat : Fin n → H_obs)
    (u : Fin n → V) (u₀ : U_init) : ℝ :=
  (1 / 2) * τ * ∑ j : Fin n, ‖uHat j - obsOp j (u j)‖ ^ 2 + (γ / 2) * ‖u₀‖ ^ 2

theorem discreteGeneralAssimilationCost_def {n : ℕ} {V H_obs U_init : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H_obs] [NormedSpace ℝ H_obs] [SeminormedAddCommGroup U_init]
    (τ γ : ℝ) (obsOp : Fin n → V →L[ℝ] H_obs) (uHat : Fin n → H_obs)
    (u : Fin n → V) (u₀ : U_init) : discreteGeneralAssimilationCost τ γ obsOp uHat u u₀ =
      (1 / 2) * τ * ∑ j : Fin n, ‖uHat j - obsOp j (u j)‖ ^ 2 + (γ / 2) * ‖u₀‖ ^ 2 := rfl

variable {d n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V_h : Submodule ℝ (W1p volume Ω 2)}

/-- Discrete `L^2(Ω)` data assimilation cost functional with identity observation operator. -/
@[expose]
def discreteAssimilationCost (τ γ : ℝ) (uHat u : Fin n → DomainL2 Ω) (u₀ : DomainL2 Ω) : ℝ :=
  (1 / 2) * τ * ∑ j : Fin n, ‖uHat j - u j‖ ^ 2 + (γ / 2) * ‖u₀‖ ^ 2

theorem discreteAssimilationCost_def (τ γ : ℝ) (uHat u : Fin n → DomainL2 Ω) (u₀ : DomainL2 Ω) :
    discreteAssimilationCost τ γ uHat u u₀ =
      (1 / 2) * τ * ∑ j : Fin n, ‖uHat j - u j‖ ^ 2 + (γ / 2) * ‖u₀‖ ^ 2 := rfl

@[simp] theorem discreteGeneralAssimilationCost_id (τ γ : ℝ)
    (uHat u : Fin n → DomainL2 Ω) (u₀ : DomainL2 Ω) :
    discreteGeneralAssimilationCost τ γ (fun _ ↦ ContinuousLinearMap.id ℝ (DomainL2 Ω)) uHat u u₀ =
      discreteAssimilationCost τ γ uHat u u₀ := rfl

/-- When `0 ≤ τ` and `0 ≤ γ`, the discrete data assimilation cost is nonnegative. -/
theorem discreteAssimilationCost_nonneg {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (uHat u : Fin n → DomainL2 Ω) (u₀ : DomainL2 Ω) :
    0 ≤ discreteAssimilationCost τ γ uHat u u₀ := by
  rw [discreteAssimilationCost_def]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity)

/-- Weak backward-Euler forward finite element trajectory for a linear parabolic PDE (`F = 0`). -/
@[expose]
def IsLinearForwardTrajectory (τ : ℝ) (A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ)
    (f : Fin n → V_h →ₗ[ℝ] ℝ) (u₀ : V_h) (u : Fin (n + 1) → V_h) : Prop :=
  u 0 = u₀ ∧ ∀ (j : Fin n) (v : V_h),
    ⟪W1p.value (u j.succ : W1p volume Ω 2) - W1p.value (u j.castSucc : W1p volume Ω 2),
      W1p.value (v : W1p volume Ω 2)⟫_ℝ / τ + A (u j.succ) v = f j v

@[simp, grind =] theorem isLinearForwardTrajectory_iff (τ : ℝ)
    (A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ)
    (f : Fin n → V_h →ₗ[ℝ] ℝ) (u₀ : V_h) (u : Fin (n + 1) → V_h) :
    IsLinearForwardTrajectory τ A f u₀ u ↔ u 0 = u₀ ∧ ∀ (j : Fin n) (v : V_h),
      ⟪W1p.value (u j.succ : W1p volume Ω 2) - W1p.value (u j.castSucc : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ / τ + A (u j.succ) v = f j v := Iff.rfl

/-- Gårding's coercivity inequality is preserved by the transpose/adjoint form `A.flip`. -/
theorem garding_coercive_flip {A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ} {C₁ C₂ : ℝ}
    (hA : ∀ v : W1p volume Ω 2, C₂ * ‖v‖ ^ 2 ≤ A v v + C₁ * ‖W1p.value v‖ ^ 2)
    (v : W1p volume Ω 2) : C₂ * ‖v‖ ^ 2 ≤ A.flip v v + C₁ * ‖W1p.value v‖ ^ 2 := by
  rw [LinearMap.flip_apply]; exact hA v

/-- Weak backward-Euler adjoint finite element trajectory for a linear PDE (`F = 0`). -/
@[expose]
def IsLinearAdjointTrajectory (τ : ℝ) (AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ)
    (uHat : Fin n → DomainL2 Ω) (uFwd : Fin n → V_h) (uStar : Fin (n + 1) → V_h) : Prop :=
  uStar (Fin.last n) = 0 ∧ ∀ (j : Fin n) (v : V_h),
    -⟪W1p.value (uStar j.succ : W1p volume Ω 2) - W1p.value (uStar j.castSucc : W1p volume Ω 2),
      W1p.value (v : W1p volume Ω 2)⟫_ℝ / τ + AStar (uStar j.castSucc) v =
      ⟪uHat j - W1p.value (uFwd j : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ

@[simp, grind =] theorem isLinearAdjointTrajectory_iff (τ : ℝ)
    (AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ)
    (uHat : Fin n → DomainL2 Ω) (uFwd : Fin n → V_h) (uStar : Fin (n + 1) → V_h) :
    IsLinearAdjointTrajectory τ AStar uHat uFwd uStar ↔
      uStar (Fin.last n) = 0 ∧ ∀ (j : Fin n) (v : V_h),
        -⟪W1p.value (uStar j.succ : W1p volume Ω 2) -
            W1p.value (uStar j.castSucc : W1p volume Ω 2),
          W1p.value (v : W1p volume Ω 2)⟫_ℝ / τ + AStar (uStar j.castSucc) v =
          ⟪uHat j - W1p.value (uFwd j : W1p volume Ω 2),
            W1p.value (v : W1p volume Ω 2)⟫_ℝ := Iff.rfl

/-- Discrete `L^2(Ω)` objective gradient `∇J(u_{0,h}) = -u^{*0}_h + γ u_{0,h}`. -/
@[expose] def discreteLinearGrad (γ : ℝ) (u₀ uStar0 : V_h) : DomainL2 Ω :=
  -W1p.value (uStar0 : W1p volume Ω 2) + γ • W1p.value (u₀ : W1p volume Ω 2)

theorem discreteLinearGrad_def (γ : ℝ) (u₀ uStar0 : V_h) : discreteLinearGrad γ u₀ uStar0 =
    -W1p.value (uStar0 : W1p volume Ω 2) + γ • W1p.value (u₀ : W1p volume Ω 2) := rfl

/-- Gradient error identity: `γ u_{0,h}` cancels, leaving `-(u^{*0}_{h,r} - u^{*0}_h)`. -/
theorem discreteLinearGrad_sub_eq (γ : ℝ) (u₀ uStarR0 uStar0 : V_h) :
    discreteLinearGrad γ u₀ uStarR0 - discreteLinearGrad γ u₀ uStar0 =
      -(W1p.value (uStarR0 : W1p volume Ω 2) - W1p.value (uStar0 : W1p volume Ω 2)) := by
  rw [discreteLinearGrad_def, discreteLinearGrad_def]; abel

/-- The `L^2(Ω)` norm of the gradient error equals `‖W1p.value (uStarR0 - uStar0)‖`. -/
theorem norm_discreteLinearGrad_sub_eq (γ : ℝ) (u₀ uStarR0 uStar0 : V_h) :
    ‖discreteLinearGrad γ u₀ uStarR0 - discreteLinearGrad γ u₀ uStar0‖ =
      ‖W1p.value ((uStarR0 - uStar0 : V_h) : W1p volume Ω 2)‖ := by
  rw [discreteLinearGrad_sub_eq, norm_neg, vh_value_sub]
end Schemes

/-! ### Section 3: Scaled Snapshot Matrix and POD Hilbert–Schmidt Identity -/

section SnapshotMatrix
variable {d m n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V_h : Submodule ℝ (W1p volume Ω 2)}

/-- Scaled snapshot matrix `U = [τ^{1/2} u_h^1, ..., τ^{1/2} u_h^n] ∈ ℝ^{m × n}`. -/
@[expose] def scaledSnapshotMatrix (τ : ℝ) (uVec : Fin n → Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt τ * uVec j i

theorem scaledSnapshotMatrix_def (τ : ℝ) (uVec : Fin n → Fin m → ℝ) :
    scaledSnapshotMatrix τ uVec = Matrix.of fun i j ↦ Real.sqrt τ * uVec j i := rfl

@[simp, grind =] theorem scaledSnapshotMatrix_apply (τ : ℝ) (uVec : Fin n → Fin m → ℝ)
    (i : Fin m) (j : Fin n) : scaledSnapshotMatrix τ uVec i j = Real.sqrt τ * uVec j i := rfl

@[simp] theorem scaledSnapshotMatrix_zero (τ : ℝ) :
    scaledSnapshotMatrix τ (0 : Fin n → Fin m → ℝ) = 0 := by ext i j; simp

@[simp] theorem scaledSnapshotMatrix_add (τ : ℝ) (uVec vVec : Fin n → Fin m → ℝ) :
    scaledSnapshotMatrix τ (uVec + vVec) =
      scaledSnapshotMatrix τ uVec + scaledSnapshotMatrix τ vVec := by ext i j; simp [mul_add]

@[simp] theorem scaledSnapshotMatrix_sub (τ : ℝ) (uVec vVec : Fin n → Fin m → ℝ) :
    scaledSnapshotMatrix τ (uVec - vVec) =
      scaledSnapshotMatrix τ uVec - scaledSnapshotMatrix τ vVec := by ext i j; simp [mul_sub]

/-- The `j`-th column of `scaledSnapshotMatrix τ uVec` is `√τ • uVec j`. -/
theorem transpose_scaledSnapshotMatrix_apply (τ : ℝ) (uVec : Fin n → Fin m → ℝ) (j : Fin n) :
    (scaledSnapshotMatrix τ uVec)ᵀ j = Real.sqrt τ • uVec j := by ext i; simp

/-- For `0 ≤ τ`, `‖weightedMatrixOp _ (scaledSnapshotMatrix τ uVec)‖_HS^2 = ∑ j, τ ‖u_h^j‖_{L^2}^2`.
-/
theorem sq_hilbertSchmidtNorm_scaledSnapshotMatrix {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : Module.Basis (Fin m) ℝ V_h) (uVec : Fin n → Fin m → ℝ) :
    (weightedMatrixOp (posDef_l2MassMatrix φ)
        (scaledSnapshotMatrix τ uVec)).hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin n, τ * ‖W1p.value (feExpand φ (uVec j) : W1p volume Ω 2)‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_weightedMatrixOp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_scaledSnapshotMatrix_apply]
  have hnorm : (Real.sqrt τ • uVec j) ⬝ᵥ l2MassMatrix φ *ᵥ (Real.sqrt τ • uVec j) =
      ‖Real.sqrt τ • WeightedEuclidean.ofVec (hM := posDef_l2MassMatrix φ) (uVec j)‖ ^ 2 := by
    rw [WeightedEuclidean.norm_sq_eq]; rfl
  rw [hnorm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg τ), mul_pow, Real.sq_sqrt hτ,
    ← norm_value_feExpand_eq]

/-- POD compression error identity: for `0 ≤ τ`, the squared `l2MassMatrix`-weighted
Hilbert–Schmidt distance between exact and compressed scaled snapshot matrices equals
`∑ j, τ * ‖u_h^j - u_{h,r}^j‖_{L^2(Ω)}^2`. -/
theorem sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : Module.Basis (Fin m) ℝ V_h) (uVec uApproxVec : Fin n → Fin m → ℝ) :
    (weightedMatrixOp (posDef_l2MassMatrix φ)
        (scaledSnapshotMatrix τ uVec -
          scaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin n, τ * ‖W1p.value (feExpand φ (uVec j) : W1p volume Ω 2) -
        W1p.value (feExpand φ (uApproxVec j) : W1p volume Ω 2)‖ ^ 2 := by
  rw [← scaledSnapshotMatrix_sub, sq_hilbertSchmidtNorm_scaledSnapshotMatrix hτ φ]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, feExpand_sub, vh_value_sub]
end SnapshotMatrix

end Papers.arxiv_2404_09323.LinearPDE
