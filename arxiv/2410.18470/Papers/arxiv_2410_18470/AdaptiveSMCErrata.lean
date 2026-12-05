module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.Examples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Statement Discrepancy Counterexamples for Adaptive Sliding-Mode Control (Theorem 6 and Lemma 6)

This module constructs compiling counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for two compiled statement discrepancies in
`autosam.tex`:

1. **Theorem 6 (, `autosam.tex:648-708`, Eq. `(28)`)**:
   `not_uub_of_adaptiveSMC_without_invariance` refutes the literal printed statement of Theorem 6
   when the safe-ball invariance / large-gain condition (`hsafe` / `hinit`) is omitted: on
   `sim1Config` (`pStar₀ = 0`, `ε = 1/2`), with `k = k_β = 1`, `τ_β = 1000`, `η_v = 20`, `β̄ = 30`,
   `β(0) = 1`, `c(0) = 0`, and `p(0) - c(0) = 0 ∈ safeBall 0 (1/2)`, there exists a smooth,
   collision-free exact Filippov solution satisfying `0 < β(t) ≤ 1` and `‖v*(t)‖_∞ ≤ 8 ≤ η_v`
   for which `‖p(t) - (0 + c(t))‖ = t → ∞`.
2. **Lemma 6 (, `autosam.tex:710-714`, Eq. `(28)`)**:
   - `not_collisionAvoidance_of_adaptiveSMC_without_eq_bound` refutes Lemma 6 for Eq. `(28)` when
     the steady-state gain condition `τ_β β̄² / (2 ϱ) ≤ α` is omitted, even with `c(0) = 0`,
     `β(0) = β̄ = 30`, and `V(0) = 0 ≤ α` for **every** `α > 0` (constructing a global smooth
     Filippov solution escaping `safeBall 0 (1/2)` and approaching beacon `4` within distance
     `< 1/2`).
   - `exists_collision_of_adaptiveSMC_zero_lyap` shows that from the exact same `V(0) = 0` initial
     state (`V(0) ≤ α` for all `α > 0`), a smooth Filippov trajectory on `[0, t_hit]` literally
     collides with beacon `sim1Config.pos 4 = (0, -2)` at `t_hit = 1 + √(log 3)`.

## Main declarations

- `Papers.arxiv_2410_18470.not_uub_of_adaptiveSMC_without_invariance`
- `Papers.arxiv_2410_18470.not_collisionAvoidance_of_adaptiveSMC_without_eq_bound`
- `Papers.arxiv_2410_18470.exists_collision_of_adaptiveSMC_zero_lyap`

## Source correspondence

- `autosam.tex`:
  - Theorem 6 (, `lines 648-708`, Eq. `(28)`):
    `not_uub_of_adaptiveSMC_without_invariance`.
  - Lemma 6 (, `lines 710-714`, Eq. `(28)`):
    `not_collisionAvoidance_of_adaptiveSMC_without_eq_bound`,
    `exists_collision_of_adaptiveSMC_zero_lyap`.

## Formalization notes

- Counterexamples for Theorem 6 (`autosam.tex:648-708`) and Lemma 6 law `(28)`
  (`autosam.tex:710-714`) under standard Lean axioms; see `Papers/arxiv_2410_18470/README.md`,
  `## Formalization Notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_18470

section Helpers

private lemma continuous_finset_sum_mem {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [TopologicalSpace α] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
      have h2 : Continuous fun a ↦ ∑ j ∈ s, f j a :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have h_eq : (fun a ↦ ∑ j ∈ insert i s, f j a) = f i + fun a ↦ ∑ j ∈ s, f j a := by
        ext a
        exact Finset.sum_insert hi
      rw [h_eq]
      exact h1.add h2

private noncomputable def unitX2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def unitY2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma unitX2_apply_0 : unitX2.ofLp 0 = 1 := rfl
private lemma unitX2_apply_1 : unitX2.ofLp 1 = 0 := rfl
private lemma unitY2_apply_0 : unitY2.ofLp 0 = 0 := rfl
private lemma unitY2_apply_1 : unitY2.ofLp 1 = 1 := rfl

private lemma unitX2_norm : ‖unitX2‖ = 1 := by
  have hsq : ‖unitX2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, unitX2]
  nlinarith [norm_nonneg unitX2]

private lemma unitY2_norm : ‖unitY2‖ = 1 := by
  have hsq : ‖unitY2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, unitY2]
  nlinarith [norm_nonneg unitY2]

private lemma ratio_div_sqrt_lt_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a / Real.sqrt (a ^ 2 + 1) < b / Real.sqrt (b ^ 2 + 1) := by
  have hpa : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpb : 0 < Real.sqrt (b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hb0 : 0 ≤ b := ha.trans hab.le
  rw [div_lt_div_iff₀ hpa hpb]
  rw [← sq_lt_sq₀ (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb0 (Real.sqrt_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_lt_sq' (by linarith) hab]

private lemma sum_pair_ratio_pos {u : ℝ} (hu : 0 < u) :
    0 < (u + 1) / Real.sqrt ((u + 1) ^ 2 + 1) + (u - 1) / Real.sqrt ((u - 1) ^ 2 + 1) := by
  by_cases hu1 : 1 ≤ u
  · have h1 : 0 < (u + 1) / Real.sqrt ((u + 1) ^ 2 + 1) := by positivity
    have h2 : 0 ≤ (u - 1) / Real.sqrt ((u - 1) ^ 2 + 1) := by
      exact div_nonneg (sub_nonneg.mpr hu1) (Real.sqrt_nonneg _)
    linarith
  · push Not at hu1
    have hlt : 1 - u < u + 1 := by linarith
    have h1 := ratio_div_sqrt_lt_of_lt (by linarith) hlt
    have heq : (u - 1) / Real.sqrt ((u - 1) ^ 2 + 1) =
        -((1 - u) / Real.sqrt ((1 - u) ^ 2 + 1)) := by
      have hsq : (u - 1) ^ 2 = (1 - u) ^ 2 := by ring
      rw [hsq, ← neg_div, neg_sub]
    linarith

private lemma sim1Config_bearing_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 6) (j : Fin 2) :
    (sim1Config.bearing p i).ofLp j =
      (sim1Config.distTo p i)⁻¹ * ((sim1Pos i).ofLp j - p.ofLp j) := by
  rw [BeaconConfig.bearing_def, BeaconConfig.disp_def, sim1Config_pos]
  rfl

private lemma sim1Config_gradControl_norm_le (p : EuclideanSpace ℝ (Fin 2)) :
    ‖sim1Config.gradControl p‖ ≤ 6 := by
  rw [BeaconConfig.gradControl_def]
  calc
    ‖∑ i : Fin 6, sim1Config.weight i • sim1Config.bearing p i‖
        ≤ ∑ i : Fin 6, ‖sim1Config.weight i • sim1Config.bearing p i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 6, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [sim1Config_weight, one_smul]
        exact sim1Config.norm_bearing_le_one p i
    _ = 6 := by norm_num

private noncomputable def decayBeta (φ : ℝ → ℝ) (β₀ k_β τ_β t : ℝ) : ℝ :=
  β₀ * Real.exp (-(k_β * τ_β) * t) +
    Real.exp (-(k_β * τ_β) * t) *
      ∫ s in (0 : ℝ)..t, Real.exp ((k_β * τ_β) * s) * (k_β * φ s)

private lemma hasDerivAt_decayBeta {φ : ℝ → ℝ} (hφ : Continuous φ) (β₀ k_β τ_β t : ℝ) :
    HasDerivAt (decayBeta φ β₀ k_β τ_β)
      (k_β * (φ t - τ_β * decayBeta φ β₀ k_β τ_β t)) t := by
  let α := k_β * τ_β
  have hlin : HasDerivAt (fun s : ℝ ↦ (-α) * s) (-α) t := by
    simpa using (hasDerivAt_id' t).const_mul (-α)
  have hexp_neg : HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
    refine (((Real.hasDerivAt_exp ((-α) * t)).comp t hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [neg_mul])).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun s ↦ β₀ * Real.exp (-α * s))
      (β₀ * (-α * Real.exp (-α * t))) t := hexp_neg.const_mul β₀
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (k_β * φ s)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.mul hφ)
  have hI : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have h2 := hexp_neg.mul hI
  refine ((h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
  dsimp only [decayBeta, g, α]
  have hmul_exp : Real.exp (-(k_β * τ_β) * t) * Real.exp ((k_β * τ_β) * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    β₀ * (-(k_β * τ_β) * Real.exp (-(k_β * τ_β) * t)) +
        (-(k_β * τ_β) * Real.exp (-(k_β * τ_β) * t) *
          (∫ s in (0 : ℝ)..t, Real.exp ((k_β * τ_β) * s) * (k_β * φ s)) +
          Real.exp (-(k_β * τ_β) * t) * (Real.exp ((k_β * τ_β) * t) * (k_β * φ t)))
        = k_β * (Real.exp (-(k_β * τ_β) * t) * Real.exp ((k_β * τ_β) * t) * φ t) -
            k_β * τ_β * (β₀ * Real.exp (-(k_β * τ_β) * t) +
              Real.exp (-(k_β * τ_β) * t) *
                ∫ s in (0 : ℝ)..t, Real.exp ((k_β * τ_β) * s) * (k_β * φ s)) := by ring
    _ = k_β * (φ t - τ_β * (β₀ * Real.exp (-(k_β * τ_β) * t) +
          Real.exp (-(k_β * τ_β) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp ((k_β * τ_β) * s) * (k_β * φ s))) := by
        rw [hmul_exp]; ring

private lemma decayBeta_bounds {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_le : ∀ s, φ s ≤ 6)
    {β₀ τ_β t : ℝ} (hβ₀ : 0 ≤ β₀) (hτ : 0 < τ_β) (ht : 0 ≤ t) :
    0 ≤ decayBeta φ β₀ 1 τ_β t ∧
      decayBeta φ β₀ 1 τ_β t ≤
        β₀ * Real.exp (-τ_β * t) + (6 / τ_β) * (1 - Real.exp (-τ_β * t)) := by
  dsimp only [decayBeta]
  simp only [one_mul, neg_mul]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (τ_β * s) * φ s :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_nonneg _) (hφ_nn s)
  have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (τ_β * s) * φ s ≤
      (6 / τ_β) * (Real.exp (τ_β * t) - 1) := by
    let F : ℝ → ℝ := fun s ↦ (6 / τ_β) * Real.exp (τ_β * s)
    have hF : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (6 * Real.exp (τ_β * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ τ_β * u) τ_β s := by
        simpa using (hasDerivAt_id' s).const_mul τ_β
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (τ_β * u)) (Real.exp (τ_β * s) * τ_β) s :=
        (Real.hasDerivAt_exp (τ_β * s)).comp s hlin
      convert hexp.const_mul (6 / τ_β) using 1
      field_simp [hτ.ne']
    have hF_int : IntervalIntegrable (fun s ↦ 6 * Real.exp (τ_β * s)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hF_eq : ∫ s in (0 : ℝ)..t, 6 * Real.exp (τ_β * s) =
        (6 / τ_β) * (Real.exp (τ_β * t) - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF_int]
      dsimp only [F]; simp [mul_sub]
    have hg_int : IntervalIntegrable (fun s ↦ Real.exp (τ_β * s) * φ s) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hφ).intervalIntegrable
        0 t
    have hmono := intervalIntegral.integral_mono_on ht hg_int hF_int fun s _ ↦ by
      nlinarith [Real.exp_pos (τ_β * s), hφ_le s]
    exact hmono.trans_eq hF_eq
  refine ⟨add_nonneg (mul_nonneg hβ₀ (Real.exp_nonneg _))
    (mul_nonneg (Real.exp_nonneg _) hint_nn), ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg (-(τ_β * t)))
  have h1 : Real.exp (-(τ_β * t)) * ((6 / τ_β) * (Real.exp (τ_β * t) - 1)) =
      (6 / τ_β) * (1 - Real.exp (-(τ_β * t))) := by
    have he : Real.exp (-(τ_β * t)) * Real.exp (τ_β * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-(τ_β * t)) * ((6 / τ_β) * (Real.exp (τ_β * t) - 1))
          = (6 / τ_β) * (Real.exp (-(τ_β * t)) * Real.exp (τ_β * t) -
              Real.exp (-(τ_β * t))) := by ring
      _ = (6 / τ_β) * (1 - Real.exp (-(τ_β * t))) := by rw [he]
  linarith

end Helpers

section Theorem6Counterexample

private noncomputable def thm6Delta (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (-t) • unitX2

private lemma thm6Delta_ne_pos (t : ℝ) (i : Fin 6) : thm6Delta t ≠ sim1Config.pos i := by
  intro h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
  dsimp only [thm6Delta] at h1
  simp only [PiLp.smul_apply, smul_eq_mul, unitX2_apply_1, mul_zero, sim1Config_pos] at h1
  fin_cases i <;> simp at h1

private lemma thm6Delta_gradControl_apply_1 (t : ℝ) :
    (sim1Config.gradControl (thm6Delta t)).ofLp 1 = 0 := by
  rw [BeaconConfig.gradControl_def]
  simp only [sim1Config_weight, one_smul, Fin.sum_univ_six, PiLp.add_apply,
    sim1Config_bearing_apply, sim1Pos_0, sim1Pos_1, sim1Pos_2, sim1Pos_3, sim1Pos_4, sim1Pos_5]
  have h05 : sim1Config.distTo (thm6Delta t) 0 = sim1Config.distTo (thm6Delta t) 5 := by
    rw [BeaconConfig.distTo_def, BeaconConfig.distTo_def, sim1Config_pos, sim1Config_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_0, sim1Pos_5]
  have h14 : sim1Config.distTo (thm6Delta t) 1 = sim1Config.distTo (thm6Delta t) 4 := by
    rw [BeaconConfig.distTo_def, BeaconConfig.distTo_def, sim1Config_pos, sim1Config_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_1, sim1Pos_4]
  have h23 : sim1Config.distTo (thm6Delta t) 2 = sim1Config.distTo (thm6Delta t) 3 := by
    rw [BeaconConfig.distTo_def, BeaconConfig.distTo_def, sim1Config_pos, sim1Config_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_2, sim1Pos_3]
  rw [h05, h14, h23]
  simp only [thm6Delta, PiLp.smul_apply, smul_eq_mul, unitX2_apply_1, mul_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
  ring

private lemma thm6Delta_gradControl_apply_0_pos {t : ℝ} (ht : 0 < t) :
    0 < (sim1Config.gradControl (thm6Delta t)).ofLp 0 := by
  rw [BeaconConfig.gradControl_def]
  simp only [sim1Config_weight, one_smul, Fin.sum_univ_six, PiLp.add_apply,
    sim1Config_bearing_apply, sim1Pos_0, sim1Pos_1, sim1Pos_2, sim1Pos_3, sim1Pos_4, sim1Pos_5]
  have hd0 : sim1Config.distTo (thm6Delta t) 0 = Real.sqrt ((t + 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_0]; ring
  have hd5 : sim1Config.distTo (thm6Delta t) 5 = Real.sqrt ((t + 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_5]; ring
  have hd1 : sim1Config.distTo (thm6Delta t) 1 = Real.sqrt (t ^ 2 + 4) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_1]; ring
  have hd4 : sim1Config.distTo (thm6Delta t) 4 = Real.sqrt (t ^ 2 + 4) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_4]; ring
  have hd2 : sim1Config.distTo (thm6Delta t) 2 = Real.sqrt ((t - 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_2]; ring
  have hd3 : sim1Config.distTo (thm6Delta t) 3 = Real.sqrt ((t - 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, thm6Delta, unitX2, sim1Pos_3]; ring
  rw [hd0, hd5, hd1, hd4, hd2, hd3]
  simp only [thm6Delta, PiLp.smul_apply, smul_eq_mul, unitX2_apply_0, mul_one,
    Matrix.cons_val_zero, sub_neg_eq_add, zero_add]
  have hmid : 0 < t / Real.sqrt (t ^ 2 + 4) := by positivity
  have hpair := sum_pair_ratio_pos ht
  have hsum_eq :
      (Real.sqrt ((t + 1) ^ 2 + 1))⁻¹ * (1 + t) + (Real.sqrt (t ^ 2 + 4))⁻¹ * t +
        (Real.sqrt ((t - 1) ^ 2 + 1))⁻¹ * (-1 + t) + (Real.sqrt ((t - 1) ^ 2 + 1))⁻¹ * (-1 + t) +
        (Real.sqrt (t ^ 2 + 4))⁻¹ * t + (Real.sqrt ((t + 1) ^ 2 + 1))⁻¹ * (1 + t) =
      2 * ((t + 1) / Real.sqrt ((t + 1) ^ 2 + 1) + (t - 1) / Real.sqrt ((t - 1) ^ 2 + 1)) +
        2 * (t / Real.sqrt (t ^ 2 + 4)) := by ring
  rw [hsum_eq]; linarith

private lemma unitX2_mem_euclideanSetValuedSgn_thm6Delta {t : ℝ} (ht : 0 ≤ t) :
    unitX2 ∈ ODE.euclideanSetValuedSgn (sim1Config.gradControl (thm6Delta t)) := by
  rw [ODE.mem_euclideanSetValuedSgn_iff]
  intro j
  fin_cases j
  · change unitX2.ofLp 0 ∈ ODE.setValuedSgn ((sim1Config.gradControl (thm6Delta t)).ofLp 0)
    rw [unitX2_apply_0]
    rcases ht.eq_or_lt with rfl | ht_pos
    · have h0 : thm6Delta 0 = 0 := by simp [thm6Delta]
      rw [h0, BeaconConfig.gradControl_def, sum_weight_bearing_sim1Config_zero, PiLp.zero_apply,
        ODE.setValuedSgn_zero]
      exact ⟨by norm_num, by norm_num⟩
    · rw [ODE.setValuedSgn_of_pos (thm6Delta_gradControl_apply_0_pos ht_pos)]
      rfl
  · change unitX2.ofLp 1 ∈ ODE.setValuedSgn ((sim1Config.gradControl (thm6Delta t)).ofLp 1)
    rw [unitX2_apply_1, thm6Delta_gradControl_apply_1, ODE.setValuedSgn_zero]
    exact ⟨by norm_num, by norm_num⟩

/-- **Statement discrepancy counterexample for Theorem 6** (`autosam.tex:648-708`,
): without a trajectory-invariance or large-gain condition
(`hsafe` / `hinit`), Theorem 6 fails on `sim1Config` even when `p(0) - c(0) = 0 ∈ B_R`,
`c(0) = 0`, `0 < β(t) ≤ 1`, and there is no collision for all `t ≥ 0`: the tracking error
`‖p(t) - (p* + c(t))‖ = t` grows linearly to `+∞`. -/
theorem not_uub_of_adaptiveSMC_without_invariance :
    let pStar₀ := sim1Config.fermatWeberPoint sim1Config_subgradientCondition
    ¬ ∀ {k k_β τ_β βBar η_v : ℝ},
      0 < k → 0 < k_β → 0 < τ_β → η_v < βBar →
      ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin 2)},
        c 0 = 0 →
        (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
        ContinuousOn vStar (Set.Ici 0) →
        (∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ η_v) →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin 2)} {β : ℝ → ℝ},
          ODE.IsNonautDiffInclusionSolFrom
            (fun t x ↦ sim1Config.filippovSMCControlSet k (β t) (x - c t)) 0 p →
          (∀ t ≥ 0, HasDerivAt β
            (k_β * ((∑ j : Fin 2,
              |(sim1Config.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) →
          p 0 - c 0 ∈ sim1Config.safeBall pStar₀ (1 / 2) →
          (∀ t ≥ 0, ∀ i : Fin 6, p t - c t ≠ sim1Config.pos i) →
          ∃ B T : ℝ, ∀ t ≥ T, ‖p t - (pStar₀ + c t)‖ ≤ B := by
  intro pStar₀ hall
  have hδ_cont : Continuous thm6Delta :=
    (continuous_id.neg).smul continuous_const
  have hg_cont : Continuous (fun t ↦ sim1Config.gradControl (thm6Delta t)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (sim1Config.continuousAt_gradControl_of_ne (thm6Delta_ne_pos t)).comp
        hδ_cont.continuousAt
  let φ : ℝ → ℝ := fun t ↦ ∑ j : Fin 2, |(sim1Config.gradControl (thm6Delta t)).ofLp j|
  have hφ_cont : Continuous φ :=
    continuous_finset_sum_mem _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp hg_cont).abs
  have hφ_nn : ∀ s, 0 ≤ φ s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_le : ∀ s, φ s ≤ 6 := fun s ↦ by
    dsimp only [φ]
    rw [Fin.sum_univ_two, thm6Delta_gradControl_apply_1, abs_zero, add_zero]
    exact (PiLp.norm_apply_le _ 0).trans (sim1Config_gradControl_norm_le (thm6Delta s))
  let β : ℝ → ℝ := decayBeta φ 1 1 1000
  have hβ_deriv_all : ∀ t : ℝ, HasDerivAt β
      (1 * (φ t - 1000 * β t)) t := fun t ↦ hasDerivAt_decayBeta hφ_cont 1 1 1000 t
  have hβ_bd : ∀ t ≥ 0, 0 ≤ β t ∧ β t ≤ 1 := fun t ht ↦ by
    obtain ⟨hlo, hhi⟩ := decayBeta_bounds hφ_cont hφ_nn hφ_le
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1000) ht
    refine ⟨hlo, hhi.trans ?_⟩
    have hexp_nn : 0 ≤ Real.exp (-(1000 : ℝ) * t) := Real.exp_nonneg _
    have hexp_le : Real.exp (-(1000 : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (1 : ℝ) • sim1Config.gradControl (thm6Delta t) + β t • unitX2
  have hβ_cont : Continuous β :=
    continuous_iff_continuousAt.mpr fun t ↦ (hβ_deriv_all t).continuousAt
  have hu_cont : Continuous u :=
    ((continuous_const (y := (1 : ℝ))).smul hg_cont).add
      (hβ_cont.smul (continuous_const (y := unitX2)))
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in (0 : ℝ)..t, u s
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p t - thm6Delta t
  let vStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u t + unitX2
  have hp0 : p 0 = 0 := by simp [p]
  have hc0 : c 0 = 0 := by simp [c, hp0, thm6Delta]
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (u t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hu_cont.continuousAt
  have hδ_deriv : ∀ t : ℝ, HasDerivAt thm6Delta ((-1 : ℝ) • unitX2) t := fun t ↦ by
    refine (((hasDerivAt_id' t).neg).smul_const unitX2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [thm6Delta, neg_smul])
  have hc_deriv : ∀ t ≥ 0, HasDerivAt c (vStar t) t := fun t _ ↦ by
    have h := (hp_deriv t).sub (hδ_deriv t)
    convert h using 1
    ext j; simp [vStar]
  have hv_cont : ContinuousOn vStar (Set.Ici 0) :=
    (hu_cont.add continuous_const).continuousOn
  have hv_bound : ∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ 20 := fun t ht j ↦ by
    dsimp only [vStar, u]
    have hg_j : |(sim1Config.gradControl (thm6Delta t)).ofLp j| ≤ 6 :=
      (PiLp.norm_apply_le _ j).trans (sim1Config_gradControl_norm_le _)
    have hβ_t := hβ_bd t ht
    have hx_j : |unitX2.ofLp j| ≤ 1 := by fin_cases j <;> simp [unitX2]
    simp only [PiLp.add_apply, PiLp.smul_apply, one_smul, smul_eq_mul]
    calc
      |(sim1Config.gradControl (thm6Delta t)).ofLp j + β t * unitX2.ofLp j + unitX2.ofLp j|
          ≤ |(sim1Config.gradControl (thm6Delta t)).ofLp j| + |β t * unitX2.ofLp j| +
              |unitX2.ofLp j| := by
            linarith [abs_add_le
              ((sim1Config.gradControl (thm6Delta t)).ofLp j + β t * unitX2.ofLp j)
              (unitX2.ofLp j),
              abs_add_le ((sim1Config.gradControl (thm6Delta t)).ofLp j) (β t * unitX2.ofLp j)]
      _ = |(sim1Config.gradControl (thm6Delta t)).ofLp j| + |β t| * |unitX2.ofLp j| +
            |unitX2.ofLp j| := by rw [abs_mul]
      _ ≤ 6 + 1 * 1 + 1 := by
          gcongr
          rw [abs_of_nonneg hβ_t.1]
          exact hβ_t.2
      _ ≤ 20 := by norm_num
  have hpc : ∀ t, p t - c t = thm6Delta t := fun t ↦ by simp [c]
  have hp_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ sim1Config.filippovSMCControlSet 1 (β t) (x - c t)) 0 p := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt).continuousOn,
      fun T _ ↦ ⟨u, hu_cont.intervalIntegrable 0 T, fun t _ ↦ by simp [p], ?_⟩⟩
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
    rw [sim1Config.mem_filippovSMCControlSet_iff, hpc t]
    exact ⟨unitX2, unitX2_mem_euclideanSetValuedSgn_thm6Delta ht.1, rfl⟩
  have hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (1 * ((∑ j : Fin 2, |(sim1Config.gradControl (p t - c t)).ofLp j|) - 1000 * β t)) t :=
    fun t _ ↦ by simpa only [hpc t] using hβ_deriv_all t
  have hsafe0 : p 0 - c 0 ∈ sim1Config.safeBall pStar₀ (1 / 2) := by
    rw [hpc 0, BeaconConfig.safeBall_def, Metric.mem_ball]
    have hpStar : pStar₀ = 0 := sim1Config_fermatWeberPoint_eq_zero
    have hR : 0 < sim1Config.safeRadius pStar₀ (1 / 2) :=
      sim1Config.safeRadius_pos (by
        rw [hpStar, sim1Config_minEqDist_zero]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    simpa [thm6Delta, hpStar] using hR
  obtain ⟨B, T, hBT⟩ := hall (k := 1) (k_β := 1) (τ_β := 1000) (βBar := 30) (η_v := 20)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) hc0 hc_deriv hv_cont hv_bound
    hp_sol hβ_deriv hsafe0 (fun t _ i ↦ by rw [hpc t]; exact thm6Delta_ne_pos t i)
  let t := max (max T 0) (B + 1)
  have ht_ge_T : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht_nn : 0 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hnorm_t : ‖p t - (pStar₀ + c t)‖ = t := by
    have hpStar : pStar₀ = 0 := sim1Config_fermatWeberPoint_eq_zero
    rw [hpStar, zero_add, hpc t]
    dsimp only [thm6Delta]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_nn, unitX2_norm, mul_one]
  linarith [hBT t ht_ge_T, le_max_right (max T 0) (B + 1)]

end Theorem6Counterexample

section Lemma6Counterexamples

private noncomputable def rampSq (t : ℝ) : ℝ := (max (t - 1) 0) ^ 2
private noncomputable def rampSqDeriv (t : ℝ) : ℝ := 2 * max (t - 1) 0

private lemma rampSq_nonneg (t : ℝ) : 0 ≤ rampSq t := sq_nonneg _

private lemma rampSq_eq_zero_of_le {t : ℝ} (ht : t ≤ 1) : rampSq t = 0 := by
  simp [rampSq, sub_nonpos.mpr ht]

private lemma hasDerivAt_rampSq (t : ℝ) : HasDerivAt rampSq (rampSqDeriv t) t := by
  rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
  · have hev : rampSq =ᶠ[𝓝 t] 0 := by
      refine Filter.mem_of_superset (isOpen_Iio.mem_nhds ht_lt) fun u (hu : u < 1) ↦ ?_
      exact rampSq_eq_zero_of_le hu.le
    have h0 : rampSqDeriv t = 0 := by simp [rampSqDeriv, sub_nonpos.mpr ht_lt.le]
    rw [h0]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
  · have h0 : rampSqDeriv 1 = 0 := by simp [rampSqDeriv]
    rw [h0, hasDerivAt_iff_tendsto_slope]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    refine Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 hε)) fun u hu ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hu
    change dist (slope rampSq 1 u) 0 < ε
    rw [Real.dist_eq, sub_zero, slope_def_module, rampSq_eq_zero_of_le le_rfl, sub_zero,
      smul_eq_mul, abs_mul]
    by_cases hu1 : u ≤ 1
    · rw [rampSq_eq_zero_of_le hu1, abs_zero, mul_zero]; exact hε
    · push Not at hu1
      have hpos : 0 < u - 1 := sub_pos.mpr hu1
      have hr : rampSq u = (u - 1) ^ 2 := by
        simp [rampSq, max_eq_left hpos.le]
      rw [hr, abs_inv, abs_pow, sq, ← mul_assoc, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne',
        one_mul]
      rwa [abs_of_pos hpos] at hu
  · have hev : rampSq =ᶠ[𝓝 t] fun u ↦ (u - 1) ^ 2 := by
      refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht_gt) fun u (hu : 1 < u) ↦ ?_
      simp [rampSq, max_eq_left (sub_pos.mpr hu).le]
    have hd : rampSqDeriv t = 2 * (t - 1) := by
      simp [rampSqDeriv, max_eq_left (sub_pos.mpr ht_gt).le]
    rw [hd]
    have hpow : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t := by
      refine ((((hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))).pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp; ring
    exact (hpow.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma continuous_rampSq : Continuous rampSq :=
  ((continuous_id.sub continuous_const).max continuous_const).pow 2

private lemma continuous_rampSqDeriv : Continuous rampSqDeriv :=
  continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

private lemma rampSqDeriv_mul_exp_neg_le_one (t : ℝ) :
    0 ≤ rampSqDeriv t * Real.exp (-rampSq t) ∧
      rampSqDeriv t * Real.exp (-rampSq t) ≤ 1 := by
  by_cases ht : t ≤ 1
  · have h0 : rampSqDeriv t = 0 := by simp [rampSqDeriv, sub_nonpos.mpr ht]
    rw [h0, zero_mul]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at ht
    let u := t - 1
    have hu : 0 < u := sub_pos.mpr ht
    have hr : rampSq t = u ^ 2 := by simp [rampSq, u, max_eq_left hu.le]
    have hd : rampSqDeriv t = 2 * u := by simp [rampSqDeriv, u, max_eq_left hu.le]
    rw [hr, hd]
    refine ⟨mul_nonneg (by positivity) (Real.exp_nonneg _), ?_⟩
    have h2u : 2 * u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have hexp : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (u ^ 2)
    have hle : 2 * u ≤ Real.exp (u ^ 2) := h2u.trans hexp
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(u ^ 2)))
    have hid : Real.exp (u ^ 2) * Real.exp (-(u ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    exact hmul.trans_eq hid

private noncomputable def negYProfile (L t : ℝ) : ℝ := L * (1 - Real.exp (-rampSq t))
private noncomputable def negYProfileDeriv (L t : ℝ) : ℝ :=
  L * (Real.exp (-rampSq t) * rampSqDeriv t)

private lemma continuous_negYProfile (L : ℝ) : Continuous (negYProfile L) :=
  continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_rampSq.neg))

private lemma continuous_negYProfileDeriv (L : ℝ) : Continuous (negYProfileDeriv L) :=
  continuous_const.mul
    ((Real.continuous_exp.comp continuous_rampSq.neg).mul continuous_rampSqDeriv)

private lemma negYProfile_eq_zero_of_le (L : ℝ) {t : ℝ} (ht : t ≤ 1) : negYProfile L t = 0 := by
  simp [negYProfile, rampSq_eq_zero_of_le ht]

private lemma negYProfile_bounds {L : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ negYProfile L t ∧ negYProfile L t < L := by
  dsimp only [negYProfile]
  have h1 : 0 < Real.exp (-rampSq t) := Real.exp_pos _
  have h2 : Real.exp (-rampSq t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rampSq_nonneg t))
  refine ⟨mul_nonneg hL.le (sub_nonneg.mpr h2), ?_⟩
  have hlt1 : 1 - Real.exp (-rampSq t) < 1 := by linarith
  exact mul_lt_of_lt_one_right hL hlt1

private lemma hasDerivAt_negYProfile (L t : ℝ) :
    HasDerivAt (negYProfile L) (negYProfileDeriv L t) t := by
  have hneg : HasDerivAt (fun s ↦ -rampSq s) (-rampSqDeriv t) t := (hasDerivAt_rampSq t).neg
  have hexp := (Real.hasDerivAt_exp (-rampSq t)).comp t hneg
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
  refine ((hsub.const_mul L).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [negYProfileDeriv]; ring

private lemma abs_negYProfileDeriv_le {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    |negYProfileDeriv L t| ≤ L := by
  obtain ⟨hnn, hle⟩ := rampSqDeriv_mul_exp_neg_le_one t
  dsimp only [negYProfileDeriv]
  rw [mul_comm (Real.exp (-rampSq t)) (rampSqDeriv t),
    abs_of_nonneg (mul_nonneg hL hnn)]
  exact mul_le_of_le_one_right hL hle

private noncomputable def rampEta (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 2 then 0
  else if t ≤ 1 then (2 * (t - 1 / 2)) • unitY2
  else unitY2

private lemma continuous_rampEta : Continuous rampEta := by
  let f : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * (t - 1 / 2)))
  have hf_eq : rampEta = fun t ↦ f t • unitY2 := by
    ext t
    dsimp only [rampEta, f]
    split_ifs with h1 h2
    · have hmin : min 1 (2 * (t - 1 / 2)) ≤ 0 := min_le_of_right_le (by linarith)
      rw [max_eq_left hmin, zero_smul]
    · have hnn : 0 ≤ 2 * (t - 1 / 2) := by linarith
      have hle : 2 * (t - 1 / 2) ≤ 1 := by linarith
      rw [min_eq_right hle, max_eq_right hnn]
    · have hge : 1 ≤ 2 * (t - 1 / 2) := by linarith
      rw [min_eq_left hge, max_eq_right zero_le_one, one_smul]
  rw [hf_eq]
  have hf_cont : Continuous f :=
    continuous_const.max
      (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))
  exact hf_cont.smul continuous_const

private lemma rampEta_apply_0 (t : ℝ) : (rampEta t).ofLp 0 = 0 := by
  dsimp only [rampEta]
  split_ifs <;> simp [unitY2_apply_0]

private lemma abs_rampEta_apply_1_le_one (t : ℝ) : |(rampEta t).ofLp 1| ≤ 1 := by
  dsimp only [rampEta]
  split_ifs with h1 h2
  · simp
  · simp only [PiLp.smul_apply, smul_eq_mul, unitY2_apply_1, mul_one]
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp [unitY2_apply_1]

private noncomputable def sim1GradNo4 (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (∑ i ∈ (Finset.univ : Finset (Fin 6)).erase 4,
    sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i) - unitY2

private lemma negY_ne_beacon_of_ne_four {y : ℝ} (hy : 0 ≤ y) {i : Fin 6} (hi : i ≠ 4) :
    (WithLp.toLp 2 ![0, -y] : EuclideanSpace ℝ (Fin 2)) ≠ sim1Config.pos i := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
  fin_cases i
  · simp [sim1Pos_0] at h0
  · simp [sim1Pos_1] at h1; linarith
  · simp [sim1Pos_2] at h0
  · simp [sim1Pos_3] at h0
  · exact absurd rfl hi
  · simp [sim1Pos_5] at h0

private lemma sim1GradNo4_eq_gradControl {y : ℝ} (_hy0 : 0 ≤ y) (hy2 : y < 2) :
    sim1GradNo4 y = sim1Config.gradControl (WithLp.toLp 2 ![0, -y]) := by
  rw [BeaconConfig.gradControl_def, sim1GradNo4]
  have hsum : ∑ i : Fin 6, sim1Config.weight i • sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i =
      (∑ i ∈ (Finset.univ : Finset (Fin 6)).erase 4,
        sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i) +
        sim1Config.bearing (WithLp.toLp 2 ![0, -y]) 4 := by
    simp_rw [sim1Config_weight, one_smul]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ (4 : Fin 6))).symm.trans (add_comm _ _)
  have hb4 : sim1Config.bearing (WithLp.toLp 2 ![0, -y]) 4 = -unitY2 := by
    have hdisp : sim1Config.disp (WithLp.toLp 2 ![0, -y]) 4 = (-(2 - y)) • unitY2 := by
      ext j; fin_cases j <;> simp [BeaconConfig.disp_def, sim1Config_pos, sim1Pos_4, unitY2]
      linarith
    have hnorm : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 4 = 2 - y := by
      rw [BeaconConfig.distTo_def, ← BeaconConfig.disp_def, hdisp, norm_smul, norm_neg,
        Real.norm_of_nonneg (by linarith), unitY2_norm, mul_one]
    rw [BeaconConfig.bearing_def, hdisp, hnorm]
    ext j; fin_cases j
    · simp [unitY2_apply_0]
    · simp [unitY2_apply_1, smul_eq_mul]
      have hne : 2 - y ≠ 0 := by linarith
      field_simp [hne]; ring
  rw [hsum, hb4, sub_eq_add_neg]

private lemma sim1GradNo4_apply_0 (y : ℝ) : (sim1GradNo4 y).ofLp 0 = 0 := by
  dsimp only [sim1GradNo4]
  simp only [PiLp.sub_apply, unitY2_apply_0, sub_zero]
  rw [show (Finset.univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, PiLp.add_apply]
  have h02 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 0 =
      sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 2 := by
    rw [BeaconConfig.distTo_def, BeaconConfig.distTo_def, sim1Config_pos, sim1Config_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sim1Pos_0, sim1Pos_2]
  have h35 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 3 =
      sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 5 := by
    rw [BeaconConfig.distTo_def, BeaconConfig.distTo_def, sim1Config_pos, sim1Config_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sim1Pos_3, sim1Pos_5]
  simp only [sim1Config_bearing_apply, sim1Pos_0, sim1Pos_1, sim1Pos_2, sim1Pos_3, sim1Pos_5,
    Matrix.cons_val_zero, sub_zero]
  rw [h02, h35]; ring

private lemma sim1GradNo4_apply_1_pos {y : ℝ} (hy : 0 < y) : 0 < (sim1GradNo4 y).ofLp 1 := by
  dsimp only [sim1GradNo4]
  simp only [PiLp.sub_apply, unitY2_apply_1]
  rw [show (Finset.univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, PiLp.add_apply]
  have hd0 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 0 = Real.sqrt ((y + 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, sim1Pos_0]; ring
  have hd2 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 2 = Real.sqrt ((y + 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, sim1Pos_2]; ring
  have hd3 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 3 = Real.sqrt ((y - 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, sim1Pos_3]; ring
  have hd5 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 5 = Real.sqrt ((y - 1) ^ 2 + 1) := by
    rw [BeaconConfig.distTo_def, sim1Config_pos, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [Fin.sum_univ_two, sim1Pos_5]; ring
  have hd1 : sim1Config.distTo (WithLp.toLp 2 ![0, -y]) 1 = 2 + y := by
    have hdisp : sim1Config.disp (WithLp.toLp 2 ![0, -y]) 1 = (2 + y) • unitY2 := by
      ext j; fin_cases j <;> simp [BeaconConfig.disp_def, sim1Config_pos, sim1Pos_1, unitY2]
    rw [BeaconConfig.distTo_def, ← BeaconConfig.disp_def, hdisp, norm_smul,
      Real.norm_of_nonneg (by linarith), unitY2_norm, mul_one]
  simp only [sim1Config_bearing_apply, sim1Pos_0, sim1Pos_1, sim1Pos_2, sim1Pos_3, sim1Pos_5,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add]
  rw [hd0, hd2, hd3, hd5, hd1, inv_mul_cancel₀ (by linarith)]
  have hpair := sum_pair_ratio_pos hy
  have hsum_eq :
      (Real.sqrt ((y + 1) ^ 2 + 1))⁻¹ * (1 + y) + 1 +
        (Real.sqrt ((y + 1) ^ 2 + 1))⁻¹ * (1 + y) +
        (Real.sqrt ((y - 1) ^ 2 + 1))⁻¹ * (-1 + y) +
        (Real.sqrt ((y - 1) ^ 2 + 1))⁻¹ * (-1 + y) - 1 =
      2 * ((y + 1) / Real.sqrt ((y + 1) ^ 2 + 1) + (y - 1) / Real.sqrt ((y - 1) ^ 2 + 1)) := by
    ring
  linarith

private lemma sim1GradNo4_norm_le (y : ℝ) : ‖sim1GradNo4 y‖ ≤ 6 := by
  dsimp only [sim1GradNo4]
  calc
    ‖(∑ i ∈ (Finset.univ : Finset (Fin 6)).erase 4,
        sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i) - unitY2‖
        ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 6)).erase 4,
            sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i‖ + ‖unitY2‖ := norm_sub_le _ _
    _ ≤ (∑ i ∈ (Finset.univ : Finset (Fin 6)).erase 4,
          ‖sim1Config.bearing (WithLp.toLp 2 ![0, -y]) i‖) + 1 := by
        rw [unitY2_norm]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (∑ _i ∈ (Finset.univ : Finset (Fin 6)).erase 4, (1 : ℝ)) + 1 := by
        gcongr with i _
        exact sim1Config.norm_bearing_le_one _ i
    _ = 6 := by simp [Finset.card_erase_of_mem]; norm_num

private lemma continuous_sim1GradNo4_comp {y : ℝ → ℝ} (hy_cont : Continuous y)
    (hy_nn : ∀ t, 0 ≤ y t) :
    Continuous (fun t ↦ sim1GradNo4 (y t)) := by
  have hpt : Continuous (fun t ↦ (WithLp.toLp 2 ![0, -y t] : EuclideanSpace ℝ (Fin 2))) := by
    have hfn : (fun t ↦ (WithLp.toLp 2 ![0, -y t] : EuclideanSpace ℝ (Fin 2))) =
        fun t ↦ (-y t) • unitY2 := by
      ext t j; fin_cases j <;> simp [unitY2]
    rw [hfn]
    exact (hy_cont.neg).smul continuous_const
  refine Continuous.sub ?_ continuous_const
  refine continuous_finset_sum_mem _ fun i hi ↦ ?_
  have hi4 : i ≠ 4 := (Finset.mem_erase.mp hi).1
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  exact ContinuousAt.comp
    (g := fun q ↦ sim1Config.bearing q i)
    (f := fun s ↦ (WithLp.toLp 2 ![0, -y s] : EuclideanSpace ℝ (Fin 2)))
    (sim1Config.continuousAt_bearing_of_ne (negY_ne_beacon_of_ne_four (hy_nn t) hi4))
    (hpt.continuousAt (x := t))

private lemma rampEta_mem_sgn_negY_lt_two {y : ℝ → ℝ}
    (hy0 : ∀ t ≤ 1, y t = 0) (hy_pos : ∀ t > 1, 0 < y t) {t : ℝ} (hy_lt : y t < 2) :
    rampEta t ∈ ODE.euclideanSetValuedSgn (sim1Config.gradControl (WithLp.toLp 2 ![0, -y t])) := by
  rw [ODE.mem_euclideanSetValuedSgn_iff]
  intro j
  by_cases ht1 : t ≤ 1
  · have hy_z : y t = 0 := hy0 t ht1
    have hpt0 : (WithLp.toLp 2 ![0, -y t] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext k; fin_cases k <;> simp [hy_z]
    rw [hpt0, BeaconConfig.gradControl_def, sum_weight_bearing_sim1Config_zero,
      PiLp.zero_apply, ODE.setValuedSgn_zero, Set.mem_Icc]
    fin_cases j
    · change -1 ≤ (rampEta t).ofLp 0 ∧ (rampEta t).ofLp 0 ≤ 1
      rw [rampEta_apply_0]; norm_num
    · exact abs_le.mp (abs_rampEta_apply_1_le_one t)
  · push Not at ht1
    have hy_p := hy_pos t ht1
    have hgrad := (sim1GradNo4_eq_gradControl hy_p.le hy_lt).symm
    rw [hgrad]
    fin_cases j
    · change (rampEta t).ofLp 0 ∈ ODE.setValuedSgn ((sim1GradNo4 (y t)).ofLp 0)
      rw [sim1GradNo4_apply_0, ODE.setValuedSgn_zero, rampEta_apply_0]
      exact ⟨by norm_num, by norm_num⟩
    · change (rampEta t).ofLp 1 ∈ ODE.setValuedSgn ((sim1GradNo4 (y t)).ofLp 1)
      rw [ODE.setValuedSgn_of_pos (sim1GradNo4_apply_1_pos hy_p)]
      have hη1 : (rampEta t).ofLp 1 = 1 := by
        dsimp only [rampEta]
        have h1 : ¬ t ≤ 1 / 2 := by linarith
        have h2 : ¬ t ≤ 1 := by linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), unitY2_apply_1]
      rw [hη1]; rfl

private lemma rampEta_mem_sgn_negY {y : ℝ → ℝ}
    (hy0 : ∀ t ≤ 1, y t = 0) (hy_pos : ∀ t > 1, 0 < y t) (hy_lt : ∀ t, y t < 2) (t : ℝ) :
    rampEta t ∈ ODE.euclideanSetValuedSgn (sim1Config.gradControl (WithLp.toLp 2 ![0, -y t])) :=
  rampEta_mem_sgn_negY_lt_two hy0 hy_pos (hy_lt t)

private lemma decayBeta_thirty_le_one_on_ge_half {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_le : ∀ s, φ s ≤ 6) {t : ℝ} (ht : 1 / 2 ≤ t) :
    0 ≤ decayBeta φ 30 1 1000 t ∧ decayBeta φ 30 1 1000 t ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := decayBeta_bounds hφ hφ_nn hφ_le
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) < 1000) (by linarith)
  refine ⟨hlo, hhi.trans ?_⟩
  have hexp_pos : 0 < Real.exp ((1000 : ℝ) * t) := Real.exp_pos _
  have hexp_ge : 501 ≤ Real.exp (1000 * t) := by
    have h1 : (501 : ℝ) ≤ 1000 * t + 1 := by linarith
    exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (1000 * t))
  have hexp_neg_le : Real.exp (-(1000 : ℝ) * t) ≤ 1 / 501 := by
    have hinv : (Real.exp ((1000 : ℝ) * t))⁻¹ ≤ (501 : ℝ)⁻¹ := by
      exact inv_anti₀ (by norm_num) hexp_ge
    simpa [Real.exp_neg, neg_mul, one_div] using hinv
  have hexp_nn : 0 ≤ Real.exp (-(1000 : ℝ) * t) := Real.exp_nonneg _
  nlinarith

private lemma adaptiveSMCLyap_zero_at_eq {βBar k_β : ℝ} :
    sim1Config.adaptiveSMCLyap 0 k_β βBar 0 βBar = 0 := by
  rw [BeaconConfig.adaptiveSMCLyap_def, sub_self, sq, mul_zero, mul_zero, add_zero]
  exact sim1Config.bearingLyap_self 0 sim1Config_ne_zero

/-- **Statement discrepancy counterexample 1 for Lemma 6** (`autosam.tex:710-714`,
, Eq. `(28)`): without the steady-state gain bound
`τ_β β̄² / (2 ϱ) ≤ α`, Lemma 6 fails for the adaptive sliding-mode controller even when
`V(0) = 0 ≤ α` for **every** `α > 0` (regardless of quantifier order): trajectories escape
`safeBall pStar₀ (1 / 2)` and enter distance `< 1 / 2` from beacon `sim1Config.pos 4`. -/
theorem not_collisionAvoidance_of_adaptiveSMC_without_eq_bound :
    let pStar₀ := sim1Config.fermatWeberPoint sim1Config_subgradientCondition
    ¬ ∀ {k k_β τ_β βBar η_v : ℝ},
      0 < k → 0 < k_β → 0 < τ_β → η_v < βBar →
      ∃ α > 0, ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin 2)},
        c 0 = 0 →
        (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
        ContinuousOn vStar (Set.Ici 0) →
        (∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ η_v) →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin 2)} {β : ℝ → ℝ},
          ODE.IsNonautDiffInclusionSolFrom
            (fun t x ↦ sim1Config.filippovSMCControlSet k (β t) (x - c t)) 0 p →
          (∀ t ≥ 0, HasDerivAt β
            (k_β * ((∑ j : Fin 2,
              |(sim1Config.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) →
          sim1Config.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤ α →
          ∀ t ≥ 0, p t - c t ∈ sim1Config.safeBall pStar₀ (1 / 2) ∧
            ∀ i : Fin 6, (1 / 2 : ℝ) < sim1Config.distTo (p t - c t) i := by
  intro pStar₀ hall
  let y : ℝ → ℝ := negYProfile (7 / 4)
  let y' : ℝ → ℝ := negYProfileDeriv (7 / 4)
  have hy_cont : Continuous y := continuous_negYProfile (7 / 4)
  have hy_bd : ∀ t, 0 ≤ y t ∧ y t < 7 / 4 := fun t ↦ negYProfile_bounds (by norm_num) t
  have hy_lt2 : ∀ t, y t < 2 := fun t ↦ (hy_bd t).2.trans (by norm_num)
  have hy0 : ∀ t ≤ 1, y t = 0 := fun t ht ↦ negYProfile_eq_zero_of_le (7 / 4) ht
  have hy_pos : ∀ t > 1, 0 < y t := fun t ht ↦ by
    dsimp only [y, negYProfile]
    have hpos : 0 < rampSq t := by
      dsimp only [rampSq]; rw [max_eq_left (sub_pos.mpr ht).le]; positivity
    have hlt1 : Real.exp (-rampSq t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    linarith
  let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, -y t]
  have hδ_eq : δ = fun t ↦ (-y t) • unitY2 := by
    ext t j; fin_cases j <;> simp [δ, unitY2]
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((-y' t) • unitY2) t := fun t ↦ by
    rw [hδ_eq]
    exact (hasDerivAt_negYProfile (7 / 4) t).neg.smul_const unitY2
  have hg_cont : Continuous (fun t ↦ sim1GradNo4 (y t)) :=
    continuous_sim1GradNo4_comp hy_cont (fun t ↦ (hy_bd t).1)
  have hgrad_eq : ∀ t, sim1Config.gradControl (δ t) = sim1GradNo4 (y t) := fun t ↦
    (sim1GradNo4_eq_gradControl (hy_bd t).1 (hy_lt2 t)).symm
  let φ : ℝ → ℝ := fun t ↦ ∑ j : Fin 2, |(sim1GradNo4 (y t)).ofLp j|
  have hφ_cont : Continuous φ :=
    continuous_finset_sum_mem _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp hg_cont).abs
  have hφ_nn : ∀ s, 0 ≤ φ s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_le : ∀ s, φ s ≤ 6 := fun s ↦ by
    dsimp only [φ]
    rw [Fin.sum_univ_two, sim1GradNo4_apply_0, abs_zero, zero_add]
    exact (PiLp.norm_apply_le _ 1).trans (sim1GradNo4_norm_le (y s))
  let β : ℝ → ℝ := decayBeta φ 30 1 1000
  have hβ_deriv_all : ∀ t : ℝ, HasDerivAt β (1 * (φ t - 1000 * β t)) t :=
    fun t ↦ hasDerivAt_decayBeta hφ_cont 30 1 1000 t
  have hβ_cont : Continuous β :=
    continuous_iff_continuousAt.mpr fun t ↦ (hβ_deriv_all t).continuousAt
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 : ℝ) • sim1GradNo4 (y t) + β t • rampEta t
  have hu_cont : Continuous u :=
    ((continuous_const (y := (1 : ℝ))).smul hg_cont).add (hβ_cont.smul continuous_rampEta)
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in (0 : ℝ)..t, u s
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p t - δ t
  let vStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u t + y' t • unitY2
  have hp0 : p 0 = 0 := by simp [p]
  have hδ0 : δ 0 = 0 := by ext j; fin_cases j <;> simp [δ, hy0 0 (by norm_num)]
  have hc0 : c 0 = 0 := by simp [c, hp0, hδ0]
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (u t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hu_cont.continuousAt
  have hc_deriv : ∀ t ≥ 0, HasDerivAt c (vStar t) t := fun t _ ↦ by
    have h := (hp_deriv t).sub (hδ_deriv t)
    convert h using 1
    ext j; simp [vStar]
  have hy'_cont : Continuous y' := continuous_negYProfileDeriv (7 / 4)
  have hv_cont : ContinuousOn vStar (Set.Ici 0) :=
    (hu_cont.add (hy'_cont.smul continuous_const)).continuousOn
  have hv_bound : ∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ 20 := fun t ht j ↦ by
    have hgn : |(sim1GradNo4 (y t)).ofLp j| ≤ 6 :=
      (PiLp.norm_apply_le _ j).trans (sim1GradNo4_norm_le (y t))
    have hy'n : |y' t| ≤ 7 / 4 := abs_negYProfileDeriv_le (by norm_num) t
    have hη_j : |(rampEta t).ofLp j| ≤ 1 := by
      fin_cases j
      · change |(rampEta t).ofLp 0| ≤ 1
        rw [rampEta_apply_0, abs_zero]; exact zero_le_one
      · exact abs_rampEta_apply_1_le_one t
    have hy_j : |unitY2.ofLp j| ≤ 1 := by fin_cases j <;> simp [unitY2]
    dsimp only [vStar, u]
    simp only [PiLp.add_apply, PiLp.smul_apply, one_smul, smul_eq_mul]
    by_cases ht_half : t ≤ 1 / 2
    · have hη0 : rampEta t = 0 := by
        dsimp only [rampEta]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_half h)]
      have ht1 : t ≤ 1 := ht_half.trans (by norm_num)
      have hy'0 : y' t = 0 := by
        dsimp only [y', negYProfileDeriv, rampSqDeriv]
        simp [sub_nonpos.mpr ht1]
      rw [hη0, PiLp.zero_apply, mul_zero, add_zero, hy'0, zero_mul, add_zero]
      exact hgn.trans (by norm_num)
    · push Not at ht_half
      have hβ1 := (decayBeta_thirty_le_one_on_ge_half hφ_cont hφ_nn hφ_le ht_half.le)
      calc
        |(sim1GradNo4 (y t)).ofLp j + β t * (rampEta t).ofLp j + y' t * unitY2.ofLp j|
            ≤ |(sim1GradNo4 (y t)).ofLp j| + |β t * (rampEta t).ofLp j| +
                |y' t * unitY2.ofLp j| := by
              linarith [abs_add_le
                ((sim1GradNo4 (y t)).ofLp j + β t * (rampEta t).ofLp j) (y' t * unitY2.ofLp j),
                abs_add_le ((sim1GradNo4 (y t)).ofLp j) (β t * (rampEta t).ofLp j)]
        _ = |(sim1GradNo4 (y t)).ofLp j| + |β t| * |(rampEta t).ofLp j| +
              |y' t| * |unitY2.ofLp j| := by simp only [abs_mul]
        _ ≤ 6 + 1 * 1 + (7 / 4) * 1 := by
            gcongr
            rw [abs_of_nonneg hβ1.1]
            exact hβ1.2
        _ ≤ 20 := by norm_num
  have hpc : ∀ t, p t - c t = δ t := fun t ↦ by simp [c]
  have hp_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ sim1Config.filippovSMCControlSet 1 (β t) (x - c t)) 0 p := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt).continuousOn,
      fun T _ ↦ ⟨u, hu_cont.intervalIntegrable 0 T, fun t _ ↦ by simp [p], ?_⟩⟩
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_
    rw [sim1Config.mem_filippovSMCControlSet_iff, hpc t, hgrad_eq t]
    exact ⟨rampEta t, (hgrad_eq t) ▸ rampEta_mem_sgn_negY hy0 hy_pos hy_lt2 t, rfl⟩
  have hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (1 * ((∑ j : Fin 2, |(sim1Config.gradControl (p t - c t)).ofLp j|) - 1000 * β t)) t :=
    fun t _ ↦ by simpa only [hpc t, hgrad_eq t] using hβ_deriv_all t
  obtain ⟨α, hα_pos, hα⟩ := hall (k := 1) (k_β := 1) (τ_β := 1000) (βBar := 30) (η_v := 20)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  have hV0 : sim1Config.adaptiveSMCLyap pStar₀ 1 30 (p 0 - c 0) (β 0) ≤ α := by
    have hβ0 : β 0 = 30 := by simp [β, decayBeta]
    have hpStar : pStar₀ = 0 := sim1Config_fermatWeberPoint_eq_zero
    rw [hpStar, hpc 0, hδ0, hβ0, adaptiveSMCLyap_zero_at_eq]
    exact hα_pos.le
  have h4 := (hα hc0 hc_deriv hv_cont hv_bound hp_sol hβ_deriv hV0 4 (by norm_num)).2 4
  rw [BeaconConfig.distTo_def, hpc 4, sim1Config_pos] at h4
  have hdist4 : ‖sim1Pos 4 - δ 4‖ = 2 - y 4 := by
    have hsub : sim1Pos 4 - δ 4 = (-(2 - y 4)) • unitY2 := by
      ext j; fin_cases j <;> simp [δ, sim1Pos_4, unitY2]; ring
    rw [hsub, norm_smul, norm_neg,
      Real.norm_of_nonneg (by linarith [(hy_bd 4).2]), unitY2_norm, mul_one]
  have hy4_ge : 63 / 40 ≤ y 4 := by
    dsimp only [y, negYProfile]
    have hr4 : rampSq 4 = 9 := by simp [rampSq]; norm_num
    have hexp9 : Real.exp (-9) ≤ 1 / 10 := by
      have h10 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
      have hinv : (Real.exp 9)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h10
      simpa [Real.exp_neg, one_div] using hinv
    rw [hr4]; linarith
  linarith

/-- **Statement discrepancy counterexample 2 for Lemma 6** (`autosam.tex:710-714`,
, Eq. `(28)`): starting from `V(0) = 0 ≤ α` for **every** `α > 0`
(`p(0) - c(0) = 0`, `β(0) = β̄`), an exact Filippov trajectory on `[0, t_hit]` under Eq. `(28)`
with smooth velocity-bounded `v*(t)` literally collides with beacon `sim1Config.pos 4 = (0, -2)`
at `t_hit = 1 + √(log 3)`. -/
theorem exists_collision_of_adaptiveSMC_zero_lyap :
    let pStar₀ := sim1Config.fermatWeberPoint sim1Config_subgradientCondition
    ∃ (k k_β τ_β βBar η_v t_hit : ℝ),
      0 < k ∧ 0 < k_β ∧ 0 < τ_β ∧ η_v < βBar ∧ 0 < t_hit ∧
      ∃ (c vStar p : ℝ → EuclideanSpace ℝ (Fin 2)) (β : ℝ → ℝ),
        c 0 = 0 ∧
        (∀ t ≥ 0, HasDerivAt c (vStar t) t) ∧
        ContinuousOn vStar (Set.Ici 0) ∧
        (∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ η_v) ∧
        (∀ α > 0, sim1Config.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤ α) ∧
        ODE.IsNonautDiffInclusionSolOn
          (fun t x ↦ sim1Config.filippovSMCControlSet k (β t) (x - c t)) 0 t_hit p ∧
        (∀ t ∈ Set.Ico (0 : ℝ) t_hit, HasDerivAt β
          (k_β * ((∑ j : Fin 2,
            |(sim1Config.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) ∧
        p t_hit - c t_hit = sim1Config.pos 4 := by
  intro pStar₀
  let y : ℝ → ℝ := negYProfile 3
  let y' : ℝ → ℝ := negYProfileDeriv 3
  let t_hit : ℝ := 1 + Real.sqrt (Real.log 3)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht_hit_gt1 : 1 < t_hit := lt_add_of_pos_right 1 (Real.sqrt_pos.mpr hlog3_pos)
  have hy_cont : Continuous y := continuous_negYProfile 3
  have hy_bd : ∀ t, 0 ≤ y t ∧ y t < 3 := fun t ↦ negYProfile_bounds (by norm_num) t
  have hy0 : ∀ t ≤ 1, y t = 0 := fun t ht ↦ negYProfile_eq_zero_of_le 3 ht
  have hy_pos : ∀ t > 1, 0 < y t := fun t ht ↦ by
    dsimp only [y, negYProfile]
    have hpos : 0 < rampSq t := by
      dsimp only [rampSq]; rw [max_eq_left (sub_pos.mpr ht).le]; positivity
    have hlt1 : Real.exp (-rampSq t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    linarith
  have hy_lt2 : ∀ t ∈ Set.Ico (0 : ℝ) t_hit, y t < 2 := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · rw [hy0 t ht1]; norm_num
    · push Not at ht1
      have hsq_lt : (t - 1) ^ 2 < Real.log 3 := by
        have h1 : t - 1 < Real.sqrt (Real.log 3) := by linarith [ht.2]
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.log 3)]) h1
        rwa [Real.sq_sqrt hlog3_pos.le] at h2
      have hr_lt : rampSq t < Real.log 3 := by
        rwa [rampSq, max_eq_left (sub_pos.mpr ht1).le]
      have hexp_gt : (1 / 3 : ℝ) < Real.exp (-rampSq t) := by
        have hlt : Real.exp (-Real.log 3) < Real.exp (-rampSq t) :=
          Real.exp_lt_exp.mpr (neg_lt_neg hr_lt)
        rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at hlt
      dsimp only [y, negYProfile]; linarith
  have hy_hit : y t_hit = 2 := by
    dsimp only [y, negYProfile, rampSq, t_hit]
    have hnn : 0 ≤ Real.sqrt (Real.log 3) := Real.sqrt_nonneg _
    rw [add_sub_cancel_left, max_eq_left hnn, Real.sq_sqrt hlog3_pos.le,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, -y t]
  have hδ_eq : δ = fun t ↦ (-y t) • unitY2 := by
    ext t j; fin_cases j <;> simp [δ, unitY2]
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((-y' t) • unitY2) t := fun t ↦ by
    rw [hδ_eq]; exact (hasDerivAt_negYProfile 3 t).neg.smul_const unitY2
  have hg_cont : Continuous (fun t ↦ sim1GradNo4 (y t)) :=
    continuous_sim1GradNo4_comp hy_cont (fun t ↦ (hy_bd t).1)
  have hgrad_eq : ∀ t ∈ Set.Ico (0 : ℝ) t_hit,
      sim1Config.gradControl (δ t) = sim1GradNo4 (y t) := fun t ht ↦
    (sim1GradNo4_eq_gradControl (hy_bd t).1 (hy_lt2 t ht)).symm
  let φ : ℝ → ℝ := fun t ↦ ∑ j : Fin 2, |(sim1GradNo4 (y t)).ofLp j|
  have hφ_cont : Continuous φ :=
    continuous_finset_sum_mem _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp hg_cont).abs
  have hφ_nn : ∀ s, 0 ≤ φ s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_le : ∀ s, φ s ≤ 6 := fun s ↦ by
    dsimp only [φ]
    rw [Fin.sum_univ_two, sim1GradNo4_apply_0, abs_zero, zero_add]
    exact (PiLp.norm_apply_le _ 1).trans (sim1GradNo4_norm_le (y s))
  let β : ℝ → ℝ := decayBeta φ 30 1 1000
  have hβ_deriv_all : ∀ t : ℝ, HasDerivAt β (1 * (φ t - 1000 * β t)) t :=
    fun t ↦ hasDerivAt_decayBeta hφ_cont 30 1 1000 t
  have hβ_cont : Continuous β :=
    continuous_iff_continuousAt.mpr fun t ↦ (hβ_deriv_all t).continuousAt
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 : ℝ) • sim1GradNo4 (y t) + β t • rampEta t
  have hu_cont : Continuous u :=
    ((continuous_const (y := (1 : ℝ))).smul hg_cont).add (hβ_cont.smul continuous_rampEta)
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in (0 : ℝ)..t, u s
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p t - δ t
  let vStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u t + y' t • unitY2
  have hp0 : p 0 = 0 := by simp [p]
  have hδ0 : δ 0 = 0 := by ext j; fin_cases j <;> simp [δ, hy0 0 (by norm_num)]
  have hc0 : c 0 = 0 := by simp [c, hp0, hδ0]
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (u t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hu_cont.continuousAt
  have hc_deriv : ∀ t ≥ 0, HasDerivAt c (vStar t) t := fun t _ ↦ by
    have h := (hp_deriv t).sub (hδ_deriv t)
    convert h using 1
    ext j; simp [vStar]
  have hy'_cont : Continuous y' := continuous_negYProfileDeriv 3
  have hv_cont : ContinuousOn vStar (Set.Ici 0) :=
    (hu_cont.add (hy'_cont.smul continuous_const)).continuousOn
  have hv_bound : ∀ t ≥ 0, ∀ j : Fin 2, |(vStar t).ofLp j| ≤ 20 := fun t _ j ↦ by
    have hgn : |(sim1GradNo4 (y t)).ofLp j| ≤ 6 :=
      (PiLp.norm_apply_le _ j).trans (sim1GradNo4_norm_le (y t))
    have hy'n : |y' t| ≤ 3 := abs_negYProfileDeriv_le (by norm_num) t
    have hη_j : |(rampEta t).ofLp j| ≤ 1 := by
      fin_cases j
      · change |(rampEta t).ofLp 0| ≤ 1
        rw [rampEta_apply_0, abs_zero]; exact zero_le_one
      · exact abs_rampEta_apply_1_le_one t
    have hy_j : |unitY2.ofLp j| ≤ 1 := by fin_cases j <;> simp [unitY2]
    dsimp only [vStar, u]
    simp only [PiLp.add_apply, PiLp.smul_apply, one_smul, smul_eq_mul]
    by_cases ht_half : t ≤ 1 / 2
    · have hη0 : rampEta t = 0 := by
        dsimp only [rampEta]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_half h)]
      have ht1 : t ≤ 1 := ht_half.trans (by norm_num)
      have hy'0 : y' t = 0 := by
        dsimp only [y', negYProfileDeriv, rampSqDeriv]
        simp [sub_nonpos.mpr ht1]
      rw [hη0, PiLp.zero_apply, mul_zero, add_zero, hy'0, zero_mul, add_zero]
      exact hgn.trans (by norm_num)
    · push Not at ht_half
      have hβ1 := decayBeta_thirty_le_one_on_ge_half hφ_cont hφ_nn hφ_le ht_half.le
      calc
        |(sim1GradNo4 (y t)).ofLp j + β t * (rampEta t).ofLp j + y' t * unitY2.ofLp j|
            ≤ |(sim1GradNo4 (y t)).ofLp j| + |β t * (rampEta t).ofLp j| +
                |y' t * unitY2.ofLp j| := by
              linarith [abs_add_le
                ((sim1GradNo4 (y t)).ofLp j + β t * (rampEta t).ofLp j) (y' t * unitY2.ofLp j),
                abs_add_le ((sim1GradNo4 (y t)).ofLp j) (β t * (rampEta t).ofLp j)]
        _ = |(sim1GradNo4 (y t)).ofLp j| + |β t| * |(rampEta t).ofLp j| +
              |y' t| * |unitY2.ofLp j| := by simp only [abs_mul]
        _ ≤ 6 + 1 * 1 + 3 * 1 := by
            gcongr
            rw [abs_of_nonneg hβ1.1]
            exact hβ1.2
        _ ≤ 20 := by norm_num
  have hpc : ∀ t, p t - c t = δ t := fun t ↦ by simp [c]
  have hp_sol : ODE.IsNonautDiffInclusionSolOn
      (fun t x ↦ sim1Config.filippovSMCControlSet 1 (β t) (x - c t)) 0 t_hit p := by
    refine ⟨u, hu_cont.intervalIntegrable 0 t_hit, fun t _ ↦ by simp [p], ?_⟩
    have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 t_hit)), t ≠ t_hit :=
      ae_iff.mpr (measure_mono_null (fun t (ht : ¬ t ≠ t_hit) ↦ by simpa using ht)
        (measure_singleton t_hit))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with t ht hne
    have ht_ico : t ∈ Set.Ico (0 : ℝ) t_hit := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    rw [sim1Config.mem_filippovSMCControlSet_iff, hpc t, hgrad_eq t ht_ico]
    exact ⟨rampEta t, (hgrad_eq t ht_ico) ▸
      rampEta_mem_sgn_negY_lt_two hy0 hy_pos (hy_lt2 t ht_ico), rfl⟩
  refine ⟨1, 1, 1000, 30, 20, t_hit, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by linarith, c, vStar, p, β, hc0, hc_deriv, hv_cont, hv_bound, ?_, hp_sol, ?_, ?_⟩
  · intro α hα
    have hβ0 : β 0 = 30 := by simp [β, decayBeta]
    have hpStar : pStar₀ = 0 := sim1Config_fermatWeberPoint_eq_zero
    rw [hpStar, hpc 0, hδ0, hβ0, adaptiveSMCLyap_zero_at_eq]
    exact hα.le
  · intro t ht
    simpa only [hpc t, hgrad_eq t ht] using hβ_deriv_all t
  · rw [hpc t_hit, sim1Config_pos]
    ext j; fin_cases j <;> simp [δ, hy_hit, sim1Pos_4]

end Lemma6Counterexamples

end Papers.arxiv_2410_18470
