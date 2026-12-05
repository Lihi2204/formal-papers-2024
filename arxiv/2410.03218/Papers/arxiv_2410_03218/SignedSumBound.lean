module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03218.FixedDirectionTail

/-!
# Signed Disturbance Sum Tail Bounds and `Lemma 4`

This module derives the exponential upper tail bound on the one-dimensional trajectory energy
`∑_{t < T} ⟪y, x_t⟫^2`, the self-normalized sub-Gaussian martingale lower tail bound on the signed
disturbance sum `∑_{w_t^i ≠ 0} ⟪y, x_t⟫ · sgn(w_t^i)` (`eqs. convert`, `subgparam`, `imp2`), and
the fixed-direction positivity bound for `∑_{t < T} z_t^i(y)` (`Lemma 4`, `fixedy`, `eq. ffbound`).

## Main declarations

* `Papers.arxiv_2410_03218.energy_sum_tail_bound`: exponential tail bound for
  `∑_{t < T} ⟪y, x_t⟫^2` under Assumptions 1 and 2.
* `Papers.arxiv_2410_03218.self_normalized_signed_sum_mgf`: supermartingale exponential bound
  `𝔼[exp(θ ∑_{t < T} ⟪y, x_t⟫ sgn(w_t^i) - θ^2 ∑_{t < T} ⟪y, x_t⟫^2)] ≤ 1`.
* `Papers.arxiv_2410_03218.signed_sum_lower_tail`: lower tail bound for
  `∑_{w_t^i ≠ 0} ⟪y, x_t⟫ sgn(w_t^i)` (`eqs. convert`, `subgparam`, `imp2`).
* `Papers.arxiv_2410_03218.fixed_y_zVar_sum_pos`: high-probability positivity of
  `∑_{t < T} z_t^i(y)` for fixed `(y, i)` (`Lemma 4`, `fixedy`, `eq. ffbound`).

## Source correspondence

* Lemma 4 (`fixedy`, `eqs. convert`, `subgparam`, `imp2`, `25`, `finalbound`, `ffbound`) in
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

* Avoids conditioning on the full-horizon sign `σ`-algebra `ℱ^i` (`ACC.tex:548–570`) via the
  `ℱ_t`-adapted supermartingale bound `self_normalized_signed_sum_mgf` and additive trajectory
  energy tail `energy_sum_tail_bound` (`README.md#formalization-notes` §3).
* Incorporates the explicit `p`-dependence required as `p → 0^+`
  (`not_inv_p_directional_margin_bound` in `ErrataCounterexample.lean`;
  `README.md#formalization-notes` §2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section ConvolutionEnergyTail

variable {Ω : Type*} {d : ℕ}

/-- Operator norm of `(Matrix.toEuclideanLin (A ^ m)).toContinuousLinearMap` is bounded by
`‖A‖ ^ m` for all `m : ℕ`. -/
lemma norm_toEuclideanLin_pow_le (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ‖(Matrix.toEuclideanLin (A ^ m)).toContinuousLinearMap‖ ≤ ‖A‖ ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext v
      simp [Matrix.toLpLin_one]
    rw [h1]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hcomp : (Matrix.toEuclideanLin (A ^ m * A)).toContinuousLinearMap =
        (Matrix.toEuclideanLin (A ^ m)).toContinuousLinearMap.comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap := by
      ext v
      simp
    rw [hcomp]
    calc
      ‖(Matrix.toEuclideanLin (A ^ m)).toContinuousLinearMap.comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap‖
        ≤ ‖(Matrix.toEuclideanLin (A ^ m)).toContinuousLinearMap‖ *
            ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ ^ m * ‖A‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg _)

private lemma sum_pow_sub_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hshift : ∑ k ∈ Finset.range t, ρ ^ (t - k) =
        ρ * ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have heq : t - k = (t - 1 - k) + 1 := by omega
      rw [heq, pow_succ']
    rw [hshift]
    have hmul : ρ * ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) ≤ ρ * (1 - ρ)⁻¹ :=
      mul_le_mul_of_nonneg_left ih hρ0
    have hid : ρ * (1 - ρ)⁻¹ + 1 = (1 - ρ)⁻¹ := by
      field_simp [h1ρ.ne']
      ring
    linarith

private lemma exp_weighted_sum_le {ι : Type*} (s : Finset ι)
    (a x : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {W : ℝ} (hW : 0 < W)
    (ha_sum : ∑ i ∈ s, a i ≤ W) :
    Real.exp ((∑ i ∈ s, a i * x i) / W) ≤
      (1 - (∑ i ∈ s, a i) / W) * 1 + ∑ i ∈ s, (a i / W) * Real.exp (x i) := by
  classical
  let t : Finset (Option ι) := insert none (s.image some)
  let w' : Option ι → ℝ := fun o ↦
    match o with
    | none => 1 - (∑ i ∈ s, a i) / W
    | some i => a i / W
  let p : Option ι → ℝ := fun o ↦
    match o with
    | none => 0
    | some i => x i
  have hnone : (none : Option ι) ∉ s.image some := by simp
  have hw_nonneg : ∀ o ∈ t, 0 ≤ w' o := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · simp only [w', sub_nonneg]
      exact (div_le_one hW).mpr ha_sum
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho'
      exact div_nonneg (ha i hi) hW.le
  have hw_sum : ∑ o ∈ t, w' o = 1 := by
    simp only [t, Finset.sum_insert hnone, Finset.sum_image (Option.some_injective ι).injOn, w',
      ← Finset.sum_div]
    ring
  have hp_sum : ∑ o ∈ t, w' o * p o = (∑ i ∈ s, a i * x i) / W := by
    simp only [t, Finset.sum_insert hnone, Finset.sum_image (Option.some_injective ι).injOn, w', p,
      mul_zero, zero_add, div_mul_eq_mul_div, ← Finset.sum_div]
  have hconv := ConvexOn.map_sum_le convexOn_exp
    (fun o ho ↦ hw_nonneg o ho) hw_sum (fun o _ ↦ Set.mem_univ (p o))
  simp only [smul_eq_mul] at hconv
  rw [hp_sum, Finset.sum_insert hnone, Finset.sum_image (Option.some_injective ι).injOn] at hconv
  simpa [w', p, Real.exp_zero] using hconv

private lemma sum_pow_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, ρ ^ m ≤ (1 - ρ)⁻¹ := by
  have heq : ∑ m ∈ Finset.range N, ρ ^ m = ∑ m ∈ Finset.range N, ρ ^ (N - 1 - m) := by
    refine Finset.sum_bij (fun m _ ↦ N - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_range] at hm
      congr 1
      omega
  rw [heq]
  exact sum_pow_sub_le_inv hρ0 hρ1 N

private lemma weighted_exp_sq_integral_le_two [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {N : ℕ} {ρ σ_w : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (Z : ℕ → Ω → ℝ)
    (hZ_meas : ∀ m ∈ Finset.range N, Measurable (Z m))
    (hZ : ∀ m ∈ Finset.range N,
      Integrable (fun ω ↦ Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ν ∧
        ∫ ω, Real.exp ((Z m ω / (2 * σ_w)) ^ 2) ∂ν ≤ 2) :
    Integrable (fun ω ↦ Real.exp ((∑ m ∈ Finset.range N,
        ρ ^ m * (Z m ω / (2 * σ_w)) ^ 2) / (1 - ρ)⁻¹)) ν ∧
      ∫ ω, Real.exp ((∑ m ∈ Finset.range N,
        ρ ^ m * (Z m ω / (2 * σ_w)) ^ 2) / (1 - ρ)⁻¹) ∂ν ≤ 2 := by
  set W1 : ℝ := (1 - ρ)⁻¹
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hW1_pos : 0 < W1 := inv_pos.mpr h1ρ
  have ha_nonneg : ∀ m ∈ Finset.range N, 0 ≤ ρ ^ m := fun m _ ↦ pow_nonneg hρ0 m
  have ha_sum : ∑ m ∈ Finset.range N, ρ ^ m ≤ W1 := sum_pow_le_inv hρ0 hρ1 N
  let Φ : Ω → ℝ := fun ω ↦
    Real.exp ((∑ m ∈ Finset.range N, ρ ^ m * (Z m ω / (2 * σ_w)) ^ 2) / W1)
  have hΦ_pt : ∀ ω, Φ ω ≤
      (1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1) * 1 +
        ∑ m ∈ Finset.range N, (ρ ^ m / W1) * Real.exp ((Z m ω / (2 * σ_w)) ^ 2) :=
    fun ω ↦ exp_weighted_sum_le (Finset.range N) (fun m ↦ ρ ^ m)
      (fun m ↦ (Z m ω / (2 * σ_w)) ^ 2) ha_nonneg hW1_pos ha_sum
  have hΦ_meas : Measurable Φ :=
    Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum (Finset.range N) fun m hm ↦
        measurable_const.mul (((hZ_meas m hm).div_const _).pow_const 2)).div_const W1)
  have hsum_exp_int : ∀ s' : Finset ℕ,
      (∀ m ∈ s', Integrable (fun ω ↦ Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ν) →
      Integrable (fun ω ↦ ∑ m ∈ s', (ρ ^ m / W1) * Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ν := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; simp
    | @insert m s'' hnot ih =>
      intro h
      simp only [Finset.sum_insert hnot]
      exact ((h m (Finset.mem_insert_self _ _)).const_mul _).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  have hsum_int : Integrable (fun ω ↦
      (1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1) * 1 +
        ∑ m ∈ Finset.range N, (ρ ^ m / W1) * Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ν :=
    (integrable_const _).add (hsum_exp_int (Finset.range N) fun m hm ↦ (hZ m hm).1)
  have hΦ_int : Integrable Φ ν :=
    hsum_int.mono' hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hΦ_pt ω)
  have hint_sum_eq : ∀ s' : Finset ℕ,
      (∀ m ∈ s', Integrable (fun ω ↦ Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ν) →
      ∫ ω, (∑ m ∈ s', (ρ ^ m / W1) * Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ∂ν =
        ∑ m ∈ s', (ρ ^ m / W1) * ∫ ω, Real.exp ((Z m ω / (2 * σ_w)) ^ 2) ∂ν := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; simp
    | @insert m s'' hnot ih =>
      intro h
      simp only [Finset.sum_insert hnot]
      rw [integral_add ((h m (Finset.mem_insert_self _ _)).const_mul _)
        (hsum_exp_int s'' fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
        integral_const_mul, ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]
  refine ⟨hΦ_int, ?_⟩
  calc
    ∫ ω, Φ ω ∂ν
      ≤ ∫ ω, ((1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1) * 1 +
          ∑ m ∈ Finset.range N, (ρ ^ m / W1) * Real.exp ((Z m ω / (2 * σ_w)) ^ 2)) ∂ν :=
        integral_mono hΦ_int hsum_int hΦ_pt
    _ = (1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1) * 1 +
          ∑ m ∈ Finset.range N, (ρ ^ m / W1) *
            ∫ ω, Real.exp ((Z m ω / (2 * σ_w)) ^ 2) ∂ν := by
        rw [integral_add (integrable_const _)
          (hsum_exp_int (Finset.range N) fun m hm ↦ (hZ m hm).1),
          integral_const, probReal_univ, one_smul,
          hint_sum_eq (Finset.range N) fun m hm ↦ (hZ m hm).1]
    _ ≤ (1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1) * 2 +
          ∑ m ∈ Finset.range N, (ρ ^ m / W1) * 2 := by
        have h1 : 0 ≤ 1 - (∑ m ∈ Finset.range N, ρ ^ m) / W1 :=
          sub_nonneg.mpr ((div_le_one hW1_pos).mpr ha_sum)
        refine add_le_add (by linarith) (Finset.sum_le_sum fun m hm ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hZ m hm).2 (div_nonneg (ha_nonneg m hm) hW1_pos.le)
    _ = 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring

/-- Exponential upper tail bound for the one-dimensional trajectory energy
`∑_{t < T} ⟪y, x_t⟫^2` under Assumptions 1 and 2 (`‖A*‖ < 1`, conditional `ψ₂`-norm `≤ σ_w`),
with additive `T + 1 + u` scaling. -/
theorem energy_sum_tail_bound [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (T : ℕ) (u : ℝ) :
    μ.real {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ‖A_star‖) ^ 2 ≤
      ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2} ≤
      Real.exp (-u) := by
  let ℱ := canonicalFiltration hx0 hw
  set ρ : ℝ := ‖A_star‖
  have hρ0 : 0 ≤ ρ := norm_nonneg A_star
  have hρ1 : ρ < 1 := hA
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hσ_pos : 0 < σ_w := hpsi2.1
  set W1 : ℝ := (1 - ρ)⁻¹
  have hW1_pos : 0 < W1 := inv_pos.mpr h1ρ
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  let uVec : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    ((Matrix.toEuclideanLin (A_star ^ m)).toContinuousLinearMap.adjoint) y
  have huVec_norm : ∀ m : ℕ, ‖uVec m‖ ≤ ρ ^ m := by
    intro m
    let L := (Matrix.toEuclideanLin (A_star ^ m)).toContinuousLinearMap
    calc
      ‖uVec m‖ ≤ ‖L.adjoint‖ * ‖y‖ := L.adjoint.le_opNorm y
      _ = ‖L‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖L‖ * 1 := by rw [hy_norm]
      _ = ‖L‖ := mul_one _
      _ ≤ ρ ^ m := norm_toEuclideanLin_pow_le A_star m
  let Z0 : ℕ → Ω → ℝ := fun t ω ↦
    if ρ ^ t = 0 then 0 else (ρ ^ t)⁻¹ * inner ℝ (x0 ω) (uVec t)
  let Zw : ℕ → ℕ → Ω → ℝ := fun k t ω ↦
    if ρ ^ (t - 1 - k) = 0 then 0 else (ρ ^ (t - 1 - k))⁻¹ * inner ℝ (w k ω) (uVec (t - 1 - k))
  have hZ0_eq : ∀ t ω, inner ℝ y (Matrix.toEuclideanLin (A_star ^ t) (x0 ω)) = ρ ^ t * Z0 t ω := by
    intro t ω
    dsimp only [Z0]
    split_ifs with h0
    · have hnorm0 : ‖uVec t‖ = 0 := le_antisymm ((huVec_norm t).trans (le_of_eq h0)) (norm_nonneg _)
      have hu0 : uVec t = 0 := norm_eq_zero.mp hnorm0
      have hadj : inner ℝ (x0 ω) (uVec t) =
          inner ℝ (Matrix.toEuclideanLin (A_star ^ t) (x0 ω)) y :=
        ContinuousLinearMap.adjoint_inner_right
          (Matrix.toEuclideanLin (A_star ^ t)).toContinuousLinearMap (x0 ω) y
      rw [real_inner_comm, ← hadj, hu0, inner_zero_right, mul_zero]
    · have hadj : inner ℝ (x0 ω) (uVec t) =
          inner ℝ (Matrix.toEuclideanLin (A_star ^ t) (x0 ω)) y :=
        ContinuousLinearMap.adjoint_inner_right
          (Matrix.toEuclideanLin (A_star ^ t)).toContinuousLinearMap (x0 ω) y
      rw [real_inner_comm, ← hadj, mul_inv_cancel_left₀ h0]
  have hZw_eq : ∀ k t ω,
      inner ℝ y (Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k ω)) =
        ρ ^ (t - 1 - k) * Zw k t ω := by
    intro k t ω
    dsimp only [Zw]
    split_ifs with h0
    · have hnorm0 : ‖uVec (t - 1 - k)‖ = 0 :=
        le_antisymm ((huVec_norm (t - 1 - k)).trans (le_of_eq h0)) (norm_nonneg _)
      have hu0 : uVec (t - 1 - k) = 0 := norm_eq_zero.mp hnorm0
      have hadj : inner ℝ (w k ω) (uVec (t - 1 - k)) =
          inner ℝ (Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k ω)) y :=
        ContinuousLinearMap.adjoint_inner_right
          (Matrix.toEuclideanLin (A_star ^ (t - 1 - k))).toContinuousLinearMap (w k ω) y
      rw [real_inner_comm, ← hadj, hu0, inner_zero_right, mul_zero]
    · have hadj : inner ℝ (w k ω) (uVec (t - 1 - k)) =
          inner ℝ (Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k ω)) y :=
        ContinuousLinearMap.adjoint_inner_right
          (Matrix.toEuclideanLin (A_star ^ (t - 1 - k))).toContinuousLinearMap (w k ω) y
      rw [real_inner_comm, ← hadj, mul_inv_cancel_left₀ h0]
  have hx0_F0 : Measurable[ℱ 0] x0 := (comap_measurable x0).mono le_sup_left le_rfl
  have hZ0_F0 : ∀ t, Measurable[ℱ 0] (Z0 t) := by
    intro t
    dsimp only [Z0]
    split_ifs
    · exact measurable_const
    · exact measurable_const.mul
        ((continuous_id.inner (continuous_const (y := uVec t))).measurable.comp hx0_F0)
  have hZ0_meas : ∀ t, Measurable (Z0 t) := fun t ↦ (hZ0_F0 t).mono (ℱ.le 0) le_rfl
  have hZw_Fk1 : ∀ k t, Measurable[ℱ (k + 1)] (Zw k t) := by
    intro k t
    have hwk : Measurable[ℱ (k + 1)] (w k) :=
      (comap_measurable (w k)).mono
        (le_sup_of_le_right (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl)) le_rfl
    dsimp only [Zw]
    split_ifs
    · exact measurable_const
    · exact measurable_const.mul
        ((continuous_id.inner (continuous_const (y := uVec (t - 1 - k)))).measurable.comp hwk)
  have hZw_meas : ∀ k t, Measurable (Zw k t) := fun k t ↦ (hZw_Fk1 k t).mono (ℱ.le (k + 1)) le_rfl
  have hZ0_exp : ∀ t,
      Integrable (fun ω ↦ Real.exp ((Z0 t ω / (2 * σ_w)) ^ 2)) μ ∧
        ∫ ω, Real.exp ((Z0 t ω / (2 * σ_w)) ^ 2) ∂μ ≤ 2 := by
    intro t
    by_cases h0 : ρ ^ t = 0
    · have hZ0_zero : Z0 t = fun _ ↦ 0 := by
        ext ω
        simp only [Z0, h0, ↓reduceIte]
      rw [hZ0_zero]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
      refine ⟨integrable_const 1, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      norm_num
    · have hZ0_fun : Z0 t = fun ω ↦ (ρ ^ t)⁻¹ * inner ℝ (x0 ω) (uVec t) := by
        ext ω
        simp only [Z0, h0, ↓reduceIte]
      rw [hZ0_fun]
      have hsub' : IsSubgaussian (fun ω ↦ (ρ ^ t)⁻¹ * inner ℝ (x0 ω) (uVec t)) μ :=
        isSubgaussian_const_mul (ρ ^ t)⁻¹ (hpsi2.2.1 (uVec t))
      have hpsi_le : psi2Norm (fun ω ↦ (ρ ^ t)⁻¹ * inner ℝ (x0 ω) (uVec t)) μ ≤ σ_w := by
        calc
          psi2Norm (fun ω ↦ (ρ ^ t)⁻¹ * inner ℝ (x0 ω) (uVec t)) μ
            = |(ρ ^ t)⁻¹| * psi2Norm (fun ω ↦ inner ℝ (x0 ω) (uVec t)) μ :=
              psi2Norm_smul (ρ ^ t)⁻¹ _
          _ ≤ (ρ ^ t)⁻¹ * (‖uVec t‖ * vecPsi2Norm x0 μ) := by
              rw [abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (pow_nonneg hρ0 t) (Ne.symm h0)))]
              exact mul_le_mul_of_nonneg_left
                (psi2Norm_inner_le_norm_mul_vecPsi2Norm hpsi2.2.1 (uVec t)) (by positivity)
          _ ≤ (ρ ^ t)⁻¹ * (ρ ^ t * σ_w) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (huVec_norm t) hpsi2.2.2.1
                  (vecPsi2Norm_nonneg x0 μ) (pow_nonneg hρ0 t)) (by positivity)
          _ = σ_w := inv_mul_cancel_left₀ h0 σ_w
      have hc := mem_subgaussianSet_of_gt (c := 2 * σ_w) hsub' (by linarith [hpsi2.1])
      exact ⟨hc.2.2.1, hc.2.2.2⟩
  let Q0 : Ω → ℝ := fun ω ↦
    (∑ t ∈ Finset.range T, ρ ^ t * (Z0 t ω / (2 * σ_w)) ^ 2) / W1
  let Qk : ℕ → Ω → ℝ := fun k ω ↦
    (∑ m ∈ Finset.range (T - 1 - k), ρ ^ m * (Zw k (k + 1 + m) ω / (2 * σ_w)) ^ 2) / W1
  have hQ0_F0 : Measurable[ℱ 0] Q0 :=
    (Finset.measurable_sum (Finset.range T) fun t _ ↦
      measurable_const.mul (((hZ0_F0 t).div_const _).pow_const 2)).div_const W1
  have hQk_Fk1 : ∀ k, Measurable[ℱ (k + 1)] (Qk k) := fun k ↦
    (Finset.measurable_sum (Finset.range (T - 1 - k)) fun m _ ↦
      measurable_const.mul (((hZw_Fk1 k (k + 1 + m)).div_const _).pow_const 2)).div_const W1
  have hQk_meas : ∀ k, Measurable (Qk k) := fun k ↦ (hQk_Fk1 k).mono (ℱ.le (k + 1)) le_rfl
  have hQ0_mgf : Integrable (fun ω ↦ Real.exp (Q0 ω)) μ ∧ ∫ ω, Real.exp (Q0 ω) ∂μ ≤ 2 :=
    weighted_exp_sq_integral_le_two hρ0 hρ1 Z0 (fun t _ ↦ hZ0_meas t) (fun t _ ↦ hZ0_exp t)
  have hQk_cond_mgf : ∀ k : ℕ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le k)),
      Integrable (fun ω ↦ Real.exp (Qk k ω)) (condExpKernel μ (ℱ k) ω₀) ∧
        ∫ ω, Real.exp (Qk k ω) ∂(condExpKernel μ (ℱ k) ω₀) ≤ 2 := by
    intro k
    filter_upwards [hpsi2.2.2.2 k] with ω₀ ⟨hsub, hnorm⟩
    set ν := condExpKernel μ (ℱ k) ω₀
    refine weighted_exp_sq_integral_le_two hρ0 hρ1 (fun m ↦ Zw k (k + 1 + m))
      (fun m _ ↦ hZw_meas k (k + 1 + m)) (fun m _ ↦ ?_)
    have hsub_eq : (k + 1 + m) - 1 - k = m := by omega
    by_cases h0 : ρ ^ ((k + 1 + m) - 1 - k) = 0
    · have hZw_zero : Zw k (k + 1 + m) = fun _ ↦ 0 := by
        ext ω
        simp only [Zw, h0, ↓reduceIte]
      rw [hZw_zero]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
      refine ⟨integrable_const 1, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      norm_num
    · have hZw_fun : Zw k (k + 1 + m) = fun ω ↦
          (ρ ^ ((k + 1 + m) - 1 - k))⁻¹ * inner ℝ (w k ω) (uVec ((k + 1 + m) - 1 - k)) := by
        ext ω
        simp only [Zw, h0, ↓reduceIte]
      rw [hZw_fun]
      set r := (k + 1 + m) - 1 - k
      have hsub' : IsSubgaussian (fun ω ↦ (ρ ^ r)⁻¹ * inner ℝ (w k ω) (uVec r)) ν :=
        isSubgaussian_const_mul (ρ ^ r)⁻¹ (hsub (uVec r))
      have hpsi_le : psi2Norm (fun ω ↦ (ρ ^ r)⁻¹ * inner ℝ (w k ω) (uVec r)) ν ≤ σ_w := by
        calc
          psi2Norm (fun ω ↦ (ρ ^ r)⁻¹ * inner ℝ (w k ω) (uVec r)) ν
            = |(ρ ^ r)⁻¹| * psi2Norm (fun ω ↦ inner ℝ (w k ω) (uVec r)) ν :=
              psi2Norm_smul (ρ ^ r)⁻¹ _
          _ ≤ (ρ ^ r)⁻¹ * (‖uVec r‖ * vecPsi2Norm (w k) ν) := by
              rw [abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (pow_nonneg hρ0 r) (Ne.symm h0)))]
              exact mul_le_mul_of_nonneg_left
                (psi2Norm_inner_le_norm_mul_vecPsi2Norm hsub (uVec r)) (by positivity)
          _ ≤ (ρ ^ r)⁻¹ * (ρ ^ r * σ_w) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (huVec_norm r) hnorm
                  (vecPsi2Norm_nonneg (w k) ν) (pow_nonneg hρ0 r)) (by positivity)
          _ = σ_w := inv_mul_cancel_left₀ h0 σ_w
      have hc := mem_subgaussianSet_of_gt (c := 2 * σ_w) hsub' (by linarith)
      exact ⟨hc.2.2.1, hc.2.2.2⟩
  have hmgf_prod : ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (Q0 ω + ∑ k ∈ Finset.range n, Qk k ω)) μ ∧
        ∫ ω, Real.exp (Q0 ω + ∑ k ∈ Finset.range n, Qk k ω) ∂μ ≤ (2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one] using hQ0_mgf
    | succ m ih =>
      set f : Ω → ℝ := fun ω ↦ Real.exp (Q0 ω + ∑ k ∈ Finset.range m, Qk k ω)
      set g : Ω → ℝ := fun ω ↦ Real.exp (Qk m ω)
      have hf_sm : StronglyMeasurable[ℱ m] f := by
        have hQ0_m : Measurable[ℱ m] Q0 := hQ0_F0.mono (ℱ.mono (Nat.zero_le m)) le_rfl
        have hsum_m : Measurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, Qk k ω) :=
          Finset.measurable_sum (Finset.range m) fun k hk ↦
            (hQk_Fk1 k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl
        exact (Real.continuous_exp.measurable.comp (hQ0_m.add hsum_m)).stronglyMeasurable
      have hg_meas : Measurable g := Real.continuous_exp.measurable.comp (hQk_meas m)
      have hfg_meas : Measurable (f * g) := ((hf_sm.mono (ℱ.le m)).measurable).mul hg_meas
      have hfg_eq : (fun ω ↦ Real.exp (Q0 ω + ∑ k ∈ Finset.range (m + 1), Qk k ω)) = f * g := by
        ext ω
        simp only [f, g, Pi.mul_apply, Finset.sum_range_succ, ← add_assoc, Real.exp_add]
      let gN : ℕ → Ω → ℝ := fun N ω ↦ min (g ω) (N : ℝ)
      have hgN_meas : ∀ N : ℕ, Measurable (gN N) := fun N ↦ hg_meas.min measurable_const
      have hgN_nonneg : ∀ N ω, 0 ≤ gN N ω :=
        fun N _ ↦ le_min (Real.exp_nonneg _) (Nat.cast_nonneg N)
      have hfgN_int : ∀ N : ℕ, Integrable (f * gN N) μ := by
        intro N
        have hb := ih.1.bdd_mul (hgN_meas N).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (hgN_nonneg N ω)]
            exact min_le_right _ _)
        exact hb.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      have hgN_int : ∀ N : ℕ, Integrable (gN N) μ := fun N ↦
        Integrable.of_bound (hgN_meas N).aestronglyMeasurable (N : ℝ)
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hgN_nonneg N ω)]; exact min_le_right _ _)
      have hfgN_mean : ∀ N : ℕ, ∫ ω, (f * gN N) ω ∂μ ≤ (2 : ℝ) ^ (m + 1 + 1) := by
        intro N
        have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm (hfgN_int N) (hgN_int N)
        have hkern := condExp_ae_eq_integral_condExpKernel (ℱ.le m) (hgN_int N)
        have hae_g : ∀ᵐ ω₀ ∂μ, ∫ ω, gN N ω ∂(condExpKernel μ (ℱ m) ω₀) ≤ 2 := by
          filter_upwards [ae_of_ae_trim (ℱ.le m) (hQk_cond_mgf m)] with ω₀ ⟨hg_int_k, hg_le_k⟩
          have hgN_kern : Integrable (gN N) (condExpKernel μ (ℱ m) ω₀) :=
            Integrable.of_bound (hgN_meas N).aestronglyMeasurable (N : ℝ)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (hgN_nonneg N ω)]; exact min_le_right _ _)
          exact (integral_mono hgN_kern hg_int_k fun _ ↦ min_le_left _ _).trans hg_le_k
        have hce_le : μ[f * gN N | ℱ m] ≤ᵐ[μ] fun ω₀ ↦ f ω₀ * 2 := by
          filter_upwards [hpull, hkern, hae_g] with ω₀ h1 h2 h3
          rw [h1, Pi.mul_apply, h2]
          exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
        calc
          ∫ ω, (f * gN N) ω ∂μ
            = ∫ ω, μ[f * gN N | ℱ m] ω ∂μ := (integral_condExp (ℱ.le m)).symm
          _ ≤ ∫ ω, f ω * 2 ∂μ :=
              integral_mono_ae integrable_condExp (ih.1.mul_const _) hce_le
          _ = (∫ ω, f ω ∂μ) * 2 := integral_mul_const _ _
          _ ≤ (2 : ℝ) ^ (m + 1) * 2 := mul_le_mul_of_nonneg_right ih.2 zero_le_two
          _ = (2 : ℝ) ^ (m + 1 + 1) := (pow_succ (2 : ℝ) (m + 1)).symm
      have hsup_eq : (fun ω ↦ ENNReal.ofReal ((f * g) ω)) =
          fun ω ↦ ⨆ N : ℕ, ENNReal.ofReal ((f * gN N) ω) := by
        ext ω
        simp only [Pi.mul_apply, gN]
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge (g ω)
          refine le_iSup_of_le N ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_min le_rfl hN) (Real.exp_nonneg _))
        · exact iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _))
      have hlint_le : ∫⁻ ω, ENNReal.ofReal ((f * g) ω) ∂μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1 + 1)) := by
        rw [hsup_eq, lintegral_iSup
          (fun N ↦ (((hf_sm.mono (ℱ.le m)).measurable).mul (hgN_meas N)).ennreal_ofReal)
          (fun _ _ hmn ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (min_le_min le_rfl (Nat.cast_le.mpr hmn)) (Real.exp_nonneg _)))]
        refine iSup_le fun N ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hfgN_int N)
          (ae_of_all _ fun ω ↦ mul_nonneg (Real.exp_nonneg _) (hgN_nonneg N ω))]
        exact ENNReal.ofReal_le_ofReal (hfgN_mean N)
      have hfg_int : Integrable (f * g) μ := by
        refine ⟨hfg_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun ω ↦ by
            rw [Pi.mul_apply]
            exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
      rw [hfg_eq]
      refine ⟨hfg_int, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hfg_int
          (ae_of_all _ fun ω ↦ by
            rw [Pi.mul_apply]
            exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      exact hlint_le
  have hpt_energy : ∀ ω,
      ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2 ≤
        8 * σ_w ^ 2 / (1 - ρ) ^ 2 * (Q0 ω + ∑ k ∈ Finset.range T, Qk k ω) := by
    intro ω
    have hswap : ∀ N : ℕ, ∑ t ∈ Finset.range N, ∑ k ∈ Finset.range t,
        (2 * W1 * ρ ^ (t - 1 - k)) * Zw k t ω ^ 2 =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - 1 - k),
          (2 * W1 * ρ ^ m) * Zw k (k + 1 + m) ω ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel,
          Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hlen : N - k = (N - 1 - k) + 1 := by omega
        have hidx : k + 1 + (N - 1 - k) = N := by omega
        rw [hlen, Finset.sum_range_succ, hidx]
    have hrhs_eq : 8 * σ_w ^ 2 / (1 - ρ) ^ 2 * (Q0 ω + ∑ k ∈ Finset.range T, Qk k ω) =
        (∑ t ∈ Finset.range T, (2 * W1 * ρ ^ t) * Z0 t ω ^ 2) +
          ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
            (2 * W1 * ρ ^ (t - 1 - k)) * Zw k t ω ^ 2 := by
      rw [hswap T, mul_add]
      congr 1
      · simp only [Q0, W1]
        rw [div_inv_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        field_simp [hσ_pos.ne', h1ρ.ne']
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Qk, W1]
        rw [div_inv_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        field_simp [hσ_pos.ne', h1ρ.ne']
        ring
    rw [hrhs_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hxt : inner ℝ y (stateSeq A_star x0 w t ω) =
        ρ ^ t * Z0 t ω + ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω := by
      rw [stateSeq_eq_sum, inner_add_right, inner_sum, hZ0_eq]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hZw_eq k t ω
    have hsq2 : (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2 ≤
        2 * (ρ ^ t * Z0 t ω) ^ 2 + 2 * (∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω) ^ 2 := by
      rw [hxt]
      set u1 := ρ ^ t * Z0 t ω
      set u2 := ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω
      linarith only [sq_nonneg (u1 - u2),
        show (u1 + u2) ^ 2 + (u1 - u2) ^ 2 = 2 * u1 ^ 2 + 2 * u2 ^ 2 by ring]
    have hW1_ge_one : 1 ≤ W1 := by
      simp only [W1]
      rw [one_le_inv₀ h1ρ]
      linarith
    have hterm0 : 2 * (ρ ^ t * Z0 t ω) ^ 2 ≤ (2 * W1 * ρ ^ t) * Z0 t ω ^ 2 := by
      have hpow_le : (ρ ^ t) ^ 2 ≤ ρ ^ t := by
        have hle1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 hρ1.le
        nlinarith [pow_nonneg hρ0 t]
      have hstep1 : 2 * (ρ ^ t * Z0 t ω) ^ 2 ≤ 2 * ρ ^ t * Z0 t ω ^ 2 := by
        have : 2 * (ρ ^ t * Z0 t ω) ^ 2 = 2 * ((ρ ^ t) ^ 2 * Z0 t ω ^ 2) := by ring
        rw [this]
        nlinarith [sq_nonneg (Z0 t ω)]
      have hstep2 : 2 * ρ ^ t * Z0 t ω ^ 2 ≤ (2 * W1 * ρ ^ t) * Z0 t ω ^ 2 := by
        have hnn : 0 ≤ 2 * ρ ^ t * Z0 t ω ^ 2 := by positivity
        calc
          2 * ρ ^ t * Z0 t ω ^ 2 = 1 * (2 * ρ ^ t * Z0 t ω ^ 2) := (one_mul _).symm
          _ ≤ W1 * (2 * ρ ^ t * Z0 t ω ^ 2) := mul_le_mul_of_nonneg_right hW1_ge_one hnn
          _ = (2 * W1 * ρ ^ t) * Z0 t ω ^ 2 := by ring
      exact hstep1.trans hstep2
    have htermw : 2 * (∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω) ^ 2 ≤
        ∑ k ∈ Finset.range t, (2 * W1 * ρ ^ (t - 1 - k)) * Zw k t ω ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
        (fun k ↦ Real.sqrt (ρ ^ (t - 1 - k)))
        (fun k ↦ Real.sqrt (ρ ^ (t - 1 - k)) * Zw k t ω)
      have hleft : (∑ k ∈ Finset.range t,
          Real.sqrt (ρ ^ (t - 1 - k)) * (Real.sqrt (ρ ^ (t - 1 - k)) * Zw k t ω)) =
          ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hρ0 _)]
      have hright1 : ∑ k ∈ Finset.range t, Real.sqrt (ρ ^ (t - 1 - k)) ^ 2 ≤ W1 := by
        have heq : ∑ k ∈ Finset.range t, Real.sqrt (ρ ^ (t - 1 - k)) ^ 2 =
            ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) :=
          Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hρ0 _)
        rw [heq]
        exact sum_pow_sub_le_inv hρ0 hρ1 t
      have hright2 : ∑ k ∈ Finset.range t, (Real.sqrt (ρ ^ (t - 1 - k)) * Zw k t ω) ^ 2 =
          ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hρ0 _)]
      rw [hleft, hright2] at hcs
      have hmul_cs : (∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω) ^ 2 ≤
          W1 * ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hright1
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)))
      have hdist : ∑ k ∈ Finset.range t, (2 * W1 * ρ ^ (t - 1 - k)) * Zw k t ω ^ 2 =
          2 * (W1 * ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * Zw k t ω ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdist]
      linarith
    linarith
  let Φ : Ω → ℝ := fun ω ↦ Real.exp (Q0 ω + ∑ k ∈ Finset.range T, Qk k ω)
  have hΦ_int : Integrable Φ μ := (hmgf_prod T).1
  have hΦ_mean : ∫ ω, Φ ω ∂μ ≤ (2 : ℝ) ^ (T + 1) := (hmgf_prod T).2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hΦ_int (Real.exp ((T : ℝ) + 1 + u))
  have hsub : {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 ≤
      ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2} ⊆
      {ω | Real.exp ((T : ℝ) + 1 + u) ≤ Φ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Φ] at hω ⊢
    apply Real.exp_le_exp.mpr
    have h1 := hpt_energy ω
    have hc_pos : 0 < 8 * σ_w ^ 2 / (1 - ρ) ^ 2 := by positivity
    have hrew : 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 =
        (8 * σ_w ^ 2 / (1 - ρ) ^ 2) * ((T : ℝ) + 1 + u) := by ring
    rw [hrew] at hω
    exact le_of_mul_le_mul_left (hω.trans h1) hc_pos
  have h2_le_exp : (2 : ℝ) ^ (T + 1) ≤ Real.exp ((T : ℝ) + 1) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ (T + 1) ≤ (Real.exp 1) ^ (T + 1) := pow_le_pow_left₀ zero_le_two h2e _
      _ = Real.exp ((T + 1 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 (T + 1)).symm
      _ = Real.exp ((T : ℝ) + 1) := by push_cast; rw [mul_one]
  have hprod : Real.exp ((T : ℝ) + 1 + u) *
      μ.real {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 ≤
        ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2} ≤
      Real.exp ((T : ℝ) + 1) := by
    calc
      Real.exp ((T : ℝ) + 1 + u) *
          μ.real {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 ≤
            ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2}
        ≤ Real.exp ((T : ℝ) + 1 + u) * μ.real {ω | Real.exp ((T : ℝ) + 1 + u) ≤ Φ ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ ω, Φ ω ∂μ := hmarkov
      _ ≤ (2 : ℝ) ^ (T + 1) := hΦ_mean
      _ ≤ Real.exp ((T : ℝ) + 1) := h2_le_exp
  calc
    μ.real {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 ≤
        ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2}
      = Real.exp (-((T : ℝ) + 1 + u)) * (Real.exp ((T : ℝ) + 1 + u) *
          μ.real {ω | 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ρ) ^ 2 ≤
            ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-((T : ℝ) + 1 + u)) * Real.exp ((T : ℝ) + 1) := by gcongr
    _ = Real.exp (-u) := by
        rw [← Real.exp_add]
        ring_nf

end ConvolutionEnergyTail

section SignedAttackSumTail

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

private lemma sign_mul_pos_eq {a b : ℝ} (hb : 0 < b) : Real.sign (a * b) = Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos (mul_pos ha hb)]

omit mΩ [StandardBorelSpace Ω] in
private lemma measurable_sign_comp {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ Real.sign (f ω)) := by
  have heq : (fun ω ↦ Real.sign (f ω)) =
      fun ω ↦ if 0 < f ω then (1 : ℝ) else if f ω < 0 then -1 else 0 := by
    ext ω
    rcases lt_trichotomy (f ω) 0 with h | h | h
    · have h1 : ¬ (0 < f ω) := not_lt.mpr h.le
      simp [Real.sign_of_neg h, h, h1]
    · simp [h]
    · simp [Real.sign_of_pos h, h]
  rw [heq]
  exact Measurable.ite (measurableSet_Ioi.preimage hf) measurable_const
    (Measurable.ite (measurableSet_Iio.preimage hf) measurable_const measurable_const)

omit [StandardBorelSpace Ω] in
private lemma integral_sign_eq_zero_of_symm {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f)
    (hsymm : ν.real {ω | 0 < f ω} = ν.real {ω | f ω < 0}) :
    ∫ ω, Real.sign (f ω) ∂ν = 0 := by
  let Epos : Set Ω := {ω | 0 < f ω}
  let Eneg : Set Ω := {ω | f ω < 0}
  have hpos_m : MeasurableSet Epos := measurableSet_Ioi.preimage hf
  have hneg_m : MeasurableSet Eneg := measurableSet_Iio.preimage hf
  have hpt : (fun ω ↦ Real.sign (f ω)) =
      fun ω ↦ Epos.indicator (fun _ ↦ (1 : ℝ)) ω - Eneg.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Epos, Eneg]
    rcases lt_trichotomy (f ω) 0 with h | h | h
    · have h1 : ¬ (0 < f ω) := not_lt.mpr h.le
      simp [Real.sign_of_neg h, h, h1]
    · simp [h]
    · have h1 : ¬ (f ω < 0) := not_lt.mpr h.le
      simp [Real.sign_of_pos h, h, h1]
  rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator hpos_m)
    ((integrable_const (1 : ℝ)).indicator hneg_m),
    integral_indicator_const (1 : ℝ) hpos_m,
    integral_indicator_const (1 : ℝ) hneg_m,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, hsymm, sub_self]

/-- Self-normalized sub-Gaussian martingale MGF bound (`eqs. convert`, `subgparam`):
for any `y ∈ ℝ^d`, `i : Fin d`, `T : ℕ`, and `θ : ℝ`, under Assumption 5,
`𝔼[exp(θ ∑_{t < T} ⟪y, x_t⟫ sgn(w_t^i) - θ^2 ∑_{t < T} ⟪y, x_t⟫^2)] ≤ 1`. -/
theorem self_normalized_signed_sum_mgf (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (T : ℕ) (θ : ℝ) :
    ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range T,
        inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) -
      θ ^ 2 * ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2) ∂μ ≤ 1 := by
  let ℱ := canonicalFiltration hx0 hw
  let U : ℕ → Ω → ℝ := fun t ω ↦ inner ℝ y (stateSeq A_star x0 w t ω)
  let D : ℕ → Ω → ℝ := fun t ω ↦ U t ω * Real.sign (w t ω i)
  let Q : ℕ → Ω → ℝ := fun t ω ↦ (U t ω) ^ 2
  have hU_adapt : ∀ t : ℕ, Measurable[ℱ t] (U t) := fun t ↦
    ((continuous_const (y := y)).inner continuous_id).measurable.comp
      (stateSeq_measurable A_star hx0 hw t)
  have hsign_meas : ∀ t : ℕ, Measurable (fun ω ↦ Real.sign (w t ω i)) := fun t ↦
    measurable_sign_comp (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
  have hD_meas : ∀ t : ℕ, Measurable (D t) := fun t ↦
    ((hU_adapt t).mono (ℱ.le t) le_rfl).mul (hsign_meas t)
  have hQ_meas : ∀ t : ℕ, Measurable (Q t) := fun t ↦
    ((hU_adapt t).mono (ℱ.le t) le_rfl).pow_const 2
  have hstep_le_quarter : ∀ t ω, θ * D t ω - θ ^ 2 * Q t ω ≤ 1 / 4 := by
    intro t ω
    have hD_abs : |D t ω| ≤ |U t ω| := by
      simp only [D, abs_mul]
      have hs : |Real.sign (w t ω i)| ≤ 1 := by
        rcases lt_trichotomy (w t ω i) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) hs
    have h1 : θ * D t ω ≤ |θ * U t ω| := by
      calc
        θ * D t ω ≤ |θ * D t ω| := le_abs_self _
        _ = |θ| * |D t ω| := abs_mul _ _
        _ ≤ |θ| * |U t ω| := mul_le_mul_of_nonneg_left hD_abs (abs_nonneg _)
        _ = |θ * U t ω| := (abs_mul _ _).symm
    have h2 : θ ^ 2 * Q t ω = |θ * U t ω| ^ 2 := by
      simp only [Q, sq_abs]
      ring
    rw [h2]
    linarith only [h1, sq_nonneg (|θ * U t ω| - 1 / 2),
      show |θ * U t ω| - |θ * U t ω| ^ 2 + (|θ * U t ω| - 1 / 2) ^ 2 = 1 / 4 by ring]
  have hstep_mgf : ∀ t : ℕ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
      ∫ ω, Real.exp (θ * D t ω - θ ^ 2 * Q t ω) ∂(condExpKernel μ (ℱ t) ω₀) ≤ 1 := by
    intro t
    have hU_const : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le t)),
        ∀ᵐ ω ∂(condExpKernel μ (ℱ t) ω₀), U t ω = U t ω₀ := by
      let X : Ω → ℝ := fun ω ↦ Real.arctan (U t ω)
      have hX_m : Measurable[ℱ t] X := Real.continuous_arctan.measurable.comp (hU_adapt t)
      have hX_b : ∀ ω, |X ω| ≤ Real.pi / 2 := fun ω ↦
        abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (U t ω)],
          (Real.arctan_lt_pi_div_two (U t ω)).le⟩
      filter_upwards [ae_eq_const_condExpKernel (ℱ.le t) hX_m hX_b] with ω₀ hω₀
      filter_upwards [hω₀] with ω hω
      exact Real.arctan_injective hω
    filter_upwards [hsign.2.2 t, hU_const] with ω₀ ⟨hα_subg, hα_symm⟩ hU_ω₀
    set ν := condExpKernel μ (ℱ t) ω₀
    have hsign_mean : ∫ ω, Real.sign (w t ω i) ∂ν = 0 := by
      have hsymm_w : ν.real {ω | 0 < w t ω i} = ν.real {ω | w t ω i < 0} := by
        have hpos_eq : {ω | 0 < w t ω i} = {ω | 0 < α t ω i} := by
          ext ω
          have hw_eq : w t ω i = α t ω i * β t ω i := by
            rw [hsign.1 t ω, hadamardProd_apply]
          simp only [Set.mem_ofPred_eq, hw_eq]
          exact mul_pos_iff_of_pos_right (hsign.2.1 t ω i)
        have hneg_eq : {ω | w t ω i < 0} = {ω | α t ω i < 0} := by
          ext ω
          have hw_eq : w t ω i = α t ω i * β t ω i := by
            rw [hsign.1 t ω, hadamardProd_apply]
          simp only [Set.mem_ofPred_eq, hw_eq]
          have hβ := hsign.2.1 t ω i
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hβ⟩
        rw [hpos_eq, hneg_eq]
        exact hα_symm i
      exact integral_sign_eq_zero_of_symm
        (((EuclideanSpace.proj i).continuous.measurable).comp (hw t)) hsymm_w
    let D0 : Ω → ℝ := fun ω ↦ U t ω₀ * Real.sign (w t ω i)
    have hD0_meas : Measurable D0 := measurable_const.mul (hsign_meas t)
    have hD0_mem : ∀ ω, D0 ω ∈ Set.Icc (-|U t ω₀|) (|U t ω₀|) := by
      intro ω
      simp only [D0, Set.mem_Icc]
      have hs1 : -1 ≤ Real.sign (w t ω i) := by
        rcases lt_trichotomy (w t ω i) 0 with h | h | h
        · rw [Real.sign_of_neg h]
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have hs2 : Real.sign (w t ω i) ≤ 1 := by
        rcases lt_trichotomy (w t ω i) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]
      rw [← abs_le]
      calc
        |U t ω₀ * Real.sign (w t ω i)| = |U t ω₀| * |Real.sign (w t ω i)| := abs_mul _ _
        _ ≤ |U t ω₀| * 1 :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs1, hs2⟩) (abs_nonneg _)
        _ = |U t ω₀| := mul_one _
    have hD0_mean : ∫ ω, D0 ω ∂ν = 0 := by
      simp only [D0]
      rw [integral_const_mul, hsign_mean, mul_zero]
    have hhoeff := cond_mgf_le_of_mem_Icc hD0_meas (by linarith [abs_nonneg (U t ω₀)])
      hD0_mem hD0_mean θ
    have hdiff_eq : ((|U t ω₀| - -|U t ω₀|) / 2) ^ 2 = Q t ω₀ := by
      have : (|U t ω₀| - -|U t ω₀|) / 2 = |U t ω₀| := by ring
      rw [this, sq_abs]
    rw [hdiff_eq] at hhoeff
    have hae_eq : (fun ω ↦ Real.exp (θ * D t ω - θ ^ 2 * Q t ω)) =ᵐ[ν]
        fun ω ↦ Real.exp (θ * D0 ω) * Real.exp (-θ ^ 2 * Q t ω₀) := by
      filter_upwards [hU_ω₀] with ω hω
      simp only [D, Q, D0, hω, ← Real.exp_add]
      congr 1
      ring
    rw [integral_congr_ae hae_eq, integral_mul_const]
    calc
      (∫ ω, Real.exp (θ * D0 ω) ∂ν) * Real.exp (-θ ^ 2 * Q t ω₀)
        ≤ Real.exp (θ ^ 2 * Q t ω₀) * Real.exp (-θ ^ 2 * Q t ω₀) :=
          mul_le_mul_of_nonneg_right hhoeff (Real.exp_nonneg _)
      _ = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
  induction T with
  | zero =>
    simp
  | succ n ih =>
    set S : Ω → ℝ := fun ω ↦
      θ * ∑ t ∈ Finset.range n, D t ω - θ ^ 2 * ∑ t ∈ Finset.range n, Q t ω
    set f : Ω → ℝ := fun ω ↦ Real.exp (S ω)
    set g : Ω → ℝ := fun ω ↦ Real.exp (θ * D n ω - θ ^ 2 * Q n ω)
    have hf_sm : StronglyMeasurable[ℱ n] f := by
      have hS_m : Measurable[ℱ n] S := by
        refine (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun t ht ↦ ?_)).sub
          (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun t ht ↦ ?_))
        · rw [Finset.mem_range] at ht
          have hwt_m : Measurable[ℱ (t + 1)] (w t) :=
            (comap_measurable (w t)).mono
              (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
          have hDm : Measurable[ℱ (t + 1)] (D t) :=
            ((hU_adapt t).mono (ℱ.mono (Nat.le_succ t)) le_rfl).mul
              (measurable_sign_comp (((EuclideanSpace.proj i).continuous.measurable).comp hwt_m))
          exact hDm.mono (ℱ.mono (Nat.succ_le_of_lt ht)) le_rfl
        · rw [Finset.mem_range] at ht
          exact ((hU_adapt t).pow_const 2).mono (ℱ.mono (Nat.le_of_lt ht)) le_rfl
      exact (Real.continuous_exp.measurable.comp hS_m).stronglyMeasurable
    have hS_le : ∀ ω, S ω ≤ (n : ℝ) * (1 / 4) := by
      intro ω
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun t _ ↦ hstep_le_quarter t ω).trans_eq
        (by simp [nsmul_eq_mul])
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound (hf_sm.mono (ℱ.le n)).aestronglyMeasurable
        (Real.exp ((n : ℝ) * (1 / 4))) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (hS_le ω)
    have hg_meas : Measurable g :=
      Real.continuous_exp.measurable.comp ((measurable_const.mul (hD_meas n)).sub
        (measurable_const.mul (hQ_meas n)))
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable
        (Real.exp (1 / 4)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (hstep_le_quarter n ω)
    have hfg_int : Integrable (f * g) μ := by
      refine Integrable.of_bound ((hf_sm.mono (ℱ.le n)).aestronglyMeasurable.mul
        hg_meas.aestronglyMeasurable)
        (Real.exp ((n : ℝ) * (1 / 4)) * Real.exp (1 / 4)) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul (Real.exp_le_exp.mpr (hS_le ω))
        (Real.exp_le_exp.mpr (hstep_le_quarter n ω)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hfg_eq : (fun ω ↦ Real.exp (θ * ∑ t ∈ Finset.range (n + 1), D t ω -
        θ ^ 2 * ∑ t ∈ Finset.range (n + 1), Q t ω)) = f * g := by
      ext ω
      simp only [f, g, S, Pi.mul_apply, Finset.sum_range_succ, ← Real.exp_add]
      congr 1
      ring
    have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
    have hkern := condExp_ae_eq_integral_condExpKernel (ℱ.le n) hg_int
    have hce_le : μ[f * g | ℱ n] ≤ᵐ[μ] f := by
      filter_upwards [hpull, hkern, ae_of_ae_trim (ℱ.le n) (hstep_mgf n)] with ω₀ h1 h2 h3
      rw [h1, Pi.mul_apply, h2]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) h3
    calc
      ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range (n + 1), D t ω -
          θ ^ 2 * ∑ t ∈ Finset.range (n + 1), Q t ω) ∂μ
        = ∫ ω, (f * g) ω ∂μ := by rw [hfg_eq]
      _ = ∫ ω, μ[f * g | ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
      _ ≤ ∫ ω, f ω ∂μ := integral_mono_ae integrable_condExp hf_int hce_le
      _ ≤ 1 := ih

/-- Lower tail bound for the signed disturbance sum `∑_{w_t^i ≠ 0} ⟪y, x_t⟫ sgn(w_t^i)`
(`eqs. convert`, `subgparam`, `imp2`). -/
theorem signed_sum_lower_tail (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (i : Fin d) (T : ℕ) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    μ.real {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i ≠ 0,
      inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) ≤ -s} ≤
      Real.exp (-s ^ 2 * (1 - ‖A_star‖) ^ 2 /
        (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u))) + Real.exp (-u) := by
  let S_att : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.range T, inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i)
  let V_sum : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.range T, (inner ℝ y (stateSeq A_star x0 w t ω)) ^ 2
  have hS_eq : ∀ ω,
      ∑ t ∈ (Finset.range T).filter (fun t ↦ w t ω i ≠ 0),
        inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) = S_att ω := by
    intro ω
    simp only [S_att, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hne
    · rfl
    · push Not at hne
      simp [hne]
  set v0 : ℝ := 8 * σ_w ^ 2 * ((T : ℝ) + 1 + u) / (1 - ‖A_star‖) ^ 2
  have h1A : 0 < 1 - ‖A_star‖ := sub_pos.mpr hA
  have hσ_pos : 0 < σ_w := hpsi2.1
  have hv0_pos : 0 < v0 := by positivity
  set θ : ℝ := -s / (2 * v0)
  let E_good : Set Ω := {ω | S_att ω ≤ -s ∧ V_sum ω ≤ v0}
  let E_bad : Set Ω := {ω | v0 ≤ V_sum ω}
  have hcov : {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i ≠ 0,
      inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) ≤ -s} ⊆
      E_good ∪ E_bad := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hS_eq] at hω
    by_cases hV : V_sum ω ≤ v0
    · exact Or.inl ⟨hω, hV⟩
    · exact Or.inr (le_of_not_ge hV)
  have hE_good_sub : E_good ⊆
      {ω | Real.exp (s ^ 2 / (4 * v0)) ≤ Real.exp (θ * S_att ω - θ ^ 2 * V_sum ω)} := by
    intro ω ⟨hS, hV⟩
    simp only [Set.mem_ofPred_eq] at hS hV ⊢
    apply Real.exp_le_exp.mpr
    have hθ_neg : θ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (by positivity)
    have h1 : (-s / (2 * v0)) * (-s) ≤ θ * S_att ω :=
      mul_le_mul_of_nonpos_left hS hθ_neg.le
    have h2 : θ ^ 2 * V_sum ω ≤ θ ^ 2 * v0 :=
      mul_le_mul_of_nonneg_left hV (sq_nonneg θ)
    have hid : (-s / (2 * v0)) * (-s) - θ ^ 2 * v0 = s ^ 2 / (4 * v0) := by
      simp only [θ]
      field_simp [hv0_pos.ne']
      ring
    linarith
  have hΦ_meas : Measurable (fun ω ↦ Real.exp (θ * S_att ω - θ ^ 2 * V_sum ω)) := by
    refine Real.continuous_exp.measurable.comp
      ((measurable_const.mul ?_).sub (measurable_const.mul ?_))
    · refine Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_
      have hm1 : Measurable (fun ω ↦ inner ℝ y (stateSeq A_star x0 w t ω)) :=
        ((continuous_const (y := y)).inner continuous_id).measurable.comp
          (stateSeq_measurable A_star hx0 hw t |>.mono ((canonicalFiltration hx0 hw).le t) le_rfl)
      exact hm1.mul
        (measurable_sign_comp (((EuclideanSpace.proj i).continuous.measurable).comp (hw t)))
    · refine Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_
      have hm1 : Measurable (fun ω ↦ inner ℝ y (stateSeq A_star x0 w t ω)) :=
        ((continuous_const (y := y)).inner continuous_id).measurable.comp
          (stateSeq_measurable A_star hx0 hw t |>.mono ((canonicalFiltration hx0 hw).le t) le_rfl)
      exact hm1.pow_const 2
  have hΦ_int : Integrable (fun ω ↦ Real.exp (θ * S_att ω - θ ^ 2 * V_sum ω)) μ := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable
      (Real.exp ((T : ℝ) * (1 / 4))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    dsimp only [S_att, V_sum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
    set u := inner ℝ y (stateSeq A_star x0 w t ω)
    have hD_abs : |u * Real.sign (w t ω i)| ≤ |u| := by
      rw [abs_mul]
      have hs1 : |Real.sign (w t ω i)| ≤ 1 := by
        rcases lt_trichotomy (w t ω i) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) hs1
    have h1 : θ * (u * Real.sign (w t ω i)) ≤ |θ * u| := by
      calc
        θ * (u * Real.sign (w t ω i)) ≤ |θ * (u * Real.sign (w t ω i))| := le_abs_self _
        _ = |θ| * |u * Real.sign (w t ω i)| := abs_mul _ _
        _ ≤ |θ| * |u| := mul_le_mul_of_nonneg_left hD_abs (abs_nonneg _)
        _ = |θ * u| := (abs_mul _ _).symm
    have h2 : θ ^ 2 * u ^ 2 = |θ * u| ^ 2 := by rw [sq_abs]; ring
    rw [h2]
    linarith only [h1, sq_nonneg (|θ * u| - 1 / 2),
      show |θ * u| - |θ * u| ^ 2 + (|θ * u| - 1 / 2) ^ 2 = 1 / 4 by ring]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hΦ_int (Real.exp (s ^ 2 / (4 * v0)))
  have hgood_bound : μ.real E_good ≤ Real.exp (-s ^ 2 / (4 * v0)) := by
    have hprod : Real.exp (s ^ 2 / (4 * v0)) * μ.real E_good ≤ 1 := by
      calc
        Real.exp (s ^ 2 / (4 * v0)) * μ.real E_good
          ≤ Real.exp (s ^ 2 / (4 * v0)) *
              μ.real {ω | Real.exp (s ^ 2 / (4 * v0)) ≤
                Real.exp (θ * S_att ω - θ ^ 2 * V_sum ω)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hE_good_sub) (Real.exp_nonneg _)
        _ ≤ ∫ ω, Real.exp (θ * S_att ω - θ ^ 2 * V_sum ω) ∂μ := hmarkov
        _ ≤ 1 := self_normalized_signed_sum_mgf A_star hx0 hw hsign y i T θ
    calc
      μ.real E_good
        = Real.exp (-(s ^ 2 / (4 * v0))) * (Real.exp (s ^ 2 / (4 * v0)) * μ.real E_good) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(s ^ 2 / (4 * v0))) * 1 := by gcongr
      _ = Real.exp (-s ^ 2 / (4 * v0)) := by rw [mul_one, neg_div]
  have hbad_bound : μ.real E_bad ≤ Real.exp (-u) :=
    energy_sum_tail_bound A_star hx0 hw hA hpsi2 y hy T u
  have hexp_eq : -s ^ 2 / (4 * v0) =
      -s ^ 2 * (1 - ‖A_star‖) ^ 2 / (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u)) := by
    simp only [v0]
    field_simp [hσ_pos.ne', h1A.ne']
    ring
  rw [hexp_eq] at hgood_bound
  calc
    μ.real {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i ≠ 0,
        inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) ≤ -s}
      ≤ μ.real (E_good ∪ E_bad) := measureReal_mono hcov
    _ ≤ μ.real E_good + μ.real E_bad := measureReal_union_le E_good E_bad
    _ ≤ Real.exp (-s ^ 2 * (1 - ‖A_star‖) ^ 2 /
          (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u))) + Real.exp (-u) :=
        add_le_add hgood_bound hbad_bound

end SignedAttackSumTail

section FixedDirectionZVarBound

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- **Lemma 4** (`fixedy`, `eq. ffbound`, repaired sample complexity): under Assumptions 1–5, for
any fixed unit direction `y ∈ 𝕊^{d-1}`, coordinate `i : Fin d`, and failure probability
`δ ∈ (0, 1]`, if `T ≥ 2^75 · max(1, τ^{12}) / (p^{14} (1 - p)^2 (1 - ‖A*‖)^2) · log(3 / δ)`
(with `τ = σ_w / λ`), then `∑_{t < T} z_t^i(y) > p^4 (1 - p) λ^4 T / (2240000 σ_w^3) > 0` with
probability at least `1 - δ`. -/
theorem fixed_y_zVar_sum_pos (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (i : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ} (hT : 4 ≤ T)
    (hT_ge : 2 ^ 75 * (max 1 ((σ_w / lam) ^ 12) /
      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * Real.log (3 / δ) ≤ (T : ℝ)) :
    μ.real {ω | ∑ t ∈ Finset.range T,
      zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y ≤
      p ^ 4 * (1 - p) * lam ^ 4 / (2240000 * σ_w ^ 3) * (T : ℝ)} ≤ δ := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hσ : 0 < σ_w := hpsi2.1
  have hlam : 0 < lam := hnd.1
  have h1A : 0 < 1 - ‖A_star‖ := sub_pos.mpr hA
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  set s0 : ℝ := p ^ 4 * (1 - p) * lam ^ 4 / (2240000 * σ_w ^ 3) * (T : ℝ)
  have hs0_pos : 0 < s0 := by positivity
  let E_zero : Set Ω := {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
    |inner ℝ y (stateSeq A_star x0 w t ω)| ≤ 2 * s0}
  let E_att : Set Ω := {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i ≠ 0,
    inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i) ≤ -s0}
  have hcov : {ω | ∑ t ∈ Finset.range T,
      zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y ≤ s0} ⊆
      E_zero ∪ E_att := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hsplit : ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y =
        (∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
          |inner ℝ y (stateSeq A_star x0 w t ω)|) +
        (∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i ≠ 0,
          inner ℝ y (stateSeq A_star x0 w t ω) * Real.sign (w t ω i)) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h0 : w t ω i = 0
      · simp [h0, zVar_of_eq_zero]
      · simp [h0, zVar_of_ne_zero]
    by_cases h1 : ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
        |inner ℝ y (stateSeq A_star x0 w t ω)| ≤ 2 * s0
    · exact Or.inl h1
    · push Not at h1
      exact Or.inr (by simp only [E_att, Set.mem_ofPred_eq]; linarith)
  set u : ℝ := Real.log (3 / δ)
  have h3δ : 3 ≤ 3 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hexp1_le : Real.exp 1 ≤ 3 := by
    have hexp_eleventh : (10 / 11 : ℝ) ≤ Real.exp (-1 / 11) := by
      linarith [Real.add_one_le_exp (-1 / 11 : ℝ)]
    have hexp_neg1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      have hpow : (10 / 11 : ℝ) ^ 11 ≤ Real.exp (-1 / 11) ^ 11 :=
        pow_le_pow_left₀ (by norm_num) hexp_eleventh 11
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith [show (1 / 3 : ℝ) ≤ 100000000000 / 285311670611 by norm_num]
    rw [Real.exp_neg] at hexp_neg1
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hexp_neg1
    linarith [show ((1 / 3 : ℝ))⁻¹ = 3 by norm_num]
  have hu_ge_one : 1 ≤ u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hu_nonneg : 0 ≤ u := by linarith
  have hexp_neg_u : Real.exp (-u) = δ / 3 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  set τ : ℝ := σ_w / lam
  have hτ_pos : 0 < τ := div_pos hσ hlam
  have hτ_ge : 1 ≤ max 1 (τ ^ 12) := le_max_left _ _
  have hτ12_le : τ ^ 12 ≤ max 1 (τ ^ 12) := le_max_right _ _
  have hτ8_le : τ ^ 8 ≤ max 1 (τ ^ 12) := by
    by_cases hτ1 : τ ≤ 1
    · exact (pow_le_one₀ hτ_pos.le hτ1).trans hτ_ge
    · push Not at hτ1
      have hpow : τ ^ 8 ≤ τ ^ 12 := pow_le_pow_right₀ hτ1.le (by norm_num)
      exact hpow.trans hτ12_le
  have hp14_le_p8 : p ^ 14 ≤ p ^ 8 := by
    have hp6 : p ^ 6 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    calc
      p ^ 14 = p ^ 8 * p ^ 6 := by ring
      _ ≤ p ^ 8 * 1 := mul_le_mul_of_nonneg_left hp6 (pow_nonneg hp0.le 8)
      _ = p ^ 8 := mul_one _
  have h1A_le_one : (1 - ‖A_star‖) ^ 2 ≤ 1 := by
    have : 1 - ‖A_star‖ ≤ 1 := by linarith [norm_nonneg A_star]
    nlinarith
  have hbound1 : μ.real E_zero ≤ δ / 3 := by
    have h2s0 : 2 * s0 = p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ) := by
      simp only [s0]
      ring
    have hlow := lower_sum_zero_attack_bound A_star hx0 hw hw_adapt hpsi2 hp hnd y hy i hT
    have hE_eq : E_zero = {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
        |inner ℝ y (stateSeq A_star x0 w t ω)| ≤
          p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ)} := by
      ext ω
      simp only [E_zero, Set.mem_ofPred_eq, h2s0]
    rw [hE_eq]
    refine hlow.trans ?_
    rw [← hexp_neg_u]
    apply Real.exp_le_exp.mpr
    have hexp_id : p ^ 14 * (1 - p) ^ 2 * lam ^ 12 /
        (16 * 9800000000 ^ 2 * σ_w ^ 12) * (T : ℝ) =
        (p ^ 14 * (1 - p) ^ 2 / ((16 * 9800000000 ^ 2) * τ ^ 12)) * (T : ℝ) := by
      simp only [τ]
      field_simp [hσ.ne', hlam.ne']
    have hneg_eq1 : -p ^ 14 * (1 - p) ^ 2 * lam ^ 12 /
        (16 * 9800000000 ^ 2 * σ_w ^ 12) * (T : ℝ) =
        -(p ^ 14 * (1 - p) ^ 2 * lam ^ 12 /
          (16 * 9800000000 ^ 2 * σ_w ^ 12) * (T : ℝ)) := by ring
    rw [hneg_eq1, neg_le_neg_iff, hexp_id]
    have hconst_le : (16 * 9800000000 ^ 2 : ℝ) ≤ 2 ^ 75 := by norm_num
    have hT1 : 2 ^ 75 * (τ ^ 12 / (p ^ 14 * (1 - p) ^ 2)) * u ≤ (T : ℝ) := by
      calc
        2 ^ 75 * (τ ^ 12 / (p ^ 14 * (1 - p) ^ 2)) * u
          ≤ 2 ^ 75 * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u := by
            have hdiv1 : τ ^ 12 / (p ^ 14 * (1 - p) ^ 2) ≤
                max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) := by
              calc
                τ ^ 12 / (p ^ 14 * (1 - p) ^ 2)
                  ≤ max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2) :=
                    div_le_div_of_nonneg_right hτ12_le (by positivity)
                _ ≤ max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) := by
                    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                    have hpos_pref : 0 < p ^ 14 * (1 - p) ^ 2 := by positivity
                    nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv1 (by positivity)) hu_nonneg
        _ ≤ (T : ℝ) := hT_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      u * (16 * 9800000000 ^ 2 * τ ^ 12)
        ≤ u * (2 ^ 75 * τ ^ 12) := by gcongr
      _ = (2 ^ 75 * (τ ^ 12 / (p ^ 14 * (1 - p) ^ 2)) * u) * (p ^ 14 * (1 - p) ^ 2) := by
          field_simp [hp0.ne', h1p.ne']
      _ ≤ (T : ℝ) * (p ^ 14 * (1 - p) ^ 2) :=
          mul_le_mul_of_nonneg_right hT1 (by positivity)
      _ = p ^ 14 * (1 - p) ^ 2 * (T : ℝ) := by ring
  have hbound2 : μ.real E_att ≤ 2 * (δ / 3) := by
    have hlow := signed_sum_lower_tail A_star hx0 hw hA hpsi2 hsign y hy i T hs0_pos hu_nonneg
    refine hlow.trans ?_
    rw [hexp_neg_u]
    have hfirst : Real.exp (-s0 ^ 2 * (1 - ‖A_star‖) ^ 2 /
        (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u))) ≤ δ / 3 := by
      rw [← hexp_neg_u]
      apply Real.exp_le_exp.mpr
      have hneg_eq2 : -s0 ^ 2 * (1 - ‖A_star‖) ^ 2 / (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u)) =
          -(s0 ^ 2 * (1 - ‖A_star‖) ^ 2 / (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u))) := by ring
      rw [hneg_eq2, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have hT4_real : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hu_le_T : u ≤ (T : ℝ) := by
        have hp14_le : p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 ≤ 1 := by
          have h1 : p ^ 14 ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have h2 : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ h1p.le (by linarith)
          calc
            p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2
              ≤ 1 * 1 * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one)
                  h1A_le_one (sq_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        have hpref_ge : 1 ≤ 2 ^ 75 * (max 1 (τ ^ 12) /
            (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) := by
          have hdiv_ge : 1 ≤ max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) :=
            (one_le_div (by positivity)).mpr (hp14_le.trans hτ_ge)
          calc
            (1 : ℝ) ≤ 2 ^ 75 * 1 := by norm_num
            _ ≤ 2 ^ 75 * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
        calc
          u = 1 * u := (one_mul u).symm
          _ ≤ 2 ^ 75 * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u :=
            mul_le_mul_of_nonneg_right hpref_ge hu_nonneg
          _ ≤ (T : ℝ) := hT_ge
      have hdenom : 32 * σ_w ^ 2 * ((T : ℝ) + 1 + u) ≤ 128 * σ_w ^ 2 * (T : ℝ) := by
        have h1 : 32 * ((T : ℝ) + 1 + u) ≤ 128 * (T : ℝ) := by linarith
        calc
          32 * σ_w ^ 2 * ((T : ℝ) + 1 + u)
            = σ_w ^ 2 * (32 * ((T : ℝ) + 1 + u)) := by ring
          _ ≤ σ_w ^ 2 * (128 * (T : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg σ_w)
          _ = 128 * σ_w ^ 2 * (T : ℝ) := by ring
      have hnum_eq : s0 ^ 2 * (1 - ‖A_star‖) ^ 2 =
          (p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 / (2240000 ^ 2 * τ ^ 8)) *
            (σ_w ^ 2 * (T : ℝ)) * (T : ℝ) := by
        simp only [s0, τ]
        field_simp [hσ.ne', hlam.ne']
      have hconst2 : (128 * 2240000 ^ 2 : ℝ) ≤ 2 ^ 75 := by norm_num
      have hT2 : 2 ^ 75 * (τ ^ 8 / (p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u ≤
          (T : ℝ) := by
        calc
          2 ^ 75 * (τ ^ 8 / (p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u
            ≤ 2 ^ 75 * (max 1 (τ ^ 12) /
                (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u := by
              have hdiv2 : τ ^ 8 / (p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) ≤
                  max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) := by
                refine div_le_div₀ (by positivity) hτ8_le (by positivity) ?_
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hp14_le_p8 (sq_nonneg _)) (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv2 (by positivity)) hu_nonneg
          _ ≤ (T : ℝ) := hT_ge
      calc
        u * (32 * σ_w ^ 2 * ((T : ℝ) + 1 + u))
          ≤ u * (128 * σ_w ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hdenom hu_nonneg
        _ = (128 * 2240000 ^ 2 * τ ^ 8 * u) *
              (1 / (2240000 ^ 2 * τ ^ 8)) * (σ_w ^ 2 * (T : ℝ)) := by
            have hne2 : 2240000 ^ 2 * τ ^ 8 ≠ 0 := by positivity
            field_simp [hne2]
        _ ≤ (2 ^ 75 * τ ^ 8 * u) *
              (1 / (2240000 ^ 2 * τ ^ 8)) * (σ_w ^ 2 * (T : ℝ)) := by gcongr
        _ = (2 ^ 75 * (τ ^ 8 / (p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * u) *
              ((p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 / (2240000 ^ 2 * τ ^ 8)) *
                (σ_w ^ 2 * (T : ℝ))) := by
            have hne1 : p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 ≠ 0 := by positivity
            have hne2 : 2240000 ^ 2 * τ ^ 8 ≠ 0 := by positivity
            field_simp [hne1, hne2]
        _ ≤ (T : ℝ) *
              ((p ^ 8 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 / (2240000 ^ 2 * τ ^ 8)) *
                (σ_w ^ 2 * (T : ℝ))) :=
            mul_le_mul_of_nonneg_right hT2 (by positivity)
        _ = s0 ^ 2 * (1 - ‖A_star‖) ^ 2 := by
            rw [hnum_eq]
            ring
    linarith
  calc
    μ.real {ω | ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y ≤ s0}
      ≤ μ.real (E_zero ∪ E_att) := measureReal_mono hcov
    _ ≤ μ.real E_zero + μ.real E_att := measureReal_union_le E_zero E_att
    _ ≤ δ / 3 + 2 * (δ / 3) := add_le_add hbound1 hbound2
    _ = δ := by ring

end FixedDirectionZVarBound

end Papers.arxiv_2410_03218
