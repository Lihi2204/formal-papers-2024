module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Perturbation

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of Gradient-Push Iterates to the Fixed Point $w^\alpha$

Formalizes Theorem 2.5 and Section 4 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- Perturbation remainder term $\mathcal{R}(t)$ (`gpRemainder`), its nonnegativity
  (`gpRemainder_nonneg`), explicit linear decay bound (`gpRemainder_le_const_mul_pow`), and
  convergence to zero (`tendsto_gpRemainder_zero`).
- **Theorem 2.5**: for both the `(1.3)` sequence `gpW` (`gpW_sub_fixedPoint_le`)
  and the literal `(1.2)` sequence `gpW12` (`gpW12_succ_sub_fixedPoint_le`), via the general
  perturbed-contraction estimate `seq_sub_fixedPoint_le`:
  $\|w_\alpha(t+1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
  \le V_\alpha (1 - C\alpha)^{t+1} \|w(0) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
  + \mathcal{R}(t)$.
- Explicit linear convergence rate bounds (`exists_linear_bound_gpW_sub_fixedPoint`,
  `exists_linear_bound_gpW12_sub_fixedPoint`) and `Filter.Tendsto` limits
  (`tendsto_gpW_sub_fixedPoint`, `tendsto_gpW12_sub_fixedPoint`).

## Main declarations

- `Papers.arxiv_2407_13564.gpRemainder`, `Papers.arxiv_2407_13564.gpRemainder_def`
- `Papers.arxiv_2407_13564.gpRemainder_nonneg`,
  `Papers.arxiv_2407_13564.gpRemainder_le_const_mul_pow`,
  `Papers.arxiv_2407_13564.tendsto_gpRemainder_zero`
- `Papers.arxiv_2407_13564.seq_sub_fixedPoint_le`
- `Papers.arxiv_2407_13564.gpW_sub_fixedPoint_le`,
  `Papers.arxiv_2407_13564.gpW12_succ_sub_fixedPoint_le` (Theorem `\label{thm-2-5}`)
- `Papers.arxiv_2407_13564.exists_linear_bound_gpW_sub_fixedPoint`,
  `Papers.arxiv_2407_13564.exists_linear_bound_gpW12_sub_fixedPoint`,
  `Papers.arxiv_2407_13564.tendsto_gpW_sub_fixedPoint`,
  `Papers.arxiv_2407_13564.tendsto_gpW12_sub_fixedPoint`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2.
- Section 4 (proof of Theorem `\label{thm-2-5}`, Eqs. `\label{eq-4-1}`–`\label{eq-4-10}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section FixedPointConvergence

/-- Perturbation remainder term $\mathcal{R}(t)$:
$t V_\alpha \alpha b R \rho^t + \alpha b R \rho^t$ when $1 - C \alpha = \rho$, and
$\frac{\alpha b R V_\alpha (1 - C \alpha)}{1 - C \alpha - \rho} ((1 - C \alpha)^t - \rho^t)
+ \alpha b R \rho^t$ when $1 - C \alpha \ne \rho$. -/
noncomputable def gpRemainder (C b R ρ α : ℝ) (t : ℕ) : ℝ :=
  if 1 - C * α = ρ then
    (t : ℝ) * vAlpha C b ρ α * α * b * R * ρ ^ t + α * b * R * ρ ^ t
  else
    ((α * b * R * vAlpha C b ρ α * (1 - C * α)) / (1 - C * α - ρ)) *
      ((1 - C * α) ^ t - ρ ^ t) + α * b * R * ρ ^ t

/-- Definitional unfolding of `gpRemainder`. -/
theorem gpRemainder_def (C b R ρ α : ℝ) (t : ℕ) :
    gpRemainder C b R ρ α t =
      if 1 - C * α = ρ then
        (t : ℝ) * vAlpha C b ρ α * α * b * R * ρ ^ t + α * b * R * ρ ^ t
      else
        ((α * b * R * vAlpha C b ρ α * (1 - C * α)) / (1 - C * α - ρ)) *
          ((1 - C * α) ^ t - ρ ^ t) + α * b * R * ρ ^ t := rfl

/-- Telescoping identity for mixed geometric sums:
`(a - r) * ∑ i ∈ range t, r ^ i * a ^ (t - i) = a * (a ^ t - r ^ t)`. -/
private lemma sub_mul_sum_pow_mul_pow_sub (a r : ℝ) (t : ℕ) :
    (a - r) * ∑ i ∈ Finset.range t, r ^ i * a ^ (t - i) = a * (a ^ t - r ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : ∑ i ∈ Finset.range (t + 1), r ^ i * a ^ (t + 1 - i) =
        a * (∑ i ∈ Finset.range t, r ^ i * a ^ (t - i)) + r ^ t * a := by
      rw [Finset.sum_range_succ, show t + 1 - t = 1 by omega, pow_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hpow : t + 1 - i = (t - i) + 1 := by omega
      rw [hpow, pow_succ']
      ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (a - r) a, mul_assoc, ih]
    ring

/-- Closed form of the geometric convolution sum `∑ i ∈ range t, ρ ^ i * (1 - C * α) ^ (t - i)`:
when multiplied by `α * b * R * V_α` and shifted by `α * b * R * ρ ^ t`, it equals
`gpRemainder C b R ρ α t`. -/
private lemma gpRemainder_eq_sum (C b R ρ α : ℝ) (t : ℕ) :
    gpRemainder C b R ρ α t =
      α * b * R * vAlpha C b ρ α *
        (∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i)) +
        α * b * R * ρ ^ t := by
  rw [gpRemainder_def]
  by_cases heq : 1 - C * α = ρ
  · simp only [heq, ↓reduceIte]
    have hsum : ∑ i ∈ Finset.range t, ρ ^ i * ρ ^ (t - i) = (t : ℝ) * ρ ^ t := by
      have hterm : ∀ i ∈ Finset.range t, ρ ^ i * ρ ^ (t - i) = ρ ^ t := fun i hi ↦ by
        have hit : i < t := Finset.mem_range.mp hi
        rw [← pow_add, show i + (t - i) = t by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    ring
  · simp only [heq, ↓reduceIte]
    have hne : 1 - C * α - ρ ≠ 0 := sub_ne_zero.mpr heq
    have hid := sub_mul_sum_pow_mul_pow_sub (1 - C * α) ρ t
    have hsum : ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) =
        ((1 - C * α) / (1 - C * α - ρ)) * ((1 - C * α) ^ t - ρ ^ t) := by
      have h1 : (1 - C * α - ρ) * ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) =
          (1 - C * α) * ((1 - C * α) ^ t - ρ ^ t) := hid
      field_simp [hne]
      linarith
    rw [hsum]
    ring

/-- Nonnegativity of `gpRemainder`. -/
theorem gpRemainder_nonneg {C b R ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) (t : ℕ) :
    0 ≤ gpRemainder C b R ρ α t := by
  rw [gpRemainder_eq_sum]
  have h1Cα : 0 ≤ 1 - C * α :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hαα₀ hC).trans_lt hCα₀).le
  have hV_nn : 0 ≤ vAlpha C b ρ α :=
    zero_le_one.trans (one_le_vAlpha hb hρ0 hρ1 hC hα0 hαα₀ hCα₀)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hρ0 i) (pow_nonneg h1Cα (t - i))
  have ht1 : 0 ≤ α * b * R * vAlpha C b ρ α *
      (∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα0 hb) hR) hV_nn) hsum_nn
  have ht2 : 0 ≤ α * b * R * ρ ^ t :=
    mul_nonneg (mul_nonneg (mul_nonneg hα0 hb) hR) (pow_nonneg hρ0 t)
  exact add_nonneg ht1 ht2

/-- Elementary bound `(t : ℝ) * r ^ t ≤ 1 / (1 - r)` for `0 ≤ r < 1` and all `t : ℕ`. -/
private lemma nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    (t : ℝ) * r ^ t ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · cases t with
    | zero => simp
    | succ t => simp
  · cases t with
    | zero => simp [hr1.le]
    | succ t =>
      let δ : ℝ := r⁻¹ - 1
      have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hr_pos).mpr hr1)
      have hpow : 1 + ((t + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (t + 1) :=
        one_add_mul_le_pow (by linarith) (t + 1)
      have h1δ : 1 + δ = r⁻¹ := by dsimp [δ]; ring
      rw [h1δ, inv_pow] at hpow
      have hstep : ((t + 1 : ℕ) : ℝ) * δ ≤ (r ^ (t + 1))⁻¹ := by linarith
      have hpos_pow : 0 < r ^ (t + 1) := pow_pos hr_pos (t + 1)
      have hmul1 : ((t + 1 : ℕ) : ℝ) * r ^ (t + 1) * δ ≤ 1 := by
        calc ((t + 1 : ℕ) : ℝ) * r ^ (t + 1) * δ
            = r ^ (t + 1) * (((t + 1 : ℕ) : ℝ) * δ) := by ring
          _ ≤ r ^ (t + 1) * (r ^ (t + 1))⁻¹ := mul_le_mul_of_nonneg_left hstep hpos_pow.le
          _ = 1 := mul_inv_cancel₀ hpos_pow.ne'
      have hmul : ((t + 1 : ℕ) : ℝ) * r ^ (t + 1) ≤ 1 / δ :=
        (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hmul1)
      have hδ_eq : δ = (1 - r) / r := by dsimp [δ]; field_simp [hr_pos.ne']
      rw [hδ_eq, one_div_div] at hmul
      exact hmul.trans (div_le_div_of_nonneg_right hr1.le h1r.le)

/-- Explicit linear bound on `gpRemainder`: for `0 ≤ b`, `0 ≤ R`, `0 ≤ ρ < 1`, `0 < C`,
`0 < α ≤ α₀`, and `C * α₀ < 1`, putting `q = (max (1 - C * α) ρ + 1) / 2 ∈ (0, 1)` yields
an explicit constant `M ≥ 0` such that `gpRemainder C b R ρ α t ≤ M * q ^ t` for all `t : ℕ`. -/
theorem gpRemainder_le_const_mul_pow {C b R ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) :
    let q : ℝ := (max (1 - C * α) ρ + 1) / 2
    0 < q ∧ q < 1 ∧ (1 - C * α) ≤ q ∧ ρ ≤ q ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℕ, gpRemainder C b R ρ α t ≤ M * q ^ t := by
  have hCα : C * α < 1 := (mul_le_mul_of_nonneg_left hαα₀ hC.le).trans_lt hCα₀
  have h1Cα_nn : 0 ≤ 1 - C * α := sub_nonneg.mpr hCα.le
  let q₀ : ℝ := max (1 - C * α) ρ
  have hq₀_nn : 0 ≤ q₀ := le_max_of_le_right hρ0
  have hq₀_lt : q₀ < 1 := max_lt (by linarith [mul_pos hC hα]) hρ1
  let q : ℝ := (q₀ + 1) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have h1Cα_le_q : 1 - C * α ≤ q := by
    have : 1 - C * α ≤ q₀ := le_max_left _ _
    dsimp [q]; linarith
  have hρ_le_q : ρ ≤ q := by
    have : ρ ≤ q₀ := le_max_right _ _
    dsimp [q]; linarith
  have hV_nn : 0 ≤ vAlpha C b ρ α :=
    zero_le_one.trans (one_le_vAlpha hb hρ0 hρ1 hC.le hα.le hαα₀ hCα₀)
  have h1_ratio : q₀ / q < 1 := (div_lt_one hq_pos).mpr (by dsimp [q]; linarith)
  have hratio_nn : 0 ≤ q₀ / q := div_nonneg hq₀_nn hq_pos.le
  let M : ℝ := α * b * R * vAlpha C b ρ α / (1 - q₀ / q) + α * b * R
  have hM_nn : 0 ≤ M := by
    refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hb) hR) hV_nn)
      (sub_pos.mpr h1_ratio).le) (mul_nonneg (mul_nonneg hα.le hb) hR)
  refine ⟨hq_pos, hq_lt, h1Cα_le_q, hρ_le_q, M, hM_nn, fun t ↦ ?_⟩
  rw [gpRemainder_eq_sum]
  have hsum_le : ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) ≤
      (t : ℝ) * q₀ ^ t := by
    have hterm : ∀ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) ≤ q₀ ^ t := by
      intro i hi
      have hit : i < t := Finset.mem_range.mp hi
      have h1 : ρ ^ i ≤ q₀ ^ i := pow_le_pow_left₀ hρ0 (le_max_right _ _) i
      have h2 : (1 - C * α) ^ (t - i) ≤ q₀ ^ (t - i) :=
        pow_le_pow_left₀ h1Cα_nn (le_max_left _ _) (t - i)
      calc ρ ^ i * (1 - C * α) ^ (t - i)
          ≤ q₀ ^ i * q₀ ^ (t - i) := mul_le_mul h1 h2 (pow_nonneg h1Cα_nn _) (pow_nonneg hq₀_nn _)
        _ = q₀ ^ (i + (t - i)) := (pow_add _ _ _).symm
        _ = q₀ ^ t := by rw [show i + (t - i) = t by omega]
    calc ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i)
        ≤ ∑ _i ∈ Finset.range t, q₀ ^ t := Finset.sum_le_sum hterm
      _ = (t : ℝ) * q₀ ^ t := by simp
  have hnat_q : (t : ℝ) * q₀ ^ t ≤ (1 / (1 - q₀ / q)) * q ^ t := by
    have hmul := mul_le_mul_of_nonneg_right (nat_mul_pow_le hratio_nn h1_ratio t)
      (pow_nonneg hq_pos.le t)
    refine hmul.trans_eq' ?_
    rw [div_pow, mul_comm ((t : ℝ) * (q₀ ^ t / q ^ t)) _, mul_comm (t : ℝ) _]
    field_simp [hq_pos.ne']
  have hpow_ρq : ρ ^ t ≤ q ^ t := pow_le_pow_left₀ hρ0 hρ_le_q t
  have hcoef1 : 0 ≤ α * b * R * vAlpha C b ρ α :=
    mul_nonneg (mul_nonneg (mul_nonneg hα.le hb) hR) hV_nn
  have hcoef2 : 0 ≤ α * b * R := mul_nonneg (mul_nonneg hα.le hb) hR
  calc α * b * R * vAlpha C b ρ α * (∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i)) +
        α * b * R * ρ ^ t
      ≤ α * b * R * vAlpha C b ρ α * ((1 / (1 - q₀ / q)) * q ^ t) + α * b * R * q ^ t := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hsum_le.trans hnat_q) hcoef1)
          (mul_le_mul_of_nonneg_left hpow_ρq hcoef2)
    _ = M * q ^ t := by
        dsimp only [M]
        ring

/-- Limit `gpRemainder C b R ρ α t → 0` as `t → ∞`. -/
theorem tendsto_gpRemainder_zero {C b R ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 < C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) :
    Filter.Tendsto (gpRemainder C b R ρ α) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hzero : gpRemainder C b R ρ 0 = fun _ ↦ 0 := by
      ext t
      rw [gpRemainder_def]
      split_ifs <;> simp
    rw [hzero]
    exact tendsto_const_nhds
  · obtain ⟨hq0, hq1, _, _, M, _, hle⟩ :=
      gpRemainder_le_const_mul_pow hb hR hρ0 hρ1 hC hα_pos hαα₀ hCα₀
    have hlim : Filter.Tendsto (fun t : ℕ ↦ M * ((max (1 - C * α) ρ + 1) / 2) ^ t)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul M
    exact squeeze_zero (gpRemainder_nonneg hb hR hρ0 hρ1 hC.le hα0 hαα₀ hCα₀) hle hlim

/-- Perturbed-contraction sequence estimate: if `w : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))`
satisfies `w (t + 1) = T_α(w t) + α • P t (w t)` where `T_α` is a `(1 - C α)`-contraction in
`‖·‖_{π ⊗ 1_d}` with fixed point `wStar` (`‖wStar‖_{π ⊗ 1_d} ≤ R`) and
`‖P t u‖_{π ⊗ 1_d} ≤ b * ρ ^ t * ‖u‖_{π ⊗ 1_d}`, then for every `t : ℕ`:
$\|w(t+1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
\le V_\alpha (1 - C\alpha)^{t+1} \|w(0) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
+ \mathcal{R}(t)$. -/
theorem seq_sub_fixedPoint_le {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (P : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (P t u) ≤ b * ρ ^ t * piVecNorm π u)
    (w : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)))
    (hw_rec : ∀ t : ℕ, w (t + 1) = gradPushOp W π g α (w t) + α • P t (w t))
    (t : ℕ) :
    piVecNorm π (w (t + 1) - wStar) ≤
      vAlpha C b ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w 0 - wStar) +
        gpRemainder C b R ρ α t := by
  have hCα : C * α < 1 := (mul_le_mul_of_nonneg_left hαα₀ hC.le).trans_lt hCα₀
  have h1Cα_nn : 0 ≤ 1 - C * α := sub_nonneg.mpr hCα.le
  have hV_ge_one : 1 ≤ vAlpha C b ρ α := one_le_vAlpha hb hρ0 hρ1 hC.le hα0 hαα₀ hCα₀
  have hstep : ∀ s : ℕ,
      piVecNorm π (w (s + 1) - wStar) ≤
        (1 - C * α + α * b * ρ ^ s) * piVecNorm π (w s - wStar) + α * b * R * ρ ^ s := by
    intro s
    have hsplit : w (s + 1) - wStar =
        (gradPushOp W π g α (w s) - gradPushOp W π g α wStar) + α • P s (w s) := by
      rw [hw_rec s, hwStar_fp]
      abel
    have htri := hsplit ▸ piVecNorm_add_le hπ _ _
    have hws_tri : piVecNorm π (w s) ≤ piVecNorm π (w s - wStar) + R := by
      have htri_s := piVecNorm_add_le hπ (w s - wStar) wStar
      have hs : (w s - wStar) + wStar = w s := by abel
      rw [hs] at htri_s
      exact htri_s.trans (add_le_add le_rfl hwStar_norm)
    have hP_bd : piVecNorm π (α • P s (w s)) ≤
        α * b * ρ ^ s * piVecNorm π (w s - wStar) + α * b * R * ρ ^ s := by
      rw [piVecNorm_smul, abs_of_nonneg hα0]
      have h1 : α * piVecNorm π (P s (w s)) ≤ α * (b * ρ ^ s * piVecNorm π (w s)) :=
        mul_le_mul_of_nonneg_left (hP s (w s)) hα0
      have h2 : α * (b * ρ ^ s * piVecNorm π (w s)) ≤
          α * (b * ρ ^ s * (piVecNorm π (w s - wStar) + R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hws_tri (mul_nonneg hb (pow_nonneg hρ0 s))) hα0
      refine (h1.trans h2).trans_eq ?_
      ring
    calc piVecNorm π (w (s + 1) - wStar)
        ≤ piVecNorm π (gradPushOp W π g α (w s) - gradPushOp W π g α wStar) +
            piVecNorm π (α • P s (w s)) := htri
      _ ≤ (1 - C * α) * piVecNorm π (w s - wStar) +
            (α * b * ρ ^ s * piVecNorm π (w s - wStar) + α * b * R * ρ ^ s) :=
          add_le_add (hT (w s) wStar) hP_bd
      _ = (1 - C * α + α * b * ρ ^ s) * piVecNorm π (w s - wStar) + α * b * R * ρ ^ s := by ring
  let dSeq : ℕ → ℝ := fun s ↦ piVecNorm π (w s - wStar)
  have hrec : ∀ m : ℕ, dSeq (m + 1) ≤
      (∏ i ∈ Finset.range (m + 1), (1 - C * α + α * b * ρ ^ i)) * dSeq 0 +
        (∑ i ∈ Finset.range m, α * b * R * ρ ^ i *
          (∏ k ∈ Finset.Icc (i + 1) m, (1 - C * α + α * b * ρ ^ k))) +
        α * b * R * ρ ^ m := by
    intro m
    induction m with
    | zero =>
      simpa [dSeq] using hstep 0
    | succ m ih =>
      have hc_nn : 0 ≤ 1 - C * α + α * b * ρ ^ (m + 1) :=
        add_nonneg h1Cα_nn (mul_nonneg (mul_nonneg hα0 hb) (pow_nonneg hρ0 (m + 1)))
      have hmul := mul_le_mul_of_nonneg_left ih hc_nn
      have h1 := (hstep (m + 1)).trans (add_le_add hmul le_rfl)
      have hprod_eq : (1 - C * α + α * b * ρ ^ (m + 1)) *
            ∏ i ∈ Finset.range (m + 1), (1 - C * α + α * b * ρ ^ i) =
          ∏ i ∈ Finset.range (m + 2), (1 - C * α + α * b * ρ ^ i) := by
        rw [Finset.prod_range_succ (n := m + 1), mul_comm]
      have hsum_eq : (1 - C * α + α * b * ρ ^ (m + 1)) *
            (∑ i ∈ Finset.range m, α * b * R * ρ ^ i *
              ∏ k ∈ Finset.Icc (i + 1) m, (1 - C * α + α * b * ρ ^ k)) +
            (1 - C * α + α * b * ρ ^ (m + 1)) * (α * b * R * ρ ^ m) =
          ∑ i ∈ Finset.range (m + 1), α * b * R * ρ ^ i *
            ∏ k ∈ Finset.Icc (i + 1) (m + 1), (1 - C * α + α * b * ρ ^ k) := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        have hlast : ∏ k ∈ Finset.Icc (m + 1) (m + 1), (1 - C * α + α * b * ρ ^ k) =
            1 - C * α + α * b * ρ ^ (m + 1) := by
          simp
        rw [hlast]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i < m := Finset.mem_range.mp hi
          have hIcc : Finset.Icc (i + 1) (m + 1) =
              insert (m + 1) (Finset.Icc (i + 1) m) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.prod_insert (by simp)]
          ring
        · ring
      refine h1.trans_eq ?_
      rw [mul_add, mul_add, ← mul_assoc, hprod_eq]
      linarith [hsum_eq]
  have hT1 : (∏ i ∈ Finset.range (t + 1), (1 - C * α + α * b * ρ ^ i)) * dSeq 0 ≤
      vAlpha C b ρ α * (1 - C * α) ^ (t + 1) * dSeq 0 := by
    have hIcc : Finset.range (t + 1) = Finset.Icc 0 t := by
      ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    have hbd := prod_Icc_contraction_add_pert_le hb hρ0 hρ1 hC.le hα0 hαα₀ hCα₀ 0 t
    have hcard : (Finset.Icc 0 t).card = t + 1 := by simp
    rw [hcard] at hbd
    rw [← hIcc] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (piVecNorm_nonneg π (w 0 - wStar))
    refine hmul.trans_eq ?_
    ring
  have hT2 : ∑ i ∈ Finset.range t, α * b * R * ρ ^ i *
        (∏ k ∈ Finset.Icc (i + 1) t, (1 - C * α + α * b * ρ ^ k)) ≤
      α * b * R * vAlpha C b ρ α * ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) := by
    calc ∑ i ∈ Finset.range t, α * b * R * ρ ^ i *
          (∏ k ∈ Finset.Icc (i + 1) t, (1 - C * α + α * b * ρ ^ k))
        ≤ ∑ i ∈ Finset.range t, α * b * R * ρ ^ i *
            ((1 - C * α) ^ (t - i) * vAlpha C b ρ α) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hit : i < t := Finset.mem_range.mp hi
          have hbd := prod_Icc_contraction_add_pert_le hb hρ0 hρ1 hC.le hα0 hαα₀ hCα₀ (i + 1) t
          have hcard : (Finset.Icc (i + 1) t).card = t - i := by
            rw [Nat.card_Icc]
            omega
          rw [hcard] at hbd
          exact mul_le_mul_of_nonneg_left hbd
            (mul_nonneg (mul_nonneg (mul_nonneg hα0 hb) hR) (pow_nonneg hρ0 i))
      _ = α * b * R * vAlpha C b ρ α * ∑ i ∈ Finset.range t, ρ ^ i * (1 - C * α) ^ (t - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [gpRemainder_eq_sum]
  exact (hrec t).trans (by linarith [hT1, hT2])

/-- Perturbed fixed-point distance bound for `gpW` iterates:
$\|w_\alpha(t+1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
\le V_\alpha (1 - C\alpha)^{t+1} \|w_0 - w^\alpha\|_{\pi \otimes \mathbf{1}_d} + \mathcal{R}(t)$. -/
theorem gpW_sub_fixedPoint_le {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    piVecNorm π (gpW W g α w₀ (t + 1) - wStar) ≤
      vAlpha C b ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w₀ - wStar) +
        gpRemainder C b R ρ α t :=
  seq_sub_fixedPoint_le hπ hC hα0 hαα₀ hCα₀ hb hR hρ0 hρ1 hwStar_fp hwStar_norm hT
    (pertOp W π g) hP (gpW W g α w₀) (gpW_succ_eq_gradPushOp_add_pertOp W π g α w₀) t

/-- Perturbed fixed-point distance bound for `gpW12` iterates:
$\|w_{12}(t+2) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
\le V_\alpha (1 - C\alpha)^{t+1} \|w_{12}(1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
+ \mathcal{R}(t)$. -/
theorem gpW12_succ_sub_fixedPoint_le {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    piVecNorm π (gpW12 W g α x₀ (t + 2) - wStar) ≤
      vAlpha C b ρ α * (1 - C * α) ^ (t + 1) *
        piVecNorm π (gpW12 W g α x₀ 1 - wStar) +
        gpRemainder C b R ρ α t := by
  have hP_shift : ∀ s : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g (s + 1) u) ≤ b * ρ ^ s * piVecNorm π u := by
    intro s u
    refine (hP (s + 1) u).trans ?_
    have hpow : ρ ^ (s + 1) ≤ ρ ^ s := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0 s) hρ1.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hb) (piVecNorm_nonneg _ _)
  exact seq_sub_fixedPoint_le hπ hC hα0 hαα₀ hCα₀ hb hR hρ0 hρ1 hwStar_fp hwStar_norm hT
    (fun s ↦ pertOp W π g (s + 1)) hP_shift (fun s ↦ gpW12 W g α x₀ (s + 1))
    (gpW12_succ_succ_eq_gradPushOp_add_pertOp W π g α x₀) t

/-- Explicit geometric decay rate for any sequence satisfying `seq_sub_fixedPoint_le`:
for `q = (max (1 - C α) ρ + 1) / 2 ∈ (0, 1)`, there exists `K ≥ 0` such that
`piVecNorm π (w t - wStar) ≤ K * q ^ t` for all `t : ℕ`. -/
theorem exists_linear_bound_of_seq_sub_fixedPoint_le {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (P : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (P t u) ≤ b * ρ ^ t * piVecNorm π u)
    (w : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)))
    (hw_rec : ∀ t : ℕ, w (t + 1) = gradPushOp W π g α (w t) + α • P t (w t)) :
    let q : ℝ := (max (1 - C * α) ρ + 1) / 2
    0 < q ∧ q < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, piVecNorm π (w t - wStar) ≤ K * q ^ t := by
  obtain ⟨hq0, hq1, h1Cα_le_q, _, M, hM_nn, hR_bd⟩ :=
    gpRemainder_le_const_mul_pow hb hR hρ0 hρ1 hC hα hαα₀ hCα₀
  have h1Cα_nn : 0 ≤ 1 - C * α :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hαα₀ hC.le).trans_lt hCα₀).le
  have hV_nn : 0 ≤ vAlpha C b ρ α :=
    zero_le_one.trans (one_le_vAlpha hb hρ0 hρ1 hC.le hα.le hαα₀ hCα₀)
  let q : ℝ := (max (1 - C * α) ρ + 1) / 2
  let K : ℝ := max (piVecNorm π (w 0 - wStar))
    (vAlpha C b ρ α * piVecNorm π (w 0 - wStar) + M / q)
  have hK_nn : 0 ≤ K := le_max_of_le_left (piVecNorm_nonneg _ _)
  refine ⟨hq0, hq1, K, hK_nn, fun t ↦ ?_⟩
  cases t with
  | zero =>
    simp [K]
  | succ t =>
    have hmain := seq_sub_fixedPoint_le hπ hC hα.le hαα₀ hCα₀ hb hR hρ0 hρ1 hwStar_fp
      hwStar_norm hT P hP w hw_rec t
    have hpow : (1 - C * α) ^ (t + 1) ≤ q ^ (t + 1) :=
      pow_le_pow_left₀ h1Cα_nn h1Cα_le_q (t + 1)
    have ht1 : vAlpha C b ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w 0 - wStar) ≤
        vAlpha C b ρ α * piVecNorm π (w 0 - wStar) * q ^ (t + 1) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hV_nn) (piVecNorm_nonneg π (w 0 - wStar))
      exact hmul.trans_eq (by ring)
    have ht2 : gpRemainder C b R ρ α t ≤ (M / q) * q ^ (t + 1) := by
      have hq_ne : q ≠ 0 := hq0.ne'
      refine (hR_bd t).trans_eq ?_
      change M * q ^ t = (M / q) * q ^ (t + 1)
      rw [pow_succ]
      field_simp [hq_ne]
    have hsum : vAlpha C b ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w 0 - wStar) +
          gpRemainder C b R ρ α t ≤
        (vAlpha C b ρ α * piVecNorm π (w 0 - wStar) + M / q) * q ^ (t + 1) := by
      linarith
    exact hmain.trans (hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hq0.le _)))

/-- Explicit linear convergence bound `‖gpW W g α w₀ t - wStar‖_{π ⊗ 1} ≤ K * q ^ t` for `gpW`.
-/
theorem exists_linear_bound_gpW_sub_fixedPoint {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℕ, piVecNorm π (gpW W g α w₀ t - wStar) ≤ K * q ^ t := by
  obtain ⟨hq0, hq1, K, hK_nn, hbd⟩ :=
    exists_linear_bound_of_seq_sub_fixedPoint_le hπ hC hα hαα₀ hCα₀ hb hR hρ0 hρ1
      hwStar_fp hwStar_norm hT (pertOp W π g) hP (gpW W g α w₀)
      (gpW_succ_eq_gradPushOp_add_pertOp W π g α w₀)
  exact ⟨_, hq0, hq1, K, hK_nn, hbd⟩

/-- Explicit linear convergence bound `‖gpW12 W g α x₀ t - wStar‖_{π ⊗ 1} ≤ K * q ^ t` for
`gpW12`. -/
theorem exists_linear_bound_gpW12_sub_fixedPoint {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℕ, piVecNorm π (gpW12 W g α x₀ t - wStar) ≤ K * q ^ t := by
  have hP_shift : ∀ s : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g (s + 1) u) ≤ b * ρ ^ s * piVecNorm π u := by
    intro s u
    refine (hP (s + 1) u).trans ?_
    have hpow : ρ ^ (s + 1) ≤ ρ ^ s := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0 s) hρ1.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hb) (piVecNorm_nonneg _ _)
  obtain ⟨hq0, hq1, K, hK_nn, hbd⟩ :=
    exists_linear_bound_of_seq_sub_fixedPoint_le hπ hC hα hαα₀ hCα₀ hb hR hρ0 hρ1
      hwStar_fp hwStar_norm hT (fun s ↦ pertOp W π g (s + 1)) hP_shift
      (fun s ↦ gpW12 W g α x₀ (s + 1)) (gpW12_succ_succ_eq_gradPushOp_add_pertOp W π g α x₀)
  let q : ℝ := (max (1 - C * α) ρ + 1) / 2
  let K' : ℝ := max (piVecNorm π (x₀ - wStar)) (K / q)
  have hK'_nn : 0 ≤ K' := le_max_of_le_left (piVecNorm_nonneg _ _)
  refine ⟨q, hq0, hq1, K', hK'_nn, fun t ↦ ?_⟩
  cases t with
  | zero =>
    simp [K', gpW12_zero]
  | succ s =>
    refine (hbd s).trans ?_
    have hq_ne : q ≠ 0 := hq0.ne'
    calc K * q ^ s
        = (K / q) * q ^ (s + 1) := by rw [pow_succ]; field_simp [hq_ne]
      _ ≤ K' * q ^ (s + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq0.le _)

/-- Convergence `gpW W g α w₀ t → wStar` in `‖·‖_{π ⊗ 1_d}` as `t → ∞`. -/
theorem tendsto_gpW_sub_fixedPoint {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun t ↦ piVecNorm π (gpW W g α w₀ t - wStar)) Filter.atTop (nhds 0) := by
  obtain ⟨q, hq0, hq1, K, _, hbd⟩ :=
    exists_linear_bound_gpW_sub_fixedPoint hπ hC hα hαα₀ hCα₀ hb hR hρ0 hρ1
      hwStar_fp hwStar_norm hT hP w₀
  have hlim : Filter.Tendsto (fun t : ℕ ↦ K * q ^ t) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul K
  exact squeeze_zero (fun t ↦ piVecNorm_nonneg _ _) hbd hlim

/-- Convergence `gpW12 W g α x₀ t → wStar` in `‖·‖_{π ⊗ 1_d}` as `t → ∞`. -/
theorem tendsto_gpW12_sub_fixedPoint {n d : ℕ}
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C α α₀ b R ρ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (hT : ∀ u v : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (gradPushOp W π g α u - gradPushOp W π g α v) ≤
        (1 - C * α) * piVecNorm π (u - v))
    (hP : ∀ t : ℕ, ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      piVecNorm π (pertOp W π g t u) ≤ b * ρ ^ t * piVecNorm π u)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun t ↦ piVecNorm π (gpW12 W g α x₀ t - wStar)) Filter.atTop (nhds 0) := by
  obtain ⟨q, hq0, hq1, K, _, hbd⟩ :=
    exists_linear_bound_gpW12_sub_fixedPoint hπ hC hα hαα₀ hCα₀ hb hR hρ0 hρ1
      hwStar_fp hwStar_norm hT hP x₀
  have hlim : Filter.Tendsto (fun t : ℕ ↦ K * q ^ t) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul K
  exact squeeze_zero (fun t ↦ piVecNorm_nonneg _ _) hbd hlim

end FixedPointConvergence

end Papers.arxiv_2407_13564
