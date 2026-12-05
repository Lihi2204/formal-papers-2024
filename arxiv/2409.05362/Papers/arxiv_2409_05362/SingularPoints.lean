module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.DifferenceFunction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Singular Points $K^{J_1}$ and Sign Intervals of `mu2TanDen`

This module formalizes the first part of Section 4.2 of Imoto and Deguchi (`arXiv:2409.05362v1`):

- Upper endpoint `upperBound` of the $J_1$-interval.
- Sign positivity of `mu2TanDen` on $(0, \mu_0)$ (`mu2TanDen_zero_to_mid_pos`) and on
  $[\mu_0, \mathrm{upperBound})$ (`mu2TanDen_sign_on_mid_to_upper`).
- Existence and uniqueness of the singular rapidity $K^{J_1}$ (`existsUnique_singularK`,
  `singularK`, `singularK_one_half`, `singularK_spec`, `singularK_mem_Ioo`,
  `singularK_eq_of_mem`).
- Constant sign and non-vanishing of `mu2TanDen` between consecutive singular points
  (`mu2TanDen_sign_left`, `mu2TanDen_sign_right`, `mu2TanDen_ne_zero_on_Ioo`,
  `singularK_interval_Ioo_subset`, `singularK_lt_lambdaStar_lt_singularK`).
-/

public section

namespace Papers.arxiv_2409_05362

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma neg_one_zpow_ne (m : ℤ) : (-1 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)

private lemma neg_one_zpow_sq (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]; norm_num

private lemma mul_neg_one_zpow_mul (m : ℤ) (a : ℝ) : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a) = a := by
  rw [← mul_assoc, neg_one_zpow_sq, one_mul]

/-! ## Section 4.2a: Singular Points `K^{J_1}` and Sign Intervals -/

/-- Upper endpoint of the $J_1$-interval $(\lambda_1^{*(J_1 - 1)}, \lambda_1^{*J_1})$ when
$J_1 + 1/2 < N/2$, and $\pi/2$ at the top quantum number $J_1 = (N-1)/2$. -/
noncomputable def upperBound (N : ℕ) (ζ J₁ : ℝ) : ℝ :=
  if J₁ + 1 / 2 < (N : ℝ) / 2 then lambdaStar N ζ J₁ else Real.pi / 2

/-- Definitional expansion of `upperBound`. -/
lemma upperBound_def (N : ℕ) (ζ J₁ : ℝ) :
    upperBound N ζ J₁ =
      if J₁ + 1 / 2 < (N : ℝ) / 2 then lambdaStar N ζ J₁ else Real.pi / 2 := by
  rfl

private lemma abs_sin_nat_mul_lt {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    |Real.sin ((N : ℝ) * x)| < (N : ℝ) * Real.sin x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hcos : |Real.cos x| < 1 := by
    by_contra h; push Not at h
    have hsq : |Real.cos x| ^ 2 = 1 := by rw [le_antisymm (Real.abs_cos_le_one x) h]; norm_num
    rw [sq_abs] at hsq
    exact hsin.ne' (sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq x]))
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hN with h2 | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [show ((1 + 1 : ℕ) : ℝ) * x = 2 * x by norm_num, Real.sin_two_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos hsin]
      simpa using mul_lt_mul_of_pos_left hcos (by positivity : (0 : ℝ) < 2 * Real.sin x)
    · have ih' := ih (by omega)
      push_cast; rw [add_mul, one_mul, Real.sin_add]
      have h1 : |Real.sin ((k : ℝ) * x) * Real.cos x + Real.cos ((k : ℝ) * x) * Real.sin x| ≤
          |Real.sin ((k : ℝ) * x)| * |Real.cos x| +
            |Real.cos ((k : ℝ) * x)| * |Real.sin x| :=
        (abs_add_le (Real.sin ((k : ℝ) * x) * Real.cos x) _).trans_eq (by simp [abs_mul])
      have h2 := mul_le_of_le_one_right
        (abs_nonneg (Real.sin ((k : ℝ) * x))) (Real.abs_cos_le_one x)
      have h3 := mul_le_of_le_one_left hsin.le (Real.abs_cos_le_one ((k : ℝ) * x))
      rw [abs_of_pos hsin] at h1; linarith

private lemma tan_nat_mul_div_tan_strictMonoOn {N : ℕ} (hN : 2 ≤ N) {m : ℤ} (hm : 1 ≤ m)
    (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    StrictMonoOn (fun α ↦ Real.tan ((N : ℝ) * α) / Real.tan α)
      (Set.Ioo ((m : ℝ) * Real.pi / N) (((m : ℝ) * Real.pi + Real.pi / 2) / N)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsub : ∀ α ∈ Set.Ioo ((m : ℝ) * Real.pi / N) (((m : ℝ) * Real.pi + Real.pi / 2) / N),
      0 < α ∧ α < Real.pi / 2 ∧ (m : ℝ) * Real.pi < (N : ℝ) * α ∧
        (N : ℝ) * α < (m : ℝ) * Real.pi + Real.pi / 2 := fun α hα ↦
    ⟨lt_trans (div_pos (mul_pos hm0 Real.pi_pos) hNpos) hα.1,
      lt_trans hα.2 (by rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos]),
      (div_lt_iff₀' hNpos).mp hα.1, (lt_div_iff₀' hNpos).mp hα.2⟩
  have hcos_n : ∀ α, (m : ℝ) * Real.pi < (N : ℝ) * α →
      (N : ℝ) * α < (m : ℝ) * Real.pi + Real.pi / 2 → Real.cos ((N : ℝ) * α) ≠ 0 := by
    intro α hlo hhi
    have hc := cos_pos_Ioo (by linarith [Real.pi_pos])
      (by linarith : (N : ℝ) * α - m * Real.pi < Real.pi / 2)
    rw [← sub_add_cancel ((N : ℝ) * α) ((m : ℝ) * Real.pi), Real.cos_add_int_mul_pi]
    exact mul_ne_zero (neg_one_zpow_ne m) hc.ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro α hα
    rcases hsub α hα with ⟨h1, h2, hlo, hhi⟩
    have hca : Real.cos α ≠ 0 := (cos_pos_Ioo (by linarith [Real.pi_pos]) h2).ne'
    have hd1 := (Real.hasDerivAt_tan (hcos_n α hlo hhi)).comp α
      ((hasDerivAt_id α).const_mul (N : ℝ))
    exact (hd1.div (Real.hasDerivAt_tan hca)
      (tan_pos_Ioo h1 h2).ne').continuousAt.continuousWithinAt
  · intro α hα
    rw [interior_Ioo] at hα
    rcases hsub α hα with ⟨h1, h2, hlo, hhi⟩
    have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
    have hca : 0 < Real.cos α := cos_pos_Ioo (by linarith [Real.pi_pos]) h2
    have hcn := hcos_n α hlo hhi
    have hd1 : HasDerivAt (fun x ↦ Real.tan ((N : ℝ) * x))
        ((N : ℝ) / Real.cos ((N : ℝ) * α) ^ 2) α := by
      have hc := (Real.hasDerivAt_tan hcn).comp α ((hasDerivAt_id α).const_mul (N : ℝ))
      exact hc.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
    have hq := hd1.div (Real.hasDerivAt_tan hca.ne') (tan_pos_Ioo h1 h2).ne'
    have hderiv : deriv (fun x ↦ Real.tan ((N : ℝ) * x) / Real.tan x) α =
        ((N : ℝ) / Real.cos ((N : ℝ) * α) ^ 2 * Real.tan α -
          Real.tan ((N : ℝ) * α) * (1 / Real.cos α ^ 2)) / Real.tan α ^ 2 := hq.deriv
    rw [hderiv]
    have hsin_lt : Real.sin (2 * ((N : ℝ) * α)) < (N : ℝ) * Real.sin (2 * α) := by
      have hlt := abs_sin_nat_mul_lt hN (by linarith : 0 < 2 * α) (by linarith : 2 * α < Real.pi)
      rw [show (N : ℝ) * (2 * α) = 2 * ((N : ℝ) * α) by ring] at hlt
      exact (le_abs_self _).trans_lt hlt
    have hnum_pos : 0 < (N : ℝ) * Real.sin α * Real.cos α -
        Real.sin ((N : ℝ) * α) * Real.cos ((N : ℝ) * α) := by
      have h1' : 2 * ((N : ℝ) * Real.sin α * Real.cos α) = (N : ℝ) * Real.sin (2 * α) := by
        rw [Real.sin_two_mul]; ring
      have h2' : 2 * (Real.sin ((N : ℝ) * α) * Real.cos ((N : ℝ) * α)) =
          Real.sin (2 * ((N : ℝ) * α)) := by rw [Real.sin_two_mul]; ring
      linarith
    have hEq : ((N : ℝ) / Real.cos ((N : ℝ) * α) ^ 2 * Real.tan α -
        Real.tan ((N : ℝ) * α) * (1 / Real.cos α ^ 2)) / Real.tan α ^ 2 =
        ((N : ℝ) * Real.sin α * Real.cos α -
          Real.sin ((N : ℝ) * α) * Real.cos ((N : ℝ) * α)) /
          (Real.cos ((N : ℝ) * α) ^ 2 * Real.sin α ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      field_simp [hsa.ne', hca.ne', hcn]
    rw [hEq]
    exact div_pos hnum_pos (mul_pos (sq_pos_of_ne_zero hcn) (sq_pos_of_pos hsa))

private lemma mu2TanDen_eq_ratio {N : ℕ} {ζ μ : ℝ} (hζ : 0 < ζ)
    (hca : Real.cos (phaseA N ζ μ) ≠ 0) (hta : Real.tan (phaseA N ζ μ / N) ≠ 0) :
    mu2TanDen N ζ μ =
      Real.cos (phaseA N ζ μ) * Real.tan (phaseA N ζ μ / N) *
        (Real.tan (phaseA N ζ μ) / Real.tan (phaseA N ζ μ / N) -
          2 * Real.tanh (ζ / 2) ^ 2 / (1 + Real.tanh (ζ / 2) ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := fun h0 ↦ by rw [h0] at hta; simp at hta
  have htanμ : Real.tan μ = Real.tanh (ζ / 2) * Real.tan (phaseA N ζ μ / N) := by
    rw [phaseA_def, mul_div_cancel_left₀ _ hN0, Real.tan_arctan,
      mul_div_cancel₀ _ (tanh_half_mem_Ioo hζ).1.ne']
  rw [mu2TanDen_def, htanμ, tanh_eq_two_tanh_half ζ, Real.tan_eq_sin_div_cos (phaseA N ζ μ)]
  generalize Real.tanh (ζ / 2) = t
  generalize Real.cos (phaseA N ζ μ) = c at hca ⊢
  generalize Real.sin (phaseA N ζ μ) = s
  generalize Real.tan (phaseA N ζ μ / N) = u at hta ⊢
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hca, hta, h1t]

/-- On $[\arctan(\tanh(\zeta/2)\tan(\pi J_1 / N)), \mathrm{upperBound}(N, \zeta, J_1))$,
`(-1)^m * mu2TanDen N ζ` is strictly positive for $J_1 = m + 1/2$. -/
lemma mu2TanDen_sign_on_mid_to_upper {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ : ℝ}
    (hlo : Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * ((m : ℝ) + 1 / 2) / N)) ≤ μ)
    (hhi : μ < upperBound N ζ ((m : ℝ) + 1 / 2)) :
    0 < (-1 : ℝ) ^ m * mu2TanDen N ζ μ := by
  set J₁ := (m : ℝ) + 1 / 2
  set mu0 := Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_nn : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ₁N : J₁ ≤ ((N : ℝ) - 1) / 2 := hmN
  have hθ0 : 0 < Real.pi * J₁ / N ∧ Real.pi * J₁ / N < Real.pi / 2 :=
    ⟨div_pos (mul_pos Real.pi_pos (by dsimp [J₁]; linarith)) hNpos,
      by rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos, hJ₁N]⟩
  have hmu0_pos : 0 < mu0 :=
    Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1 (tan_pos_Ioo hθ0.1 hθ0.2))
  have hmu_bounds : 0 < μ ∧ μ < Real.pi / 2 := by
    refine ⟨lt_of_lt_of_le hmu0_pos hlo, ?_⟩
    rw [upperBound_def] at hhi
    split_ifs at hhi
    · exact lt_trans hhi (lambdaStar_lt_pi_div_two N ζ J₁)
    · exact hhi
  have hA_lo : (m : ℝ) * Real.pi + Real.pi / 2 ≤ phaseA N ζ μ := by
    have hA0 : phaseA N ζ mu0 = Real.pi * J₁ := by
      rw [phaseA_arctan_tanh_mul_tan (N := N) hζ (by linarith [Real.pi_pos, hθ0.1]) hθ0.2]
      field_simp [hNpos.ne']
    have hA_le : phaseA N ζ mu0 ≤ phaseA N ζ μ := by
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · rfl
      · exact (strictMonoOn_phaseA hN hζ ⟨by linarith [Real.pi_pos], Real.arctan_lt_pi_div_two _⟩
          ⟨by linarith [Real.pi_pos], hmu_bounds.2⟩ hlt).le
    have : Real.pi * J₁ = (m : ℝ) * Real.pi + Real.pi / 2 := by dsimp [J₁]; ring
    linarith
  have hA_hi : phaseA N ζ μ < ((m : ℝ) + 1) * Real.pi := by
    rw [upperBound_def] at hhi
    split_ifs at hhi with htop
    · have htop' : (m : ℝ) + 1 / 2 + 1 / 2 < (N : ℝ) / 2 := htop
      have hθ1 : -Real.pi / 2 < Real.pi / N * (J₁ + 1 / 2) ∧
          Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2 :=
        ⟨by dsimp [J₁]; nlinarith [div_pos Real.pi_pos hNpos, hm_nn],
          by rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]
             dsimp [J₁]; nlinarith [Real.pi_pos, htop']⟩
      have hlt := strictMonoOn_phaseA hN hζ ⟨by linarith [Real.pi_pos], hmu_bounds.2⟩
        ⟨lambdaStar_gt_neg_pi_div_two N ζ J₁, lambdaStar_lt_pi_div_two N ζ J₁⟩ hhi
      rw [phaseA_lambdaStar hN hζ hθ1.1 hθ1.2] at hlt
      linarith [show Real.pi * (J₁ + 1 / 2) = ((m : ℝ) + 1) * Real.pi by dsimp [J₁]; ring]
    · have hJtop : (m : ℝ) + 1 = (N : ℝ) / 2 := by dsimp [J₁] at *; linarith
      have harc : phaseA N ζ μ < (N : ℝ) * (Real.pi / 2) := by
        rw [phaseA_def]; exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hNpos
      linarith [show ((m : ℝ) + 1) * Real.pi = (N : ℝ) * (Real.pi / 2) by rw [hJtop]; ring]
  set φ := phaseA N ζ μ - (m : ℝ) * Real.pi
  have hsin_φ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
  have hcos_φ : Real.cos φ ≤ 0 := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - φ = -(φ - Real.pi / 2) by ring, Real.sin_neg]
    exact neg_nonpos.mpr
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have hden_pos : 0 < Real.sin φ - Real.tan μ * Real.tanh ζ * Real.cos φ := by
    nlinarith [mul_pos (tan_pos_Ioo hmu_bounds.1 hmu_bounds.2) (tanh_mem_Ioo hζ).1]
  have hEq : (-1 : ℝ) ^ m * mu2TanDen N ζ μ =
      Real.sin φ - Real.tan μ * Real.tanh ζ * Real.cos φ := by
    rw [mu2TanDen_def, show phaseA N ζ μ = φ + (m : ℝ) * Real.pi by dsimp [φ]; ring,
      Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_sub, mul_neg_one_zpow_mul,
      show (-1 : ℝ) ^ m * (Real.tan μ * Real.tanh ζ * ((-1 : ℝ) ^ m * Real.cos φ)) =
        Real.tan μ * Real.tanh ζ * ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.cos φ)) by ring,
      mul_neg_one_zpow_mul]
  rwa [hEq]

/-- On $(0, \arctan(\tanh(\zeta/2)\tan(\pi/(2N))))$, `mu2TanDen N ζ` is strictly positive. -/
lemma mu2TanDen_zero_to_mid_pos {N : ℕ} (hN : 2 ≤ N) {ζ μ : ℝ} (hζ : 0 < ζ)
    (hlo : 0 < μ) (hhi : μ < Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * (1 / 2) / N))) :
    0 < mu2TanDen N ζ μ := by
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht2 := tanh_half_mem_Ioo hζ
  have hθ0_hi : Real.pi * (1 / 2 : ℝ) / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos]
  have hmu_lt : μ < Real.pi / 2 := lt_trans hhi (Real.arctan_lt_pi_div_two _)
  have hA_pos : 0 < phaseA N ζ μ := by
    rw [← phaseA_zero N ζ]
    exact strictMonoOn_phaseA hNpos_nat hζ ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩
      ⟨by linarith [Real.pi_pos], hmu_lt⟩ hlo
  have hA_lt : phaseA N ζ μ < Real.pi / 2 := by
    have hlt := strictMonoOn_phaseA hNpos_nat hζ ⟨by linarith [Real.pi_pos], hmu_lt⟩
      ⟨by linarith [Real.pi_pos], Real.arctan_lt_pi_div_two _⟩ hhi
    have hθ0_lo : 0 < Real.pi * (1 / 2 : ℝ) / N := by positivity
    rw [phaseA_arctan_tanh_mul_tan (N := N) hζ (by linarith [Real.pi_pos, hθ0_lo]) hθ0_hi] at hlt
    have hEq : (N : ℝ) * (Real.pi * (1 / 2 : ℝ) / N) = Real.pi / 2 := by field_simp [hNpos.ne']
    linarith
  set α := phaseA N ζ μ / N
  have hα_pos : 0 < α := div_pos hA_pos hNpos
  have hα_lt : α < phaseA N ζ μ := by dsimp [α]; rw [div_lt_iff₀ hNpos]; nlinarith
  have hα_lt_pi2 : α < Real.pi / 2 := lt_trans hα_lt hA_lt
  have hca : 0 < Real.cos (phaseA N ζ μ) := cos_pos_Ioo (by linarith [Real.pi_pos]) hA_lt
  have hta : 0 < Real.tan α := tan_pos_Ioo hα_pos hα_lt_pi2
  have htan_lt := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
    ⟨by linarith [Real.pi_pos], hA_lt⟩ hα_lt
  have hratio_gt : 1 < Real.tan (phaseA N ζ μ) / Real.tan α := (one_lt_div hta).mpr htan_lt
  have ht2_lt : 2 * Real.tanh (ζ / 2) ^ 2 / (1 + Real.tanh (ζ / 2) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [ht2.1, ht2.2]
  rw [mu2TanDen_eq_ratio hζ hca.ne' hta.ne']
  exact mul_pos (mul_pos hca hta) (by linarith)

private lemma singularK_interval_props {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    let mu_lo := lambdaStar N ζ (J₁ - 1)
    let mu0 := Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))
    ∃ K ∈ Set.Ioo mu_lo mu0, mu2TanDen N ζ K = 0 ∧
      (∀ μ ∈ Set.Ioo mu_lo K, (-1 : ℝ) ^ m * mu2TanDen N ζ μ < 0) ∧
      (∀ μ ∈ Set.Ioo K mu0, 0 < (-1 : ℝ) ^ m * mu2TanDen N ζ μ) := by
  intro J₁ mu_lo mu0
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ_lo : 0 < Real.pi / N * (m : ℝ) ∧ Real.pi / N * (m : ℝ) < Real.pi * J₁ / N :=
    ⟨mul_pos (div_pos Real.pi_pos hNpos) hm0,
      by rw [show Real.pi / N * (m : ℝ) = Real.pi * (m : ℝ) / N by ring]
         have hmJ : (m : ℝ) < J₁ := by dsimp [J₁]; linarith
         exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos, hmJ]) hNpos⟩
  have hθ_hi : Real.pi * J₁ / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]; dsimp [J₁]; nlinarith [Real.pi_pos]
  have ht2 := tanh_half_mem_Ioo hζ
  have hm_eq : J₁ - 1 + 1 / 2 = (m : ℝ) := by dsimp [J₁]; ring
  have hlo_lt_mu0 : mu_lo < mu0 := by
    dsimp [mu_lo, mu0]; rw [lambdaStar_def, hm_eq]
    refine Real.arctan_strictMono (mul_lt_mul_of_pos_left ?_ ht2.1)
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], lt_trans hθ_lo.2 hθ_hi⟩
      ⟨by linarith [Real.pi_pos], hθ_hi⟩ hθ_lo.2
  have hlo_pos : 0 < mu_lo := by
    dsimp [mu_lo]; rw [lambdaStar_def, hm_eq]
    exact Real.arctan_pos.mpr (mul_pos ht2.1 (tan_pos_Ioo hθ_lo.1 (lt_trans hθ_lo.2 hθ_hi)))
  have hmu0_lt : mu0 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hA_lo : phaseA N ζ mu_lo = Real.pi * (m : ℝ) := by
    have hθm : -Real.pi / 2 < Real.pi / N * (J₁ - 1 + 1 / 2) ∧
        Real.pi / N * (J₁ - 1 + 1 / 2) < Real.pi / 2 := by
      rw [hm_eq]; exact ⟨by linarith [Real.pi_pos, hθ_lo.1], lt_trans hθ_lo.2 hθ_hi⟩
    have h := phaseA_lambdaStar hNpos_nat hζ hθm.1 hθm.2 (J₁ := J₁ - 1)
    rwa [hm_eq] at h
  have hA_0 : phaseA N ζ mu0 = Real.pi * (m : ℝ) + Real.pi / 2 := by
    have h := phaseA_arctan_tanh_mul_tan (N := N) hζ (by linarith [Real.pi_pos]) hθ_hi
    have hEq : (N : ℝ) * (Real.pi * J₁ / N) = Real.pi * (m : ℝ) + Real.pi / 2 := by
      dsimp [J₁]; field_simp [hNpos.ne']
    exact h.trans hEq
  have hval_lo : (-1 : ℝ) ^ m * mu2TanDen N ζ mu_lo < 0 := by
    rw [mu2TanDen_def, hA_lo, mul_comm Real.pi (m : ℝ), Real.sin_int_mul_pi,
      Real.cos_int_mul_pi]
    have hEq : (-1 : ℝ) ^ m * (0 - Real.tan mu_lo * Real.tanh ζ * (-1 : ℝ) ^ m) =
        -(Real.tan mu_lo * Real.tanh ζ) := by
      calc (-1 : ℝ) ^ m * (0 - Real.tan mu_lo * Real.tanh ζ * (-1 : ℝ) ^ m)
          = -(((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Real.tan mu_lo * Real.tanh ζ)) := by ring
        _ = -(Real.tan mu_lo * Real.tanh ζ) := by rw [neg_one_zpow_sq m, one_mul]
    rw [hEq]
    exact neg_lt_zero.mpr (mul_pos (tan_pos_Ioo hlo_pos (lt_trans hlo_lt_mu0 hmu0_lt))
      (tanh_mem_Ioo hζ).1)
  have hval_0 : 0 < (-1 : ℝ) ^ m * mu2TanDen N ζ mu0 :=
    mu2TanDen_sign_on_mid_to_upper hNpos_nat hζ (by omega) hmN le_rfl (by
      rw [upperBound_def]
      split_ifs with hlt
      · dsimp [mu0]; rw [lambdaStar_def]
        refine Real.arctan_strictMono (mul_lt_mul_of_pos_left ?_ ht2.1)
        have hθ1_lo : 0 < Real.pi / N * (J₁ + 1 / 2) := by
          have : 0 < J₁ + 1 / 2 := by dsimp [J₁]; linarith
          positivity
        have hθ1_hi : Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos, hlt]
        dsimp [J₁] at hθ1_lo hθ1_hi
        refine Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hθ_lo.1, hθ_lo.2], hθ_hi⟩
          ⟨by linarith [Real.pi_pos, hθ1_lo], hθ1_hi⟩ ?_
        rw [div_mul_eq_mul_div]
        exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hNpos
      · exact hmu0_lt)
  have hcont : ContinuousOn (fun μ ↦ (-1 : ℝ) ^ m * mu2TanDen N ζ μ) (Set.Icc mu_lo mu0) :=
    continuousOn_const.mul ((continuousOn_mu2TanDen hζ).mono fun μ hμ ↦
      ⟨by linarith [Real.pi_pos, hμ.1], lt_of_le_of_lt hμ.2 hmu0_lt⟩)
  obtain ⟨K, hKmem, hKeq⟩ := intermediate_value_Ioo hlo_lt_mu0.le hcont ⟨hval_lo, hval_0⟩
  have hKzero : mu2TanDen N ζ K = 0 := (mul_eq_zero.mp hKeq).resolve_left (neg_one_zpow_ne m)
  have hα_props : ∀ μ ∈ Set.Ioo mu_lo mu0,
      phaseA N ζ μ / N ∈
          Set.Ioo ((m : ℝ) * Real.pi / N) (((m : ℝ) * Real.pi + Real.pi / 2) / N) ∧
        0 < (-1 : ℝ) ^ m * Real.cos (phaseA N ζ μ) ∧ 0 < Real.tan (phaseA N ζ μ / N) := by
    intro μ hμ
    have hμ_in : μ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hμ.1], lt_trans hμ.2 hmu0_lt⟩
    have hA_lo' : (m : ℝ) * Real.pi < phaseA N ζ μ := by
      have := strictMonoOn_phaseA hNpos_nat hζ
        ⟨by linarith [Real.pi_pos], lt_trans hlo_lt_mu0 hmu0_lt⟩ hμ_in hμ.1
      linarith [hA_lo]
    have hA_hi' : phaseA N ζ μ < (m : ℝ) * Real.pi + Real.pi / 2 := by
      have := strictMonoOn_phaseA hNpos_nat hζ hμ_in ⟨by linarith [Real.pi_pos], hmu0_lt⟩ hμ.2
      linarith [hA_0]
    have hα_in : phaseA N ζ μ / N ∈
        Set.Ioo ((m : ℝ) * Real.pi / N) (((m : ℝ) * Real.pi + Real.pi / 2) / N) :=
      ⟨div_lt_div_of_pos_right hA_lo' hNpos, div_lt_div_of_pos_right hA_hi' hNpos⟩
    have hcos_pos : 0 < (-1 : ℝ) ^ m * Real.cos (phaseA N ζ μ) := by
      have hc := cos_pos_Ioo (by linarith [Real.pi_pos])
        (by linarith : phaseA N ζ μ - (m : ℝ) * Real.pi < Real.pi / 2)
      rw [← sub_add_cancel (phaseA N ζ μ) ((m : ℝ) * Real.pi), Real.cos_add_int_mul_pi,
        mul_neg_one_zpow_mul]
      exact hc
    have hα_pi2 : phaseA N ζ μ / N < Real.pi / 2 :=
      lt_trans hα_in.2 (by rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos])
    exact ⟨hα_in, hcos_pos, tan_pos_Ioo (div_pos (by nlinarith [Real.pi_pos]) hNpos) hα_pi2⟩
  have hratio_mono : StrictMonoOn
      (fun μ ↦ Real.tan (phaseA N ζ μ) / Real.tan (phaseA N ζ μ / N)) (Set.Ioo mu_lo mu0) := by
    intro x hx y hy hxy
    have hAx := strictMonoOn_phaseA hNpos_nat hζ
      ⟨by linarith [Real.pi_pos, hx.1], lt_trans hx.2 hmu0_lt⟩
      ⟨by linarith [Real.pi_pos, hy.1], lt_trans hy.2 hmu0_lt⟩ hxy
    simpa [mul_div_cancel₀ _ hNpos.ne'] using tan_nat_mul_div_tan_strictMonoOn hN hm hmN
      (hα_props x hx).1 (hα_props y hy).1 (div_lt_div_of_pos_right hAx hNpos)
  rcases hα_props K hKmem with ⟨_, hcosK, htanK⟩
  have hcosK0 : Real.cos (phaseA N ζ K) ≠ 0 := fun h0 ↦ by simp [h0] at hcosK
  have hK_ratio : Real.tan (phaseA N ζ K) / Real.tan (phaseA N ζ K / N) =
      2 * Real.tanh (ζ / 2) ^ 2 / (1 + Real.tanh (ζ / 2) ^ 2) := by
    have hEq := mu2TanDen_eq_ratio hζ hcosK0 htanK.ne'
    rw [hKzero] at hEq
    linarith [(mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hcosK0 htanK.ne')]
  have hden_fac : ∀ μ ∈ Set.Ioo mu_lo mu0, (-1 : ℝ) ^ m * mu2TanDen N ζ μ =
      ((-1 : ℝ) ^ m * Real.cos (phaseA N ζ μ)) * Real.tan (phaseA N ζ μ / N) *
        (Real.tan (phaseA N ζ μ) / Real.tan (phaseA N ζ μ / N) -
          Real.tan (phaseA N ζ K) / Real.tan (phaseA N ζ K / N)) := by
    intro μ hμ
    rcases hα_props μ hμ with ⟨_, hcosμ, htanμ⟩
    have hcosμ0 : Real.cos (phaseA N ζ μ) ≠ 0 := fun h0 ↦ by simp [h0] at hcosμ
    rw [mu2TanDen_eq_ratio hζ hcosμ0 htanμ.ne', hK_ratio]; ring
  refine ⟨K, hKmem, hKzero, ?_, ?_⟩
  · intro μ hμ
    have hμ_in : μ ∈ Set.Ioo mu_lo mu0 := ⟨hμ.1, lt_trans hμ.2 hKmem.2⟩
    rcases hα_props μ hμ_in with ⟨_, hcosμ, htanμ⟩
    rw [hden_fac μ hμ_in]
    exact mul_neg_of_pos_of_neg (mul_pos hcosμ htanμ) (sub_neg.mpr (hratio_mono hμ_in hKmem hμ.2))
  · intro μ hμ
    have hμ_in : μ ∈ Set.Ioo mu_lo mu0 := ⟨lt_trans hKmem.1 hμ.1, hμ.2⟩
    rcases hα_props μ hμ_in with ⟨_, hcosμ, htanμ⟩
    rw [hden_fac μ hμ_in]
    exact mul_pos (mul_pos hcosμ htanμ) (sub_pos.mpr (hratio_mono hKmem hμ_in hμ.1))

/-- Existence and uniqueness of the singular rapidity $K^{J_1}$ in
$(\lambda_1^{*(J_1 - 1)}, \arctan(\tanh(\zeta/2)\tan(\pi J_1 / N)))$ where `mu2TanDen N ζ`
vanishes, for $J_1 = m + 1/2$ with $1 \le m$ and $J_1 \le (N-1)/2$. -/
theorem existsUnique_singularK {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    ∃! K ∈ Set.Ioo (lambdaStar N ζ (J₁ - 1))
        (Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))),
      mu2TanDen N ζ K = 0 := by
  intro J₁
  obtain ⟨K, hKmem, hKzero, hleft, hright⟩ := singularK_interval_props hN hζ hm hmN
  refine ⟨K, ⟨hKmem, hKzero⟩, fun x ⟨hxmem, hxzero⟩ ↦ ?_⟩
  rcases lt_trichotomy x K with hlt | rfl | hgt
  · have h := hleft x ⟨hxmem.1, hlt⟩; rw [hxzero, mul_zero] at h; exact absurd h (lt_irrefl 0)
  · rfl
  · have h := hright x ⟨hgt, hxmem.2⟩; rw [hxzero, mul_zero] at h; exact absurd h (lt_irrefl 0)

/-- The singular rapidity $K^{J_1}$ (`eq:def_KJ`) in
$(\lambda_1^{*(J_1 - 1)}, \arctan(\tanh(\zeta/2)\tan(\pi J_1 / N)))$, equal to $0$ when no
interior zero exists (in particular $K^{1/2} = 0$). -/
noncomputable def singularK (N : ℕ) (ζ J₁ : ℝ) : ℝ :=
  @dite ℝ
    (∃ K ∈ Set.Ioo (lambdaStar N ζ (J₁ - 1))
        (Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))),
      mu2TanDen N ζ K = 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ 0)

/-- At $J_1 = 1/2$, `singularK N ζ (1 / 2) = 0` for all $N \ge 2$ and $\zeta > 0$. -/
lemma singularK_one_half {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    singularK N ζ (1 / 2) = 0 := by
  rw [singularK]
  split_ifs with h
  · exfalso
    rcases h with ⟨K, hK, hK0⟩
    have hlo : 0 < K := by
      rw [lambdaStar_def, show (1 / 2 : ℝ) - 1 + 1 / 2 = 0 by norm_num, mul_zero,
        Real.tan_zero, mul_zero, Real.arctan_zero] at hK
      exact hK.1
    exact (mu2TanDen_zero_to_mid_pos hN hζ hlo hK.2).ne' hK0
  · rfl

/-- Characteristic property of `singularK N ζ ((m : ℝ) + 1 / 2)` for $1 \le m$ and
$m + 1/2 \le (N - 1)/2$. -/
theorem singularK_spec {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    singularK N ζ J₁ ∈ Set.Ioo (lambdaStar N ζ (J₁ - 1))
        (Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))) ∧
      mu2TanDen N ζ (singularK N ζ J₁) = 0 := by
  intro J₁
  obtain ⟨K, hKmem, hKzero, _⟩ := singularK_interval_props hN hζ hm hmN
  rw [singularK]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd ⟨K, hKmem, hKzero⟩ h

/-- `singularK N ζ ((m : ℝ) + 1 / 2)` lies in $(\lambda_1^{*(J_1 - 1)}, \mathrm{upperBound})$
and in $(0, \pi/2)$. -/
lemma singularK_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    singularK N ζ J₁ ∈ Set.Ioo (lambdaStar N ζ (J₁ - 1)) (upperBound N ζ J₁) ∧
      singularK N ζ J₁ ∈ Set.Ioo 0 (Real.pi / 2) := by
  intro J₁
  have hspec := singularK_spec hN hζ hm hmN
  have hNpos : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hJ₁_pos : 0 < J₁ := by dsimp [J₁]; linarith
  have hJ₁N : J₁ ≤ ((N : ℝ) - 1) / 2 := hmN
  have hθ0_lo : 0 < Real.pi * J₁ / N := div_pos (mul_pos Real.pi_pos hJ₁_pos) hNpos
  have hθ0_hi : Real.pi * J₁ / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos, hJ₁N]
  have hmu0_up : Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N)) <
      upperBound N ζ J₁ := by
    rw [upperBound_def]; split_ifs with hlt
    · rw [lambdaStar_def]
      refine Real.arctan_strictMono (mul_lt_mul_of_pos_left ?_ (tanh_half_mem_Ioo hζ).1)
      have hθ1_lo : 0 < Real.pi / N * (J₁ + 1 / 2) := by positivity
      have hθ1_hi : Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos, hlt]
      refine Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθ0_hi⟩
        ⟨by linarith [Real.pi_pos, hθ1_lo], hθ1_hi⟩ ?_
      rw [div_mul_eq_mul_div]
      exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hNpos
    · exact Real.arctan_lt_pi_div_two _
  have hlo_pos : 0 < lambdaStar N ζ (J₁ - 1) := by
    rw [lambdaStar_def, show J₁ - 1 + 1 / 2 = (m : ℝ) by dsimp [J₁]; ring]
    exact Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1
      (tan_pos_Ioo (mul_pos (div_pos Real.pi_pos hNpos) hm0)
        (by rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos, hmN])))
  have hup_le : upperBound N ζ J₁ ≤ Real.pi / 2 := by
    rw [upperBound_def]; split_ifs
    · exact (lambdaStar_lt_pi_div_two N ζ J₁).le
    · exact le_rfl
  exact ⟨⟨hspec.1.1, lt_trans hspec.1.2 hmu0_up⟩,
    ⟨lt_trans hlo_pos hspec.1.1, lt_of_lt_of_le (lt_trans hspec.1.2 hmu0_up) hup_le⟩⟩

/-- Any root of `mu2TanDen N ζ` in $(\lambda_1^{*(J_1 - 1)}, \mathrm{upperBound})$ equals
`singularK N ζ J₁`. -/
theorem singularK_eq_of_mem {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {K : ℝ}
    (hKmem : K ∈ Set.Ioo (lambdaStar N ζ ((m : ℝ) + 1 / 2 - 1))
      (upperBound N ζ ((m : ℝ) + 1 / 2))) (hKzero : mu2TanDen N ζ K = 0) :
    K = singularK N ζ ((m : ℝ) + 1 / 2) := by
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hK_lt_mu0 : K < Real.arctan (Real.tanh (ζ / 2) *
      Real.tan (Real.pi * ((m : ℝ) + 1 / 2) / N)) := by
    by_contra hge; push Not at hge
    have hpos := mu2TanDen_sign_on_mid_to_upper hNpos_nat hζ (by omega) hmN hge hKmem.2
    rw [hKzero, mul_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨_, _, huniq⟩ := existsUnique_singularK hN hζ hm hmN
  exact (huniq K ⟨⟨hKmem.1, hK_lt_mu0⟩, hKzero⟩).trans
    (huniq _ (singularK_spec hN hζ hm hmN)).symm

/-- On $(\lambda_1^{*(J_1 - 1)}, K^{J_1})$, `(-1)^m * mu2TanDen N ζ` is strictly negative. -/
lemma mu2TanDen_sign_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (lambdaStar N ζ ((m : ℝ) + 1 / 2 - 1))
      (singularK N ζ ((m : ℝ) + 1 / 2))) :
    (-1 : ℝ) ^ m * mu2TanDen N ζ μ < 0 := by
  obtain ⟨K, hKmem, hKzero, hleft, _⟩ := singularK_interval_props hN hζ hm hmN
  obtain ⟨_, _, huniq⟩ := existsUnique_singularK hN hζ hm hmN
  have hKeq : K = singularK N ζ ((m : ℝ) + 1 / 2) :=
    (huniq K ⟨hKmem, hKzero⟩).trans (huniq _ (singularK_spec hN hζ hm hmN)).symm
  rw [← hKeq] at hμ
  exact hleft μ hμ

/-- On $(K^{J_1}, \mathrm{upperBound}(N, \zeta, J_1))$, `(-1)^m * mu2TanDen N ζ` is positive. -/
lemma mu2TanDen_sign_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2)) (upperBound N ζ ((m : ℝ) + 1 / 2))) :
    0 < (-1 : ℝ) ^ m * mu2TanDen N ζ μ := by
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  set J₁ := (m : ℝ) + 1 / 2
  set mu0 := Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))
  by_cases hmid : mu0 ≤ μ
  · exact mu2TanDen_sign_on_mid_to_upper hNpos_nat hζ hm hmN hmid hμ.2
  · push Not at hmid
    rcases eq_or_lt_of_le hm with rfl | hm1
    · have hlo : 0 < μ := by
        have h1 := hμ.1
        dsimp [J₁] at h1; rw [Int.cast_zero, zero_add, singularK_one_half hN hζ] at h1
        exact h1
      have hhi : μ < Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * (1 / 2) / N)) := by
        dsimp [mu0, J₁] at hmid; rwa [Int.cast_zero, zero_add] at hmid
      simpa using mu2TanDen_zero_to_mid_pos hN hζ hlo hhi
    · obtain ⟨K, hKmem, hKzero, _, hright⟩ := singularK_interval_props hN hζ hm1 hmN
      obtain ⟨_, _, huniq⟩ := existsUnique_singularK hN hζ hm1 hmN
      have hKeq : singularK N ζ J₁ = K :=
        (huniq _ (singularK_spec hN hζ hm1 hmN)).trans (huniq K ⟨hKmem, hKzero⟩).symm
      rw [hKeq] at hμ
      exact hright μ ⟨hμ.1, hmid⟩

/-- Between consecutive singular points $K^{J_1}$ and $K^{J_1 + 1}$ (or $\pi/2$ at the top
quantum number $J_1 = (N-1)/2$), `mu2TanDen N ζ` never vanishes and has constant sign `(-1)^m`. -/
theorem mu2TanDen_ne_zero_on_Ioo {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) :
    0 < (-1 : ℝ) ^ m * mu2TanDen N ζ μ ∧ mu2TanDen N ζ μ ≠ 0 := by
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  set J₁ := (m : ℝ) + 1 / 2
  suffices hpos : 0 < (-1 : ℝ) ^ m * mu2TanDen N ζ μ from
    ⟨hpos, fun h0 ↦ by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos⟩
  split_ifs at hμ with htop
  · have hm1N : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by
      rcases hNeven with ⟨r, rfl⟩
      have hm_lt : m + 1 < r := by
        have : (m : ℝ) + 1 < (r : ℝ) := by push_cast at htop; linarith
        exact_mod_cast this
      have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
      push_cast; linarith
    have hup : upperBound N ζ J₁ = lambdaStar N ζ J₁ := by
      rw [upperBound_def]; exact ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [J₁]; linarith) h)
    rcases lt_trichotomy μ (lambdaStar N ζ J₁) with hlt | rfl | hgt
    · exact mu2TanDen_sign_right hN hζ hm hmN ⟨hμ.1, by rwa [hup]⟩
    · have hNpos : (0 : ℝ) < N := by positivity
      have hm_pos : 0 < (m : ℝ) + 1 := by exact_mod_cast (by omega : 0 < m + 1)
      have hθ : 0 < Real.pi / N * ((m : ℝ) + 1) ∧ Real.pi / N * ((m : ℝ) + 1) < Real.pi / 2 :=
        ⟨mul_pos (div_pos Real.pi_pos hNpos) hm_pos,
          by rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos]⟩
      have hJ_eq : J₁ + 1 / 2 = (m : ℝ) + 1 := by dsimp [J₁]; ring
      have hA : phaseA N ζ (lambdaStar N ζ J₁) = Real.pi * ((m + 1 : ℤ) : ℝ) := by
        have h := phaseA_lambdaStar hNpos_nat hζ
          (by rw [hJ_eq]; linarith [Real.pi_pos, hθ.1]) (by rw [hJ_eq]; exact hθ.2) (J₁ := J₁)
        push_cast; rwa [hJ_eq] at h
      have htan_pos : 0 < Real.tan (lambdaStar N ζ J₁) := by
        rw [lambdaStar_def, hJ_eq]
        exact tan_pos_Ioo (Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1
          (tan_pos_Ioo hθ.1 hθ.2))) (Real.arctan_lt_pi_div_two _)
      rw [mu2TanDen_def, hA, mul_comm Real.pi _, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 : ℤ) = -1 := by
        rw [← zpow_add₀ (by norm_num), show m + (m + 1) = 2 * m + 1 by ring,
          zpow_add₀ (by norm_num), zpow_mul]
        norm_num
      have hEq : (-1 : ℝ) ^ m * (0 - Real.tan (lambdaStar N ζ J₁) * Real.tanh ζ *
          (-1 : ℝ) ^ (m + 1 : ℤ)) = Real.tan (lambdaStar N ζ J₁) * Real.tanh ζ := by
        calc (-1 : ℝ) ^ m * (0 - Real.tan (lambdaStar N ζ J₁) * Real.tanh ζ *
              (-1 : ℝ) ^ (m + 1 : ℤ))
            = -(((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 : ℤ)) *
                (Real.tan (lambdaStar N ζ J₁) * Real.tanh ζ)) := by ring
          _ = Real.tan (lambdaStar N ζ J₁) * Real.tanh ζ := by rw [hsq]; ring
      rw [hEq]
      exact mul_pos htan_pos (tanh_mem_Ioo hζ).1
    · have hJeq : ((m + 1 : ℤ) : ℝ) + 1 / 2 - 1 = J₁ := by push_cast; dsimp [J₁]; ring
      have hJeq2 : ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 := by push_cast; ring
      have hleft := mu2TanDen_sign_left hN hζ (by omega) hm1N
        ⟨by rwa [hJeq], by rw [hJeq2]; exact hμ.2⟩
      have hEq : (-1 : ℝ) ^ (m + 1 : ℤ) * mu2TanDen N ζ μ =
          -((-1 : ℝ) ^ m * mu2TanDen N ζ μ) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
      linarith
  · have hup : upperBound N ζ J₁ = Real.pi / 2 := by
      rw [upperBound_def]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (by dsimp [J₁] at h; linarith) htop)
    exact mu2TanDen_sign_right hN hζ hm hmN ⟨hμ.1, by rw [hup]; exact hμ.2⟩

/-- Each inter-singular open interval $(K^{J_1}, K^{J_1 + 1})$ (or $(K^{(N-1)/2}, \pi/2)$) is
contained in $(-\pi/2, \pi/2)$. -/
lemma singularK_interval_Ioo_subset {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) ⊆
      Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  intro μ hμ
  have hlo : 0 ≤ singularK N ζ ((m : ℝ) + 1 / 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · rw [Int.cast_zero, zero_add, singularK_one_half hN hζ]
    · exact (singularK_mem_Ioo hN hζ hm1 hmN).2.1.le
  have hhi : (if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) ≤ Real.pi / 2 := by
    split_ifs with htop
    · rcases hNeven with ⟨r, rfl⟩
      have hm1N : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by
        have hm_lt : m + 1 < r := by
          have : (m : ℝ) + 1 < (r : ℝ) := by push_cast at htop; linarith
          exact_mod_cast this
        have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
        push_cast; linarith
      have hspec := (singularK_mem_Ioo hN hζ (by omega : 1 ≤ m + 1) hm1N).2.2.le
      rwa [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring] at hspec
    · exact le_rfl
  exact ⟨by linarith [Real.pi_pos, hμ.1], lt_of_lt_of_le hμ.2 hhi⟩

/-- Strict interlacing $K^{J_1} < \lambda_1^{*J_1} < K^{J_1 + 1}$ for even $N \ge 2$ and
$0 \le m$ with $m + 1 < N / 2$. -/
lemma singularK_lt_lambdaStar_lt_singularK {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    singularK N ζ ((m : ℝ) + 1 / 2) < lambdaStar N ζ ((m : ℝ) + 1 / 2) ∧
      lambdaStar N ζ ((m : ℝ) + 1 / 2) < singularK N ζ ((m : ℝ) + 3 / 2) := by
  have hmN' : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by linarith
  have hm1N : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by
    rcases hNeven with ⟨r, rfl⟩
    have hm_lt : m + 1 < r := by
      have : (m : ℝ) + 1 < (r : ℝ) := by push_cast at hmN; linarith
      exact_mod_cast this
    have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
    push_cast; linarith
  have hleft : singularK N ζ ((m : ℝ) + 1 / 2) < lambdaStar N ζ ((m : ℝ) + 1 / 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · rw [Int.cast_zero, zero_add, singularK_one_half hN hζ, lambdaStar_def]
      have hNpos : (0 : ℝ) < N := by positivity
      have hθ_lo : 0 < Real.pi / N * (1 / 2 + 1 / 2 : ℝ) := by positivity
      have hθ_hi : Real.pi / N * (1 / 2 + 1 / 2 : ℝ) < Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]
        simp only [Int.cast_zero, zero_add] at hmN
        nlinarith [Real.pi_pos]
      exact Real.arctan_pos.mpr
        (mul_pos (tanh_half_mem_Ioo hζ).1 (tan_pos_Ioo hθ_lo hθ_hi))
    · have hmem := (singularK_mem_Ioo hN hζ hm1 hmN').1.2
      rw [upperBound_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : (m : ℝ) + 1 / 2 + 1 / 2 < _) h)] at hmem
      exact hmem
  have hright : lambdaStar N ζ ((m : ℝ) + 1 / 2) < singularK N ζ ((m : ℝ) + 3 / 2) := by
    have hK1 := (singularK_spec hN hζ (by omega : 1 ≤ m + 1) hm1N).1.1
    rwa [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring,
      show (m : ℝ) + 3 / 2 - 1 = (m : ℝ) + 1 / 2 by ring] at hK1
  exact ⟨hleft, hright⟩

end Papers.arxiv_2409_05362
