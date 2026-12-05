module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.BirkhoffSectorBridge
public import Papers.arxiv_2402_05697.EigenvalueAsymptotics
public import Papers.arxiv_2402_05697.SpectralMappings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville

/-!
# Eigenfunction Proportionality and Branch Derivative Asymptotics

This module establishes the exact proportionality between the canonical solutions $\varphi$ and
$\psi$ at any eigenvalue $\Delta(\lambda) = 0$, together with the leading-order asymptotics of
$\Delta'(\lambda_{k1})$, $\Delta'(\lambda_{k2})$, $\Delta_0(\lambda_{k1})$, and
$\varphi(T, \lambda_{k2})$ along the two spectral branches of V. A. Yurko, *"Global Solution of
the Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `phi_eq_phiRight_T_mul_psi`, `charDeltaZero_mul_phiRight_T`,
  `phiRight_T_ne_zero_of_charDelta_eq_zero`, `charDeltaZero_eq_inv_phiRight_T`:
  at any eigenvalue $\Delta(\lambda) = 0$, $\varphi(x, \lambda) = \varphi(T, \lambda)\psi(x,
  \lambda)$
  on $[0, T]$ and $\varphi(T, \lambda)\Delta_0(\lambda) = 1$.
* `deriv_charDelta_branch1_asymptotics`, `deriv_charDelta_branch2_asymptotics`:
  Cauchy-integral asymptotics of $\Delta'(\lambda_{k1})$ and $\Delta'(\lambda_{k2})$.
* `charDeltaZero_branch1_asymptotics`, `phiRight_T_branch2_asymptotics`:
  leading asymptotics of $\Delta_0(\lambda_{k1})$ and $\varphi(T, \lambda_{k2})$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 251–266
  (Eqs. (2.9)–(2.10)).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Eigenfunction Proportionality and `φ(T, λ) · Δ₀(λ) = 1` at Eigenvalues -/

private lemma isIntervalODESol_const_mul_local (α : ℂ) {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' : ℝ → ℂ} (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol q a lam c d (fun x ↦ α * y x) (fun x ↦ α * y' x) := by
  refine ⟨continuousOn_const.mul hy.1, continuousOn_const.mul hy.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).const_mul α, fun x hx ↦ ?_⟩
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (α * y t)) =
      fun t ↦ α * ((q t - lam * a ^ 2) * y t) := by ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, ← hy.2.2.2 x hx]; ring

/-- At any eigenvalue `L.charDelta lam = 0`, the canonical solutions satisfy
`φ(x, λ) = φ(T, λ) · ψ(x, λ)` and `φ'(x, λ) = φ(T, λ) · ψ'(x, λ)` on both `[0, b]` and `[b, T]`. -/
theorem phi_eq_phiRight_T_mul_psi (L : JumpSturmLiouville) {lam : ℂ} (hΔ : L.charDelta lam = 0) :
    (∀ x ∈ Icc 0 L.b,
      L.phiLeft lam x = L.phiRight lam L.T * L.psiLeft lam x ∧
      L.phiDerivLeft lam x = L.phiRight lam L.T * L.psiDerivLeft lam x) ∧
    (∀ x ∈ Icc L.b L.T,
      L.phiRight lam x = L.phiRight lam L.T * L.psiRight lam x ∧
      L.phiDerivRight lam x = L.phiRight lam L.T * L.psiDerivRight lam x) := by
  set c : ℂ := L.phiRight lam L.T
  have hphi'T : L.phiDerivRight lam L.T = c * L.psiDerivRight lam L.T := by
    have hV := L.charDelta_eq_neg_boundaryV lam
    rw [hΔ, L.boundaryV_apply] at hV
    have hsum : L.phiDerivRight lam L.T + L.H * c = 0 := neg_eq_zero.mp hV.symm
    rw [L.psiDerivRight_T]
    linear_combination hsum
  have hphiT : L.phiRight lam L.T = c * L.psiRight lam L.T := by
    rw [L.psiRight_T, mul_one]
  have hright : ∀ x ∈ Icc L.b L.T,
      L.phiRight lam x = c * L.psiRight lam x ∧
      L.phiDerivRight lam x = c * L.psiDerivRight lam x :=
    intervalODESol_unique_backward L.hb_lt.le L.hq_int_right
      (L.phi_isJumpODESol lam).2.1
      (isIntervalODESol_const_mul_local c (L.psi_isJumpODESol lam).2.1)
      hphiT hphi'T
  obtain ⟨hb_val, hb_der⟩ := hright L.b (left_mem_Icc.mpr L.hb_lt.le)
  have hphi_b : L.phiLeft lam L.b = c * L.psiLeft lam L.b := by
    have h1 := (L.phi_isJumpODESol lam).2.2.1
    have h2 := (L.psi_isJumpODESol lam).2.2.1
    rw [h1, h2] at hb_val
    exact mul_left_cancel₀ L.hd₁_ne (by linear_combination hb_val)
  have hphi'_b : L.phiDerivLeft lam L.b = c * L.psiDerivLeft lam L.b := by
    have h1 := (L.phi_isJumpODESol lam).2.2.2
    have h2 := (L.psi_isJumpODESol lam).2.2.2
    rw [h1, h2, hphi_b] at hb_der
    have hdiv : L.phiDerivLeft lam L.b * L.d₁⁻¹ = (c * L.psiDerivLeft lam L.b) * L.d₁⁻¹ := by
      simp only [← div_eq_mul_inv]
      linear_combination hb_der
    exact mul_right_cancel₀ (inv_ne_zero L.hd₁_ne) hdiv
  have hleft : ∀ x ∈ Icc 0 L.b,
      L.phiLeft lam x = c * L.psiLeft lam x ∧
      L.phiDerivLeft lam x = c * L.psiDerivLeft lam x :=
    intervalODESol_unique_backward L.hb_pos.le L.hq_int_left
      (L.phi_isJumpODESol lam).1
      (isIntervalODESol_const_mul_local c (L.psi_isJumpODESol lam).1)
      hphi_b hphi'_b
  exact ⟨hleft, hright⟩

/-- Exact reciprocal identity at any eigenvalue `L.charDelta lam = 0`:
`φ(T, λ) · Δ₀(λ) = 1`. -/
theorem charDeltaZero_mul_phiRight_T (L : JumpSturmLiouville) {lam : ℂ}
    (hΔ : L.charDelta lam = 0) :
    L.phiRight lam L.T * L.charDeltaZero lam = 1 := by
  have h0 := ((phi_eq_phiRight_T_mul_psi L hΔ).1 0 (left_mem_Icc.mpr L.hb_pos.le)).1
  rw [L.phiLeft_zero, ← L.charDeltaZero_def] at h0
  exact h0.symm

/-- At any eigenvalue `L.charDelta lam = 0`, `φ(T, λ) ≠ 0`. -/
theorem phiRight_T_ne_zero_of_charDelta_eq_zero (L : JumpSturmLiouville) {lam : ℂ}
    (hΔ : L.charDelta lam = 0) :
    L.phiRight lam L.T ≠ 0 :=
  left_ne_zero_of_mul_eq_one (charDeltaZero_mul_phiRight_T L hΔ)

/-- At any eigenvalue `L.charDelta lam = 0`, `Δ₀(λ) = φ(T, λ)⁻¹`. -/
theorem charDeltaZero_eq_inv_phiRight_T (L : JumpSturmLiouville) {lam : ℂ}
    (hΔ : L.charDelta lam = 0) :
    L.charDeltaZero lam = (L.phiRight lam L.T)⁻¹ :=
  eq_inv_of_mul_eq_one_right (charDeltaZero_mul_phiRight_T L hΔ)

/-! ### Part 2: General Cauchy-Derivative and Ray-Evaluation Helpers -/

/-- General Cauchy-integral derivative asymptotics for `deriv L.charDelta ((ρ_seq k)^2)` along
either spectral branch. -/
private lemma deriv_charDelta_ray_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L)
    (a_dom a_sub ω_lead A : ℂ) (l_dom l_sub : ℝ)
    (ha_sub : a_sub ≠ 0) (hl_dom : 0 < l_dom) (hl_sub : 0 < l_sub)
    (hω : ω_lead ≠ 0) (hA : A ≠ 0)
    (hLead : ∀ z : ℂ, charDeltaLead L z =
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub) *
        ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
         (Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom)) *
           (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)))
    (hExpNorm : ∀ z : ℂ, ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖ =
      ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)
    (c_seq ρ_seq : ℕ → ℂ)
    (hc_exp : ∀ k, Complex.exp (-2 * Complex.I * a_sub * (l_sub : ℂ) * c_seq k) = A)
    {M_sub0 c_dom0 s_lo : ℝ} (hM_sub0 : 0 ≤ M_sub0) (hc_dom0 : 0 < c_dom0) (hs_lo : 0 < s_lo)
    {k₁ : ℕ}
    (hc_im_sub : ∀ k, |(c_seq k * a_sub).im| ≤ M_sub0)
    (hc_im_dom : ∀ k ≥ k₁, c_dom0 * ‖c_seq k‖ ≤ (c_seq k * a_dom).im)
    (hc_norm : ∀ k ≥ k₁, s_lo * (k : ℝ) ≤ ‖c_seq k‖)
    {k_rho : ℕ} {C_ρ : ℝ} (hC_ρ : 0 ≤ C_ρ)
    (hρ_spec : ∀ k ≥ k_rho,
      L.charDelta ((ρ_seq k) ^ 2) = 0 ∧ ‖ρ_seq k - c_seq k‖ ≤ C_ρ / (k : ℝ)) :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let leadDeriv : ℂ :=
        (-(ω_lead * a_sub * (l_sub : ℂ) * A) / 4) *
          Complex.exp (-Complex.I * ρ_seq k * a_dom * (l_dom : ℂ)) *
          Complex.exp (Complex.I * ρ_seq k * a_sub * (l_sub : ℂ))
      ‖deriv L.charDelta ((ρ_seq k) ^ 2) / leadDeriv - 1‖ ≤ C / (k : ℝ) := by
  obtain ⟨ρ₀_as, hρ₀_as, C_as, hC_as, hΔ_as⟩ := charDelta_asymptotics L F
  set r : ℝ := min (branchBallRadius a_sub l_sub / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos (branchBallRadius_pos ha_sub hl_sub)) zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right _ _
  set M_sub : ℝ := (M_sub0 + 2 * ‖a_sub‖) * l_sub
  have hM_sub : 0 ≤ M_sub := by positivity
  set c_dom : ℝ := c_dom0 / 4
  have hc_dom : 0 < c_dom := by positivity
  set M_exp : ℝ := Real.exp M_sub
  set K_pert : ℝ :=
    ((2 * c_dom * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1)) + 4 * C_as * M_exp ^ 2 / ‖ω_lead‖
  have hK_pert : 0 ≤ K_pert := by positivity
  set α : ℂ := -2 * Complex.I * a_sub * (l_sub : ℂ)
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
      ha_sub) (Complex.ofReal_ne_zero.mpr hl_sub.ne')
  have hαA_ne : α * A ≠ 0 := mul_ne_zero hα_ne hA
  have hαA_pos : 0 < ‖α * A‖ := norm_pos_iff.mpr hαA_ne
  set C_g : ℝ := 2 * K_pert / (s_lo * r)
  set C_exp : ℝ := 2 * ‖α‖ * C_ρ
  set C_out : ℝ := C_g / ‖α * A‖ + C_exp
  have hC_out : 0 ≤ C_out := by positivity
  set R_thresh : ℝ := max (2 * ρ₀_as) (max (4 * (2 * ‖a_dom‖ + c_dom0 * 2) / c_dom0) 8)
  set k₀ : ℕ := max (max k₁ k_rho)
    (max (Nat.ceil (R_thresh / s_lo) + 1)
      (max (Nat.ceil (C_ρ / r) + 1) (Nat.ceil (C_ρ * (‖α‖ + 1)) + 1)))
  refine ⟨k₀, C_out, hC_out, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk_rho : k_rho ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk_R : R_thresh / s_lo < (k : ℝ) := by
    have hnat : Nat.ceil (R_thresh / s_lo) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have hcast : ((Nat.ceil (R_thresh / s_lo) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (R_thresh / s_lo)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnat : 1 ≤ k :=
      le_trans (Nat.le_add_left 1 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    exact_mod_cast hnat
  have hk_Cρ_r : C_ρ / r ≤ (k : ℝ) := by
    have hnat : Nat.ceil (C_ρ / r) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil (C_ρ / r) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C_ρ / r)]
  have hk_Cρ_α : C_ρ * (‖α‖ + 1) ≤ (k : ℝ) := by
    have hnat : Nat.ceil (C_ρ * (‖α‖ + 1)) + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil (C_ρ * (‖α‖ + 1)) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C_ρ * (‖α‖ + 1))]
  obtain ⟨hΔ_k, hρ_dist⟩ := hρ_spec k hk_rho
  have hρ_le_r : ‖ρ_seq k - c_seq k‖ ≤ r := by
    calc
      ‖ρ_seq k - c_seq k‖ ≤ C_ρ / (k : ℝ) := hρ_dist
      _ ≤ r := (div_le_iff₀ hk_pos).mpr ((div_le_iff₀ hr_pos).mp hk_Cρ_r |>.trans_eq (mul_comm _ _))
  have hc_ge_R : R_thresh ≤ ‖c_seq k‖ := by
    have h1 : R_thresh ≤ s_lo * (k : ℝ) :=
      ((div_lt_iff₀ hs_lo).mp hk_R).le.trans_eq (mul_comm _ _)
    exact h1.trans (hc_norm k hk₁)
  have hR_ge_8 : 8 ≤ R_thresh := le_trans (le_max_right _ _) (le_max_right _ _)
  let denom : ℂ → ℂ := fun z ↦
    (-Complex.I * z / 4) * ω_lead *
      Complex.exp (-Complex.I * z * a_dom * (l_dom : ℂ)) *
      Complex.exp (Complex.I * z * a_sub * (l_sub : ℂ))
  let g : ℂ → ℂ := fun z ↦
    L.charDelta (z ^ 2) / denom z - (Complex.exp (α * z) - A)
  have hball_props : ∀ z ∈ closedBall (ρ_seq k) r,
      ‖z - c_seq k‖ ≤ 2 ∧
      (s_lo / 2) * (k : ℝ) ≤ ‖z‖ ∧
      ρ₀_as ≤ ‖z‖ ∧
      denom z ≠ 0 ∧
      ‖g z‖ ≤ (2 * K_pert / s_lo) / (k : ℝ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzc : ‖z - c_seq k‖ ≤ 2 := by
      have hid : z - c_seq k = (z - ρ_seq k) + (ρ_seq k - c_seq k) := by ring
      rw [hid]
      calc
        ‖(z - ρ_seq k) + (ρ_seq k - c_seq k)‖ ≤ ‖z - ρ_seq k‖ + ‖ρ_seq k - c_seq k‖ :=
          norm_add_le _ _
        _ ≤ r + r := add_le_add hz hρ_le_r
        _ ≤ 2 := by linarith
    have hz_half_c : ‖c_seq k‖ / 2 ≤ ‖z‖ := by
      have htri := norm_sub_norm_le (c_seq k) (c_seq k - z)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      linarith
    have hz_sk : (s_lo / 2) * (k : ℝ) ≤ ‖z‖ := by
      have := hc_norm k hk₁
      linarith
    have hz_ρ₀ : ρ₀_as ≤ ‖z‖ := by
      have h1 : 2 * ρ₀_as ≤ R_thresh := le_max_left _ _
      linarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_sk
    have hz_le_2c : ‖z‖ ≤ 2 * ‖c_seq k‖ := by
      have htri : ‖z‖ ≤ ‖c_seq k‖ + ‖z - c_seq k‖ := by
        simpa using norm_add_le (c_seq k) (z - c_seq k)
      linarith
    have hz_sub : |(z * a_sub).im| * l_sub ≤ M_sub := by
      have him : |(z * a_sub).im| ≤ M_sub0 + 2 * ‖a_sub‖ := by
        have hdiff : (z * a_sub).im = (c_seq k * a_sub).im + ((z - c_seq k) * a_sub).im := by
          have : z * a_sub = c_seq k * a_sub + (z - c_seq k) * a_sub := by ring
          rw [this, Complex.add_im]
        have h2 : |((z - c_seq k) * a_sub).im| ≤ 2 * ‖a_sub‖ := by
          calc
            |((z - c_seq k) * a_sub).im| ≤ ‖(z - c_seq k) * a_sub‖ := Complex.abs_im_le_norm _
            _ = ‖z - c_seq k‖ * ‖a_sub‖ := norm_mul _ _
            _ ≤ 2 * ‖a_sub‖ := mul_le_mul_of_nonneg_right hzc (norm_nonneg _)
        rw [hdiff]
        exact (abs_add_le _ _).trans (add_le_add (hc_im_sub k) h2)
      exact mul_le_mul_of_nonneg_right him hl_sub.le
    have hz_dom : c_dom * ‖z‖ ≤ (z * a_dom).im := by
      have hdiff : (z * a_dom).im = (c_seq k * a_dom).im + ((z - c_seq k) * a_dom).im := by
        have : z * a_dom = c_seq k * a_dom + (z - c_seq k) * a_dom := by ring
        rw [this, Complex.add_im]
      have h2 : |((z - c_seq k) * a_dom).im| ≤ 2 * ‖a_dom‖ := by
        calc
          |((z - c_seq k) * a_dom).im| ≤ ‖(z - c_seq k) * a_dom‖ := Complex.abs_im_le_norm _
          _ = ‖z - c_seq k‖ * ‖a_dom‖ := norm_mul _ _
          _ ≤ 2 * ‖a_dom‖ := mul_le_mul_of_nonneg_right hzc (norm_nonneg _)
      have hdom_c : c_dom0 * ‖c_seq k‖ ≤ (c_seq k * a_dom).im := hc_im_dom k hk₁
      have hR_dom : 4 * (2 * ‖a_dom‖ + c_dom0 * 2) / c_dom0 ≤ ‖c_seq k‖ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc_ge_R
      have hdom_big : 4 * (2 * ‖a_dom‖ + c_dom0 * 2) ≤ c_dom0 * ‖c_seq k‖ :=
        ((div_le_iff₀ hc_dom0).mp hR_dom).trans_eq (mul_comm _ _)
      have h2_bound : 2 * ‖a_dom‖ ≤ (c_dom0 / 2) * ‖c_seq k‖ := by nlinarith [norm_nonneg a_dom]
      have h1 : (c_dom0 / 2) * ‖c_seq k‖ ≤ (z * a_dom).im := by
        have hneg := neg_abs_le ((z - c_seq k) * a_dom).im
        linarith
      have h2' : c_dom * ‖z‖ ≤ (c_dom0 / 2) * ‖c_seq k‖ := by
        dsimp only [c_dom]; nlinarith
      exact h2'.trans h1
    obtain ⟨hden_ne, hpert⟩ := normalized_charDelta_perturbation_bound L hl_dom hl_sub hω hc_dom
      hM_sub hC_as hLead hExpNorm hz_pos (hΔ_as z hz_ρ₀) hz_dom hz_sub
    refine ⟨hzc, hz_sk, hz_ρ₀, hden_ne, ?_⟩
    have hpert' : ‖g z‖ ≤ K_pert / ‖z‖ := by
      simpa only [g, denom, α, K_pert, M_exp] using hpert
    calc
      ‖g z‖ ≤ K_pert / ‖z‖ := hpert'
      _ ≤ K_pert / ((s_lo / 2) * (k : ℝ)) :=
        div_le_div_of_nonneg_left hK_pert (by positivity) hz_sk
      _ = (2 * K_pert / s_lo) / (k : ℝ) := by field_simp [hs_lo.ne', hk_pos.ne']
  have hg_diff : DifferentiableOn ℂ g (closedBall (ρ_seq k) r) := by
    have hnum : DifferentiableOn ℂ (fun z : ℂ ↦ L.charDelta (z ^ 2)) (closedBall (ρ_seq k) r) :=
      (L.differentiable_charDelta.comp (differentiable_id.pow 2)).differentiableOn
    have hden_d : DifferentiableOn ℂ denom (closedBall (ρ_seq k) r) := by
      have hd : Differentiable ℂ denom := by dsimp only [denom]; fun_prop
      exact hd.differentiableOn
    have hexp_d : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (α * z) - A)
        (closedBall (ρ_seq k) r) := by
      have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (α * z) - A) := by fun_prop
      exact hd.differentiableOn
    exact (hnum.div hden_d (fun z hz ↦ (hball_props z hz).2.2.2.1)).sub hexp_d
  have hg_dc : DiffContOnCl ℂ g (ball (ρ_seq k) r) :=
    ⟨hg_diff.mono ball_subset_closedBall, hg_diff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hderiv_g_le : ‖deriv g (ρ_seq k)‖ ≤ C_g / (k : ℝ) := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hg_dc
      (fun z hz ↦ (hball_props z (sphere_subset_closedBall hz)).2.2.2.2)
    calc
      ‖deriv g (ρ_seq k)‖ ≤ ((2 * K_pert / s_lo) / (k : ℝ)) / r := h1
      _ = C_g / (k : ℝ) := by dsimp only [C_g]; ring
  have hρ_mem : ρ_seq k ∈ closedBall (ρ_seq k) r := mem_closedBall_self hr_pos.le
  have hden_ρ_ne : denom (ρ_seq k) ≠ 0 := (hball_props (ρ_seq k) hρ_mem).2.2.2.1
  have hρ_ne : ρ_seq k ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hball_props (ρ_seq k) hρ_mem).2.1)
  have hderiv_num : HasDerivAt (fun z : ℂ ↦ L.charDelta (z ^ 2))
      (deriv L.charDelta ((ρ_seq k) ^ 2) * (2 * ρ_seq k)) (ρ_seq k) := by
    have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ρ_seq k) (ρ_seq k) := by
      simpa using hasDerivAt_pow 2 (ρ_seq k)
    exact (L.differentiable_charDelta.differentiableAt.hasDerivAt).comp (ρ_seq k) hsq
  have hden_diff : DifferentiableAt ℂ denom (ρ_seq k) := by
    have hd : Differentiable ℂ denom := by dsimp only [denom]; fun_prop
    exact hd.differentiableAt
  have hderiv_quot : HasDerivAt (fun z : ℂ ↦ L.charDelta (z ^ 2) / denom z)
      (deriv L.charDelta ((ρ_seq k) ^ 2) * (2 * ρ_seq k) / denom (ρ_seq k)) (ρ_seq k) := by
    have hq := hderiv_num.div hden_diff.hasDerivAt hden_ρ_ne
    refine hq.congr_deriv ?_
    rw [hΔ_k, zero_mul, sub_zero]
    field_simp [hden_ρ_ne]
  have hderiv_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (α * z) - A)
      (α * Complex.exp (α * ρ_seq k)) (ρ_seq k) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ α * z) α (ρ_seq k) := by
      simpa using (hasDerivAt_id (ρ_seq k)).const_mul α
    have h2 := (Complex.hasDerivAt_exp (α * ρ_seq k)).comp (ρ_seq k) h1
    simpa [mul_comm] using h2.sub_const A
  have hderiv_g_eq : deriv g (ρ_seq k) =
      deriv L.charDelta ((ρ_seq k) ^ 2) * (2 * ρ_seq k) / denom (ρ_seq k) -
        α * Complex.exp (α * ρ_seq k) :=
    (hderiv_quot.sub hderiv_exp).deriv
  have hexp_diff : ‖Complex.exp (α * ρ_seq k) / A - 1‖ ≤ C_exp / (k : ℝ) := by
    have hratio : Complex.exp (α * ρ_seq k) / A = Complex.exp (α * (ρ_seq k - c_seq k)) := by
      rw [← hc_exp k, ← Complex.exp_sub]
      congr 1; dsimp only [α]; ring
    rw [hratio]
    have harg_le1 : ‖α * (ρ_seq k - c_seq k)‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖α‖ * C_ρ ≤ (k : ℝ) := by nlinarith
      calc
        ‖α‖ * ‖ρ_seq k - c_seq k‖ ≤ ‖α‖ * (C_ρ / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hρ_dist (norm_nonneg _)
        _ = (‖α‖ * C_ρ) / (k : ℝ) := by ring
        _ ≤ 1 := (div_le_one hk_pos).mpr h1
    calc
      ‖Complex.exp (α * (ρ_seq k - c_seq k)) - 1‖
          ≤ 2 * ‖α * (ρ_seq k - c_seq k)‖ := Complex.norm_exp_sub_one_le harg_le1
      _ = 2 * ‖α‖ * ‖ρ_seq k - c_seq k‖ := by rw [norm_mul]; ring
      _ ≤ 2 * ‖α‖ * (C_ρ / (k : ℝ)) := by gcongr
      _ = C_exp / (k : ℝ) := by dsimp only [C_exp]; ring
  intro leadDeriv
  have hlead_eq : leadDeriv = (denom (ρ_seq k) / (2 * ρ_seq k)) * (α * A) := by
    dsimp only [leadDeriv, denom, α]
    have hcoeff : (-Complex.I * ρ_seq k / 4) / (2 * ρ_seq k) * (-2 * Complex.I) = -(1 / 4 : ℂ) := by
      have h1 : (-Complex.I * ρ_seq k / 4) / (2 * ρ_seq k) * (-2 * Complex.I) =
          (Complex.I * Complex.I) / 4 := by
        field_simp [hρ_ne]
      rw [h1, Complex.I_mul_I]
      ring
    calc
      -(ω_lead * a_sub * (l_sub : ℂ) * A) / 4 *
          Complex.exp (-Complex.I * ρ_seq k * a_dom * (l_dom : ℂ)) *
          Complex.exp (Complex.I * ρ_seq k * a_sub * (l_sub : ℂ))
          = (-(1 / 4 : ℂ)) * (ω_lead * a_sub * (l_sub : ℂ) * A *
              Complex.exp (-Complex.I * ρ_seq k * a_dom * (l_dom : ℂ)) *
              Complex.exp (Complex.I * ρ_seq k * a_sub * (l_sub : ℂ))) := by ring
      _ = ((-Complex.I * ρ_seq k / 4) / (2 * ρ_seq k) * (-2 * Complex.I)) *
            (ω_lead * a_sub * (l_sub : ℂ) * A *
              Complex.exp (-Complex.I * ρ_seq k * a_dom * (l_dom : ℂ)) *
              Complex.exp (Complex.I * ρ_seq k * a_sub * (l_sub : ℂ))) := by rw [hcoeff]
      _ = _ := by ring
  have hid : deriv L.charDelta ((ρ_seq k) ^ 2) / leadDeriv - 1 =
      deriv g (ρ_seq k) / (α * A) + (Complex.exp (α * ρ_seq k) / A - 1) := by
    rw [hderiv_g_eq, hlead_eq]
    field_simp [hden_ρ_ne, hρ_ne, hα_ne, hA]
    ring
  rw [hid]
  calc
    ‖deriv g (ρ_seq k) / (α * A) + (Complex.exp (α * ρ_seq k) / A - 1)‖
        ≤ ‖deriv g (ρ_seq k)‖ / ‖α * A‖ + ‖Complex.exp (α * ρ_seq k) / A - 1‖ := by
          rw [← norm_div]; exact norm_add_le _ _
    _ ≤ (C_g / (k : ℝ)) / ‖α * A‖ + C_exp / (k : ℝ) :=
          add_le_add (div_le_div_of_nonneg_right hderiv_g_le hαA_pos.le) hexp_diff
    _ = C_out / (k : ℝ) := by dsimp only [C_out]; ring

/-- Shared leading-value evaluation helper for `Δ₀(λ_{k1})` (`s = -1`) and `φ(T, λ_{k2})`
(`s = +1`) along either spectral branch. -/
private lemma eval_ray_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (a_dom a_sub s : ℂ) (l_dom l_sub : ℝ) (f : ℂ → ℂ) (c_seq ρ_seq : ℕ → ℂ)
    (ha_sub : a_sub ≠ 0) (hl_dom : 0 < l_dom) (_hl_sub : 0 < l_sub)
    (hs : s = 1 ∨ s = -1)
    (hc_exp : ∀ k, Complex.exp (-2 * Complex.I * a_sub * (l_sub : ℂ) * c_seq k) =
      s * L.omegaMinusL / L.omegaPlusL)
    {ρ₀_f C_f : ℝ} (hρ₀_f : 1 ≤ ρ₀_f) (hC_f : 0 ≤ C_f)
    (hf_as : ∀ ρ : ℂ, ρ₀_f ≤ ‖ρ‖ →
      ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C_f / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C_f / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C_f / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C_f / ‖ρ‖ ∧
        f ρ = (4 * a_sub)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * a_dom * (l_dom : ℂ)) * (1 + ε₁₁) +
            s * L.omegaMinusL * Complex.exp (-Complex.I * ρ * a_dom * (l_dom : ℂ)) * (1 + ε₁₂)) *
              Complex.exp (Complex.I * ρ * a_sub * (l_sub : ℂ)) +
           (s * L.omegaMinusL * Complex.exp (Complex.I * ρ * a_dom * (l_dom : ℂ)) * (1 + ε₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * a_dom * (l_dom : ℂ)) * (1 + ε₂₂)) *
              Complex.exp (-Complex.I * ρ * a_sub * (l_sub : ℂ))))
    {s_lo μ_half : ℝ} (hs_lo : 0 < s_lo) (hμ_pos : 0 < μ_half)
    {k₁ k_rho : ℕ} {C_ρ : ℝ} (hC_ρ : 0 ≤ C_ρ)
    (hc_norm : ∀ k ≥ k₁, s_lo * (k : ℝ) ≤ ‖c_seq k‖)
    (hc_im_dom : ∀ k ≥ k₁, μ_half * (k : ℝ) ≤ (c_seq k * a_dom).im)
    (hρ_dist_all : ∀ k ≥ k_rho, ‖ρ_seq k - c_seq k‖ ≤ C_ρ / (k : ℝ)) :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        (s * L.omegaMinusL / (2 * a_sub)) *
          Complex.exp (-Complex.I * ρ_seq k * a_dom * (l_dom : ℂ)) *
          Complex.exp (Complex.I * ρ_seq k * a_sub * (l_sub : ℂ))
      ‖f (ρ_seq k) / lead - 1‖ ≤ C / (k : ℝ) := by
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have hs_norm : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set α : ℂ := -2 * Complex.I * a_sub * (l_sub : ℂ)
  set C_e : ℝ := 2 * ‖α‖ * C_ρ
  have hC_e : 0 ≤ C_e := by positivity
  set R_cut : ℝ := max (2 * ρ₀_f) (max (2 * C_ρ) 2)
  set k₀ : ℕ := max (max k₁ k_rho)
    (max (Nat.ceil (R_cut / s_lo) + 1)
      (max (Nat.ceil (C_ρ * (‖α‖ + 1)) + 1)
        (Nat.ceil (2 * C_ρ * ‖a_dom‖ / μ_half) + 1)))
  set A_norm : ℝ := ‖L.omegaMinusL / L.omegaPlusL‖
  set C_out : ℝ :=
    (1 / (2 * ‖L.omegaMinusL‖)) *
      ((‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) +
        ‖L.omegaPlusL‖ * A_norm * C_e +
        (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) / (μ_half * l_dom))
  have hC_out : 0 ≤ C_out := by positivity
  refine ⟨k₀, C_out, hC_out, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk_rho : k_rho ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnat : 1 ≤ k :=
      le_trans (Nat.le_add_left 1 _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    exact_mod_cast hnat
  have hk_R : R_cut / s_lo < (k : ℝ) := by
    have hnat : Nat.ceil (R_cut / s_lo) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have hcast : ((Nat.ceil (R_cut / s_lo) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (R_cut / s_lo)]
  have hk_α : C_ρ * (‖α‖ + 1) ≤ (k : ℝ) := by
    have hnat : Nat.ceil (C_ρ * (‖α‖ + 1)) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil (C_ρ * (‖α‖ + 1)) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C_ρ * (‖α‖ + 1))]
  have hk_im : 2 * C_ρ * ‖a_dom‖ / μ_half ≤ (k : ℝ) := by
    have hnat : Nat.ceil (2 * C_ρ * ‖a_dom‖ / μ_half) + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil (2 * C_ρ * ‖a_dom‖ / μ_half) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hnat
    linarith [Nat.le_ceil (2 * C_ρ * ‖a_dom‖ / μ_half)]
  set ρ := ρ_seq k
  have hρ_dist : ‖ρ - c_seq k‖ ≤ C_ρ / (k : ℝ) := hρ_dist_all k hk_rho
  have hρ_le1 : ‖ρ - c_seq k‖ ≤ 1 := by
    have h1 : C_ρ ≤ (k : ℝ) := by nlinarith [norm_nonneg α]
    exact hρ_dist.trans ((div_le_one hk_pos).mpr h1)
  have hc_ge_R : R_cut ≤ ‖c_seq k‖ := by
    have h1 : R_cut ≤ s_lo * (k : ℝ) :=
      ((div_lt_iff₀ hs_lo).mp hk_R).le.trans_eq (mul_comm _ _)
    exact h1.trans (hc_norm k hk₁)
  have hρ_sk : (s_lo / 2) * (k : ℝ) ≤ ‖ρ‖ := by
    have htri := norm_sub_norm_le (c_seq k) (c_seq k - ρ)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have h2 : 2 ≤ R_cut := le_trans (le_max_right _ _) (le_max_right _ _)
    have := hc_norm k hk₁
    linarith
  have hρ_ge : ρ₀_f ≤ ‖ρ‖ := by
    have htri := norm_sub_norm_le (c_seq k) (c_seq k - ρ)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have h1 : 2 * ρ₀_f ≤ R_cut := le_max_left _ _
    have h2 : 2 ≤ R_cut := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hρ_ge1 : 1 ≤ ‖ρ‖ := le_trans hρ₀_f hρ_ge
  obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, hε₁₁, hε₁₂, hε₂₁, hε₂₂, hf_eq⟩ := hf_as ρ hρ_ge
  have hε_k : ∀ {ε : ℂ}, ‖ε‖ ≤ C_f / ‖ρ‖ → ‖ε‖ ≤ (2 * C_f / s_lo) / (k : ℝ) := by
    intro ε hε
    calc
      ‖ε‖ ≤ C_f / ‖ρ‖ := hε
      _ ≤ C_f / ((s_lo / 2) * (k : ℝ)) :=
        div_le_div_of_nonneg_left hC_f (by positivity) hρ_sk
      _ = (2 * C_f / s_lo) / (k : ℝ) := by field_simp [hs_lo.ne', hk_pos.ne']
  have h1ε : ∀ {ε : ℂ}, ‖ε‖ ≤ C_f / ‖ρ‖ → ‖1 + ε‖ ≤ 1 + C_f :=
    fun hε ↦ norm_one_add_le_of_div hC_f hρ_ge1 hε
  set e_sub := Complex.exp (-2 * Complex.I * ρ * a_sub * (l_sub : ℂ))
  have harg1 : ‖α * (ρ - c_seq k)‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖α‖ * C_ρ ≤ (k : ℝ) := by nlinarith
    calc
      ‖α‖ * ‖ρ - c_seq k‖ ≤ ‖α‖ * (C_ρ / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hρ_dist (norm_nonneg _)
      _ = (‖α‖ * C_ρ) / (k : ℝ) := by ring
      _ ≤ 1 := (div_le_one hk_pos).mpr h1
  have hA_s : ‖s * L.omegaMinusL / L.omegaPlusL‖ = A_norm := by
    rw [mul_div_assoc, norm_mul, hs_norm, one_mul]
  have he_sub_diff : ‖e_sub - s * L.omegaMinusL / L.omegaPlusL‖ ≤ A_norm * C_e / (k : ℝ) := by
    have hfac : e_sub - s * L.omegaMinusL / L.omegaPlusL =
        (s * L.omegaMinusL / L.omegaPlusL) * (Complex.exp (α * (ρ - c_seq k)) - 1) := by
      rw [← hc_exp k, mul_sub, mul_one, ← Complex.exp_add]
      dsimp only [e_sub, α]; congr 2; ring
    rw [hfac, norm_mul, hA_s]
    calc
      A_norm * ‖Complex.exp (α * (ρ - c_seq k)) - 1‖
          ≤ A_norm * (2 * ‖α * (ρ - c_seq k)‖) :=
            mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le harg1) (norm_nonneg _)
      _ = A_norm * (2 * ‖α‖ * ‖ρ - c_seq k‖) := by rw [norm_mul]; ring
      _ ≤ A_norm * (2 * ‖α‖ * (C_ρ / (k : ℝ))) := by gcongr
      _ = A_norm * C_e / (k : ℝ) := by dsimp only [C_e]; ring
  have he_sub_le : ‖e_sub‖ ≤ 3 * A_norm := by
    have h2 : C_e / (k : ℝ) ≤ 2 := by
      dsimp only [C_e]
      have : ‖α‖ * C_ρ ≤ (k : ℝ) := by nlinarith
      rw [div_le_iff₀ hk_pos]; linarith
    have htri : ‖e_sub‖ ≤ ‖e_sub - s * L.omegaMinusL / L.omegaPlusL‖ +
        ‖s * L.omegaMinusL / L.omegaPlusL‖ := by
      simpa using norm_add_le (e_sub - s * L.omegaMinusL / L.omegaPlusL)
        (s * L.omegaMinusL / L.omegaPlusL)
    rw [hA_s] at htri
    have hmul : A_norm * C_e / (k : ℝ) ≤ 2 * A_norm := by
      calc
        A_norm * C_e / (k : ℝ) = A_norm * (C_e / (k : ℝ)) := by ring
        _ ≤ A_norm * 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = 2 * A_norm := by ring
    linarith
  set e_dom := Complex.exp (2 * Complex.I * ρ * a_dom * (l_dom : ℂ))
  have he_dom_le : ‖e_dom‖ ≤ (μ_half * l_dom)⁻¹ / (k : ℝ) := by
    have him_diff : (ρ * a_dom).im = (c_seq k * a_dom).im + ((ρ - c_seq k) * a_dom).im := by
      have : ρ * a_dom = c_seq k * a_dom + (ρ - c_seq k) * a_dom := by ring
      rw [this, Complex.add_im]
    have herr_im : |((ρ - c_seq k) * a_dom).im| ≤ (μ_half / 2) * (k : ℝ) := by
      have h1 : 2 * C_ρ * ‖a_dom‖ ≤ μ_half * (k : ℝ) :=
        ((div_le_iff₀ hμ_pos).mp hk_im).trans_eq (mul_comm _ _)
      have h2 : C_ρ * ‖a_dom‖ / (k : ℝ) ≤ (μ_half / 2) * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          have hnat : 1 ≤ k :=
            le_trans (Nat.le_add_left 1 _)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
          exact_mod_cast hnat
        calc
          C_ρ * ‖a_dom‖ / (k : ℝ) ≤ C_ρ * ‖a_dom‖ := div_le_self (by positivity) hk1
          _ ≤ (μ_half / 2) * (k : ℝ) := by linarith
      calc
        |((ρ - c_seq k) * a_dom).im| ≤ ‖(ρ - c_seq k) * a_dom‖ := Complex.abs_im_le_norm _
        _ = ‖ρ - c_seq k‖ * ‖a_dom‖ := norm_mul _ _
        _ ≤ (C_ρ / (k : ℝ)) * ‖a_dom‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
        _ = C_ρ * ‖a_dom‖ / (k : ℝ) := by ring
        _ ≤ (μ_half / 2) * (k : ℝ) := h2
    have him_ge : (μ_half / 2) * (k : ℝ) ≤ (ρ * a_dom).im := by
      have h0 := hc_im_dom k hk₁
      have hneg := neg_abs_le ((ρ - c_seq k) * a_dom).im
      linarith
    have hre : (2 * Complex.I * ρ * a_dom * (l_dom : ℂ)).re = -(2 * (ρ * a_dom).im * l_dom) := by
      simp [Complex.mul_re]; ring
    rw [Complex.norm_exp, hre, Real.exp_neg]
    have h1 : μ_half * l_dom * (k : ℝ) ≤ 2 * (ρ * a_dom).im * l_dom := by nlinarith
    have h2 : 2 * (ρ * a_dom).im * l_dom ≤ Real.exp (2 * (ρ * a_dom).im * l_dom) := by
      linarith [Real.add_one_le_exp (2 * (ρ * a_dom).im * l_dom)]
    calc
      (Real.exp (2 * (ρ * a_dom).im * l_dom))⁻¹ ≤ (μ_half * l_dom * (k : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (h1.trans h2)
      _ = (μ_half * l_dom)⁻¹ / (k : ℝ) := by rw [mul_inv, div_eq_mul_inv]
  intro lead
  have hEd_ne : Complex.exp (-Complex.I * ρ * a_dom * (l_dom : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hEs_ne : Complex.exp (Complex.I * ρ * a_sub * (l_sub : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hratio_eq : f ρ / lead - 1 =
      (2 * s * L.omegaMinusL)⁻¹ *
        ((s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂) +
          L.omegaPlusL * (e_sub - s * L.omegaMinusL / L.omegaPlusL) +
          e_dom * (L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁))) := by
    rw [hf_eq]
    have hEd_p : Complex.exp (Complex.I * ρ * a_dom * (l_dom : ℂ)) =
        e_dom * Complex.exp (-Complex.I * ρ * a_dom * (l_dom : ℂ)) := by
      dsimp only [e_dom]; rw [← Complex.exp_add]; congr 1; ring
    have hEs_n : Complex.exp (-Complex.I * ρ * a_sub * (l_sub : ℂ)) =
        e_sub * Complex.exp (Complex.I * ρ * a_sub * (l_sub : ℂ)) := by
      dsimp only [e_sub]; rw [← Complex.exp_add]; congr 1; ring
    rw [hEd_p, hEs_n]
    dsimp only [lead]
    field_simp [ha_sub, hwp, hwm, hs_ne, hEd_ne, hEs_ne]
    ring
  rw [hratio_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, hs_norm, mul_one]
  have ht1 : ‖s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂‖ ≤
      (‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) / (k : ℝ) := by
    calc
      ‖s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂‖
          ≤ ‖s * L.omegaMinusL * ε₁₂‖ + ‖L.omegaPlusL * e_sub * ε₂₂‖ := norm_add_le _ _
      _ = ‖L.omegaMinusL‖ * ‖ε₁₂‖ + ‖L.omegaPlusL‖ * ‖e_sub‖ * ‖ε₂₂‖ := by
            simp only [norm_mul, hs_norm, one_mul]
      _ ≤ ‖L.omegaMinusL‖ * ((2 * C_f / s_lo) / (k : ℝ)) +
            ‖L.omegaPlusL‖ * (3 * A_norm) * ((2 * C_f / s_lo) / (k : ℝ)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hε_k hε₁₂) (norm_nonneg _))
              (mul_le_mul (mul_le_mul_of_nonneg_left he_sub_le (norm_nonneg _))
                (hε_k hε₂₂) (norm_nonneg _) (by positivity))
      _ = (‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) / (k : ℝ) := by ring
  have ht2 : ‖L.omegaPlusL * (e_sub - s * L.omegaMinusL / L.omegaPlusL)‖ ≤
      ‖L.omegaPlusL‖ * A_norm * C_e / (k : ℝ) := by
    rw [norm_mul]
    calc
      ‖L.omegaPlusL‖ * ‖e_sub - s * L.omegaMinusL / L.omegaPlusL‖
          ≤ ‖L.omegaPlusL‖ * (A_norm * C_e / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left he_sub_diff (norm_nonneg _)
      _ = ‖L.omegaPlusL‖ * A_norm * C_e / (k : ℝ) := by ring
  have ht3 : ‖e_dom * (L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁))‖ ≤
      (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) / (μ_half * l_dom) / (k : ℝ) := by
    rw [norm_mul]
    have hbr : ‖L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁)‖ ≤
        (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) := by
      calc
        ‖L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁)‖
            ≤ ‖L.omegaPlusL * (1 + ε₁₁)‖ + ‖s * L.omegaMinusL * e_sub * (1 + ε₂₁)‖ :=
              norm_add_le _ _
        _ = ‖L.omegaPlusL‖ * ‖1 + ε₁₁‖ + ‖L.omegaMinusL‖ * ‖e_sub‖ * ‖1 + ε₂₁‖ := by
              simp only [norm_mul, hs_norm, one_mul]
        _ ≤ ‖L.omegaPlusL‖ * (1 + C_f) + ‖L.omegaMinusL‖ * (3 * A_norm) * (1 + C_f) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (h1ε hε₁₁) (norm_nonneg _))
                (mul_le_mul (mul_le_mul_of_nonneg_left he_sub_le (norm_nonneg _))
                  (h1ε hε₂₁) (norm_nonneg _) (by positivity))
        _ = (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) := by ring
    calc
      ‖e_dom‖ * ‖L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁)‖
          ≤ ((μ_half * l_dom)⁻¹ / (k : ℝ)) *
              ((‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f)) :=
            mul_le_mul he_dom_le hbr (norm_nonneg _) (by positivity)
      _ = (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) /
            (μ_half * l_dom) / (k : ℝ) := by ring
  have hsum : ‖(s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂) +
      L.omegaPlusL * (e_sub - s * L.omegaMinusL / L.omegaPlusL) +
      e_dom * (L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁))‖ ≤
      ((‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) +
        ‖L.omegaPlusL‖ * A_norm * C_e +
        (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) / (μ_half * l_dom)) /
        (k : ℝ) := by
    have hsplit :
        ((‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) +
          ‖L.omegaPlusL‖ * A_norm * C_e +
          (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) / (μ_half * l_dom)) /
          (k : ℝ) =
        (‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) / (k : ℝ) +
          ‖L.omegaPlusL‖ * A_norm * C_e / (k : ℝ) +
          (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) /
            (μ_half * l_dom) / (k : ℝ) := by ring
    rw [hsplit]
    calc
      ‖_ + _ + _‖
          ≤ ‖(s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂) +
              L.omegaPlusL * (e_sub - s * L.omegaMinusL / L.omegaPlusL)‖ +
            ‖e_dom * (L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁))‖ :=
          norm_add_le _ _
      _ ≤ (‖s * L.omegaMinusL * ε₁₂ + L.omegaPlusL * e_sub * ε₂₂‖ +
            ‖L.omegaPlusL * (e_sub - s * L.omegaMinusL / L.omegaPlusL)‖) +
            ‖e_dom * (L.omegaPlusL * (1 + ε₁₁) + s * L.omegaMinusL * e_sub * (1 + ε₂₁))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3
  calc
    (2 * ‖L.omegaMinusL‖)⁻¹ * ‖_‖
        ≤ (2 * ‖L.omegaMinusL‖)⁻¹ *
            (((‖L.omegaMinusL‖ + 3 * ‖L.omegaPlusL‖ * A_norm) * (2 * C_f / s_lo) +
              ‖L.omegaPlusL‖ * A_norm * C_e +
              (‖L.omegaPlusL‖ + 3 * ‖L.omegaMinusL‖ * A_norm) * (1 + C_f) / (μ_half * l_dom)) /
              (k : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C_out / (k : ℝ) := by dsimp only [C_out]; ring

/-! ### Part 3: Center-Ray Bounds and Branch Asymptotics for `Δ'`, `Δ₀`, and `φ(T)` -/

private lemma asympRhoBranch1_ray_bounds (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ (M_sub0 c_dom0 s_lo : ℝ) (k₁ : ℕ), 0 ≤ M_sub0 ∧ 0 < c_dom0 ∧ 0 < s_lo ∧
      (∀ k, |(L.asympRhoBranch1 k * L.a₁).im| ≤ M_sub0) ∧
      (∀ k ≥ k₁, c_dom0 * ‖L.asympRhoBranch1 k‖ ≤ (L.asympRhoBranch1 k * L.a₂).im) ∧
      (∀ k ≥ k₁, s_lo * (k : ℝ) ≤ ‖L.asympRhoBranch1 k‖) ∧
      (∀ k ≥ k₁, (Real.pi / (2 * L.l₁) * (-L.a₂ / L.a₁).im) * k ≤
        (L.asympRhoBranch1 k * L.a₂).im) := by
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set s₁ : ℝ := Real.pi / (‖L.a₁‖ * L.l₁)
  have hs₁ : 0 < s₁ := by have := norm_pos_iff.mpr L.ha₁_ne; have := L.hl₁_pos; positivity
  have him_q : 0 < (-L.a₂ / L.a₁).im := im_neg_a2_div_a1_pos L
  set μ₁ : ℝ := (Real.pi / L.l₁) * (-L.a₂ / L.a₁).im
  have hμ₁ : 0 < μ₁ := mul_pos (div_pos Real.pi_pos L.hl₁_pos) him_q
  set k₁ : ℕ := max (Nat.ceil (2 * ‖C₁‖ / s₁) + 1) (Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) + 1)
  have hlead_norm : ∀ k : ℕ, ‖(k : ℂ) * Real.pi / (L.a₁ * L.l₁)‖ = s₁ * (k : ℝ) := by
    intro k
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg L.hl₁_pos.le]
    dsimp only [s₁]; ring
  have him_eq : ∀ k : ℕ, (L.asympRhoBranch1 k * L.a₂).im = μ₁ * (k : ℝ) + (C₁ * L.a₂).im := by
    intro k
    have hmul : L.asympRhoBranch1 k * L.a₂ =
        (((k : ℝ) * (Real.pi / L.l₁) : ℝ) : ℂ) * (-L.a₂ / L.a₁) + C₁ * L.a₂ := by
      rw [L.asympRhoBranch1_def, add_mul]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
    rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [μ₁]; ring
  have hk_bounds : ∀ k ≥ k₁, ‖C₁‖ ≤ (s₁ / 2) * (k : ℝ) ∧ |(C₁ * L.a₂).im| ≤ (μ₁ / 2) * (k : ℝ) := by
    intro k hk
    have hk_ge1 : 2 * ‖C₁‖ / s₁ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₁‖ / s₁) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₁‖ / s₁) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₁‖ / s₁)]
    have hk_ge2 : 2 * |(C₁ * L.a₂).im| / μ₁ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * |(C₁ * L.a₂).im| / μ₁)]
    exact ⟨by have h := ((div_le_iff₀ hs₁).mp hk_ge1).trans_eq (mul_comm _ _); linarith,
      by have h := ((div_le_iff₀ hμ₁).mp hk_ge2).trans_eq (mul_comm _ _); linarith⟩
  refine ⟨|(C₁ * L.a₁).im|, μ₁ / (3 * s₁), s₁ / 2, k₁, abs_nonneg _, by positivity, half_pos hs₁,
    ?_, ?_, ?_, ?_⟩
  · intro k
    have hmul : L.asympRhoBranch1 k * L.a₁ =
        ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
      rw [L.asympRhoBranch1_def, add_mul]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
    rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
  · intro k hk
    obtain ⟨hC₁_le, hC₁_im_le⟩ := hk_bounds k hk
    have hnorm_up : ‖L.asympRhoBranch1 k‖ ≤ (3 * s₁ / 2) * (k : ℝ) := by
      rw [L.asympRhoBranch1_def]
      calc
        ‖-((k : ℂ) * Real.pi / (L.a₁ * L.l₁)) + C₁‖
            ≤ ‖-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))‖ + ‖C₁‖ := norm_add_le _ _
        _ = s₁ * (k : ℝ) + ‖C₁‖ := by rw [norm_neg, hlead_norm]
        _ ≤ (3 * s₁ / 2) * (k : ℝ) := by linarith
    have him_ge : (μ₁ / 2) * (k : ℝ) ≤ (L.asympRhoBranch1 k * L.a₂).im := by
      rw [him_eq]; linarith [neg_abs_le (C₁ * L.a₂).im]
    calc
      (μ₁ / (3 * s₁)) * ‖L.asympRhoBranch1 k‖
          ≤ (μ₁ / (3 * s₁)) * ((3 * s₁ / 2) * (k : ℝ)) := by gcongr
      _ = (μ₁ / 2) * (k : ℝ) := by field_simp [hs₁.ne']
      _ ≤ (L.asympRhoBranch1 k * L.a₂).im := him_ge
  · intro k hk
    obtain ⟨hC₁_le, _⟩ := hk_bounds k hk
    have htri := norm_sub_norm_le (-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))) (-C₁)
    rw [sub_neg_eq_add, norm_neg, norm_neg, hlead_norm] at htri
    rw [L.asympRhoBranch1_def]; linarith
  · intro k hk
    obtain ⟨_, hC₁_im_le⟩ := hk_bounds k hk
    have heq : Real.pi / (2 * L.l₁) * (-L.a₂ / L.a₁).im * (k : ℝ) = (μ₁ / 2) * (k : ℝ) := by
      dsimp only [μ₁]; ring
    rw [heq, him_eq]; linarith [neg_abs_le (C₁ * L.a₂).im]

private lemma asympRhoBranch2_ray_bounds (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ (M_sub0 c_dom0 s_lo : ℝ) (k₁ : ℕ), 0 ≤ M_sub0 ∧ 0 < c_dom0 ∧ 0 < s_lo ∧
      (∀ k, |(L.asympRhoBranch2 k * L.a₂).im| ≤ M_sub0) ∧
      (∀ k ≥ k₁, c_dom0 * ‖L.asympRhoBranch2 k‖ ≤ (L.asympRhoBranch2 k * L.a₁).im) ∧
      (∀ k ≥ k₁, s_lo * (k : ℝ) ≤ ‖L.asympRhoBranch2 k‖) ∧
      (∀ k ≥ k₁, (Real.pi / (2 * L.l₂) * (L.a₁ / L.a₂).im) * k ≤
        (L.asympRhoBranch2 k * L.a₁).im) := by
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  set s₂ : ℝ := Real.pi / (‖L.a₂‖ * L.l₂)
  have hs₂ : 0 < s₂ := by have := norm_pos_iff.mpr L.ha₂_ne; have := L.hl₂_pos; positivity
  have him_q : 0 < (L.a₁ / L.a₂).im := im_a1_div_a2_pos L
  set μ₂ : ℝ := (Real.pi / L.l₂) * (L.a₁ / L.a₂).im
  have hμ₂ : 0 < μ₂ := mul_pos (div_pos Real.pi_pos L.hl₂_pos) him_q
  set k₁ : ℕ := max (Nat.ceil (2 * ‖C₂‖ / s₂) + 1) (Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) + 1)
  have hlead_norm : ∀ k : ℕ, ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ = s₂ * (k : ℝ) := by
    intro k
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg L.hl₂_pos.le]
    dsimp only [s₂]; ring
  have him_eq : ∀ k : ℕ, (L.asympRhoBranch2 k * L.a₁).im = μ₂ * (k : ℝ) + (C₂ * L.a₁).im := by
    intro k
    have hmul : L.asympRhoBranch2 k * L.a₁ =
        (((k : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * (L.a₁ / L.a₂) + C₂ * L.a₁ := by
      rw [L.asympRhoBranch2_def, add_mul]
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
    rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [μ₂]; ring
  have hk_bounds : ∀ k ≥ k₁, ‖C₂‖ ≤ (s₂ / 2) * (k : ℝ) ∧ |(C₂ * L.a₁).im| ≤ (μ₂ / 2) * (k : ℝ) := by
    intro k hk
    have hk_ge1 : 2 * ‖C₂‖ / s₂ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₂‖ / s₂) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₂‖ / s₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₂‖ / s₂)]
    have hk_ge2 : 2 * |(C₂ * L.a₁).im| / μ₂ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * |(C₂ * L.a₁).im| / μ₂)]
    exact ⟨by have h := ((div_le_iff₀ hs₂).mp hk_ge1).trans_eq (mul_comm _ _); linarith,
      by have h := ((div_le_iff₀ hμ₂).mp hk_ge2).trans_eq (mul_comm _ _); linarith⟩
  refine ⟨|(C₂ * L.a₂).im|, μ₂ / (3 * s₂), s₂ / 2, k₁, abs_nonneg _, by positivity, half_pos hs₂,
    ?_, ?_, ?_, ?_⟩
  · intro k
    have hmul : L.asympRhoBranch2 k * L.a₂ =
        (((k : ℝ) * Real.pi / L.l₂ : ℝ) : ℂ) + C₂ * L.a₂ := by
      rw [L.asympRhoBranch2_def, add_mul]
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
    rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
  · intro k hk
    obtain ⟨hC₂_le, hC₂_im_le⟩ := hk_bounds k hk
    have hnorm_up : ‖L.asympRhoBranch2 k‖ ≤ (3 * s₂ / 2) * (k : ℝ) := by
      rw [L.asympRhoBranch2_def]
      calc
        ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂) + C₂‖
            ≤ ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ + ‖C₂‖ := norm_add_le _ _
        _ = s₂ * (k : ℝ) + ‖C₂‖ := by rw [hlead_norm]
        _ ≤ (3 * s₂ / 2) * (k : ℝ) := by linarith
    have him_ge : (μ₂ / 2) * (k : ℝ) ≤ (L.asympRhoBranch2 k * L.a₁).im := by
      rw [him_eq]; linarith [neg_abs_le (C₂ * L.a₁).im]
    calc
      (μ₂ / (3 * s₂)) * ‖L.asympRhoBranch2 k‖
          ≤ (μ₂ / (3 * s₂)) * ((3 * s₂ / 2) * (k : ℝ)) := by gcongr
      _ = (μ₂ / 2) * (k : ℝ) := by field_simp [hs₂.ne']
      _ ≤ (L.asympRhoBranch2 k * L.a₁).im := him_ge
  · intro k hk
    obtain ⟨hC₂_le, _⟩ := hk_bounds k hk
    have htri := norm_sub_norm_le ((k : ℂ) * Real.pi / (L.a₂ * L.l₂)) (-C₂)
    rw [sub_neg_eq_add, norm_neg, hlead_norm] at htri
    rw [L.asympRhoBranch2_def]; linarith
  · intro k hk
    obtain ⟨_, hC₂_im_le⟩ := hk_bounds k hk
    have heq : Real.pi / (2 * L.l₂) * (L.a₁ / L.a₂).im * (k : ℝ) = (μ₂ / 2) * (k : ℝ) := by
      dsimp only [μ₂]; ring
    rw [heq, him_eq]; linarith [neg_abs_le (C₂ * L.a₁).im]

/-- Cauchy-integral derivative asymptotics of `Δ'(λ_{k1})` along Branch 1. -/
theorem deriv_charDelta_branch1_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        -(L.a₁ * (L.l₁ : ℂ) * L.omegaMinusL / 4) *
          Complex.exp (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)) *
          Complex.exp (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
      ‖deriv L.charDelta (L.lambdaBranch1 k) / lead - 1‖ ≤ C / (k : ℝ) := by
  let F := canonicalBirkhoffSectorFSS L
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  obtain ⟨M_sub0, c_dom0, s_lo, k₁, hM_sub0, hc_dom0, hs_lo, hc_sub, hc_dom, hc_norm, _⟩ :=
    asympRhoBranch1_ray_bounds L
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch1_asymptotics L F
  obtain ⟨k₀, C, hC, hmain⟩ := deriv_charDelta_ray_asymptotics L F
    L.a₂ L.a₁ (-L.omegaPlusL) (-L.omegaMinusL / L.omegaPlusL) L.l₂ L.l₁
    L.ha₁_ne L.hl₂_pos L.hl₁_pos (neg_ne_zero.mpr hwp) (div_ne_zero (neg_ne_zero.mpr hwm) hwp)
    (charDeltaLead_factor_branch1 L) (fun _ ↦ mul_comm _ _)
    L.asympRhoBranch1 L.rhoBranch1 L.exp_neg_two_I_mul_asympRhoBranch1
    hM_sub0 hc_dom0 hs_lo hc_sub hc_dom hc_norm hC_ρ
    (fun k hk ↦ ⟨(hrho k hk).2.1, (hrho k hk).2.2.2.1⟩)
  refine ⟨k₀, C, hC, fun k hk ↦ ?_⟩
  have hspec := hmain k hk
  have hlead_eq : -((-L.omegaPlusL) * L.a₁ * (L.l₁ : ℂ) * (-L.omegaMinusL / L.omegaPlusL)) / 4 =
      -(L.a₁ * (L.l₁ : ℂ) * L.omegaMinusL / 4) := by field_simp [hwp]
  simpa only [L.lambdaBranch1_def, hlead_eq] using hspec

/-- Cauchy-integral derivative asymptotics of `Δ'(λ_{k2})` along Branch 2. -/
theorem deriv_charDelta_branch2_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        (L.a₂ * (L.l₂ : ℂ) * L.omegaMinusL / 4) *
          Complex.exp (-Complex.I * L.rhoBranch2 k * L.a₁ * (L.l₁ : ℂ)) *
          Complex.exp (Complex.I * L.rhoBranch2 k * L.a₂ * (L.l₂ : ℂ))
      ‖deriv L.charDelta (L.lambdaBranch2 k) / lead - 1‖ ≤ C / (k : ℝ) := by
  let F := canonicalBirkhoffSectorFSS L
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  obtain ⟨M_sub0, c_dom0, s_lo, k₁, hM_sub0, hc_dom0, hs_lo, hc_sub, hc_dom, hc_norm, _⟩ :=
    asympRhoBranch2_ray_bounds L
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch2_asymptotics L F
  obtain ⟨k₀, C, hC, hmain⟩ := deriv_charDelta_ray_asymptotics L F
    L.a₁ L.a₂ (-L.omegaPlusL) (L.omegaMinusL / L.omegaPlusL) L.l₁ L.l₂
    L.ha₂_ne L.hl₁_pos L.hl₂_pos (neg_ne_zero.mpr hwp) (div_ne_zero hwm hwp)
    (charDeltaLead_factor_branch2 L) (fun _ ↦ rfl)
    L.asympRhoBranch2 L.rhoBranch2 L.exp_neg_two_I_mul_asympRhoBranch2
    hM_sub0 hc_dom0 hs_lo hc_sub hc_dom hc_norm hC_ρ
    (fun k hk ↦ ⟨(hrho k hk).2.1, (hrho k hk).2.2.2.1⟩)
  refine ⟨k₀, C, hC, fun k hk ↦ ?_⟩
  have hspec := hmain k hk
  have hlead_eq : -((-L.omegaPlusL) * L.a₂ * (L.l₂ : ℂ) * (L.omegaMinusL / L.omegaPlusL)) / 4 =
      (L.a₂ * (L.l₂ : ℂ) * L.omegaMinusL / 4) := by field_simp [hwp]
  simpa only [L.lambdaBranch2_def, hlead_eq] using hspec

/-- Leading asymptotics of `Δ₀(λ_{k1}) = ψ(0, λ_{k1})` along Branch 1. -/
theorem charDeltaZero_branch1_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        -(L.omegaMinusL / (2 * L.a₁)) *
          Complex.exp (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)) *
          Complex.exp (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
      ‖L.charDeltaZero (L.lambdaBranch1 k) / lead - 1‖ ≤ C / (k : ℝ) := by
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨ρ₀_ψ, hρ₀_ψ, C_ψ, hC_ψ, hpsi⟩ := psi_asymptotics_left L F
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch1_asymptotics L F
  obtain ⟨_, _, s_lo, k₁, _, _, hs_lo, _, _, hc_norm, hc_im_dom⟩ := asympRhoBranch1_ray_bounds L
  have hμ₁_pos : 0 < Real.pi / (2 * L.l₁) * (-L.a₂ / L.a₁).im :=
    mul_pos (div_pos Real.pi_pos (by linarith [L.hl₁_pos])) (im_neg_a2_div_a1_pos L)
  have hf_as : ∀ ρ : ℂ, ρ₀_ψ ≤ ‖ρ‖ →
      ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C_ψ / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C_ψ / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C_ψ / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C_ψ / ‖ρ‖ ∧
        L.charDeltaZero (ρ ^ 2) = (4 * L.a₁)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₁) +
            (-1 : ℂ) * L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) *
              (1 + ε₁₂)) * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) +
           ((-1 : ℂ) * L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) *
              (1 + ε₂₁) + L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) *
              (1 + ε₂₂)) * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))) := by
    intro ρ hρ
    obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, _, _, _, _, hε₁₁, hε₁₂, hε₂₁, hε₂₂, _, _, _, _, hpsi0, _⟩ :=
      hpsi ρ hρ 0 (left_mem_Icc.mpr L.hb_pos.le)
    refine ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, hε₁₁, hε₁₂, hε₂₁, hε₂₂, ?_⟩
    rw [L.charDeltaZero_def, hpsi0]
    simp only [sub_zero, ← L.l₁_def]
    ring
  obtain ⟨k₀, C, hC, hmain⟩ := eval_ray_asymptotics L L.a₂ L.a₁ (-1) L.l₂ L.l₁
    (fun ρ ↦ L.charDeltaZero (ρ ^ 2)) L.asympRhoBranch1 L.rhoBranch1 L.ha₁_ne L.hl₂_pos L.hl₁_pos
    (Or.inr rfl) (fun k ↦ by simpa using L.exp_neg_two_I_mul_asympRhoBranch1 k)
    hρ₀_ψ hC_ψ hf_as hs_lo hμ₁_pos hC_ρ hc_norm hc_im_dom
    (fun k hk ↦ (hrho k hk).2.2.2.1)
  refine ⟨k₀, C, hC, fun k hk ↦ ?_⟩
  have hspec := hmain k hk
  have hlead_eq : ((-1 : ℂ) * L.omegaMinusL / (2 * L.a₁)) = -(L.omegaMinusL / (2 * L.a₁)) := by ring
  simpa only [L.lambdaBranch1_def, hlead_eq] using hspec

/-- Leading asymptotics of `φ(T, λ_{k2})` along Branch 2. -/
theorem phiRight_T_branch2_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        (L.omegaMinusL / (2 * L.a₂)) *
          Complex.exp (-Complex.I * L.rhoBranch2 k * L.a₁ * (L.l₁ : ℂ)) *
          Complex.exp (Complex.I * L.rhoBranch2 k * L.a₂ * (L.l₂ : ℂ))
      ‖L.phiRight (L.lambdaBranch2 k) L.T / lead - 1‖ ≤ C / (k : ℝ) := by
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨ρ₀_φ, hρ₀_φ, C_φ, hC_φ, hphi⟩ := phi_asymptotics_right L F
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch2_asymptotics L F
  obtain ⟨_, _, s_lo, k₁, _, _, hs_lo, _, _, hc_norm, hc_im_dom⟩ := asympRhoBranch2_ray_bounds L
  have hμ₂_pos : 0 < Real.pi / (2 * L.l₂) * (L.a₁ / L.a₂).im :=
    mul_pos (div_pos Real.pi_pos (by linarith [L.hl₂_pos])) (im_a1_div_a2_pos L)
  have hf_as : ∀ ρ : ℂ, ρ₀_φ ≤ ‖ρ‖ →
      ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C_φ / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C_φ / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C_φ / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C_φ / ‖ρ‖ ∧
        L.phiRight (ρ ^ 2) L.T = (4 * L.a₂)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₁₁) +
            (1 : ℂ) * L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
              (1 + ε₁₂)) * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) +
           ((1 : ℂ) * L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
              (1 + ε₂₁) + L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
              (1 + ε₂₂)) * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))) := by
    intro ρ hρ
    obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, _, _, _, _, hε₁₁, hε₁₂, hε₂₁, hε₂₂, _, _, _, _, hphiT, _⟩ :=
      hphi ρ hρ L.T (right_mem_Icc.mpr L.hb_lt.le)
    refine ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, hε₁₁, hε₁₂, hε₂₁, hε₂₂, ?_⟩
    rw [hphiT]; simp only [← L.l₂_def]; ring
  obtain ⟨k₀, C, hC, hmain⟩ := eval_ray_asymptotics L L.a₁ L.a₂ 1 L.l₁ L.l₂
    (fun ρ ↦ L.phiRight (ρ ^ 2) L.T) L.asympRhoBranch2 L.rhoBranch2 L.ha₂_ne L.hl₁_pos L.hl₂_pos
    (Or.inl rfl) (fun k ↦ by simpa using L.exp_neg_two_I_mul_asympRhoBranch2 k)
    hρ₀_φ hC_φ hf_as hs_lo hμ₂_pos hC_ρ hc_norm hc_im_dom
    (fun k hk ↦ (hrho k hk).2.2.2.1)
  refine ⟨k₀, C, hC, fun k hk ↦ ?_⟩
  simpa only [L.lambdaBranch2_def, one_mul] using hmain k hk

end Papers.arxiv_2402_05697
