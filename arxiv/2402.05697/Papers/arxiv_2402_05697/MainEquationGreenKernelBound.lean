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

public import Papers.arxiv_2402_05697.MainEquationGreenKernel

/-!
# Off-Diagonal Green Kernel Disk Bounds on `[0, b]`

This module proves `greenKernelDEvalLeft_ball_bound`, establishing the uniform off-diagonal bound
`‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤ C * P.theta n * P.theta k / (|n - k| + 1)`
on `[0, b]` for `z₁ ∈ closedBall (P.rhot n) (1/2)` and `z₂ ∈ closedBall (P.rhot k) (1/2)`,
split cleanly into modular estimates for V. A. Yurko, *"Global Solution of the Inverse
Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `greenKernelDEvalLeft_ball_bound`: uniform disk bound `C θ_n θ_k / (|n - k| + 1)` on `[0, b]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398: off-diagonal
  estimates on `D(x, λ, μ)` for Eq. `(3.4)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma greenKernelDEvalLeft_int_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L₀]
    (P : SpectralPairing L Ltilde) {C_φ : ℝ} (hC_φ : 0 ≤ C_φ)
    (hphi : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * P.theta k)
    {n k : ℕ} {z₁ z₂ : ℂ} {x : ℝ}
    (hz₁ : z₁ ∈ closedBall (P.rhot n) (1 / 2)) (hz₂ : z₂ ∈ closedBall (P.rhot k) (1 / 2))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      (‖L₀.a₁‖ ^ 2 * L₀.b * C_φ ^ 2) * P.theta n * P.theta k := by
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  rw [greenKernelDEvalLeft_eq_integral L₀ (z₁ ^ 2) (z₂ ^ 2) hx, norm_mul, norm_pow]
  have hsub : Icc 0 x ⊆ Icc 0 L₀.b := Icc_subset_Icc le_rfl hx.2
  have hcont : ContinuousOn (fun t ↦ L₀.phiLeft (z₁ ^ 2) t * L₀.phiLeft (z₂ ^ 2) t) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact ((L₀.phi_isJumpODESol (z₁ ^ 2)).1.1.mono hsub).mul
      ((L₀.phi_isJumpODESol (z₂ ^ 2)).1.1.mono hsub)
  have hint_le : ‖∫ t in (0 : ℝ)..x, L₀.phiLeft (z₁ ^ 2) t * L₀.phiLeft (z₂ ^ 2) t‖ ≤
      ∫ _t in (0 : ℝ)..x, (C_φ * P.theta n) * (C_φ * P.theta k) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
      (intervalIntegral.integral_mono_on hx.1 (hcont.norm.intervalIntegrable (μ := volume))
        intervalIntegrable_const fun t ht ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hphi n hz₁ t (hsub ht)) (hphi k hz₂ t (hsub ht))
      (norm_nonneg _) (mul_nonneg hC_φ hthn)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  calc
    ‖L₀.a₁‖ ^ 2 * ‖∫ t in (0 : ℝ)..x, L₀.phiLeft (z₁ ^ 2) t * L₀.phiLeft (z₂ ^ 2) t‖
        ≤ ‖L₀.a₁‖ ^ 2 * (x * ((C_φ * P.theta n) * (C_φ * P.theta k))) :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
    _ ≤ ‖L₀.a₁‖ ^ 2 * (L₀.b * ((C_φ * P.theta n) * (C_φ * P.theta k))) := by
          gcongr; exact hx.2
    _ = (‖L₀.a₁‖ ^ 2 * L₀.b * C_φ ^ 2) * P.theta n * P.theta k := by ring

private lemma greenKernelDEvalLeft_wr_div {L Ltilde L₀ : JumpSturmLiouville}
    (P : SpectralPairing L Ltilde) {C_φ C_φ' c_den : ℝ}
    (hC_φ : 0 ≤ C_φ) (hC_φ' : 0 ≤ C_φ') (hc_den : 0 < c_den)
    (hphi : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * P.theta k)
    (hphi' : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_φ' * (‖z‖ + 1) * P.theta k)
    {n k : ℕ} {z₁ z₂ : ℂ} {x : ℝ}
    (hz₁ : z₁ ∈ closedBall (P.rhot n) (1 / 2)) (hz₂ : z₂ ∈ closedBall (P.rhot k) (1 / 2))
    (hx : x ∈ Icc 0 L₀.b)
    (hlow : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) ≤ ‖z₁ ^ 2 - z₂ ^ 2‖) :
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      (4 * C_φ * C_φ' / c_den) * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  have hsum_pos : 0 < ‖z₁‖ + ‖z₂‖ + 1 := by positivity
  have hdiff_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  have hsub := sub_mul_greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x
  have hwr_le : ‖wronskian (L₀.phiLeft (z₁ ^ 2)) (L₀.phiDerivLeft (z₁ ^ 2))
      (L₀.phiLeft (z₂ ^ 2)) (L₀.phiDerivLeft (z₂ ^ 2)) x‖ ≤
      4 * C_φ * C_φ' * (‖z₁‖ + ‖z₂‖ + 1) * (P.theta n * P.theta k) := by
    rw [wronskian_apply]
    have h1 := hphi n hz₁ x hx
    have h2 := hphi' k hz₂ x hx
    have h3 := hphi' n hz₁ x hx
    have h4 := hphi k hz₂ x hx
    have hp1 : ‖L₀.phiLeft (z₁ ^ 2) x * L₀.phiDerivLeft (z₂ ^ 2) x‖ ≤
        (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₂‖ + 1) := by
      rw [norm_mul]
      calc
        ‖L₀.phiLeft (z₁ ^ 2) x‖ * ‖L₀.phiDerivLeft (z₂ ^ 2) x‖
            ≤ (C_φ * P.theta n) * (C_φ' * (‖z₂‖ + 1) * P.theta k) :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC_φ hthn)
        _ = (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₂‖ + 1) := by ring
    have hp2 : ‖L₀.phiDerivLeft (z₁ ^ 2) x * L₀.phiLeft (z₂ ^ 2) x‖ ≤
        (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₁‖ + 1) := by
      rw [norm_mul]
      calc
        ‖L₀.phiDerivLeft (z₁ ^ 2) x‖ * ‖L₀.phiLeft (z₂ ^ 2) x‖
            ≤ (C_φ' * (‖z₁‖ + 1) * P.theta n) * (C_φ * P.theta k) :=
              mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
        _ = (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₁‖ + 1) := by ring
    have hsum4 : (‖z₂‖ + 1) + (‖z₁‖ + 1) ≤ 4 * (‖z₁‖ + ‖z₂‖ + 1) := by
      linarith only [norm_nonneg z₁, norm_nonneg z₂]
    have hcc_nn : 0 ≤ (C_φ * C_φ') * (P.theta n * P.theta k) :=
      mul_nonneg (mul_nonneg hC_φ hC_φ') (mul_nonneg hthn hthk)
    calc
      ‖_ - _‖ ≤ ‖L₀.phiLeft (z₁ ^ 2) x * L₀.phiDerivLeft (z₂ ^ 2) x‖ +
          ‖L₀.phiDerivLeft (z₁ ^ 2) x * L₀.phiLeft (z₂ ^ 2) x‖ := norm_sub_le _ _
      _ ≤ (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₂‖ + 1) +
          (C_φ * C_φ') * (P.theta n * P.theta k) * (‖z₁‖ + 1) := add_le_add hp1 hp2
      _ = (C_φ * C_φ') * (P.theta n * P.theta k) * ((‖z₂‖ + 1) + (‖z₁‖ + 1)) := by ring
      _ ≤ (C_φ * C_φ') * (P.theta n * P.theta k) * (4 * (‖z₁‖ + ‖z₂‖ + 1)) :=
          mul_le_mul_of_nonneg_left hsum4 hcc_nn
      _ = 4 * C_φ * C_φ' * (‖z₁‖ + ‖z₂‖ + 1) * (P.theta n * P.theta k) := by ring
  have hmul_le : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) *
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      4 * C_φ * C_φ' * (‖z₁‖ + ‖z₂‖ + 1) * (P.theta n * P.theta k) := by
    calc
      c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) *
          ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖
          ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ * ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ :=
            mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
      _ = ‖(z₁ ^ 2 - z₂ ^ 2) * greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ :=
            (norm_mul _ _).symm
      _ ≤ 4 * C_φ * C_φ' * (‖z₁‖ + ‖z₂‖ + 1) * (P.theta n * P.theta k) := by
            rw [hsub]; exact hwr_le
  have hcancel : c_den * (|(n : ℝ) - (k : ℝ)| + 1) *
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      4 * C_φ * C_φ' * (P.theta n * P.theta k) := by
    have h1 : (c_den * (|(n : ℝ) - (k : ℝ)| + 1) *
        ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖) * (‖z₁‖ + ‖z₂‖ + 1) ≤
        (4 * C_φ * C_φ' * (P.theta n * P.theta k)) * (‖z₁‖ + ‖z₂‖ + 1) := by
      calc
        _ = c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) *
            ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ := by ring
        _ ≤ 4 * C_φ * C_φ' * (‖z₁‖ + ‖z₂‖ + 1) * (P.theta n * P.theta k) := hmul_le
        _ = (4 * C_φ * C_φ' * (P.theta n * P.theta k)) * (‖z₁‖ + ‖z₂‖ + 1) := by ring
    exact le_of_mul_le_mul_right h1 hsum_pos
  rw [le_div_iff₀ hdiff_pos]
  calc
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ * (|(n : ℝ) - (k : ℝ)| + 1)
        = (c_den * (|(n : ℝ) - (k : ℝ)| + 1) *
            ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖) / c_den := by
          field_simp [hc_den.ne']
    _ ≤ (4 * C_φ * C_φ' * (P.theta n * P.theta k)) / c_den :=
          div_le_div_of_nonneg_right hcancel hc_den.le
    _ = (4 * C_φ * C_φ' / c_den) * P.theta n * P.theta k := by ring

private lemma greenKernelDEvalLeft_branch1_decomp {L Ltilde : JumpSturmLiouville}
    (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde)
    {k_ρt1 : ℕ} {C_ρt1 : ℝ} (hC_ρt1 : 0 ≤ C_ρt1)
    (hrhott1 : ∀ k ≥ k_ρt1,
      ‖Ltilde.rhoBranch1 k - Ltilde.asympRhoBranch1 k‖ ≤ C_ρt1 / (k : ℝ))
    {m : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (P.rhot (P.K_init + 2 * m)) (1 / 2))
    (hm : k_ρt1 ≤ P.k₁ + m) (hm_pos : 1 ≤ m) :
    ∃ err : ℂ, ‖err‖ ≤ ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ + C_ρt1 + 1 / 2 ∧
      z = ((((P.k₁ : ℝ) + (m : ℝ)) * (Real.pi / (P.r₁ * L.l₁)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi - P.φ₁)) + err := by
  have ha₁_t : Ltilde.a₁ = (P.r₁ : ℂ) * Complex.exp (Complex.I * (P.φ₁ : ℂ)) :=
    ha₁.symm.trans P.ha₁_polar
  have hl₁_eq := shared_l1_eq hb
  have hbr := P.rho_branch1 m
  rw [hbr.2.1, mem_closedBall, dist_eq_norm] at hz
  have hρ := hrhott1 (P.k₁ + m) hm
  have hm1 : (1 : ℝ) ≤ ((P.k₁ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₁ + m)
  have hρ1 : ‖Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m)‖ ≤ C_ρt1 :=
    hρ.trans (div_le_self hC_ρt1 hm1)
  have hc := Ltilde.asympRhoBranch1_eq_polar P.hr₁ ha₁_t (P.k₁ + m) (φ₂ := P.φ₂)
  rw [← hl₁_eq, ← ha₁, ← ha₂, ← hd₁, sectorTheta_one] at hc
  refine ⟨(z - Ltilde.rhoBranch1 (P.k₁ + m)) +
      (Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m)) +
      shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁, ?_, ?_⟩
  · calc
      ‖_‖ ≤ ‖z - Ltilde.rhoBranch1 (P.k₁ + m)‖ +
          ‖Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m)‖ +
          ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 / 2 + C_ρt1 + ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ :=
        add_le_add (add_le_add hz hρ1) le_rfl
      _ = ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ + C_ρt1 + 1 / 2 := by ring
  · have hid : z = Ltilde.asympRhoBranch1 (P.k₁ + m) +
        ((z - Ltilde.rhoBranch1 (P.k₁ + m)) +
          (Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m))) := by ring
    rw [hid, hc]; push_cast; ring

private lemma greenKernelDEvalLeft_branch2_decomp {L Ltilde : JumpSturmLiouville}
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde)
    {k_ρt2 : ℕ} {C_ρt2 : ℝ} (hC_ρt2 : 0 ≤ C_ρt2)
    (hrhott2 : ∀ k ≥ k_ρt2,
      ‖Ltilde.rhoBranch2 k - Ltilde.asympRhoBranch2 k‖ ≤ C_ρt2 / (k : ℝ))
    {m : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (P.rhot (P.K_init + 2 * m + 1)) (1 / 2))
    (hm : k_ρt2 ≤ P.k₂ + m) (hm_pos : 1 ≤ m) :
    ∃ err : ℂ, ‖err‖ ≤ ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ + C_ρt2 + 1 / 2 ∧
      z = ((((P.k₂ : ℝ) + (m : ℝ)) * (Real.pi / (P.r₂ * L.l₂)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ↑(-P.φ₂)) + err := by
  have ha₂_t : Ltilde.a₂ = (P.r₂ : ℂ) * Complex.exp (Complex.I * (P.φ₂ : ℂ)) :=
    ha₂.symm.trans P.ha₂_polar
  have hl₂_eq := shared_l2_eq hT hb
  have hbr := P.rho_branch2 m
  rw [hbr.2.1, mem_closedBall, dist_eq_norm] at hz
  have hρ := hrhott2 (P.k₂ + m) hm
  have hm1 : (1 : ℝ) ≤ ((P.k₂ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₂ + m)
  have hρ1 : ‖Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)‖ ≤ C_ρt2 :=
    hρ.trans (div_le_self hC_ρt2 hm1)
  have hc := Ltilde.asympRhoBranch2_eq_polar P.hr₂ ha₂_t (P.k₂ + m) (φ₁ := P.φ₁)
  rw [← hl₂_eq, ← ha₁, ← ha₂, ← hd₁, sectorTheta_zero] at hc
  refine ⟨(z - Ltilde.rhoBranch2 (P.k₂ + m)) +
      (Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)) +
      shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂, ?_, ?_⟩
  · calc
      ‖_‖ ≤ ‖z - Ltilde.rhoBranch2 (P.k₂ + m)‖ +
          ‖Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)‖ +
          ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 / 2 + C_ρt2 + ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ :=
        add_le_add (add_le_add hz hρ1) le_rfl
      _ = ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ + C_ρt2 + 1 / 2 := by ring
  · have hid : z = Ltilde.asympRhoBranch2 (P.k₂ + m) +
        ((z - Ltilde.rhoBranch2 (P.k₂ + m)) +
          (Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m))) := by ring
    rw [hid, hc]; push_cast; ring

private lemma greenKernelDEvalLeft_pref_tail {L Ltilde L₀ : JumpSturmLiouville}
    (P : SpectralPairing L Ltilde)
    {C_φ C_φ' c_den s₁ s₂ s_min E₁ E₂ E_max R_pref_norm : ℝ}
    {N_pref N_tail M_req k_ρt1 k_ρt2 : ℕ}
    (hC_φ : 0 ≤ C_φ) (hC_φ' : 0 ≤ C_φ') (hc_den : 0 < c_den) (hc_le : c_den ≤ s_min / 32)
    (hs_min : 0 < s_min) (hs1_min : s_min ≤ s₁) (hs2_min : s_min ≤ s₂)
    (hE_max : 0 ≤ E_max) (hE₁ : E₁ ≤ E_max) (hE₂ : E₂ ≤ E_max)
    (hR0 : 0 ≤ R_pref_norm)
    (hN_pref : N_pref = P.K_init + 2 * M_req + 4)
    (hM_req1 : k_ρt1 ≤ M_req) (hM_req2 : k_ρt2 ≤ M_req) (hM_K : P.K_init + 2 ≤ M_req)
    (hN_tail_pref : N_pref ≤ N_tail)
    (hN_tail_ceil : P.K_init + 2 * (Nat.ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min) + 4) + 4 ≤
      N_tail)
    (hphi : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * P.theta k)
    (hphi' : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_φ' * (‖z‖ + 1) * P.theta k)
    (hpref_norm : ∀ j < N_pref, ∀ z ∈ closedBall (P.rhot j) (1 / 2), ‖z‖ ≤ R_pref_norm)
    (hb1 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m)) (1 / 2) →
      k_ρt1 ≤ P.k₁ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₁ ∧
        z = ((((P.k₁ : ℝ) + (m : ℝ)) * s₁ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(Real.pi - P.φ₁)) + err)
    (hb2 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m + 1)) (1 / 2) →
      k_ρt2 ≤ P.k₂ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₂ ∧
        z = ((((P.k₂ : ℝ) + (m : ℝ)) * s₂ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(-P.φ₂)) + err)
    {n k : ℕ} {z₁ z₂ : ℂ} {x : ℝ}
    (hn_p : n < N_pref) (hk_t : N_tail ≤ k)
    (hz₁ : z₁ ∈ closedBall (P.rhot n) (1 / 2)) (hz₂ : z₂ ∈ closedBall (P.rhot k) (1 / 2))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      (4 * C_φ * C_φ' / c_den) * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  apply greenKernelDEvalLeft_wr_div P hC_φ hC_φ' hc_den hphi hphi' hz₁ hz₂ hx
  have hz₁_le : ‖z₁‖ ≤ R_pref_norm := hpref_norm n hn_p z₁ hz₁
  have hs₁_nn : 0 ≤ s₁ := hs_min.le.trans hs1_min
  have hs₂_nn : 0 ≤ s₂ := hs_min.le.trans hs2_min
  set m₂ := (k - P.K_init) / 2
  have hk1 : P.K_init + 2 * (Nat.ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min) + 4) + 4 ≤ k :=
    le_trans hN_tail_ceil hk_t
  have hm₂_big : 2 * R_pref_norm + 2 * E_max + 2 ≤ (m₂ : ℝ) * s_min := by
    have hm2_nat : Nat.ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min) + 4 ≤ m₂ := by omega
    have h1 : (2 * R_pref_norm + 2 * E_max + 2) / s_min ≤ (m₂ : ℝ) := by
      have h2 : (Nat.ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min) + 4 : ℝ) ≤ (m₂ : ℝ) := by
        exact_mod_cast hm2_nat
      linarith only [h2, Nat.le_ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min)]
    exact (div_le_iff₀ hs_min).mp h1
  have hk_np : N_pref ≤ k := le_trans hN_tail_pref hk_t
  have hm2_req : M_req ≤ m₂ := by omega
  have hm2_z2 : (m₂ : ℝ) * s_min - E_max ≤ ‖z₂‖ := by
    by_cases hev : (k - P.K_init) % 2 = 0
    · have hk_eq : k = P.K_init + 2 * m₂ := by omega
      rw [hk_eq] at hz₂
      obtain ⟨err, herr, hz2_eq⟩ := hb1 m₂ hz₂ (by omega) (by omega)
      have htri := norm_sub_norm_le
        (((((P.k₁ : ℝ) + (m₂ : ℝ)) * s₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(Real.pi - P.φ₁)))
        (-err)
      have hnn1 : 0 ≤ ((P.k₁ : ℝ) + (m₂ : ℝ)) * s₁ :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs₁_nn
      rw [sub_neg_eq_add, ← hz2_eq, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hnn1, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      have hmin : (m₂ : ℝ) * s_min ≤ ((P.k₁ : ℝ) + (m₂ : ℝ)) * s₁ :=
        mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) P.k₁]) hs1_min hs_min.le
          (by positivity)
      linarith only [htri, herr, hmin, hE₁]
    · have hk_eq : k = P.K_init + 2 * m₂ + 1 := by omega
      rw [hk_eq] at hz₂
      obtain ⟨err, herr, hz2_eq⟩ := hb2 m₂ hz₂ (by omega) (by omega)
      have htri := norm_sub_norm_le
        (((((P.k₂ : ℝ) + (m₂ : ℝ)) * s₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(-P.φ₂))) (-err)
      have hnn2 : 0 ≤ ((P.k₂ : ℝ) + (m₂ : ℝ)) * s₂ :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs₂_nn
      rw [sub_neg_eq_add, ← hz2_eq, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hnn2, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      have hmin : (m₂ : ℝ) * s_min ≤ ((P.k₂ : ℝ) + (m₂ : ℝ)) * s₂ :=
        mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) P.k₂]) hs2_min hs_min.le
          (by positivity)
      linarith only [htri, herr, hmin, hE₂]
  have hz2_big : 2 * ‖z₁‖ + 2 ≤ ‖z₂‖ := by
    linarith only [hz₁_le, hm₂_big, hm2_z2, hE_max]
  have hsq_low : (1 / 2 : ℝ) * ‖z₂‖ ^ 2 ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := by
    have htri := norm_sub_norm_le (z₂ ^ 2) (z₁ ^ 2)
    rw [norm_sub_rev, norm_pow, norm_pow] at htri
    nlinarith only [htri, hz2_big, norm_nonneg z₁, norm_nonneg z₂]
  have hk_diff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ 4 * (m₂ : ℝ) := by
    have h1 : (n : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : n < k)
    rw [abs_of_neg (sub_neg.mpr h1)]
    have hkm : k + 1 ≤ 4 * m₂ := by omega
    have hkm' : (k : ℝ) + 1 ≤ 4 * (m₂ : ℝ) := by exact_mod_cast hkm
    linarith only [hkm', Nat.cast_nonneg (α := ℝ) n]
  have hm2_le_z2 : (m₂ : ℝ) * (s_min / 2) ≤ ‖z₂‖ := by
    linarith only [hm₂_big, hm2_z2, hR0]
  calc
    c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1)
        ≤ (s_min / 32) * (2 * ‖z₂‖) * (4 * (m₂ : ℝ)) := by
          have hsum_2 : ‖z₁‖ + ‖z₂‖ + 1 ≤ 2 * ‖z₂‖ := by
            linarith only [hz2_big, norm_nonneg z₁, norm_nonneg z₂]
          have hpos_sum : 0 ≤ ‖z₁‖ + ‖z₂‖ + 1 := by positivity
          have hpos_diff : 0 ≤ |(n : ℝ) - (k : ℝ)| + 1 := by positivity
          have hmul1 : c_den * (‖z₁‖ + ‖z₂‖ + 1) ≤ (s_min / 32) * (2 * ‖z₂‖) :=
            mul_le_mul hc_le hsum_2 hpos_sum (by positivity)
          exact mul_le_mul hmul1 hk_diff_le hpos_diff (by positivity)
    _ = ‖z₂‖ * ((m₂ : ℝ) * (s_min / 2)) / 2 := by ring
    _ ≤ ‖z₂‖ * ‖z₂‖ / 2 := by
          gcongr
    _ = (1 / 2 : ℝ) * ‖z₂‖ ^ 2 := by ring
    _ ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := hsq_low

private lemma greenKernelDEvalLeft_both_tail {L Ltilde L₀ : JumpSturmLiouville}
    (P : SpectralPairing L Ltilde)
    {C_int C_φ C_φ' c_den c_sep s₁ s₂ s_min E₁ E₂ E_max : ℝ}
    {N_pref M_req M_diag k_ρt1 k_ρt2 : ℕ}
    (hC_int : 0 ≤ C_int) (hC_φ : 0 ≤ C_φ) (hC_φ' : 0 ≤ C_φ')
    (hc_den : 0 < c_den) (hc_same1 : c_den ≤ s₁ / 12) (hc_same2 : c_den ≤ s₂ / 12)
    (hc_cross : c_den ≤ c_sep * s_min / 32)
    (hc_sep : 0 < c_sep) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs_min : 0 < s_min)
    (hs1_min : s_min ≤ s₁) (hs2_min : s_min ≤ s₂)
    (hE_max : 0 ≤ E_max) (hE₁ : E₁ ≤ E_max) (hE₂ : E₂ ≤ E_max)
    (hN_pref : N_pref = P.K_init + 2 * M_req + 4)
    (hM_req1 : k_ρt1 ≤ M_req) (hM_req2 : k_ρt2 ≤ M_req) (hM_K : P.K_init + 2 ≤ M_req)
    (hM_4E : Nat.ceil ((4 * E_max + 2) / s_min) + 4 ≤ M_req)
    (hM_csep : Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) + 4 ≤ M_req)
    (hM_diag : 4 * E_max / s_min + 2 ≤ (M_diag : ℝ))
    (hphi : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * P.theta k)
    (hphi' : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_φ' * (‖z‖ + 1) * P.theta k)
    (hint_bound : ∀ n k z₁ z₂ x,
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      x ∈ Icc 0 L₀.b →
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤ C_int * P.theta n * P.theta k)
    (hb1 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m)) (1 / 2) →
      k_ρt1 ≤ P.k₁ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₁ ∧
        z = ((((P.k₁ : ℝ) + (m : ℝ)) * s₁ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(Real.pi - P.φ₁)) + err)
    (hb2 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m + 1)) (1 / 2) →
      k_ρt2 ≤ P.k₂ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₂ ∧
        z = ((((P.k₂ : ℝ) + (m : ℝ)) * s₂ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(-P.φ₂)) + err)
    (hray : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
      c_sep * (s + t) ≤ ‖(s : ℂ) * Complex.exp (2 * Complex.I * (↑Real.pi - ↑P.φ₁)) -
        (t : ℂ) * Complex.exp (-2 * Complex.I * ↑P.φ₂)‖)
    {n k : ℕ} {z₁ z₂ : ℂ} {x : ℝ}
    (hn_p : N_pref ≤ n) (hk_p : N_pref ≤ k)
    (hz₁ : z₁ ∈ closedBall (P.rhot n) (1 / 2)) (hz₂ : z₂ ∈ closedBall (P.rhot k) (1 / 2))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
      max (C_int * (2 * (M_diag : ℝ) + 1)) (4 * C_φ * C_φ' / c_den) *
        P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  set m₁ := (n - P.K_init) / 2
  set m₂ := (k - P.K_init) / 2
  have hm1_big_req : M_req ≤ m₁ := by omega
  have hm2_big_req : M_req ≤ m₂ := by omega
  have hm₁_rho : k_ρt1 ≤ P.k₁ + m₁ := by omega
  have hm₂_rho : k_ρt1 ≤ P.k₁ + m₂ := by omega
  have hm₁_rho2 : k_ρt2 ≤ P.k₂ + m₁ := by omega
  have hm₂_rho2 : k_ρt2 ≤ P.k₂ + m₂ := by omega
  have hm1_4E : 4 * E_max + 2 ≤ (m₁ : ℝ) * s_min := by
    have h1 : (Nat.ceil ((4 * E_max + 2) / s_min) : ℝ) ≤ (m₁ : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((4 * E_max + 2) / s_min) ≤ m₁)
    exact (div_le_iff₀ hs_min).mp ((Nat.le_ceil _).trans h1)
  have hm2_4E : 4 * E_max + 2 ≤ (m₂ : ℝ) * s_min := by
    have h1 : (Nat.ceil ((4 * E_max + 2) / s_min) : ℝ) ≤ (m₂ : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((4 * E_max + 2) / s_min) ≤ m₂)
    exact (div_le_iff₀ hs_min).mp ((Nat.le_ceil _).trans h1)
  by_cases hpar : (n - P.K_init) % 2 = (k - P.K_init) % 2
  · by_cases hdiag : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) < M_diag
    · have hdiff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ 2 * (M_diag : ℝ) + 1 := by
        have hn_k : (n : ℤ) - (k : ℤ) = 2 * ((m₁ : ℤ) - (m₂ : ℤ)) := by omega
        have hnat : Int.natAbs ((n : ℤ) - (k : ℤ)) ≤ 2 * M_diag := by omega
        have hreal : |(n : ℝ) - (k : ℝ)| ≤ 2 * (M_diag : ℝ) := by
          have h1 : ((Int.natAbs ((n : ℤ) - (k : ℤ)) : ℕ) : ℝ) = |(n : ℝ) - (k : ℝ)| := by
            have h := congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs ((n : ℤ) - (k : ℤ)))
            simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at h
            exact h
          have h3 : ((Int.natAbs ((n : ℤ) - (k : ℤ)) : ℕ) : ℝ) ≤ ((2 * M_diag : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at h3; linarith only [h1, h3]
        linarith only [hreal]
      have hdiff_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
      have h1 := hint_bound n k z₁ z₂ x hz₁ hz₂ hx
      rw [le_div_iff₀ hdiff_pos]
      calc
        ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ * (|(n : ℝ) - (k : ℝ)| + 1)
            ≤ (C_int * P.theta n * P.theta k) * (2 * (M_diag : ℝ) + 1) :=
              mul_le_mul h1 hdiff_le hdiff_pos.le (by positivity)
        _ = (C_int * (2 * (M_diag : ℝ) + 1)) * P.theta n * P.theta k := by ring
        _ ≤ max (C_int * (2 * (M_diag : ℝ) + 1)) (4 * C_φ * C_φ' / c_den) *
              P.theta n * P.theta k := by
            gcongr; exact le_max_left _ _
    · push Not at hdiag
      have hdiag_real : 4 * E_max / s_min + 2 ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        have h1 : (M_diag : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
          have hcast : ((M_diag : ℕ) : ℝ) ≤ ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℝ) := by
            exact_mod_cast hdiag
          have hnat : ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℝ) = |(m₁ : ℝ) - (m₂ : ℝ)| := by
            have h := congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs ((m₁ : ℤ) - (m₂ : ℤ)))
            simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at h
            exact h
          linarith only [hcast, hnat]
        linarith only [h1, hM_diag]
      have hnk_eq : |(n : ℝ) - (k : ℝ)| + 1 = 2 * |(m₁ : ℝ) - (m₂ : ℝ)| + 1 := by
        have : (n : ℝ) - (k : ℝ) = 2 * ((m₁ : ℝ) - (m₂ : ℝ)) := by
          have h1 : (n : ℤ) - (k : ℤ) = 2 * ((m₁ : ℤ) - (m₂ : ℤ)) := by omega
          exact_mod_cast h1
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (greenKernelDEvalLeft_wr_div P hC_φ hC_φ' hc_den hphi hphi' hz₁ hz₂ hx ?_).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hthn) hthk)
          (by positivity))
      by_cases hev : (n - P.K_init) % 2 = 0
      · have hev_k : (k - P.K_init) % 2 = 0 := by omega
        have hn_eq : n = P.K_init + 2 * m₁ := by omega
        have hk_eq : k = P.K_init + 2 * m₂ := by omega
        rw [hn_eq] at hz₁; rw [hk_eq] at hz₂
        obtain ⟨err₁, herr₁, hz1_eq⟩ := hb1 m₁ hz₁ hm₁_rho (by omega)
        obtain ⟨err₂, herr₂, hz2_eq⟩ := hb1 m₂ hz₂ hm₂_rho (by omega)
        have h4E : 0 ≤ 4 * E_max := mul_nonneg (by norm_num) hE_max
        have hdiv : 4 * E_max / s₁ ≤ 4 * E_max / s_min :=
          div_le_div_of_nonneg_left h4E hs_min hs1_min
        have hsep := same_branch_sq_sep hs₁ hE_max (Nat.cast_nonneg P.k₁)
          (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂)
          (herr₁.trans hE₁) (herr₂.trans hE₁)
          hz1_eq hz2_eq (by linarith only [hdiv, hdiag_real])
          (hm1_4E.trans (mul_le_mul_of_nonneg_left hs1_min (Nat.cast_nonneg _)))
          (hm2_4E.trans (mul_le_mul_of_nonneg_left hs1_min (Nat.cast_nonneg _)))
        rw [hnk_eq]
        have hmul : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |(m₁ : ℝ) - (m₂ : ℝ)| + 1) ≤
            (s₁ / 12) * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |(m₁ : ℝ) - (m₂ : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_same1 (by positivity)) (by positivity)
        exact hmul.trans hsep
      · have hodd_k : (k - P.K_init) % 2 ≠ 0 := by omega
        have hn_eq : n = P.K_init + 2 * m₁ + 1 := by omega
        have hk_eq : k = P.K_init + 2 * m₂ + 1 := by omega
        rw [hn_eq] at hz₁; rw [hk_eq] at hz₂
        obtain ⟨err₁, herr₁, hz1_eq⟩ := hb2 m₁ hz₁ hm₁_rho2 (by omega)
        obtain ⟨err₂, herr₂, hz2_eq⟩ := hb2 m₂ hz₂ hm₂_rho2 (by omega)
        have h4E : 0 ≤ 4 * E_max := mul_nonneg (by norm_num) hE_max
        have hdiv : 4 * E_max / s₂ ≤ 4 * E_max / s_min :=
          div_le_div_of_nonneg_left h4E hs_min hs2_min
        have hsep := same_branch_sq_sep hs₂ hE_max (Nat.cast_nonneg P.k₂)
          (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂)
          (herr₁.trans hE₂) (herr₂.trans hE₂)
          hz1_eq hz2_eq (by linarith only [hdiv, hdiag_real])
          (hm1_4E.trans (mul_le_mul_of_nonneg_left hs2_min (Nat.cast_nonneg _)))
          (hm2_4E.trans (mul_le_mul_of_nonneg_left hs2_min (Nat.cast_nonneg _)))
        rw [hnk_eq]
        have hmul : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |(m₁ : ℝ) - (m₂ : ℝ)| + 1) ≤
            (s₂ / 12) * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |(m₁ : ℝ) - (m₂ : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_same2 (by positivity)) (by positivity)
        exact hmul.trans hsep
  · have hm1_c : 8 * E_max + 4 * E_max ^ 2 + 2 ≤ c_sep * ((m₁ : ℝ) * s_min) := by
      have h1 : (Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) : ℝ) ≤ (m₁ : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) ≤
          m₁)
      have hmul := (div_le_iff₀ (mul_pos hc_sep hs_min)).mp ((Nat.le_ceil _).trans h1)
      linarith only [hmul]
    have hm2_c : 8 * E_max + 4 * E_max ^ 2 + 2 ≤ c_sep * ((m₂ : ℝ) * s_min) := by
      have h1 : (Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) : ℝ) ≤ (m₂ : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) ≤
          m₂)
      have hmul := (div_le_iff₀ (mul_pos hc_sep hs_min)).mp ((Nat.le_ceil _).trans h1)
      linarith only [hmul]
    have hm_E : 2 * E_max + 1 ≤ ((m₁ : ℝ) + (m₂ : ℝ)) * s_min := by
      rw [add_mul]; linarith only [hm1_4E, hm2_4E, hE_max]
    refine (greenKernelDEvalLeft_wr_div P hC_φ hC_φ' hc_den hphi hphi' hz₁ hz₂ hx ?_).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hthn) hthk)
        (by positivity))
    by_cases hev : (n - P.K_init) % 2 = 0
    · have hodd_k : (k - P.K_init) % 2 ≠ 0 := by omega
      have hn_eq : n = P.K_init + 2 * m₁ := by omega
      have hk_eq : k = P.K_init + 2 * m₂ + 1 := by omega
      rw [hn_eq] at hz₁; rw [hk_eq] at hz₂
      obtain ⟨err₁, herr₁, hz1_eq⟩ := hb1 m₁ hz₁ hm₁_rho (by omega)
      obtain ⟨err₂, herr₂, hz2_eq⟩ := hb2 m₂ hz₂ hm₂_rho2 (by omega)
      have hsep := cross_branch_sq_sep (K_init := (P.K_init : ℝ))
        hc_sep hs₁ hs₂ hs_min hs1_min hs2_min hE_max
        (Nat.cast_nonneg P.k₁) (Nat.cast_nonneg P.k₂) (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂)
        (Nat.cast_nonneg n) (Nat.cast_nonneg k) (herr₁.trans hE₁) (herr₂.trans hE₂)
        hz1_eq hz2_eq (by exact_mod_cast (by omega : n ≤ P.K_init + 2 * m₁ + 1))
        (by exact_mod_cast (by omega : k ≤ P.K_init + 2 * m₂ + 1))
        (by exact_mod_cast (by omega : P.K_init + 2 ≤ m₁ + m₂))
        hm1_c hm2_c hm_E hray
      have hmul : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) ≤
          (c_sep * s_min / 32) * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_cross (by positivity)) (by positivity)
      exact hmul.trans hsep
    · have hev_k : (k - P.K_init) % 2 = 0 := by omega
      have hn_eq : n = P.K_init + 2 * m₁ + 1 := by omega
      have hk_eq : k = P.K_init + 2 * m₂ := by omega
      rw [hn_eq] at hz₁; rw [hk_eq] at hz₂
      obtain ⟨err₁, herr₁, hz1_eq⟩ := hb2 m₁ hz₁ hm₁_rho2 (by omega)
      obtain ⟨err₂, herr₂, hz2_eq⟩ := hb1 m₂ hz₂ hm₂_rho (by omega)
      have hsep := cross_branch_sq_sep (K_init := (P.K_init : ℝ))
        hc_sep hs₁ hs₂ hs_min hs1_min hs2_min hE_max
        (Nat.cast_nonneg P.k₁) (Nat.cast_nonneg P.k₂) (Nat.cast_nonneg m₂) (Nat.cast_nonneg m₁)
        (Nat.cast_nonneg k) (Nat.cast_nonneg n) (herr₂.trans hE₁) (herr₁.trans hE₂)
        hz2_eq hz1_eq (by exact_mod_cast (by omega : k ≤ P.K_init + 2 * m₂ + 1))
        (by exact_mod_cast (by omega : n ≤ P.K_init + 2 * m₁ + 1))
        (by exact_mod_cast (by omega : P.K_init + 2 ≤ m₂ + m₁))
        hm2_c hm1_c (by rw [add_comm (m₂ : ℝ) (m₁ : ℝ)]; exact hm_E) hray
      rw [norm_sub_rev (z₁ ^ 2) (z₂ ^ 2)]
      have hmul : c_den * (‖z₁‖ + ‖z₂‖ + 1) * (|(n : ℝ) - (k : ℝ)| + 1) ≤
          (c_sep * s_min / 32) * (‖z₂‖ + ‖z₁‖ + 1) * (|(k : ℝ) - (n : ℝ)| + 1) := by
        rw [abs_sub_comm (n : ℝ) (k : ℝ), add_comm ‖z₁‖ ‖z₂‖]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_cross (by positivity)) (by positivity)
      exact hmul.trans hsep

/-- Uniform off-diagonal bound on `greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x` for all
`z₁ ∈ closedBall (P.rhot n) (1 / 2)`, `z₂ ∈ closedBall (P.rhot k) (1 / 2)`, and `x ∈ Icc 0 L₀.b`. -/
theorem greenKernelDEvalLeft_ball_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b,
        ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
          C * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨C_φ, hC_φ, hphi⟩ := phiLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨C_φ', hC_φ', hphi'⟩ := phiDerivLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨k_ρt1, C_ρt1, hC_ρt1, hrhott1⟩ := rhoBranch1_asymptotics Ltilde Ft
  obtain ⟨k_ρt2, C_ρt2, hC_ρt2, hrhott2⟩ := rhoBranch2_asymptotics Ltilde Ft
  obtain ⟨c_sep, hc_sep, hray⟩ := exists_ray_sep_bound P.hφ₂ P.hφ₁₂ P.hφ₁
  set C_int : ℝ := ‖L₀.a₁‖ ^ 2 * L₀.b * C_φ ^ 2
  have hC_int : 0 ≤ C_int := mul_nonneg (mul_nonneg (sq_nonneg _) L₀.hb_pos.le) (sq_nonneg _)
  set s₁ : ℝ := Real.pi / (P.r₁ * L.l₁)
  set s₂ : ℝ := Real.pi / (P.r₂ * L.l₂)
  have hs₁ : 0 < s₁ := div_pos Real.pi_pos (mul_pos P.hr₁ L.hl₁_pos)
  have hs₂ : 0 < s₂ := div_pos Real.pi_pos (mul_pos P.hr₂ L.hl₂_pos)
  set E₁ : ℝ := ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ + C_ρt1 + 1 / 2
  set E₂ : ℝ := ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ + C_ρt2 + 1 / 2
  set E_max : ℝ := max E₁ E₂
  have hE_max : 0 ≤ E_max := le_trans (by dsimp only [E₁]; positivity) (le_max_left _ _)
  set s_min : ℝ := min s₁ s₂
  have hs_min : 0 < s_min := lt_min hs₁ hs₂
  set M_diag : ℕ := Nat.ceil (4 * E_max / s_min) + 2
  set M_req : ℕ :=
    max (max k_ρt1 k_ρt2)
      (max (P.K_init + 2)
        (Nat.ceil (max ((4 * E_max + 2) / s_min)
          ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min))) + 4))
  set N_pref : ℕ := P.K_init + 2 * M_req + 4
  set R_pref_norm : ℝ :=
    (Finset.range N_pref).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ ‖P.rhot j‖ + 1 / 2)
  set N_tail : ℕ :=
    max N_pref (P.K_init + 2 * (Nat.ceil ((2 * R_pref_norm + 2 * E_max + 2) / s_min) + 4) + 4)
  set c_den : ℝ := min (s_min / 32) (min (s_min / 12) (c_sep * s_min / 32))
  have hc_den : 0 < c_den :=
    lt_min (div_pos hs_min (by norm_num))
      (lt_min (div_pos hs_min (by norm_num)) (div_pos (mul_pos hc_sep hs_min) (by norm_num)))
  set C_wr : ℝ := 4 * C_φ * C_φ' / c_den
  set C_box : ℝ := C_int * (max ((N_tail : ℝ) + 1) (2 * (M_diag : ℝ) + 1))
  set C_all : ℝ := max C_box C_wr
  have hC_box : 0 ≤ C_box := mul_nonneg hC_int (le_trans (by positivity) (le_max_left _ _))
  have hC_all : 0 ≤ C_all := le_trans hC_box (le_max_left _ _)
  have hpref_norm : ∀ j < N_pref, ∀ z ∈ closedBall (P.rhot j) (1 / 2), ‖z‖ ≤ R_pref_norm := by
    intro j hj z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖P.rhot j‖ + 1 / 2 := by
      have := norm_add_le (z - P.rhot j) (P.rhot j)
      rw [sub_add_cancel] at this; linarith only [this, hz]
    exact htri.trans (Finset.le_sup' (fun m ↦ ‖P.rhot m‖ + 1 / 2) (Finset.mem_range.mpr hj))
  have hR0 : 0 ≤ R_pref_norm := by
    have := hpref_norm 0 (by omega) (P.rhot 0) (mem_closedBall_self (by norm_num))
    exact (norm_nonneg _).trans this
  have hM_req1 : k_ρt1 ≤ M_req := (le_max_left _ _).trans (le_max_left _ _)
  have hM_req2 : k_ρt2 ≤ M_req := (le_max_right _ _).trans (le_max_left _ _)
  have hM_K : P.K_init + 2 ≤ M_req := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ceil : Nat.ceil (max ((4 * E_max + 2) / s_min)
      ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min))) + 4 ≤ M_req :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hM_4E : Nat.ceil ((4 * E_max + 2) / s_min) + 4 ≤ M_req := by
    have h := Nat.ceil_mono (le_max_left ((4 * E_max + 2) / s_min)
      ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)))
    omega
  have hM_csep : Nat.ceil ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)) + 4 ≤ M_req := by
    have h := Nat.ceil_mono (le_max_right ((4 * E_max + 2) / s_min)
      ((8 * E_max + 4 * E_max ^ 2 + 2) / (c_sep * s_min)))
    omega
  have hM_diag_le : 4 * E_max / s_min + 2 ≤ (M_diag : ℝ) := by
    have hceil := Nat.le_ceil (4 * E_max / s_min)
    dsimp only [M_diag]; push_cast; linarith only [hceil]
  have hint_b : ∀ n k z₁ z₂ x,
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      x ∈ Icc 0 L₀.b →
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤ C_int * P.theta n * P.theta k :=
    fun _ _ _ _ _ hz₁ hz₂ hx ↦ greenKernelDEvalLeft_int_bound P hC_φ.le hphi hz₁ hz₂ hx
  have hb1 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m)) (1 / 2) →
      k_ρt1 ≤ P.k₁ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₁ ∧
        z = ((((P.k₁ : ℝ) + (m : ℝ)) * s₁ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(Real.pi - P.φ₁)) + err :=
    fun _ _ hz hm hm_pos ↦ greenKernelDEvalLeft_branch1_decomp hb ha₁ ha₂ hd₁ P hC_ρt1
      (fun k hk ↦ (hrhott1 k hk).2.2.2.1) hz hm hm_pos
  have hb2 : ∀ (m : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot (P.K_init + 2 * m + 1)) (1 / 2) →
      k_ρt2 ≤ P.k₂ + m → 1 ≤ m → ∃ err : ℂ, ‖err‖ ≤ E₂ ∧
        z = ((((P.k₂ : ℝ) + (m : ℝ)) * s₂ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(-P.φ₂)) + err :=
    fun _ _ hz hm hm_pos ↦ greenKernelDEvalLeft_branch2_decomp hT hb ha₁ ha₂ hd₁ P hC_ρt2
      (fun k hk ↦ (hrhott2 k hk).2.2.2.1) hz hm hm_pos
  have hc_le_32 : c_den ≤ s_min / 32 := min_le_left _ _
  have hc_same1 : c_den ≤ s₁ / 12 := (min_le_right _ _).trans ((min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  have hc_same2 : c_den ≤ s₂ / 12 := (min_le_right _ _).trans ((min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  have hc_cross : c_den ≤ c_sep * s_min / 32 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C_all, hC_all, fun n k z₁ z₂ hz₁ hz₂ x hx ↦ ?_⟩
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  by_cases hbox : n < N_tail ∧ k < N_tail
  · have hdiff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ (N_tail : ℝ) + 1 := by
      have hn' : (n : ℝ) ≤ (N_tail : ℝ) := by exact_mod_cast hbox.1.le
      have hk' : (k : ℝ) ≤ (N_tail : ℝ) := by exact_mod_cast hbox.2.le
      have h1 : |(n : ℝ) - (k : ℝ)| ≤ (N_tail : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hn', hk', Nat.cast_nonneg (α := ℝ) n,
          Nat.cast_nonneg (α := ℝ) k]
      linarith only [h1]
    have hdiff_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
    have h1 := hint_b n k z₁ z₂ x hz₁ hz₂ hx
    rw [le_div_iff₀ hdiff_pos]
    calc
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ * (|(n : ℝ) - (k : ℝ)| + 1)
          ≤ (C_int * P.theta n * P.theta k) * ((N_tail : ℝ) + 1) :=
            mul_le_mul h1 hdiff_le hdiff_pos.le (by positivity)
      _ = (C_int * ((N_tail : ℝ) + 1)) * P.theta n * P.theta k := by ring
      _ ≤ C_box * P.theta n * P.theta k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_int) hthn) hthk
      _ ≤ C_all * P.theta n * P.theta k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hthn) hthk
  · have hboth_le : max (C_int * (2 * (M_diag : ℝ) + 1)) C_wr ≤ C_all := by
      refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC_int
    by_cases hk_t : N_tail ≤ k
    · by_cases hn_p : n < N_pref
      · exact (greenKernelDEvalLeft_pref_tail P hC_φ.le hC_φ'.le hc_den hc_le_32 hs_min
          (min_le_left _ _) (min_le_right _ _) hE_max (le_max_left _ _) (le_max_right _ _)
          hR0 rfl hM_req1 hM_req2 hM_K (le_max_left _ _) (le_max_right _ _)
          hphi hphi' hpref_norm hb1 hb2 hn_p hk_t hz₁ hz₂ hx).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hthn) hthk)
            (by positivity))
      · push Not at hn_p
        exact (greenKernelDEvalLeft_both_tail P hC_int hC_φ.le hC_φ'.le hc_den hc_same1 hc_same2
          hc_cross hc_sep hs₁ hs₂ hs_min (min_le_left _ _) (min_le_right _ _) hE_max
          (le_max_left _ _) (le_max_right _ _) rfl hM_req1 hM_req2 hM_K hM_4E hM_csep hM_diag_le
          hphi hphi' hint_b hb1 hb2 hray hn_p (le_trans (le_max_left _ _) hk_t) hz₁ hz₂ hx).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hboth_le hthn) hthk)
            (by positivity))
    · push Not at hk_t
      have hn_t : N_tail ≤ n := by omega
      by_cases hk_p : k < N_pref
      · rw [greenKernelDEvalLeft_symm, abs_sub_comm (n : ℝ) (k : ℝ),
          mul_assoc C_all (P.theta n) (P.theta k), mul_comm (P.theta n) (P.theta k),
          ← mul_assoc C_all (P.theta k) (P.theta n)]
        exact (greenKernelDEvalLeft_pref_tail P hC_φ.le hC_φ'.le hc_den hc_le_32 hs_min
          (min_le_left _ _) (min_le_right _ _) hE_max (le_max_left _ _) (le_max_right _ _)
          hR0 rfl hM_req1 hM_req2 hM_K (le_max_left _ _) (le_max_right _ _)
          hphi hphi' hpref_norm hb1 hb2 hk_p hn_t hz₂ hz₁ hx).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hthk) hthn)
            (by positivity))
      · push Not at hk_p
        exact (greenKernelDEvalLeft_both_tail P hC_int hC_φ.le hC_φ'.le hc_den hc_same1 hc_same2
          hc_cross hc_sep hs₁ hs₂ hs_min (min_le_left _ _) (min_le_right _ _) hE_max
          (le_max_left _ _) (le_max_right _ _) rfl hM_req1 hM_req2 hM_K hM_4E hM_csep hM_diag_le
          hphi hphi' hint_b hb1 hb2 hray (le_trans (le_max_left _ _) hn_t) hk_p hz₁ hz₂ hx).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hboth_le hthn) hthk)
            (by positivity))

end Papers.arxiv_2402_05697
