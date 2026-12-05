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

public import Papers.arxiv_2402_05697.WeylSequenceAsymptotics

/-!
# Eigenfunction Estimates Along Both Spectral Branches (Eq. (2.10))

This module establishes the uniform eigenfunction estimates of Eq. (2.10) across the entire
spatial interval $[0, T]$ (both $[0, b]$ and $[b, T]$) for V. A. Yurko, *"Global Solution of the
Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `phi_branch1_bound_left`: uniform bound $|\varphi(x, \lambda_{k1})| \le C$ for all
  $k \in \mathbb{N}$ and $x \in [0, b]$.
* `phi_branch1_bound_right`: uniform bound $|\varphi(x, \lambda_{k1})| \le C$ for all
  $k \in \mathbb{N}$ and $x \in [b, T]$, derived via the exact eigenvalue identity
  $\varphi(x, \lambda_{k1}) = \Delta_0(\lambda_{k1})^{-1}\psi(x, \lambda_{k1})$.
* `phi_branch2_bounds`: uniform exponential growth bound
  $|\varphi(x, \lambda_{k2})| \le C\exp(-k\pi r_1 l_1 \cos\alpha / (r_2 l_2))$ for all
  $k \in \mathbb{N}$ and all $x \in [0, T]$.
* `eigenfunction_bounds_eq_2_10`: combined Eq. (2.10) package for both spectral branches on
  $[0, b]$ and $[b, T]$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 261–267 (Eq. (2.10)).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Auxiliary finite-prefix uniform bound for `φ` on `[c, d]` over `k < k₀`. -/
private lemma exists_bound_finset_continuousOn {c d : ℝ} (f : ℕ → ℝ → ℂ) (k₀ : ℕ)
    (hcont : ∀ k < k₀, ContinuousOn (f k) (Icc c d)) :
    ∃ M ≥ (0 : ℝ), ∀ k < k₀, ∀ x ∈ Icc c d, ‖f k x‖ ≤ M := by
  have hex : ∀ k : Fin k₀, ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc c d, ‖f k x‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont k k.isLt)
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM_nn hM using hex
  refine ⟨∑ k : Fin k₀, M k, Finset.sum_nonneg fun k _ ↦ hM_nn k, fun k hk x hx ↦ ?_⟩
  let idx : Fin k₀ := ⟨k, hk⟩
  have hle : M idx ≤ ∑ j : Fin k₀, M j :=
    Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ idx)
  exact (hM idx x hx).trans hle

/-- **Eq. (2.10a) on `[0, b]`**: `|φ(x, λ_{k1})| ≤ C` uniformly for all `k : ℕ` and `x ∈ [0, b]`. -/
theorem phi_branch1_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ C > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ Icc 0 L.b,
      ‖L.phiLeft (L.lambdaBranch1 k) x‖ ≤ C := by
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨C_φ, hC_φ, hφ⟩ := phi_expGrowth_bound_left L F
  obtain ⟨k₀, C_ρ, hC_ρ, hrho⟩ := rhoBranch1_asymptotics L F
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set M_im : ℝ := |(C₁ * L.a₁).im| + C_ρ * ‖L.a₁‖
  have hM_im : 0 ≤ M_im := by positivity
  obtain ⟨M_fin, hM_fin, hfin⟩ := exists_bound_finset_continuousOn
    (fun k ↦ L.phiLeft (L.lambdaBranch1 k)) (max k₀ 1)
    (fun k _ ↦ (L.phi_isJumpODESol (L.lambdaBranch1 k)).1.1)
  set C_tail : ℝ := C_φ * Real.exp (M_im * L.l₁)
  set C : ℝ := max C_tail (M_fin + 1)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun k x hx ↦ ?_⟩
  by_cases hk : k < max k₀ 1
  · exact (hfin k hk x hx).trans (le_trans (by linarith) (le_max_right _ _))
  · push Not at hk
    have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
    have hρ_dist : ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ C_ρ :=
      (hrho k hk₀).2.2.2.1.trans (div_le_self hC_ρ hk1)
    have him_c : (L.asympRhoBranch1 k * L.a₁).im = (C₁ * L.a₁).im := by
      have hmul : L.asympRhoBranch1 k * L.a₁ =
          ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
        rw [L.asympRhoBranch1_def, add_mul]
        have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
        push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
      rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
    have him_le : |(L.rhoBranch1 k * L.a₁).im| ≤ M_im := by
      have hsplit : (L.rhoBranch1 k * L.a₁).im =
          (L.asympRhoBranch1 k * L.a₁).im + ((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im := by
        have : L.rhoBranch1 k * L.a₁ =
            L.asympRhoBranch1 k * L.a₁ + (L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁ := by ring
        rw [this, Complex.add_im]
      rw [hsplit, him_c]
      have h2 : |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im| ≤ C_ρ * ‖L.a₁‖ := by
        calc
          |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im|
              ≤ ‖(L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁‖ := Complex.abs_im_le_norm _
          _ = ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ C_ρ * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    have hE_le : ‖expGrowthE L.a₁ (L.rhoBranch1 k) x‖ ≤ Real.exp (M_im * L.l₁) := by
      rw [norm_expGrowthE]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul him_le hx.2 hx.1 hM_im
    rw [L.lambdaBranch1_def]
    calc
      ‖L.phiLeft (L.rhoBranch1 k ^ 2) x‖ ≤ C_φ * ‖expGrowthE L.a₁ (L.rhoBranch1 k) x‖ :=
        hφ (L.rhoBranch1 k) x hx
      _ ≤ C_φ * Real.exp (M_im * L.l₁) := mul_le_mul_of_nonneg_left hE_le hC_φ.le
      _ ≤ C := le_max_left _ _

/-- **Eq. (2.10a) on `[b, T]`**: `|φ(x, λ_{k1})| ≤ C` uniformly for all `k : ℕ` and `x ∈ [b, T]`.
Uses `φ(x, λ_{k1}) = Δ₀(λ_{k1})⁻¹ · ψ(x, λ_{k1})` together with the sharp lower bound on
`|Δ₀(λ_{k1})|` and the upper bound on `|ψ(x, λ_{k1})|`. -/
theorem phi_branch1_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ C > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ Icc L.b L.T,
      ‖L.phiRight (L.lambdaBranch1 k) x‖ ≤ C := by
  let F := canonicalBirkhoffSectorFSS L
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := psi_expGrowth_bound_right L F
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch1_asymptotics L F
  obtain ⟨k_d0, C_d0, hC_d0, hd0⟩ := charDeltaZero_branch1_asymptotics L
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set μ₁ : ℝ := (Real.pi / L.l₁) * (-L.a₂ / L.a₁).im
  have hμ₁ : 0 < μ₁ := mul_pos (div_pos Real.pi_pos L.hl₁_pos) (im_neg_a2_div_a1_pos L)
  set M_im : ℝ := |(C₁ * L.a₁).im| + C_ρ * ‖L.a₁‖
  have hM_im : 0 ≤ M_im := by positivity
  set k_cut : ℕ := max (max k_rho k_d0)
    (max (Nat.ceil (2 * C_d0) + 1)
      (max (Nat.ceil ((|(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖) / μ₁) + 1) 1))
  obtain ⟨M_fin, hM_fin, hfin⟩ := exists_bound_finset_continuousOn
    (fun k ↦ L.phiRight (L.lambdaBranch1 k)) k_cut
    (fun k _ ↦ (L.phi_isJumpODESol (L.lambdaBranch1 k)).2.1.1)
  set c_low : ℝ := (1 / 2) * (‖L.omegaMinusL‖ / (2 * ‖L.a₁‖)) * Real.exp (-M_im * L.l₁)
  have hc_low_pos : 0 < c_low := by
    have hwm_p : 0 < ‖L.omegaMinusL‖ := norm_pos_iff.mpr hwm
    have ha₁_p : 0 < ‖L.a₁‖ := norm_pos_iff.mpr L.ha₁_ne
    positivity
  set C_tail : ℝ := C_ψ / c_low
  set C : ℝ := max C_tail (M_fin + 1)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun k x hx ↦ ?_⟩
  by_cases hk : k < k_cut
  · exact (hfin k hk x hx).trans (le_trans (by linarith) (le_max_right _ _))
  · push Not at hk
    have hk_rho : k_rho ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
    have hk_d0 : k_d0 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hk))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hΔ_k : L.charDelta (L.lambdaBranch1 k) = 0 := (hrho k hk_rho).2.1
    have hρ_dist : ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ C_ρ :=
      (hrho k hk_rho).2.2.2.1.trans (div_le_self hC_ρ hk1)
    have him2_nonneg : 0 ≤ (L.rhoBranch1 k * L.a₂).im := by
      have hmul : L.asympRhoBranch1 k * L.a₂ =
          (((k : ℝ) * (Real.pi / L.l₁) : ℝ) : ℂ) * (-L.a₂ / L.a₁) + C₁ * L.a₂ := by
        rw [L.asympRhoBranch1_def, add_mul]
        have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
        push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
      have hc_im : (L.asympRhoBranch1 k * L.a₂).im = μ₁ * (k : ℝ) + (C₁ * L.a₂).im := by
        rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        dsimp only [μ₁]; ring
      have hsplit : (L.rhoBranch1 k * L.a₂).im =
          (L.asympRhoBranch1 k * L.a₂).im + ((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂).im := by
        have : L.rhoBranch1 k * L.a₂ =
            L.asympRhoBranch1 k * L.a₂ + (L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂ := by ring
        rw [this, Complex.add_im]
      have herr : |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂).im| ≤ C_ρ * ‖L.a₂‖ := by
        calc
          |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂).im|
              ≤ ‖(L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂‖ := Complex.abs_im_le_norm _
          _ = ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ * ‖L.a₂‖ := norm_mul _ _
          _ ≤ C_ρ * ‖L.a₂‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
      have hk_im : (|(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖) / μ₁ ≤ (k : ℝ) := by
        have hnat : Nat.ceil ((|(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖) / μ₁) + 1 ≤ k :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hk))
        have hcast : ((Nat.ceil ((|(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖) / μ₁) : ℕ) : ℝ) + 1 ≤
            (k : ℝ) := by exact_mod_cast hnat
        linarith [Nat.le_ceil ((|(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖) / μ₁)]
      have hμk : |(C₁ * L.a₂).im| + C_ρ * ‖L.a₂‖ ≤ μ₁ * (k : ℝ) :=
        ((div_le_iff₀ hμ₁).mp hk_im).trans_eq (mul_comm _ _)
      rw [hsplit, hc_im]
      linarith [neg_abs_le (C₁ * L.a₂).im,
        neg_abs_le ((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₂).im]
    have him1_le : |(L.rhoBranch1 k * L.a₁).im| ≤ M_im := by
      have him_c : (L.asympRhoBranch1 k * L.a₁).im = (C₁ * L.a₁).im := by
        have hmul : L.asympRhoBranch1 k * L.a₁ =
            ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
          rw [L.asympRhoBranch1_def, add_mul]
          have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
          push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
        rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
      have hsplit : (L.rhoBranch1 k * L.a₁).im =
          (L.asympRhoBranch1 k * L.a₁).im + ((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im := by
        have : L.rhoBranch1 k * L.a₁ =
            L.asympRhoBranch1 k * L.a₁ + (L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁ := by ring
        rw [this, Complex.add_im]
      rw [hsplit, him_c]
      have h2 : |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im| ≤ C_ρ * ‖L.a₁‖ := by
        calc
          |((L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁).im|
              ≤ ‖(L.rhoBranch1 k - L.asympRhoBranch1 k) * L.a₁‖ := Complex.abs_im_le_norm _
          _ = ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ C_ρ * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    set lead : ℂ := -(L.omegaMinusL / (2 * L.a₁)) *
      Complex.exp (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)) *
      Complex.exp (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
    have hlead_ne : lead ≠ 0 := by
      dsimp only [lead]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hwm
        (mul_ne_zero two_ne_zero L.ha₁_ne))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hCd0_half : C_d0 / (k : ℝ) ≤ 1 / 2 := by
      have hnat : Nat.ceil (2 * C_d0) + 1 ≤ k :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
      have hcast : ((Nat.ceil (2 * C_d0) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      have h1 : 2 * C_d0 ≤ (k : ℝ) := by linarith [Nat.le_ceil (2 * C_d0)]
      rw [div_le_iff₀ hk_pos]; linarith
    have hratio_ge : 1 / 2 ≤ ‖L.charDeltaZero (L.lambdaBranch1 k) / lead‖ := by
      have h1 := (hd0 k hk_d0).trans hCd0_half
      have htri := norm_sub_norm_le (1 : ℂ) (1 - L.charDeltaZero (L.lambdaBranch1 k) / lead)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
      linarith
    have hlead_norm : ‖lead‖ ≥ (‖L.omegaMinusL‖ / (2 * ‖L.a₁‖)) *
        Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂) * Real.exp (-M_im * L.l₁) := by
      dsimp only [lead]
      rw [norm_mul, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat,
        Complex.norm_exp, Complex.norm_exp]
      have hre2 : (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)).re =
          (L.rhoBranch1 k * L.a₂).im * L.l₂ := by simp [Complex.mul_re]; ring
      have hre1 : (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ)).re =
          -((L.rhoBranch1 k * L.a₁).im * L.l₁) := by simp [Complex.mul_re]; ring
      rw [hre2, hre1]
      have hexp1 : Real.exp (-M_im * L.l₁) ≤ Real.exp (-((L.rhoBranch1 k * L.a₁).im * L.l₁)) := by
        apply Real.exp_le_exp.mpr
        have hle := le_abs_self (L.rhoBranch1 k * L.a₁).im
        nlinarith [L.hl₁_pos]
      exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hd0_ge : c_low * Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂) ≤
        ‖L.charDeltaZero (L.lambdaBranch1 k)‖ := by
      have hmul : ‖L.charDeltaZero (L.lambdaBranch1 k)‖ =
          ‖L.charDeltaZero (L.lambdaBranch1 k) / lead‖ * ‖lead‖ := by
        rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hlead_ne)]
      rw [hmul]
      calc
        c_low * Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂)
            = (1 / 2) * ((‖L.omegaMinusL‖ / (2 * ‖L.a₁‖)) *
                Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂) * Real.exp (-M_im * L.l₁)) := by
              dsimp only [c_low]; ring
        _ ≤ ‖L.charDeltaZero (L.lambdaBranch1 k) / lead‖ * ‖lead‖ :=
              mul_le_mul hratio_ge hlead_norm (by positivity) (by positivity)
    have hphi_eq : L.phiRight (L.lambdaBranch1 k) x =
        (L.charDeltaZero (L.lambdaBranch1 k))⁻¹ * L.psiRight (L.lambdaBranch1 k) x := by
      have h1 := ((phi_eq_phiRight_T_mul_psi L hΔ_k).2 x hx).1
      rw [h1, charDeltaZero_eq_inv_phiRight_T L hΔ_k, inv_inv]
    have hpsi_le : ‖L.psiRight (L.lambdaBranch1 k) x‖ ≤
        C_ψ * Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂) := by
      have h1 : ‖L.psiRight (L.lambdaBranch1 k) x‖ ≤
          C_ψ * ‖expGrowthE L.a₂ (L.rhoBranch1 k) (L.T - x)‖ := by
        rw [L.lambdaBranch1_def]; exact hψ (L.rhoBranch1 k) x hx
      rw [norm_expGrowthE, abs_of_nonneg him2_nonneg] at h1
      have hTx : L.T - x ≤ L.l₂ := by rw [L.l₂_def]; linarith [hx.1]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTx him2_nonneg)) hC_ψ.le)
    rw [hphi_eq, norm_mul, norm_inv, inv_mul_eq_div]
    calc
      ‖L.psiRight (L.lambdaBranch1 k) x‖ / ‖L.charDeltaZero (L.lambdaBranch1 k)‖
          ≤ (C_ψ * Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂)) /
              (c_low * Real.exp ((L.rhoBranch1 k * L.a₂).im * L.l₂)) :=
            div_le_div₀ (by positivity) hpsi_le (by positivity) hd0_ge
      _ = C_tail := by
            dsimp only [C_tail]
            field_simp [hc_low_pos.ne', (Real.exp_pos _).ne']
      _ ≤ C := le_max_left _ _

/-- **Eq. (2.10b) on `[0, b]` and `[b, T]`**:
`‖φ(x, λ_{k2})‖ ≤ C · exp(-k π r₁ l₁ cos α / (r₂ l₂))` for all `k : ℕ` and all `x ∈ [0, T]`. -/
theorem phi_branch2_bounds (L : JumpSturmLiouville) [IsRegularJumpSL L]
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) :
    let α : ℝ := φ₁ - φ₂ + Real.pi / 2
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      (∀ x ∈ Icc 0 L.b,
        ‖L.phiLeft (L.lambdaBranch2 k) x‖ ≤
          C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) ∧
      (∀ x ∈ Icc L.b L.T,
        ‖L.phiRight (L.lambdaBranch2 k) x‖ ≤
          C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) := by
  intro α
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨C_φL, hC_φL, hφL⟩ := phi_expGrowth_bound_left L F
  obtain ⟨C_φR, hC_φR, hφR⟩ := phi_expGrowth_bound_right L F
  obtain ⟨k₀, C_ρ, hC_ρ, hrho⟩ := rhoBranch2_asymptotics L F
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  have hcos_eq : -Real.cos α = Real.sin (φ₁ - φ₂) := by
    have h1 : Real.cos α = -Real.sin (φ₁ - φ₂) := by
      dsimp only [α]; exact Real.cos_add_pi_div_two (φ₁ - φ₂)
    linarith
  have hsin_pos : 0 < Real.sin (φ₁ - φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq_im : (L.a₁ / L.a₂).im = -(r₁ / r₂) * Real.cos α := by
    have hq : L.a₁ / L.a₂ =
      ((r₁ / r₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ₁ - φ₂ : ℝ) : ℂ)) := by
      rw [ha₁, ha₂]
      have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
      have hexp_ne : Complex.exp (Complex.I * (φ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      push_cast
      rw [mul_sub, Complex.exp_sub]
      field_simp [hr₂_ne, hexp_ne]
    rw [hq, mul_comm Complex.I ((φ₁ - φ₂ : ℝ) : ℂ), Complex.exp_mul_I,
      show -(r₁ / r₂) * Real.cos α = (r₁ / r₂) * (-Real.cos α) by ring, hcos_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set M₁ : ℝ := |(C₂ * L.a₁).im| + C_ρ * ‖L.a₁‖
  set M₂ : ℝ := |(C₂ * L.a₂).im| + C_ρ * ‖L.a₂‖
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  obtain ⟨M_finL, hM_finL, hfinL⟩ := exists_bound_finset_continuousOn
    (fun k ↦ L.phiLeft (L.lambdaBranch2 k)) (max k₀ 1)
    (fun k _ ↦ (L.phi_isJumpODESol (L.lambdaBranch2 k)).1.1)
  obtain ⟨M_finR, hM_finR, hfinR⟩ := exists_bound_finset_continuousOn
    (fun k ↦ L.phiRight (L.lambdaBranch2 k)) (max k₀ 1)
    (fun k _ ↦ (L.phi_isJumpODESol (L.lambdaBranch2 k)).2.1.1)
  set C_tailL : ℝ := C_φL * Real.exp (M₁ * L.l₁)
  set C_tailR : ℝ := C_φR * Real.exp (M₁ * L.l₁) * Real.exp (M₂ * L.l₂)
  set C : ℝ := max (max C_tailL C_tailR) (max M_finL M_finR + 1)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by linarith [le_max_left M_finL M_finR]) (le_max_right _ _)
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  have hexp_ge1 : (1 : ℝ) ≤
      Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) := by
    apply Real.one_le_exp
    have heq : -(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂) =
        (k : ℝ) * Real.pi * r₁ * L.l₁ * Real.sin (φ₁ - φ₂) / (r₂ * L.l₂) := by
      rw [← hcos_eq]; ring
    rw [heq]
    have := Real.pi_pos; have := L.hl₁_pos; have := L.hl₂_pos
    positivity
  by_cases hk : k < max k₀ 1
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · calc
        ‖L.phiLeft (L.lambdaBranch2 k) x‖ ≤ M_finL := hfinL k hk x hx
        _ ≤ C * 1 := by
          have h1 : M_finL ≤ max M_finL M_finR := le_max_left _ _
          have h2 : max M_finL M_finR + 1 ≤ C := le_max_right _ _
          linarith
        _ ≤ C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hC_pos.le
    · calc
        ‖L.phiRight (L.lambdaBranch2 k) x‖ ≤ M_finR := hfinR k hk x hx
        _ ≤ C * 1 := by
          have h1 : M_finR ≤ max M_finL M_finR := le_max_right _ _
          have h2 : max M_finL M_finR + 1 ≤ C := le_max_right _ _
          linarith
        _ ≤ C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hC_pos.le
  · push Not at hk
    have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
    have hρ_dist : ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ ≤ C_ρ :=
      (hrho k hk₀).2.2.2.1.trans (div_le_self hC_ρ hk1)
    have hlead_nn : 0 ≤ -(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) := by
      have heq : -(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) =
          (k : ℝ) * Real.pi * r₁ * Real.sin (φ₁ - φ₂) / (r₂ * L.l₂) := by
        rw [← hcos_eq]; ring
      rw [heq]; have := Real.pi_pos; have := L.hl₂_pos; positivity
    have him1_le : |(L.rhoBranch2 k * L.a₁).im| ≤
        -(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) + M₁ := by
      have hmul : L.asympRhoBranch2 k * L.a₁ =
          (((k : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * (L.a₁ / L.a₂) + C₂ * L.a₁ := by
        rw [L.asympRhoBranch2_def, add_mul]
        have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
        push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
      have hc_im : (L.asympRhoBranch2 k * L.a₁).im =
          -(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) + (C₂ * L.a₁).im := by
        rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hq_im]
        ring
      have hsplit : (L.rhoBranch2 k * L.a₁).im =
          (L.asympRhoBranch2 k * L.a₁).im + ((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁).im := by
        have : L.rhoBranch2 k * L.a₁ =
            L.asympRhoBranch2 k * L.a₁ + (L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁ := by ring
        rw [this, Complex.add_im]
      have herr : |((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁).im| ≤ C_ρ * ‖L.a₁‖ := by
        calc
          |((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁).im|
              ≤ ‖(L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁‖ := Complex.abs_im_le_norm _
          _ = ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ C_ρ * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
      rw [hsplit, hc_im]
      have h1 := abs_add_le (-(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂)) (C₂ * L.a₁).im
      have h2 := abs_add_le (-(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) + (C₂ * L.a₁).im)
        ((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₁).im
      rw [abs_of_nonneg hlead_nn] at h1
      dsimp only [M₁]; linarith
    have him2_le : |(L.rhoBranch2 k * L.a₂).im| ≤ M₂ := by
      have him_c : (L.asympRhoBranch2 k * L.a₂).im = (C₂ * L.a₂).im := by
        have hmul : L.asympRhoBranch2 k * L.a₂ =
            (((k : ℝ) * Real.pi / L.l₂ : ℝ) : ℂ) + C₂ * L.a₂ := by
          rw [L.asympRhoBranch2_def, add_mul]
          have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
          push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
        rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
      have hsplit : (L.rhoBranch2 k * L.a₂).im =
          (L.asympRhoBranch2 k * L.a₂).im + ((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂).im := by
        have : L.rhoBranch2 k * L.a₂ =
            L.asympRhoBranch2 k * L.a₂ + (L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂ := by ring
        rw [this, Complex.add_im]
      rw [hsplit, him_c]
      have h2 : |((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂).im| ≤ C_ρ * ‖L.a₂‖ := by
        calc
          |((L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂).im|
              ≤ ‖(L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂‖ := Complex.abs_im_le_norm _
          _ = ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ * ‖L.a₂‖ := norm_mul _ _
          _ ≤ C_ρ * ‖L.a₂‖ := mul_le_mul_of_nonneg_right hρ_dist (norm_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    have hE1_le : ∀ u ∈ Icc 0 L.l₁, ‖expGrowthE L.a₁ (L.rhoBranch2 k) u‖ ≤
        Real.exp (M₁ * L.l₁) *
          Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) := by
      intro u hu
      rw [norm_expGrowthE, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : |(L.rhoBranch2 k * L.a₁).im| * u ≤
          (-(k : ℝ) * Real.pi * r₁ * Real.cos α / (r₂ * L.l₂) + M₁) * L.l₁ :=
        mul_le_mul him1_le hu.2 hu.1 (by linarith)
      exact h1.trans_eq (by ring)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [L.lambdaBranch2_def]
      calc
        ‖L.phiLeft (L.rhoBranch2 k ^ 2) x‖ ≤ C_φL * ‖expGrowthE L.a₁ (L.rhoBranch2 k) x‖ :=
          hφL (L.rhoBranch2 k) x hx
        _ ≤ C_φL * (Real.exp (M₁ * L.l₁) *
              Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) :=
            mul_le_mul_of_nonneg_left (hE1_le x hx) hC_φL.le
        _ = C_tailL * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) := by
            dsimp only [C_tailL]; ring
        _ ≤ C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (Real.exp_pos _).le
    · have hE2_le : ‖expGrowthE L.a₂ (L.rhoBranch2 k) (x - L.b)‖ ≤ Real.exp (M₂ * L.l₂) := by
        rw [norm_expGrowthE]
        apply Real.exp_le_exp.mpr
        have hxb : x - L.b ≤ L.l₂ := by rw [L.l₂_def]; linarith [hx.2]
        exact mul_le_mul him2_le hxb (sub_nonneg.mpr hx.1) hM₂
      rw [L.lambdaBranch2_def]
      calc
        ‖L.phiRight (L.rhoBranch2 k ^ 2) x‖
            ≤ C_φR * ‖expGrowthE L.a₁ (L.rhoBranch2 k) L.l₁‖ *
                ‖expGrowthE L.a₂ (L.rhoBranch2 k) (x - L.b)‖ := hφR (L.rhoBranch2 k) x hx
        _ ≤ C_φR * (Real.exp (M₁ * L.l₁) *
              Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) *
              Real.exp (M₂ * L.l₂) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hE1_le L.l₁ (right_mem_Icc.mpr L.hl₁_pos.le)) hC_φR.le)
              hE2_le (norm_nonneg _) (by positivity)
        _ = C_tailR * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) := by
            dsimp only [C_tailR]; ring
        _ ≤ C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂)) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (Real.exp_pos _).le

/-- Combined **Eq. (2.10)**: uniform eigenfunction estimates for both spectral branches on all of
`[0, b]` and `[b, T]`. -/
theorem eigenfunction_bounds_eq_2_10 (L : JumpSturmLiouville) [IsRegularJumpSL L]
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) :
    let α : ℝ := φ₁ - φ₂ + Real.pi / 2
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      (∀ x ∈ Icc 0 L.b, ‖L.phiLeft (L.lambdaBranch1 k) x‖ ≤ C) ∧
      (∀ x ∈ Icc L.b L.T, ‖L.phiRight (L.lambdaBranch1 k) x‖ ≤ C) ∧
      (∀ x ∈ Icc 0 L.b,
        ‖L.phiLeft (L.lambdaBranch2 k) x‖ ≤
          C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) ∧
      (∀ x ∈ Icc L.b L.T,
        ‖L.phiRight (L.lambdaBranch2 k) x‖ ≤
          C * Real.exp (-(k : ℝ) * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))) := by
  intro α
  obtain ⟨C₁L, _, h1L⟩ := phi_branch1_bound_left L
  obtain ⟨C₁R, _, h1R⟩ := phi_branch1_bound_right L
  obtain ⟨C₂, hC₂, h2⟩ := phi_branch2_bounds L hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂
  set C : ℝ := max (max C₁L C₁R) C₂
  refine ⟨C, lt_of_lt_of_le hC₂ (le_max_right _ _), fun k ↦
    ⟨fun x hx ↦ (h1L k x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
     fun x hx ↦ (h1R k x hx).trans ((le_max_right _ _).trans (le_max_left _ _)),
     fun x hx ↦ (h2 k).1 x hx |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
       (Real.exp_pos _).le),
     fun x hx ↦ (h2 k).2 x hx |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
       (Real.exp_pos _).le)⟩⟩

end Papers.arxiv_2402_05697
