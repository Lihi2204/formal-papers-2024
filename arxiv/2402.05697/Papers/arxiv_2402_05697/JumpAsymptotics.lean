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

public import Papers.arxiv_2402_05697.SectorBounds

/-!
# Jump-Propagated Cramer-Rule Asymptotics on `[b, T]` and `[0, b]`

This module establishes the jump-propagated Cramer-rule asymptotics for `φ^{(ν)}(x, ρ²)` on
`[b, T]` and `ψ^{(ν)}(x, ρ²)` on `[0, b]` across the interior jump at `b` (Eq. (1.3)), following
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `phi_sector_asymptotics_right`, `phi_asymptotics_right`: uniform Cramer-rule asymptotics of
  `φ^{(ν)}(x, ρ²)` on `[b, T]`.
* `psi_sector_asymptotics_left`, `psi_asymptotics_left`: uniform Cramer-rule asymptotics of
  `ψ^{(ν)}(x, ρ²)` on `[0, b]`, with the exact derivative sign `(∓ i ρ a₁)^ν` multiplying
  `exp(± i ρ a₁ (b - x))`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 170–188: jump-propagated
  Cramer-rule asymptotics of `φ^{(ν)}` on `[b, T]` and `ψ^{(ν)}` on `[0, b]`.

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), lines 182 and 187 (statement
  discrepancy): in the asymptotic formula for `ψ^{(ν)}(x, λ)` on `[0, b]`, `main.tex` writes
  `(i ρ a₁)^ν` multiplying `exp(i ρ a₁ (b - x))` and `(-i ρ a₁)^ν` multiplying
  `exp(-i ρ a₁ (b - x))`. Differentiating `exp(± i ρ a₁ (b - x))` with respect to `x` reverses
  the sign to `(∓ i ρ a₁)^ν`, proved in `psi_sector_asymptotics_left` and `psi_asymptotics_left`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma birkhoff_jump_cramer {q : ℝ → ℂ} {a_out ρ : ℂ} {c d x₀ : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a_out ≠ 0) (hρ : 1 ≤ ‖ρ‖)
    {K C₀ : ℝ} (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hr : 6 * K + 1 ≤ ‖ρ‖)
    {y y' e₁ e₁' e₂ e₂' : ℝ → ℂ}
    (hy : IsIntervalODESol q a_out (ρ ^ 2) c d y y')
    (he₁ : IsIntervalODESol q a_out (ρ ^ 2) c d e₁ e₁')
    (he₂ : IsIntervalODESol q a_out (ρ ^ 2) c d e₂ e₂')
    (hx₀ : x₀ ∈ Icc c d)
    (hasymp : ∀ x ∈ Icc c d,
      ‖e₁ x * Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₁' x / (Complex.I * ρ * a_out) *
          Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₂ x * Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₂' x / (-Complex.I * ρ * a_out) *
          Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖)
    {α_in β_in γ_in Ep_in En_in : ℂ}
    (hωp : α_in * a_out + β_in ≠ 0) (hωm : α_in * a_out - β_in ≠ 0)
    {η₁ η₂ ζ₁ ζ₂ : ℂ}
    (hη₁ : ‖η₁‖ ≤ C₀ / ‖ρ‖) (hη₂ : ‖η₂‖ ≤ C₀ / ‖ρ‖)
    (hζ₁ : ‖ζ₁‖ ≤ C₀ / ‖ρ‖) (hζ₂ : ‖ζ₂‖ ≤ C₀ / ‖ρ‖)
    (hyx₀ : y x₀ = (1 / 2 : ℂ) * (α_in * Ep_in * (1 + η₁) + α_in * En_in * (1 + η₂)))
    (hy'x₀ : y' x₀ = (1 / 2 : ℂ) *
      ((Complex.I * ρ * β_in) * Ep_in * (1 + ζ₁) -
       (Complex.I * ρ * β_in) * En_in * (1 + ζ₂)) +
      (γ_in / 2) * (Ep_in * (1 + η₁) + En_in * (1 + η₂))) :
    let ωp := α_in * a_out + β_in
    let ωm := α_in * a_out - β_in
    let C_CK := C₀ + K + C₀ * K
    let M_num := ‖α_in * a_out‖ * C_CK + ‖β_in‖ * C_CK + ‖γ_in‖ * (1 + C₀) * (1 + K)
    let C₁ := M_num / min ‖ωp‖ ‖ωm‖ + 6 * K + (M_num / min ‖ωp‖ ‖ωm‖) * (6 * K)
    let C := C₁ + K + C₁ * K
    ∀ x ∈ Icc c d, ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
      ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
      ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
      y x = (4 * a_out)⁻¹ *
        ((ωp * Ep_in * (1 + ε₁₁) + ωm * En_in * (1 + ε₁₂)) *
            Complex.exp (Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)) +
         (ωm * Ep_in * (1 + ε₂₁) + ωp * En_in * (1 + ε₂₂)) *
            Complex.exp (-Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ))) ∧
      y' x = (4 * a_out)⁻¹ *
        ((ωp * Ep_in * (1 + δ₁₁) + ωm * En_in * (1 + δ₁₂)) *
            (Complex.I * ρ * a_out) *
            Complex.exp (Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)) +
         (ωm * Ep_in * (1 + δ₂₁) + ωp * En_in * (1 + δ₂₂)) *
            (-Complex.I * ρ * a_out) *
            Complex.exp (-Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ))) := by
  intro ωp ωm C_CK M_num C₁ C x hx
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha_x₀ := hasymp x₀ hx₀
  obtain ⟨u₁₀, v₁₀, u₂₀, v₂₀, hu₁₀, hv₁₀, hu₂₀, hv₂₀, he₁₀, he₁'₀, he₂₀, he₂'₀⟩ :=
    birkhoff_pair_extract ((x₀ - c : ℝ) : ℂ) ha hρ_ne ha_x₀.1 ha_x₀.2.1 ha_x₀.2.2.1 ha_x₀.2.2.2
  set Ep₀ := Complex.exp (Complex.I * ρ * a_out * ((x₀ - c : ℝ) : ℂ))
  set En₀ := Complex.exp (-Complex.I * ρ * a_out * ((x₀ - c : ℝ) : ℂ))
  have hE₀_mul : Ep₀ * En₀ = 1 := by
    simp only [Ep₀, En₀, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  set W₀ := wronskian e₁ e₁' e₂ e₂' x₀
  have hW_asymp : W₀ ≠ 0 ∧ ‖W₀ / (-2 * Complex.I * ρ * a_out) - 1‖ ≤ (3 * K) / ‖ρ‖ := by
    have hfac : -2 * Complex.I * ρ * a_out ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) hρ_ne)
        ha
    have hw_eq : W₀ = (-2 * Complex.I * ρ * a_out) *
        (1 + (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2) := by
      simp only [W₀, wronskian_apply, he₁₀, he₁'₀, he₂₀, he₂'₀]
      calc
        (1 + u₁₀) * Ep₀ * ((-Complex.I * ρ * a_out) * (1 + v₂₀) * En₀) -
            (Complex.I * ρ * a_out) * (1 + v₁₀) * Ep₀ * ((1 + u₂₀) * En₀)
            = (-Complex.I * ρ * a_out) * ((1 + u₁₀) * (1 + v₂₀) + (1 + v₁₀) * (1 + u₂₀)) *
                (Ep₀ * En₀) := by ring
        _ = (-2 * Complex.I * ρ * a_out) *
              (1 + (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2) := by
            rw [hE₀_mul, mul_one]; ring
    have hK_le : K / ‖ρ‖ ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hp1 : ‖u₁₀ + v₂₀ + u₁₀ * v₂₀‖ ≤ (9 / 4) * (K / ‖ρ‖) := by
      have huv : ‖u₁₀ * v₂₀‖ ≤ (K / ‖ρ‖) * (1 / 4) := by
        rw [norm_mul]
        exact mul_le_mul hu₁₀ (hv₂₀.trans hK_le) (norm_nonneg _) (div_nonneg hK (by linarith))
      calc
        ‖u₁₀ + v₂₀ + u₁₀ * v₂₀‖ ≤ ‖u₁₀ + v₂₀‖ + ‖u₁₀ * v₂₀‖ := norm_add_le _ _
        _ ≤ ‖u₁₀‖ + ‖v₂₀‖ + ‖u₁₀ * v₂₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ K / ‖ρ‖ + K / ‖ρ‖ + (K / ‖ρ‖) * (1 / 4) := add_le_add (add_le_add hu₁₀ hv₂₀) huv
        _ = (9 / 4) * (K / ‖ρ‖) := by ring
    have hp2 : ‖v₁₀ + u₂₀ + v₁₀ * u₂₀‖ ≤ (9 / 4) * (K / ‖ρ‖) := by
      have hvu : ‖v₁₀ * u₂₀‖ ≤ (K / ‖ρ‖) * (1 / 4) := by
        rw [norm_mul]
        exact mul_le_mul hv₁₀ (hu₂₀.trans hK_le) (norm_nonneg _) (div_nonneg hK (by linarith))
      calc
        ‖v₁₀ + u₂₀ + v₁₀ * u₂₀‖ ≤ ‖v₁₀ + u₂₀‖ + ‖v₁₀ * u₂₀‖ := norm_add_le _ _
        _ ≤ ‖v₁₀‖ + ‖u₂₀‖ + ‖v₁₀ * u₂₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ K / ‖ρ‖ + K / ‖ρ‖ + (K / ‖ρ‖) * (1 / 4) := add_le_add (add_le_add hv₁₀ hu₂₀) hvu
        _ = (9 / 4) * (K / ‖ρ‖) := by ring
    have herr_le : ‖(u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2‖ ≤ (3 * K) / ‖ρ‖ := by
      rw [norm_div, Complex.norm_ofNat,
        show u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀ =
          (u₁₀ + v₂₀ + u₁₀ * v₂₀) + (v₁₀ + u₂₀ + v₁₀ * u₂₀) by ring]
      have hsum : ‖(u₁₀ + v₂₀ + u₁₀ * v₂₀) + (v₁₀ + u₂₀ + v₁₀ * u₂₀)‖ ≤
          (9 / 2) * (K / ‖ρ‖) := by
        calc
          ‖(u₁₀ + v₂₀ + u₁₀ * v₂₀) + (v₁₀ + u₂₀ + v₁₀ * u₂₀)‖
              ≤ ‖u₁₀ + v₂₀ + u₁₀ * v₂₀‖ + ‖v₁₀ + u₂₀ + v₁₀ * u₂₀‖ := norm_add_le _ _
          _ ≤ (9 / 4) * (K / ‖ρ‖) + (9 / 4) * (K / ‖ρ‖) := add_le_add hp1 hp2
          _ = (9 / 2) * (K / ‖ρ‖) := by ring
      have hnn : 0 ≤ K / ‖ρ‖ := div_nonneg hK (by linarith)
      calc
        ‖(u₁₀ + v₂₀ + u₁₀ * v₂₀) + (v₁₀ + u₂₀ + v₁₀ * u₂₀)‖ / 2
            ≤ ((9 / 2) * (K / ‖ρ‖)) / 2 := by gcongr
        _ = (9 / 4) * (K / ‖ρ‖) := by ring
        _ ≤ 3 * (K / ‖ρ‖) := by linarith
        _ = (3 * K) / ‖ρ‖ := by ring
    have hunit_ne : (1 + (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2) ≠ 0 := by
      intro h0
      have hnorm0 : ‖(1 : ℂ) + (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2‖ = 0 := by
        rw [h0, norm_zero]
      have hrev := norm_sub_norm_le (1 : ℂ) (-((u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2))
      rw [sub_neg_eq_add, norm_one, norm_neg, hnorm0] at hrev
      have h34 : (3 * K) / ‖ρ‖ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    refine ⟨hw_eq ▸ mul_ne_zero hfac hunit_ne, ?_⟩
    rw [hw_eq]
    have hdiv : (-2 * Complex.I * ρ * a_out) *
        (1 + (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2) /
        (-2 * Complex.I * ρ * a_out) - 1 =
        (u₁₀ + v₂₀ + u₁₀ * v₂₀ + v₁₀ + u₂₀ + v₁₀ * u₂₀) / 2 := by
      field_simp [hfac]; ring
    rw [hdiv]; exact herr_le
  set den := W₀ / (-2 * Complex.I * ρ * a_out)
  have h1m_den : ‖(1 - den) - 0‖ ≤ (3 * K) / ‖ρ‖ := by
    rw [sub_zero, norm_sub_rev]; exact hW_asymp.2
  obtain ⟨hden_ne, hinv_den⟩ :=
    oneAdd_div_norm (by positivity) (by positivity) (by linarith : 2 * (3 * K) + 1 ≤ ‖ρ‖)
      h1m_den hW_asymp.2
  set α_den : ℂ := 1 / den - 1
  have hα_den : ‖α_den‖ ≤ (6 * K) / ‖ρ‖ := by
    have heq : α_den = (1 - den) / den - 0 := by
      dsimp only [α_den]; field_simp [hden_ne]; ring
    rw [heq]
    have h2 : (2 * (3 * K + ‖(0 : ℂ)‖ * (3 * K))) / ‖ρ‖ = (6 * K) / ‖ρ‖ := by
      rw [norm_zero, zero_mul, add_zero]; ring
    exact hinv_den.trans_eq h2
  have hden_inv_eq : den⁻¹ = 1 + α_den := by dsimp only [α_den]; rw [one_div]; ring
  obtain ⟨hm11_eq, hm11⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁ hv₂₀
  obtain ⟨hm12_eq, hm12⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂ hv₂₀
  obtain ⟨hn11_eq, hn11⟩ := oneAdd_mul_norm hC₀ hK hρ hζ₁ hu₂₀
  obtain ⟨hn12_eq, hn12⟩ := oneAdd_mul_norm hC₀ hK hρ hζ₂ hu₂₀
  obtain ⟨hm21_eq, hm21⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁ hv₁₀
  obtain ⟨hm22_eq, hm22⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂ hv₁₀
  obtain ⟨hn21_eq, hn21⟩ := oneAdd_mul_norm hC₀ hK hρ hζ₁ hu₁₀
  obtain ⟨hn22_eq, hn22⟩ := oneAdd_mul_norm hC₀ hK hρ hζ₂ hu₁₀
  have hC_CK : 0 ≤ C_CK := by positivity
  have hM_num : 0 ≤ M_num := by positivity
  have hmω_pos : 0 < min ‖ωp‖ ‖ωm‖ := lt_min (norm_pos_iff.mpr hωp) (norm_pos_iff.mpr hωm)
  have hrem_bound : ∀ {a_t b_t g_t : ℂ},
      ‖a_t‖ ≤ C_CK / ‖ρ‖ → ‖b_t‖ ≤ C_CK / ‖ρ‖ → ‖g_t‖ ≤ (1 + C₀) * (1 + K) →
      ‖α_in * a_out * a_t + β_in * b_t + (γ_in / (Complex.I * ρ)) * g_t‖ ≤ M_num / ‖ρ‖ := by
    intro a_t b_t g_t hat hbt hgt
    have hg_div : ‖(γ_in / (Complex.I * ρ)) * g_t‖ ≤ (‖γ_in‖ * (1 + C₀) * (1 + K)) / ‖ρ‖ := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul]
      calc
        ‖γ_in‖ / ‖ρ‖ * ‖g_t‖ ≤ ‖γ_in‖ / ‖ρ‖ * ((1 + C₀) * (1 + K)) := by gcongr
        _ = (‖γ_in‖ * (1 + C₀) * (1 + K)) / ‖ρ‖ := by ring
    calc
      ‖α_in * a_out * a_t + β_in * b_t + (γ_in / (Complex.I * ρ)) * g_t‖
          ≤ ‖α_in * a_out * a_t‖ + ‖β_in * b_t‖ + ‖(γ_in / (Complex.I * ρ)) * g_t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖α_in * a_out‖ * (C_CK / ‖ρ‖) + ‖β_in‖ * (C_CK / ‖ρ‖) +
            (‖γ_in‖ * (1 + C₀) * (1 + K)) / ‖ρ‖ := by
        rw [norm_mul (α_in * a_out) a_t, norm_mul β_in b_t]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hat (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hbt (norm_nonneg _))) hg_div
      _ = M_num / ‖ρ‖ := by dsimp only [M_num]; ring
  set m11 := η₁ + v₂₀ + η₁ * v₂₀
  set m12 := η₂ + v₂₀ + η₂ * v₂₀
  set n11 := ζ₁ + u₂₀ + ζ₁ * u₂₀
  set n12 := ζ₂ + u₂₀ + ζ₂ * u₂₀
  set m21 := η₁ + v₁₀ + η₁ * v₁₀
  set m22 := η₂ + v₁₀ + η₂ * v₁₀
  set n21 := ζ₁ + u₁₀ + ζ₁ * u₁₀
  set n22 := ζ₂ + u₁₀ + ζ₂ * u₁₀
  set r₁₁ := α_in * a_out * m11 + β_in * n11 + (γ_in / (Complex.I * ρ)) * ((1 + η₁) * (1 + u₂₀))
  set r₁₂ := α_in * a_out * m12 - β_in * n12 + (γ_in / (Complex.I * ρ)) * ((1 + η₂) * (1 + u₂₀))
  set r₂₁ := α_in * a_out * m21 - β_in * n21 - (γ_in / (Complex.I * ρ)) * ((1 + η₁) * (1 + u₁₀))
  set r₂₂ := α_in * a_out * m22 + β_in * n22 - (γ_in / (Complex.I * ρ)) * ((1 + η₂) * (1 + u₁₀))
  have h1u₂ : ‖1 + u₂₀‖ ≤ 1 + K := norm_one_add_le_of_div hK hρ hu₂₀
  have h1u₁ : ‖1 + u₁₀‖ ≤ 1 + K := norm_one_add_le_of_div hK hρ hu₁₀
  have h1η₁ : ‖1 + η₁‖ ≤ 1 + C₀ := norm_one_add_le_of_div hC₀ hρ hη₁
  have h1η₂ : ‖1 + η₂‖ ≤ 1 + C₀ := norm_one_add_le_of_div hC₀ hρ hη₂
  have hr₁₁ : ‖r₁₁‖ ≤ M_num / ‖ρ‖ :=
    hrem_bound hm11 hn11
      (by rw [norm_mul]; exact mul_le_mul h1η₁ h1u₂ (norm_nonneg _) (by positivity))
  have hr₁₂ : ‖r₁₂‖ ≤ M_num / ‖ρ‖ := by
    have heq : r₁₂ = α_in * a_out * m12 + β_in * (-n12) +
        (γ_in / (Complex.I * ρ)) * ((1 + η₂) * (1 + u₂₀)) := by dsimp only [r₁₂]; ring
    rw [heq]
    exact hrem_bound hm12 (by simpa using hn12)
      (by rw [norm_mul]; exact mul_le_mul h1η₂ h1u₂ (norm_nonneg _) (by positivity))
  have hr₂₁ : ‖r₂₁‖ ≤ M_num / ‖ρ‖ := by
    have heq : r₂₁ = α_in * a_out * m21 + β_in * (-n21) +
        (γ_in / (Complex.I * ρ)) * (-((1 + η₁) * (1 + u₁₀))) := by dsimp only [r₂₁]; ring
    rw [heq]
    exact hrem_bound hm21 (by simpa using hn21)
      (by rw [norm_neg, norm_mul]; exact mul_le_mul h1η₁ h1u₁ (norm_nonneg _) (by positivity))
  have hr₂₂ : ‖r₂₂‖ ≤ M_num / ‖ρ‖ := by
    have heq : r₂₂ = α_in * a_out * m22 + β_in * n22 +
        (γ_in / (Complex.I * ρ)) * (-((1 + η₂) * (1 + u₁₀))) := by dsimp only [r₂₂]; ring
    rw [heq]
    exact hrem_bound hm22 hn22
      (by rw [norm_neg, norm_mul]; exact mul_le_mul h1η₂ h1u₁ (norm_nonneg _) (by positivity))
  have hdiv_ω : ∀ {r_c ω : ℂ}, min ‖ωp‖ ‖ωm‖ ≤ ‖ω‖ → ‖r_c‖ ≤ M_num / ‖ρ‖ →
      ‖r_c / ω‖ ≤ (M_num / min ‖ωp‖ ‖ωm‖) / ‖ρ‖ := by
    intro r_c ω hω hrc
    rw [norm_div]
    calc
      ‖r_c‖ / ‖ω‖ ≤ (M_num / ‖ρ‖) / min ‖ωp‖ ‖ωm‖ :=
        div_le_div₀ (by positivity) hrc hmω_pos hω
      _ = (M_num / min ‖ωp‖ ‖ωm‖) / ‖ρ‖ := by ring
  obtain ⟨hq₁₁_eq, hq₁₁⟩ := oneAdd_mul_norm (div_nonneg hM_num hmω_pos.le) (by positivity) hρ
    (hdiv_ω (min_le_left _ _) hr₁₁) hα_den
  obtain ⟨hq₁₂_eq, hq₁₂⟩ := oneAdd_mul_norm (div_nonneg hM_num hmω_pos.le) (by positivity) hρ
    (hdiv_ω (min_le_right _ _) hr₁₂) hα_den
  obtain ⟨hq₂₁_eq, hq₂₁⟩ := oneAdd_mul_norm (div_nonneg hM_num hmω_pos.le) (by positivity) hρ
    (hdiv_ω (min_le_right _ _) hr₂₁) hα_den
  obtain ⟨hq₂₂_eq, hq₂₂⟩ := oneAdd_mul_norm (div_nonneg hM_num hmω_pos.le) (by positivity) hρ
    (hdiv_ω (min_le_left _ _) hr₂₂) hα_den
  set q₁₁ := r₁₁ / ωp + α_den + r₁₁ / ωp * α_den
  set q₁₂ := r₁₂ / ωm + α_den + r₁₂ / ωm * α_den
  set q₂₁ := r₂₁ / ωm + α_den + r₂₁ / ωm * α_den
  set q₂₂ := r₂₂ / ωp + α_den + r₂₂ / ωp * α_den
  set num₁ := (wronskian y y' e₂ e₂' x₀ / (-2 * Complex.I * ρ * a_out)) * Ep₀
  set num₂ := (wronskian e₁ e₁' y y' x₀ / (-2 * Complex.I * ρ * a_out)) * En₀
  have hnum₁_eq : num₁ = (4 * a_out)⁻¹ * (Ep_in * (ωp + r₁₁) + En_in * (ωm + r₁₂)) := by
    simp only [num₁, wronskian_apply, hyx₀, hy'x₀, he₂₀, he₂'₀, r₁₁, r₁₂, ωp, ωm]
    have hid : ((1 / 2 : ℂ) * (α_in * Ep_in * (1 + η₁) + α_in * En_in * (1 + η₂)) *
          ((-Complex.I * ρ * a_out) * (1 + v₂₀) * En₀) -
        ((1 / 2 : ℂ) * ((Complex.I * ρ * β_in) * Ep_in * (1 + ζ₁) -
            (Complex.I * ρ * β_in) * En_in * (1 + ζ₂)) +
          (γ_in / 2) * (Ep_in * (1 + η₁) + En_in * (1 + η₂))) * ((1 + u₂₀) * En₀)) /
        (-2 * Complex.I * ρ * a_out) * Ep₀ =
        (4 * a_out)⁻¹ * (Ep_in * (α_in * a_out * ((1 + η₁) * (1 + v₂₀)) +
            β_in * ((1 + ζ₁) * (1 + u₂₀)) +
            (γ_in / (Complex.I * ρ)) * ((1 + η₁) * (1 + u₂₀))) +
          En_in * (α_in * a_out * ((1 + η₂) * (1 + v₂₀)) -
            β_in * ((1 + ζ₂) * (1 + u₂₀)) +
            (γ_in / (Complex.I * ρ)) * ((1 + η₂) * (1 + u₂₀)))) * (Ep₀ * En₀) := by
      field_simp [ha, hρ_ne]; ring
    rw [hid, hE₀_mul, mul_one, hm11_eq, hm12_eq, hn11_eq, hn12_eq]; ring
  have hnum₂_eq : num₂ = (4 * a_out)⁻¹ * (Ep_in * (ωm + r₂₁) + En_in * (ωp + r₂₂)) := by
    simp only [num₂, wronskian_apply, hyx₀, hy'x₀, he₁₀, he₁'₀, r₂₁, r₂₂, ωp, ωm]
    have hid : ((1 + u₁₀) * Ep₀ * ((1 / 2 : ℂ) * ((Complex.I * ρ * β_in) * Ep_in * (1 + ζ₁) -
            (Complex.I * ρ * β_in) * En_in * (1 + ζ₂)) +
          (γ_in / 2) * (Ep_in * (1 + η₁) + En_in * (1 + η₂))) -
        (Complex.I * ρ * a_out) * (1 + v₁₀) * Ep₀ *
          ((1 / 2 : ℂ) * (α_in * Ep_in * (1 + η₁) + α_in * En_in * (1 + η₂)))) /
        (-2 * Complex.I * ρ * a_out) * En₀ =
        (4 * a_out)⁻¹ * (Ep_in * (α_in * a_out * ((1 + η₁) * (1 + v₁₀)) -
            β_in * ((1 + ζ₁) * (1 + u₁₀)) -
            (γ_in / (Complex.I * ρ)) * ((1 + η₁) * (1 + u₁₀))) +
          En_in * (α_in * a_out * ((1 + η₂) * (1 + v₁₀)) +
            β_in * ((1 + ζ₂) * (1 + u₁₀)) -
            (γ_in / (Complex.I * ρ)) * ((1 + η₂) * (1 + u₁₀)))) * (Ep₀ * En₀) := by
      field_simp [ha, hρ_ne]; ring
    rw [hid, hE₀_mul, mul_one, hm21_eq, hm22_eq, hn21_eq, hn22_eq]; ring
  let c₁ := wronskian y y' e₂ e₂' x₀ / W₀
  let c₂ := wronskian e₁ e₁' y y' x₀ / W₀
  have hc₁_eq : c₁ = (4 * a_out)⁻¹ *
      (ωp * Ep_in * (1 + q₁₁) + ωm * En_in * (1 + q₁₂)) * En₀ := by
    have h1 : c₁ = num₁ * den⁻¹ * En₀ := by
      dsimp only [c₁, num₁, den, W₀]
      calc
        wronskian y y' e₂ e₂' x₀ / W₀ = (wronskian y y' e₂ e₂' x₀ / W₀) * (Ep₀ * En₀) := by
          rw [hE₀_mul, mul_one]
        _ = _ := by field_simp [ha, hρ_ne]; ring
    rw [h1, hnum₁_eq, hden_inv_eq]
    have hmul1 : (ωp + r₁₁) * (1 + α_den) = ωp * (1 + q₁₁) := by
      have hdiv : ωp * (1 + r₁₁ / ωp) = ωp + r₁₁ := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hωp]
      rw [← hq₁₁_eq, ← mul_assoc, hdiv]
    have hmul2 : (ωm + r₁₂) * (1 + α_den) = ωm * (1 + q₁₂) := by
      have hdiv : ωm * (1 + r₁₂ / ωm) = ωm + r₁₂ := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hωm]
      rw [← hq₁₂_eq, ← mul_assoc, hdiv]
    calc
      (4 * a_out)⁻¹ * (Ep_in * (ωp + r₁₁) + En_in * (ωm + r₁₂)) * (1 + α_den) * En₀
          = (4 * a_out)⁻¹ *
              (Ep_in * ((ωp + r₁₁) * (1 + α_den)) + En_in * ((ωm + r₁₂) * (1 + α_den))) * En₀ := by
            ring
      _ = _ := by rw [hmul1, hmul2]; ring
  have hc₂_eq : c₂ = (4 * a_out)⁻¹ *
      (ωm * Ep_in * (1 + q₂₁) + ωp * En_in * (1 + q₂₂)) * Ep₀ := by
    have h1 : c₂ = num₂ * den⁻¹ * Ep₀ := by
      dsimp only [c₂, num₂, den, W₀]
      calc
        wronskian e₁ e₁' y y' x₀ / W₀ = (wronskian e₁ e₁' y y' x₀ / W₀) * (Ep₀ * En₀) := by
          rw [hE₀_mul, mul_one]
        _ = _ := by field_simp [ha, hρ_ne]; ring
    rw [h1, hnum₂_eq, hden_inv_eq]
    have hmul1 : (ωm + r₂₁) * (1 + α_den) = ωm * (1 + q₂₁) := by
      have hdiv : ωm * (1 + r₂₁ / ωm) = ωm + r₂₁ := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hωm]
      rw [← hq₂₁_eq, ← mul_assoc, hdiv]
    have hmul2 : (ωp + r₂₂) * (1 + α_den) = ωp * (1 + q₂₂) := by
      have hdiv : ωp * (1 + r₂₂ / ωp) = ωp + r₂₂ := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hωp]
      rw [← hq₂₂_eq, ← mul_assoc, hdiv]
    calc
      (4 * a_out)⁻¹ * (Ep_in * (ωm + r₂₁) + En_in * (ωp + r₂₂)) * (1 + α_den) * Ep₀
          = (4 * a_out)⁻¹ *
              (Ep_in * ((ωm + r₂₁) * (1 + α_den)) + En_in * ((ωp + r₂₂) * (1 + α_den))) * Ep₀ := by
            ring
      _ = _ := by rw [hmul1, hmul2]; ring
  rcases intervalODESol_cramer hcd hq he₁ he₂ hy hx₀ hW_asymp.1 x hx with ⟨hcram1, hcram2⟩
  change y x = c₁ * e₁ x + c₂ * e₂ x at hcram1
  change y' x = c₁ * e₁' x + c₂ * e₂' x at hcram2
  have ha_x := hasymp x hx
  obtain ⟨u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, he₁x, he₁'x, he₂x, he₂'x⟩ :=
    birkhoff_pair_extract ((x - c : ℝ) : ℂ) ha hρ_ne ha_x.1 ha_x.2.1 ha_x.2.2.1 ha_x.2.2.2
  have hexp_p : En₀ * Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)) := by
    dsimp only [En₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_n : Ep₀ * Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)) := by
    dsimp only [Ep₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hC₁_nn : 0 ≤ C₁ := by positivity
  obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, δ₁₁, δ₁₂, δ₂₁, δ₂₂, hε₁₁, hε₁₂, hε₂₁, hε₂₂,
      hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, hcomb1, hcomb2⟩ :=
    birkhoff_comb_asymp hC₁_nn hK hρ hq₁₁ hq₁₂ hq₂₁ hq₂₂ hu₁ hv₁ hu₂ hv₂
      (4 * a_out)⁻¹ Ep_in En_in ωp ωm ωm ωp
      (Complex.exp (Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)))
      (Complex.I * ρ * a_out)
  refine ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, δ₁₁, δ₁₂, δ₂₁, δ₂₂,
    hε₁₁, hε₁₂, hε₂₁, hε₂₂, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, ?_, ?_⟩
  · rw [hcram1, hc₁_eq, hc₂_eq, he₁x, he₂x, ← hcomb1]
    calc
      (4 * a_out)⁻¹ * (ωp * Ep_in * (1 + q₁₁) + ωm * En_in * (1 + q₁₂)) * En₀ *
            ((1 + u₁) * Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ))) +
          (4 * a_out)⁻¹ * (ωm * Ep_in * (1 + q₂₁) + ωp * En_in * (1 + q₂₂)) * Ep₀ *
            ((1 + u₂) * Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))
          = (4 * a_out)⁻¹ * (ωp * Ep_in * (1 + q₁₁) + ωm * En_in * (1 + q₁₂)) *
              ((1 + u₁) * (En₀ * Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))) +
            (4 * a_out)⁻¹ * (ωm * Ep_in * (1 + q₂₁) + ωp * En_in * (1 + q₂₂)) *
              ((1 + u₂) * (Ep₀ * Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))) := by
            ring
      _ = _ := by rw [hexp_p, hexp_n]
  · rw [hcram2, hc₁_eq, hc₂_eq, he₁'x, he₂'x]
    calc
      (4 * a_out)⁻¹ * (ωp * Ep_in * (1 + q₁₁) + ωm * En_in * (1 + q₁₂)) * En₀ *
            ((Complex.I * ρ * a_out) * (1 + v₁) *
              Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ))) +
          (4 * a_out)⁻¹ * (ωm * Ep_in * (1 + q₂₁) + ωp * En_in * (1 + q₂₂)) * Ep₀ *
            ((-Complex.I * ρ * a_out) * (1 + v₂) *
              Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))
          = (4 * a_out)⁻¹ * (ωp * Ep_in * (1 + q₁₁) + ωm * En_in * (1 + q₁₂)) *
              ((Complex.I * ρ * a_out) * (1 + v₁) *
                (En₀ * Complex.exp (Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))) +
            (4 * a_out)⁻¹ * (ωm * Ep_in * (1 + q₂₁) + ωp * En_in * (1 + q₂₂)) *
              ((-Complex.I * ρ * a_out) * (1 + v₂) *
                (Ep₀ * Complex.exp (-Complex.I * ρ * a_out * ((x - c : ℝ) : ℂ)))) := by
            ring
      _ = (4 * a_out)⁻¹ *
            ((ωp * Ep_in * (1 + δ₁₁) + ωm * En_in * (1 + δ₁₂)) *
                (Complex.I * ρ * a_out) *
                Complex.exp (Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ)) +
             (ωm * Ep_in * (1 + δ₂₁) + ωp * En_in * (1 + δ₂₂)) *
                (-Complex.I * ρ * a_out) *
                Complex.exp (-Complex.I * ρ * a_out * ((x - x₀ : ℝ) : ℂ))) := by
            rw [hexp_p, hexp_n]
            simpa only [neg_mul] using hcomb2

/-- Uniform Cramer-rule sector asymptotics of `φ(x, ρ²)` and `φ'(x, ρ²)` on `[b, T]`. -/
theorem phi_sector_asymptotics_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
      ρ ∈ closure (sectorS L.a₁ L.a₂ j) → ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T, ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        L.phiRight (ρ ^ 2) x = (4 * L.a₂)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₁₁) +
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₁₂)) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) +
           (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₂₂)) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ))) ∧
        L.phiDerivRight (ρ ^ 2) x = (4 * L.a₂)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₁₁) +
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₁₂)) *
              (Complex.I * ρ * L.a₂) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) +
           (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₂₂)) *
              (-Complex.I * ρ * L.a₂) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ))) := by
  obtain ⟨ρL, hρL, CL, hCL, hphiL⟩ := phi_sector_asymptotics_left L F
  set K := F.asympConst
  have hK : 0 ≤ K := F.asympConst_nonneg
  set C_CK := CL + K + CL * K
  set M_num := ‖L.d₁ * L.a₂‖ * C_CK + ‖L.a₁ / L.d₁‖ * C_CK + ‖L.d₂‖ * (1 + CL) * (1 + K)
  set C₁ := M_num / min ‖L.omegaPlusL‖ ‖L.omegaMinusL‖ + 6 * K +
    (M_num / min ‖L.omegaPlusL‖ ‖L.omegaMinusL‖) * (6 * K)
  set C := C₁ + K + C₁ * K
  set ρ₀ := max (max ρL F.rhoMin) (6 * K + 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, le_trans hρL (le_trans (le_max_left _ _) (le_max_left _ _)), C, hC,
    fun j ρ hρ_sec hρ_norm x hx ↦ ?_⟩
  have hρ_L : ρL ≤ ‖ρ‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_6K : 6 * K + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρL hρ_L
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hη₁, hη₂, hζ₁, hζ₂, hphi_b, hphi'_b⟩ :=
    hphiL j ρ hρ_sec hρ_L L.b (right_mem_Icc.mpr L.hb_pos.le)
  have hasymp : ∀ t ∈ Icc L.b L.T,
      ‖F.eRight j 0 ρ t * Complex.exp (-Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤
        K / ‖ρ‖ ∧
      ‖F.eDerivRight j 0 ρ t / (Complex.I * ρ * L.a₂) *
          Complex.exp (-Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eRight j 1 ρ t * Complex.exp (Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤
        K / ‖ρ‖ ∧
      ‖F.eDerivRight j 1 ρ t / (-Complex.I * ρ * L.a₂) *
          Complex.exp (Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ := by
    intro t ht
    have ha0 := F.eRight_asymp j 0 ρ hρ_sec hρ_min t ht
    have ha1 := F.eRight_asymp j 1 ρ hρ_sec hρ_min t ht
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
    exact ⟨ha0.1, ha0.2, ha1.1, ha1.2⟩
  have hωp : L.d₁ * L.a₂ + L.a₁ / L.d₁ ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hωm : L.d₁ * L.a₂ - L.a₁ / L.d₁ ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have hyb : L.phiRight (ρ ^ 2) L.b = (1 / 2 : ℂ) *
      (L.d₁ * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + η₁) +
       L.d₁ * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + η₂)) := by
    rw [L.phiRight_b, hphi_b, L.l₁_def]; ring
  have hy'b : L.phiDerivRight (ρ ^ 2) L.b = (1 / 2 : ℂ) *
      ((Complex.I * ρ * (L.a₁ / L.d₁)) *
          Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ζ₁) -
       (Complex.I * ρ * (L.a₁ / L.d₁)) *
          Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ζ₂)) +
      (L.d₂ / 2) * (Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + η₁) +
        Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + η₂)) := by
    rw [L.phiDerivRight_b, hphi_b, hphi'_b, L.l₁_def]; ring
  have hcr := birkhoff_jump_cramer L.hb_lt.le L.hq_int_right L.ha₂_ne hρ_1 hK hCL hρ_6K
    (L.phi_isJumpODESol (ρ ^ 2)).2.1 (F.eRight_sol j 0 ρ hρ_sec hρ_min)
    (F.eRight_sol j 1 ρ hρ_sec hρ_min) (left_mem_Icc.mpr L.hb_lt.le)
    hasymp hωp hωm hη₁ hη₂ hζ₁ hζ₂ hyb hy'b x hx
  simpa only [← L.omegaPlusL_apply, ← L.omegaMinusL_apply] using hcr

/-- Uniform sector-free asymptotics of `φ(x, ρ²)` and `φ'(x, ρ²)` on `[b, T]` for `ρ₀ ≤ ‖ρ‖`. -/
theorem phi_asymptotics_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T, ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        L.phiRight (ρ ^ 2) x = (4 * L.a₂)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₁₁) +
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₁₂)) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) +
           (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + ε₂₂)) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ))) ∧
        L.phiDerivRight (ρ ^ 2) x = (4 * L.a₂)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₁₁) +
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₁₂)) *
              (Complex.I * ρ * L.a₂) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) +
           (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (1 + δ₂₂)) *
              (-Complex.I * ρ * L.a₂) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ))) := by
  obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ := phi_sector_asymptotics_right L F
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_closure_sectorS_univ L ρ
  exact hsec j ρ hj hρ x hx

/-- Uniform Cramer-rule sector asymptotics of `ψ(x, ρ²)` and `ψ'(x, ρ²)` on `[0, b]`, with the
exact derivative sign `(∓ i ρ a₁)^ν` multiplying `exp(± i ρ a₁ (b - x))`. -/
theorem psi_sector_asymptotics_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
      ρ ∈ closure (sectorS L.a₁ L.a₂ j) → ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        L.psiLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₁) -
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₂)) *
              Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
           (-L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₂)) *
              Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) ∧
        L.psiDerivLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₁) -
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₂)) *
              (-Complex.I * ρ * L.a₁) *
              Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
           (-L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₂)) *
              (Complex.I * ρ * L.a₁) *
              Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) := by
  obtain ⟨ρR, hρR, CR, hCR, hpsiR⟩ := psi_sector_asymptotics_right L F
  set K := F.asympConst
  have hK : 0 ≤ K := F.asympConst_nonneg
  set α_in : ℂ := L.d₁⁻¹
  set β_in : ℂ := -L.d₁ * L.a₂
  set γ_in : ℂ := -L.d₂
  set C_CK := CR + K + CR * K
  set M_num := ‖α_in * L.a₁‖ * C_CK + ‖β_in‖ * C_CK + ‖γ_in‖ * (1 + CR) * (1 + K)
  set ωp := α_in * L.a₁ + β_in
  set ωm := α_in * L.a₁ - β_in
  set C₁ := M_num / min ‖ωp‖ ‖ωm‖ + 6 * K + (M_num / min ‖ωp‖ ‖ωm‖) * (6 * K)
  set C := C₁ + K + C₁ * K
  set ρ₀ := max (max ρR F.rhoMin) (6 * K + 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, le_trans hρR (le_trans (le_max_left _ _) (le_max_left _ _)), C, hC,
    fun j ρ hρ_sec hρ_norm x hx ↦ ?_⟩
  have hρ_R : ρR ≤ ‖ρ‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_6K : 6 * K + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρR hρ_R
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hη₁, hη₂, hζ₁, hζ₂, hpsi_b, hpsi'_b⟩ :=
    hpsiR j ρ hρ_sec hρ_R L.b (left_mem_Icc.mpr L.hb_lt.le)
  have hasymp : ∀ t ∈ Icc 0 L.b,
      ‖F.eLeft j 0 ρ t * Complex.exp (-Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eDerivLeft j 0 ρ t / (Complex.I * ρ * L.a₁) *
          Complex.exp (-Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eLeft j 1 ρ t * Complex.exp (Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eDerivLeft j 1 ρ t / (-Complex.I * ρ * L.a₁) *
          Complex.exp (Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ := by
    intro t ht
    have ha0 := F.eLeft_asymp j 0 ρ hρ_sec hρ_min t ht
    have ha1 := F.eLeft_asymp j 1 ρ hρ_sec hρ_min t ht
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
    simpa only [sub_zero] using And.intro ha0.1 (And.intro ha0.2 (And.intro ha1.1 ha1.2))
  have hωp_eq : ωp = -L.omegaMinusL := by
    dsimp only [ωp, α_in, β_in]; rw [L.omegaMinusL_apply, inv_eq_one_div]; ring
  have hωm_eq : ωm = L.omegaPlusL := by
    dsimp only [ωm, α_in, β_in]; rw [L.omegaPlusL_apply, inv_eq_one_div]; ring
  have hωp : ωp ≠ 0 := hωp_eq ▸ neg_ne_zero.mpr IsRegularJumpSL.omegaMinus_ne
  have hωm : ωm ≠ 0 := hωm_eq ▸ IsRegularJumpSL.omegaPlus_ne
  have hyb : L.psiLeft (ρ ^ 2) L.b = (1 / 2 : ℂ) *
      (α_in * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + η₁) +
       α_in * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + η₂)) := by
    rw [L.psiLeft_b, hpsi_b, L.l₂_def]; dsimp only [α_in]; ring
  have hy'b : L.psiDerivLeft (ρ ^ 2) L.b = (1 / 2 : ℂ) *
      ((Complex.I * ρ * β_in) * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ζ₁) -
       (Complex.I * ρ * β_in) * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ζ₂)) +
      (γ_in / 2) * (Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + η₁) +
        Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + η₂)) := by
    rw [L.psiDerivLeft_b, hpsi_b, hpsi'_b, L.l₂_def]; dsimp only [β_in, γ_in]; ring
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, b₁₁, b₁₂, b₂₁, b₂₂,
      ha₁₁, ha₁₂, ha₂₁, ha₂₂, hb₁₁, hb₁₂, hb₂₁, hb₂₂, hpsi_x, hpsi'_x⟩ :=
    birkhoff_jump_cramer L.hb_pos.le L.hq_int_left L.ha₁_ne hρ_1 hK hCR hρ_6K
      (L.psi_isJumpODESol (ρ ^ 2)).1 (F.eLeft_sol j 0 ρ hρ_sec hρ_min)
      (F.eLeft_sol j 1 ρ hρ_sec hρ_min) (right_mem_Icc.mpr L.hb_pos.le)
      hasymp hωp hωm hη₁ hη₂ hζ₁ hζ₂ hyb hy'b x hx
  have hexp_p : Complex.exp (Complex.I * ρ * L.a₁ * ((x - L.b : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have hexp_n : Complex.exp (-Complex.I * ρ * L.a₁ * ((x - L.b : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  dsimp only [ωp, ωm] at hωp_eq hωm_eq
  refine ⟨a₂₁, a₂₂, a₁₁, a₁₂, b₂₁, b₂₂, b₁₁, b₁₂,
    ha₂₁, ha₂₂, ha₁₁, ha₁₂, hb₂₁, hb₂₂, hb₁₁, hb₁₂, ?_, ?_⟩
  · rw [hpsi_x, hωp_eq, hωm_eq, hexp_p, hexp_n]; ring
  · rw [hpsi'_x, hωp_eq, hωm_eq, hexp_p, hexp_n]; ring

/-- Uniform sector-free asymptotics of `ψ(x, ρ²)` and `ψ'(x, ρ²)` on `[0, b]` for `ρ₀ ≤ ‖ρ‖`. -/
theorem psi_asymptotics_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        L.psiLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₁) -
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₂)) *
              Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
           (-L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₂)) *
              Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) ∧
        L.psiDerivLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₁) -
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₂)) *
              (-Complex.I * ρ * L.a₁) *
              Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
           (-L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₂)) *
              (Complex.I * ρ * L.a₁) *
              Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) := by
  obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ := psi_sector_asymptotics_left L F
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_closure_sectorS_univ L ρ
  exact hsec j ρ hj hρ x hx

end Papers.arxiv_2402_05697
