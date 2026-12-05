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

public import Papers.arxiv_2402_05697.JumpAsymptotics

/-!
# Characteristic Function and Weyl Function Asymptotics (Eqs. (2.4)–(2.5), (2.11))

This module establishes the leading characteristic function `charDeltaLead` and uniform Eq. (2.4)
asymptotics of `Δ(ρ²)`, the shrunk-sector and half-plane Eq. (2.5) asymptotics of the Weyl
function `M(ρ²) = ± (i ρ a₁)⁻¹ + O(1/ρ²)`, and the Eq. (2.11) asymptotic recovery and uniqueness
of `a₁`, following V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `charDeltaLead`, `charDeltaLead_def`, `charDelta_sector_asymptotics`, `charDelta_asymptotics`:
  leading characteristic function and Eq. `(2.4)` asymptotics of `Δ(ρ²)`.
* `weylM_sectorSDelta_asymptotics`, `weylM_halfPlane_asymptotics`: Eq. `(2.5)` asymptotics of
  `M(ρ²)` on shrunk sectors `S_{j, δ}` and open half-planes `Π₁^±`.
* `recover_a1_from_weylM`, `eq_a1_of_weylM_eq`: Eq. `(2.11)` ray recovery and uniqueness of `a₁`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 193–205 (Eqs. (2.4)–(2.5))
  and lines 274–275 (Eq. (2.11)): asymptotics of `Δ(ρ²)` and `M(ρ²)` and recovery of `a₁`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Leading Characteristic Function `charDeltaLead` and Eq. (2.4) -/

/-- Leading asymptotic characteristic function `Δ_lead(ρ)` in Eq. (2.4). -/
@[expose]
def charDeltaLead (L : JumpSturmLiouville) (ρ : ℂ) : ℂ :=
  (-Complex.I * ρ / 4) *
    ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) +
      L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁)) *
        Complex.exp (Complex.I * ρ * L.a₂ * L.l₂) -
     (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) +
      L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁)) *
        Complex.exp (-Complex.I * ρ * L.a₂ * L.l₂))

theorem charDeltaLead_def (L : JumpSturmLiouville) (ρ : ℂ) :
    charDeltaLead L ρ =
      (-Complex.I * ρ / 4) *
        ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) +
          L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁)) *
            Complex.exp (Complex.I * ρ * L.a₂ * L.l₂) -
         (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) +
          L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁)) *
            Complex.exp (-Complex.I * ρ * L.a₂ * L.l₂)) := rfl

private lemma norm_exp_prod_le (a₁ a₂ ρ : ℂ) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (s₁ s₂ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ‖Complex.exp (s₁ * Complex.I * ρ * a₁ * (u₁ : ℂ)) *
        Complex.exp (s₂ * Complex.I * ρ * a₂ * (u₂ : ℂ))‖ ≤
      ‖expGrowthE a₁ ρ u₁‖ * ‖expGrowthE a₂ ρ u₂‖ := by
  obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE a₁ ρ hu₁
  obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE a₂ ρ hu₂
  have h1 : ‖Complex.exp (s₁ * Complex.I * ρ * a₁ * (u₁ : ℂ))‖ ≤ ‖expGrowthE a₁ ρ u₁‖ := by
    rcases hs₁ with rfl | rfl
    · simpa only [one_mul] using hp1
    · simpa only [neg_mul, one_mul] using hn1
  have h2 : ‖Complex.exp (s₂ * Complex.I * ρ * a₂ * (u₂ : ℂ))‖ ≤ ‖expGrowthE a₂ ρ u₂‖ := by
    rcases hs₂ with rfl | rfl
    · simpa only [one_mul] using hp2
    · simpa only [neg_mul, one_mul] using hn2
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Eq. (2.4) on each closed sector `closure (sectorS L.a₁ L.a₂ j)` in `[1]` remainder form. -/
theorem charDelta_sector_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
      ρ ∈ closure (sectorS L.a₁ L.a₂ j) → ρ₀ ≤ ‖ρ‖ →
      ∃ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        L.charDelta (ρ ^ 2) = (-Complex.I * ρ / 4) *
          ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) * (1 + δ₁₁) +
            L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁) * (1 + δ₁₂)) *
              Complex.exp (Complex.I * ρ * L.a₂ * L.l₂) -
           (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * L.l₁) * (1 + δ₂₁) +
            L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * L.l₁) * (1 + δ₂₂)) *
              Complex.exp (-Complex.I * ρ * L.a₂ * L.l₂)) := by
  obtain ⟨ρ₀, hρ₀, C₁, hC₁, hphiR⟩ := phi_sector_asymptotics_right L F
  set C := C₁ + ‖L.H‖ * (1 + C₁) / ‖L.a₂‖
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, hρ₀, C, hC, fun j ρ hρ_sec hρ_norm ↦ ?_⟩
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hρ_norm
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, ζ₁₁, ζ₁₂, ζ₂₁, ζ₂₂,
      hε₁₁, hε₁₂, hε₂₁, hε₂₂, hζ₁₁, hζ₁₂, hζ₂₁, hζ₂₂, hphiT, hphi'T⟩ :=
    hphiR j ρ hρ_sec hρ_norm L.T (right_mem_Icc.mpr L.hb_lt.le)
  set δ₁₁ := ζ₁₁ + (L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₁₁)
  set δ₁₂ := ζ₁₂ + (L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₁₂)
  set δ₂₁ := ζ₂₁ - (L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₂₁)
  set δ₂₂ := ζ₂₂ - (L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₂₂)
  have hH_div : ∀ {ε : ℂ}, ‖ε‖ ≤ C₁ / ‖ρ‖ →
      ‖(L.H / (Complex.I * ρ * L.a₂)) * (1 + ε)‖ ≤ (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := by
    intro ε hε
    have h1ε := norm_one_add_le_of_div hC₁ hρ_1 hε
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc
      ‖L.H‖ / (‖ρ‖ * ‖L.a₂‖) * ‖1 + ε‖ ≤ ‖L.H‖ / (‖ρ‖ * ‖L.a₂‖) * (1 + C₁) := by gcongr
      _ = (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := by ring
  have hδ₁₁ : ‖δ₁₁‖ ≤ C / ‖ρ‖ := by
    calc
      ‖δ₁₁‖ ≤ ‖ζ₁₁‖ + ‖(L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₁₁)‖ := norm_add_le _ _
      _ ≤ C₁ / ‖ρ‖ + (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := add_le_add hζ₁₁ (hH_div hε₁₁)
      _ = C / ‖ρ‖ := by dsimp only [C]; ring
  have hδ₁₂ : ‖δ₁₂‖ ≤ C / ‖ρ‖ := by
    calc
      ‖δ₁₂‖ ≤ ‖ζ₁₂‖ + ‖(L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₁₂)‖ := norm_add_le _ _
      _ ≤ C₁ / ‖ρ‖ + (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := add_le_add hζ₁₂ (hH_div hε₁₂)
      _ = C / ‖ρ‖ := by dsimp only [C]; ring
  have hδ₂₁ : ‖δ₂₁‖ ≤ C / ‖ρ‖ := by
    calc
      ‖δ₂₁‖ ≤ ‖ζ₂₁‖ + ‖(L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₂₁)‖ := norm_sub_le _ _
      _ ≤ C₁ / ‖ρ‖ + (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := add_le_add hζ₂₁ (hH_div hε₂₁)
      _ = C / ‖ρ‖ := by dsimp only [C]; ring
  have hδ₂₂ : ‖δ₂₂‖ ≤ C / ‖ρ‖ := by
    calc
      ‖δ₂₂‖ ≤ ‖ζ₂₂‖ + ‖(L.H / (Complex.I * ρ * L.a₂)) * (1 + ε₂₂)‖ := norm_sub_le _ _
      _ ≤ C₁ / ‖ρ‖ + (‖L.H‖ * (1 + C₁) / ‖L.a₂‖) / ‖ρ‖ := add_le_add hζ₂₂ (hH_div hε₂₂)
      _ = C / ‖ρ‖ := by dsimp only [C]; ring
  refine ⟨δ₁₁, δ₁₂, δ₂₁, δ₂₂, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, ?_⟩
  rw [L.charDelta_eq_neg_boundaryV (ρ ^ 2), L.boundaryV_apply, hphiT, hphi'T, ← L.l₂_def]
  dsimp only [δ₁₁, δ₁₂, δ₂₁, δ₂₂]
  field_simp [L.ha₂_ne, hρ_ne]
  ring

/-- Uniform Eq. (2.4) asymptotics `‖Δ(ρ²) - charDeltaLead L ρ‖ ≤ (C / ‖ρ‖) ‖ρ ℰ₁(ρ l₁) ℰ₂(ρ l₂)‖`
valid for all `ρ : ℂ` with `ρ₀ ≤ ‖ρ‖`. -/
theorem charDelta_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ ≤
        (C / ‖ρ‖) * (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) := by
  obtain ⟨ρ₀, hρ₀, C₁, hC₁, hsec⟩ := charDelta_sector_asymptotics L F
  set C := (‖L.omegaPlusL‖ + ‖L.omegaMinusL‖) * C₁ / 2
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_closure_sectorS_univ L ρ
  obtain ⟨δ₁₁, δ₁₂, δ₂₁, δ₂₂, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, hΔ⟩ := hsec j ρ hj hρ
  set Ep₁ := Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))
  set En₁ := Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))
  set Ep₂ := Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  set En₂ := Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  have hdiff : L.charDelta (ρ ^ 2) - charDeltaLead L ρ = (-Complex.I * ρ / 4) *
      (L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂) -
       L.omegaMinusL * δ₂₁ * (Ep₁ * En₂) - L.omegaPlusL * δ₂₂ * (En₁ * En₂)) := by
    rw [hΔ, charDeltaLead_def]; ring
  set Eprod := ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖
  have hE_nn : 0 ≤ Eprod := by positivity
  have hEn₁_eq : En₁ = Complex.exp (-(Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))) := by
    dsimp only [En₁]; congr 1; ring
  have hEn₂_eq : En₂ = Complex.exp (-(Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))) := by
    dsimp only [En₂]; congr 1; ring
  have hpp : ‖Ep₁ * Ep₂‖ ≤ Eprod := by
    simpa only [one_mul] using
      norm_exp_prod_le L.a₁ L.a₂ ρ L.hl₁_pos.le L.hl₂_pos.le 1 1 (Or.inl rfl) (Or.inl rfl)
  have hnp : ‖En₁ * Ep₂‖ ≤ Eprod := by
    rw [hEn₁_eq]
    simpa only [neg_mul, one_mul] using
      norm_exp_prod_le L.a₁ L.a₂ ρ L.hl₁_pos.le L.hl₂_pos.le (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hpn : ‖Ep₁ * En₂‖ ≤ Eprod := by
    rw [hEn₂_eq]
    simpa only [neg_mul, one_mul] using
      norm_exp_prod_le L.a₁ L.a₂ ρ L.hl₁_pos.le L.hl₂_pos.le 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hnn : ‖En₁ * En₂‖ ≤ Eprod := by
    rw [hEn₁_eq, hEn₂_eq]
    simpa only [neg_mul, one_mul] using
      norm_exp_prod_le L.a₁ L.a₂ ρ L.hl₁_pos.le L.hl₂_pos.le (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hterm : ∀ {ω δ E : ℂ}, ‖δ‖ ≤ C₁ / ‖ρ‖ → ‖E‖ ≤ Eprod →
      ‖ω * δ * E‖ ≤ ‖ω‖ * (C₁ / ‖ρ‖) * Eprod := fun {ω δ E} hδ hE ↦ by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)) hE (norm_nonneg _)
      (by positivity)
  have hsum : ‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂) -
      L.omegaMinusL * δ₂₁ * (Ep₁ * En₂) - L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖ ≤
      2 * (‖L.omegaPlusL‖ + ‖L.omegaMinusL‖) * (C₁ / ‖ρ‖) * Eprod := by
    calc
      ‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂) -
          L.omegaMinusL * δ₂₁ * (Ep₁ * En₂) - L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖
          ≤ ‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂) -
              L.omegaMinusL * δ₂₁ * (Ep₁ * En₂)‖ +
            ‖L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖ := norm_sub_le _ _
      _ ≤ (‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂)‖ +
            ‖L.omegaMinusL * δ₂₁ * (Ep₁ * En₂)‖) +
            ‖L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂)‖ + ‖L.omegaMinusL * δ₁₂ * (En₁ * Ep₂)‖ +
            ‖L.omegaMinusL * δ₂₁ * (Ep₁ * En₂)‖) +
            ‖L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (‖L.omegaPlusL‖ * (C₁ / ‖ρ‖) * Eprod + ‖L.omegaMinusL‖ * (C₁ / ‖ρ‖) * Eprod +
            ‖L.omegaMinusL‖ * (C₁ / ‖ρ‖) * Eprod) +
            ‖L.omegaPlusL‖ * (C₁ / ‖ρ‖) * Eprod :=
          add_le_add (add_le_add (add_le_add (hterm hδ₁₁ hpp) (hterm hδ₁₂ hnp))
            (hterm hδ₂₁ hpn)) (hterm hδ₂₂ hnn)
      _ = 2 * (‖L.omegaPlusL‖ + ‖L.omegaMinusL‖) * (C₁ / ‖ρ‖) * Eprod := by ring
  have hpre : ‖-Complex.I * ρ / 4‖ = ‖ρ‖ / 4 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
  rw [hdiff, norm_mul, hpre]
  calc
    (‖ρ‖ / 4) * ‖L.omegaPlusL * δ₁₁ * (Ep₁ * Ep₂) + L.omegaMinusL * δ₁₂ * (En₁ * Ep₂) -
        L.omegaMinusL * δ₂₁ * (Ep₁ * En₂) - L.omegaPlusL * δ₂₂ * (En₁ * En₂)‖
        ≤ (‖ρ‖ / 4) * (2 * (‖L.omegaPlusL‖ + ‖L.omegaMinusL‖) * (C₁ / ‖ρ‖) * Eprod) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (C / ‖ρ‖) * (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) := by
          dsimp only [C, Eprod]; ring

/-! ### Part 2: Weyl Function Asymptotics (Eq. (2.5)) and Leading Weight Recovery (Eq. (2.11)) -/

private lemma sectorSDelta_mem_sectorS_and_im {a₁ a₂ : ℂ} {r₁ r₂ φ₁ φ₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hδ : 0 < δ) (j : Fin 4) {ρ : ℂ} (hρ : ρ ∈ sectorSDelta φ₁ φ₂ δ j) :
    0 < Real.sin δ ∧ ρ ∈ sectorS a₁ a₂ j ∧ ρ ≠ 0 ∧
      min r₁ r₂ * Real.sin δ * ‖ρ‖ ≤ |(ρ * a₁).im| ∧
      min r₁ r₂ * Real.sin δ * ‖ρ‖ ≤ |(ρ * a₂).im| := by
  obtain ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩ := hρ
  have hgap : sectorTheta φ₁ φ₂ j.succ - sectorTheta φ₁ φ₂ j.castSucc < Real.pi := by
    fin_cases j <;> simp <;> linarith
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hsec : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ sectorS a₁ a₂ j := by
    rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ j]
    exact ⟨r, hr, θ, ⟨by linarith, by linarith⟩, rfl⟩
  have hne : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have him := sectorSDelta_im_margin hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ.le j
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩
  have hmin1 : min r₁ r₂ * Real.sin δ * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      r₁ * Real.sin δ * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    gcongr; exact min_le_left _ _
  have hmin2 : min r₁ r₂ * Real.sin δ * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      r₂ * Real.sin δ * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    gcongr; exact min_le_right _ _
  exact ⟨hsin, hsec, hne, hmin1.trans him.1, hmin2.trans him.2⟩

private lemma norm_exp_ratio_le_inv {w : ℂ} {u c r : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hr : 0 < r) (hw : c * r ≤ |w.im|) :
    (∀ s : ℝ, (s = 1 ∧ 0 < w.im ∨ s = -1 ∧ w.im < 0) →
      ‖Complex.exp (s * Complex.I * w * (u : ℂ)) /
          Complex.exp (-s * Complex.I * w * (u : ℂ))‖ ≤ (2 * c * u * r)⁻¹) := by
  rintro s (⟨rfl, him⟩ | ⟨rfl, him⟩)
  · simp only [Complex.ofReal_one, one_mul, neg_mul]
    have heq : Complex.exp (Complex.I * w * (u : ℂ)) /
        Complex.exp (-(Complex.I * w * (u : ℂ))) =
        Complex.exp (2 * Complex.I * w * (u : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hre : (2 * Complex.I * w * (u : ℂ)).re = -(2 * w.im * u) := by
      simp [Complex.mul_re]
    rw [heq, Complex.norm_exp, hre, Real.exp_neg]
    rw [abs_of_pos him] at hw
    have h1 : 2 * c * u * r ≤ 2 * w.im * u := by nlinarith
    have h2 : 2 * w.im * u ≤ Real.exp (2 * w.im * u) := by
      linarith [Real.add_one_le_exp (2 * w.im * u)]
    exact inv_anti₀ (by positivity) (h1.trans h2)
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg]
    have heq : Complex.exp (-(Complex.I * w * (u : ℂ))) /
        Complex.exp (Complex.I * w * (u : ℂ)) =
        Complex.exp (-2 * Complex.I * w * (u : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hre : (-2 * Complex.I * w * (u : ℂ)).re = -(2 * (-w.im) * u) := by
      simp [Complex.mul_re]
    rw [heq, Complex.norm_exp, hre, Real.exp_neg]
    rw [abs_of_neg him] at hw
    have h1 : 2 * c * u * r ≤ 2 * (-w.im) * u := by nlinarith
    have h2 : 2 * (-w.im) * u ≤ Real.exp (2 * (-w.im) * u) := by
      linarith [Real.add_one_le_exp (2 * (-w.im) * u)]
    exact inv_anti₀ (by positivity) (h1.trans h2)

private lemma weylM_sectorSDelta_branch (L : JumpSturmLiouville) {ρ : ℂ} (hρ_ne : ρ ≠ 0)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hρ_C₁ : 2 * C₁ + 1 ≤ ‖ρ‖)
    (s₁ s₂ ω E₁ E₂ : ℂ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ≠ 0) (hω : ω ≠ 0)
    (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (hnum : ‖L.charDeltaZero (ρ ^ 2) / ((4 * L.a₁)⁻¹ * s₁ * s₂ * ω * E₁ * E₂) - 1‖ ≤ C₀ / ‖ρ‖)
    (hden : ‖L.charDelta (ρ ^ 2) / ((Complex.I * ρ / 4) * s₂ * ω * E₁ * E₂) - 1‖ ≤ C₁ / ‖ρ‖) :
    L.charDelta (ρ ^ 2) ≠ 0 ∧
      ‖L.weylM (ρ ^ 2) - s₁ * (Complex.I * ρ * L.a₁)⁻¹‖ ≤
        (2 * (C₀ + C₁) / ‖L.a₁‖) / ‖ρ‖ ^ 2 := by
  have hs₁_ne : s₁ ≠ 0 := by intro h0; rw [h0] at hs₁; norm_num at hs₁
  have hfour : (4 : ℂ) ≠ 0 := by norm_num
  set P₀ := (4 * L.a₁)⁻¹ * s₁ * s₂ * ω * E₁ * E₂
  set P₁ := (Complex.I * ρ / 4) * s₂ * ω * E₁ * E₂
  obtain ⟨hden_ne, hdiv_le⟩ := oneAdd_div_norm hC₀ hC₁ hρ_C₁ hnum hden
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 := fun h0 ↦ hden_ne (by simp [P₁, h0])
  refine ⟨hΔ_ne, ?_⟩
  have hm_eq : L.weylM (ρ ^ 2) - s₁ * (Complex.I * ρ * L.a₁)⁻¹ =
      s₁ * (Complex.I * ρ * L.a₁)⁻¹ *
        ((L.charDeltaZero (ρ ^ 2) / P₀) / (L.charDelta (ρ ^ 2) / P₁) - 1) := by
    rw [L.weylM_def]
    dsimp only [P₀, P₁]
    field_simp [L.ha₁_ne, hρ_ne, hs₁_ne, hs₂, hω, hE₁, hE₂, hΔ_ne, hfour]
  have hs₁_sq_norm : ‖s₁‖ ^ 2 = 1 := by rw [← norm_pow, hs₁, norm_one]
  have hs₁_norm : ‖s₁‖ = 1 :=
    (sq_eq_one_iff.mp hs₁_sq_norm).resolve_right (by linarith [norm_nonneg s₁])
  rw [hm_eq, norm_mul, norm_mul, hs₁_norm, one_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_I, one_mul]
  calc
    (‖ρ‖ * ‖L.a₁‖)⁻¹ * ‖(L.charDeltaZero (ρ ^ 2) / P₀) / (L.charDelta (ρ ^ 2) / P₁) - 1‖
        ≤ (‖ρ‖ * ‖L.a₁‖)⁻¹ * ((2 * (C₀ + ‖(1 : ℂ)‖ * C₁)) / ‖ρ‖) := by gcongr
    _ = (2 * (C₀ + C₁) / ‖L.a₁‖) / ‖ρ‖ ^ 2 := by rw [norm_one, one_mul]; ring

/-- Eq. (2.5) on shrunk sectors `S_{j, δ}`: for `j ∈ {0, 3}` (`Π₁⁺`),
`M(ρ²) = (i ρ a₁)⁻¹ + O(1/ρ²)`; for `j ∈ {1, 2}` (`Π₁⁻`), `M(ρ²) = -(i ρ a₁)⁻¹ + O(1/ρ²)`. -/
theorem weylM_sectorSDelta_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∀ {r₁ r₂ φ₁ φ₂ δ : ℝ}, 0 < r₁ → 0 < r₂ → 0 ≤ φ₂ → φ₂ < φ₁ → φ₁ < Real.pi →
      L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) →
      L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) →
      0 < δ →
      ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
        ρ ∈ sectorSDelta φ₁ φ₂ δ j → ρ₀ ≤ ‖ρ‖ →
        L.charDelta (ρ ^ 2) ≠ 0 ∧
        (if j = 0 ∨ j = 3 then
          ‖L.weylM (ρ ^ 2) - (Complex.I * ρ * L.a₁)⁻¹‖ ≤ C / ‖ρ‖ ^ 2
        else
          ‖L.weylM (ρ ^ 2) + (Complex.I * ρ * L.a₁)⁻¹‖ ≤ C / ‖ρ‖ ^ 2) := by
  intro r₁ r₂ φ₁ φ₂ δ hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ
  obtain ⟨ρψ, hρψ, Cψ, hCψ, hpsiL⟩ := psi_asymptotics_left L F
  obtain ⟨ρΔ, hρΔ, CΔ, hCΔ, hΔsec⟩ := charDelta_sector_asymptotics L F
  set Rω := max (‖L.omegaMinusL‖ / ‖L.omegaPlusL‖) (‖L.omegaPlusL‖ / ‖L.omegaMinusL‖)
  have hRω : 0 ≤ Rω := by positivity
  set s_δ : ℝ := if 0 < Real.sin δ then Real.sin δ else 1
  have hs_δ : 0 < s_δ := by dsimp only [s_δ]; split_ifs with h <;> [exact h; exact one_pos]
  set m_im := min r₁ r₂ * s_δ
  have hm_im : 0 < m_im := mul_pos (lt_min hr₁ hr₂) hs_δ
  set K₁ := (2 * m_im * L.l₁)⁻¹
  set K₂ := (2 * m_im * L.l₂)⁻¹
  have hK₁ : 0 < K₁ := inv_pos.mpr (mul_pos (mul_pos two_pos hm_im) L.hl₁_pos)
  have hK₂ : 0 < K₂ := inv_pos.mpr (mul_pos (mul_pos two_pos hm_im) L.hl₂_pos)
  set C₀ := Cψ + Rω * K₂ * (1 + Cψ) + Rω * K₁ * (1 + Cψ) + K₁ * (1 + Cψ)
  set C₁ := CΔ + Rω * K₁ * (1 + CΔ) + Rω * K₂ * (1 + CΔ) + K₁ * (1 + CΔ)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  set ρ₀ := max (max (max ρψ ρΔ) (K₂ + 1)) (2 * C₁ + 1)
  have hρ₀ : 1 ≤ ρ₀ := le_trans hρψ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  set C := 2 * (C₀ + C₁) / ‖L.a₁‖
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, hρ₀, C, hC, fun j ρ hρ_mem hρ_norm ↦ ?_⟩
  obtain ⟨hsin, hρ_sec, hρ_ne, him₁, him₂⟩ :=
    sectorSDelta_mem_sectorS_and_im hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ j hρ_mem
  have hm_eq : min r₁ r₂ * Real.sin δ = m_im := by
    dsimp only [m_im, s_δ]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hsin).elim)]
  rw [hm_eq] at him₁ him₂
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  have hρ_ψ : ρψ ≤ ‖ρ‖ := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hρ_norm))
  have hρ_Δ : ρΔ ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hρ_norm))
  have hρ_K₂ : K₂ + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_C₁ : 2 * C₁ + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hρ_norm
  obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, _, _, _, _, hε₁₁, hε₁₂, hε₂₁, hε₂₂, _, _, _, _, hpsi0, _⟩ :=
    hpsiL ρ hρ_ψ 0 (left_mem_Icc.mpr L.hb_pos.le)
  have hsub0 : ((L.b - (0 : ℝ) : ℝ) : ℂ) = (L.l₁ : ℂ) := by rw [sub_zero, L.l₁_def]
  rw [hsub0] at hpsi0
  obtain ⟨δ₁₁, δ₁₂, δ₂₁, δ₂₂, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, hΔ⟩ :=
    hΔsec j ρ (subset_closure hρ_sec) hρ_Δ
  set Ep₁ := Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))
  set En₁ := Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ))
  set Ep₂ := Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  set En₂ := Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  have hEp₁ : Ep₁ ≠ 0 := Complex.exp_ne_zero _
  have hEn₁ : En₁ ≠ 0 := Complex.exp_ne_zero _
  have hEp₂ : Ep₂ ≠ 0 := Complex.exp_ne_zero _
  have hEn₂ : En₂ ≠ 0 := Complex.exp_ne_zero _
  have h1ε₁₁ : ‖1 + ε₁₁‖ ≤ 1 + Cψ := norm_one_add_le_of_div hCψ hρ_1 hε₁₁
  have h1ε₁₂ : ‖1 + ε₁₂‖ ≤ 1 + Cψ := norm_one_add_le_of_div hCψ hρ_1 hε₁₂
  have h1ε₂₁ : ‖1 + ε₂₁‖ ≤ 1 + Cψ := norm_one_add_le_of_div hCψ hρ_1 hε₂₁
  have h1ε₂₂ : ‖1 + ε₂₂‖ ≤ 1 + Cψ := norm_one_add_le_of_div hCψ hρ_1 hε₂₂
  have h1δ₁₁ : ‖1 + δ₁₁‖ ≤ 1 + CΔ := norm_one_add_le_of_div hCΔ hρ_1 hδ₁₁
  have h1δ₁₂ : ‖1 + δ₁₂‖ ≤ 1 + CΔ := norm_one_add_le_of_div hCΔ hρ_1 hδ₁₂
  have h1δ₂₁ : ‖1 + δ₂₁‖ ≤ 1 + CΔ := norm_one_add_le_of_div hCΔ hρ_1 hδ₂₁
  have h1δ₂₂ : ‖1 + δ₂₂‖ ≤ 1 + CΔ := norm_one_add_le_of_div hCΔ hρ_1 hδ₂₂
  have hRω1 : ‖L.omegaMinusL / L.omegaPlusL‖ ≤ Rω := by rw [norm_div]; exact le_max_left _ _
  have hRω2 : ‖L.omegaPlusL / L.omegaMinusL‖ ≤ Rω := by rw [norm_div]; exact le_max_right _ _
  have hZ_bnd : ∀ {Z₁ Z₂ : ℂ}, ‖Z₁‖ ≤ K₁ / ‖ρ‖ → ‖Z₂‖ ≤ K₂ / ‖ρ‖ →
      (∀ (d₀ : ℂ) (_ : ‖d₀‖ ≤ Cψ / ‖ρ‖) (w₁ w₂ : ℂ) (_ : ‖w₁‖ ≤ Rω) (_ : ‖w₂‖ ≤ Rω)
        (a₁ a₂ a₃ : ℂ) (_ : ‖a₁‖ ≤ 1 + Cψ) (_ : ‖a₂‖ ≤ 1 + Cψ) (_ : ‖a₃‖ ≤ 1 + Cψ),
        ‖d₀ - w₁ * Z₂ * a₁ - w₂ * Z₁ * a₂ + Z₁ * Z₂ * a₃‖ ≤ C₀ / ‖ρ‖) ∧
      (∀ (d₀ : ℂ) (_ : ‖d₀‖ ≤ CΔ / ‖ρ‖) (w₁ w₂ : ℂ) (_ : ‖w₁‖ ≤ Rω) (_ : ‖w₂‖ ≤ Rω)
        (a₁ a₂ a₃ : ℂ) (_ : ‖a₁‖ ≤ 1 + CΔ) (_ : ‖a₂‖ ≤ 1 + CΔ) (_ : ‖a₃‖ ≤ 1 + CΔ),
        ‖d₀ + w₁ * Z₁ * a₁ - w₂ * Z₂ * a₂ - Z₁ * Z₂ * a₃‖ ≤ C₁ / ‖ρ‖) := by
    intro Z₁ Z₂ hZ₁ hZ₂
    have hZ₂_le1 : ‖Z₂‖ ≤ 1 := hZ₂.trans ((div_le_iff₀ hρ_pos).mpr (by linarith))
    have hZ₁₂ : ‖Z₁ * Z₂‖ ≤ K₁ / ‖ρ‖ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hZ₂_le1 (norm_nonneg _)).trans (by simpa using hZ₁)
    refine ⟨fun d₀ h0 w₁ w₂ hw₁ hw₂ a₁ a₂ a₃ ha₁ ha₂ ha₃ ↦ ?_,
      fun d₀ h0 w₁ w₂ hw₁ hw₂ a₁ a₂ a₃ ha₁ ha₂ ha₃ ↦ ?_⟩
    · have ht1 : ‖w₁ * Z₂ * a₁‖ ≤ Rω * (K₂ / ‖ρ‖) * (1 + Cψ) := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hw₁ hZ₂ (norm_nonneg _) hRω) ha₁ (norm_nonneg _)
          (by positivity)
      have ht2 : ‖w₂ * Z₁ * a₂‖ ≤ Rω * (K₁ / ‖ρ‖) * (1 + Cψ) := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hw₂ hZ₁ (norm_nonneg _) hRω) ha₂ (norm_nonneg _)
          (by positivity)
      have ht3 : ‖Z₁ * Z₂ * a₃‖ ≤ (K₁ / ‖ρ‖) * (1 + Cψ) := by
        rw [norm_mul]
        exact mul_le_mul hZ₁₂ ha₃ (norm_nonneg _) (by positivity)
      calc
        ‖d₀ - w₁ * Z₂ * a₁ - w₂ * Z₁ * a₂ + Z₁ * Z₂ * a₃‖
            ≤ ‖d₀ - w₁ * Z₂ * a₁ - w₂ * Z₁ * a₂‖ + ‖Z₁ * Z₂ * a₃‖ := norm_add_le _ _
        _ ≤ (‖d₀ - w₁ * Z₂ * a₁‖ + ‖w₂ * Z₁ * a₂‖) + ‖Z₁ * Z₂ * a₃‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (‖d₀‖ + ‖w₁ * Z₂ * a₁‖ + ‖w₂ * Z₁ * a₂‖) + ‖Z₁ * Z₂ * a₃‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ ≤ Cψ / ‖ρ‖ + Rω * (K₂ / ‖ρ‖) * (1 + Cψ) + Rω * (K₁ / ‖ρ‖) * (1 + Cψ) +
              (K₁ / ‖ρ‖) * (1 + Cψ) :=
            add_le_add (add_le_add (add_le_add h0 ht1) ht2) ht3
        _ = C₀ / ‖ρ‖ := by dsimp only [C₀]; ring
    · have ht1 : ‖w₁ * Z₁ * a₁‖ ≤ Rω * (K₁ / ‖ρ‖) * (1 + CΔ) := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hw₁ hZ₁ (norm_nonneg _) hRω) ha₁ (norm_nonneg _)
          (by positivity)
      have ht2 : ‖w₂ * Z₂ * a₂‖ ≤ Rω * (K₂ / ‖ρ‖) * (1 + CΔ) := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hw₂ hZ₂ (norm_nonneg _) hRω) ha₂ (norm_nonneg _)
          (by positivity)
      have ht3 : ‖Z₁ * Z₂ * a₃‖ ≤ (K₁ / ‖ρ‖) * (1 + CΔ) := by
        rw [norm_mul]
        exact mul_le_mul hZ₁₂ ha₃ (norm_nonneg _) (by positivity)
      calc
        ‖d₀ + w₁ * Z₁ * a₁ - w₂ * Z₂ * a₂ - Z₁ * Z₂ * a₃‖
            ≤ ‖d₀ + w₁ * Z₁ * a₁ - w₂ * Z₂ * a₂‖ + ‖Z₁ * Z₂ * a₃‖ := norm_sub_le _ _
        _ ≤ (‖d₀ + w₁ * Z₁ * a₁‖ + ‖w₂ * Z₂ * a₂‖) + ‖Z₁ * Z₂ * a₃‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (‖d₀‖ + ‖w₁ * Z₁ * a₁‖ + ‖w₂ * Z₂ * a₂‖) + ‖Z₁ * Z₂ * a₃‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ CΔ / ‖ρ‖ + Rω * (K₁ / ‖ρ‖) * (1 + CΔ) + Rω * (K₂ / ‖ρ‖) * (1 + CΔ) +
              (K₁ / ‖ρ‖) * (1 + CΔ) :=
            add_le_add (add_le_add (add_le_add h0 ht1) ht2) ht3
        _ = C₁ / ‖ρ‖ := by dsimp only [C₁]; ring
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, true_or, ↓reduceIte]
    change ρ ∈ sectorS L.a₁ L.a₂ 0 at hρ_sec
    rw [sectorS_zero, Set.mem_inter_iff, mem_halfPlanePos, mem_halfPlanePos] at hρ_sec
    have hZ₁ : ‖Ep₁ / En₁‖ ≤ K₁ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₁_pos hm_im hρ_pos him₁ 1 (Or.inl ⟨rfl, hρ_sec.1⟩)
      simpa [Ep₁, En₁, K₁, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hZ₂ : ‖Ep₂ / En₂‖ ≤ K₂ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₂_pos hm_im hρ_pos him₂ 1 (Or.inl ⟨rfl, hρ_sec.2⟩)
      simpa [Ep₂, En₂, K₂, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    obtain ⟨hb0, hb1⟩ := hZ_bnd hZ₁ hZ₂
    have hres := weylM_sectorSDelta_branch L hρ_ne hC₀ hC₁ hρ_C₁ 1 1 L.omegaPlusL En₁ En₂
      (one_pow 2) one_ne_zero hwp hEn₁ hEn₂ ?_ ?_
    · dsimp only [C]; simpa only [one_mul] using hres
    · have hid : L.charDeltaZero (ρ ^ 2) /
          ((4 * L.a₁)⁻¹ * 1 * 1 * L.omegaPlusL * En₁ * En₂) - 1 =
          ε₂₂ - (L.omegaMinusL / L.omegaPlusL) * (Ep₂ / En₂) * (1 + ε₂₁) -
          (L.omegaMinusL / L.omegaPlusL) * (Ep₁ / En₁) * (1 + ε₁₂) +
          (Ep₁ / En₁) * (Ep₂ / En₂) * (1 + ε₁₁) := by
        rw [L.charDeltaZero_def, hpsi0, inv_eq_one_div (4 * L.a₁)]
        field_simp [L.ha₁_ne, hwp, hEn₁, hEn₂]; ring
      rw [hid]; exact hb0 ε₂₂ hε₂₂ _ _ hRω1 hRω1 _ _ _ h1ε₂₁ h1ε₁₂ h1ε₁₁
    · have hid : L.charDelta (ρ ^ 2) /
          ((Complex.I * ρ / 4) * 1 * L.omegaPlusL * En₁ * En₂) - 1 =
          δ₂₂ + (L.omegaMinusL / L.omegaPlusL) * (Ep₁ / En₁) * (1 + δ₂₁) -
          (L.omegaMinusL / L.omegaPlusL) * (Ep₂ / En₂) * (1 + δ₁₂) -
          (Ep₁ / En₁) * (Ep₂ / En₂) * (1 + δ₁₁) := by
        rw [hΔ]
        field_simp [hρ_ne, hwp, hEn₁, hEn₂]; ring
      rw [hid]; exact hb1 δ₂₂ hδ₂₂ _ _ hRω1 hRω1 _ _ _ h1δ₂₁ h1δ₁₂ h1δ₁₁
  · split_ifs with h
    · rcases h with h | h <;> cases h
    change ρ ∈ sectorS L.a₁ L.a₂ 1 at hρ_sec
    rw [sectorS_one, Set.mem_inter_iff, mem_halfPlaneNeg, mem_halfPlanePos] at hρ_sec
    have hZ₁ : ‖En₁ / Ep₁‖ ≤ K₁ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₁_pos hm_im hρ_pos him₁ (-1) (Or.inr ⟨rfl, hρ_sec.1⟩)
      simpa [Ep₁, En₁, K₁, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hZ₂ : ‖Ep₂ / En₂‖ ≤ K₂ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₂_pos hm_im hρ_pos him₂ 1 (Or.inl ⟨rfl, hρ_sec.2⟩)
      simpa [Ep₂, En₂, K₂, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    obtain ⟨hb0, hb1⟩ := hZ_bnd hZ₁ hZ₂
    have hres := weylM_sectorSDelta_branch L hρ_ne hC₀ hC₁ hρ_C₁ (-1) 1 L.omegaMinusL Ep₁ En₂
      (by norm_num : (-1 : ℂ) ^ 2 = 1) one_ne_zero hwm hEp₁ hEn₂ ?_ ?_
    · dsimp only [C]; simpa only [neg_mul, one_mul, sub_neg_eq_add] using hres
    · have hid : L.charDeltaZero (ρ ^ 2) /
          ((4 * L.a₁)⁻¹ * (-1) * 1 * L.omegaMinusL * Ep₁ * En₂) - 1 =
          ε₁₂ - (L.omegaPlusL / L.omegaMinusL) * (Ep₂ / En₂) * (1 + ε₁₁) -
          (L.omegaPlusL / L.omegaMinusL) * (En₁ / Ep₁) * (1 + ε₂₂) +
          (En₁ / Ep₁) * (Ep₂ / En₂) * (1 + ε₂₁) := by
        rw [L.charDeltaZero_def, hpsi0, inv_eq_one_div (4 * L.a₁)]
        field_simp [L.ha₁_ne, hwm, hEp₁, hEn₂]; ring
      rw [hid]; exact hb0 ε₁₂ hε₁₂ _ _ hRω2 hRω2 _ _ _ h1ε₁₁ h1ε₂₂ h1ε₂₁
    · have hid : L.charDelta (ρ ^ 2) /
          ((Complex.I * ρ / 4) * 1 * L.omegaMinusL * Ep₁ * En₂) - 1 =
          δ₂₁ + (L.omegaPlusL / L.omegaMinusL) * (En₁ / Ep₁) * (1 + δ₂₂) -
          (L.omegaPlusL / L.omegaMinusL) * (Ep₂ / En₂) * (1 + δ₁₁) -
          (En₁ / Ep₁) * (Ep₂ / En₂) * (1 + δ₁₂) := by
        rw [hΔ]
        field_simp [hρ_ne, hwm, hEp₁, hEn₂]; ring
      rw [hid]; exact hb1 δ₂₁ hδ₂₁ _ _ hRω2 hRω2 _ _ _ h1δ₂₂ h1δ₁₁ h1δ₁₂
  · split_ifs with h
    · rcases h with h | h <;> cases h
    change ρ ∈ sectorS L.a₁ L.a₂ 2 at hρ_sec
    rw [sectorS_two, Set.mem_inter_iff, mem_halfPlaneNeg, mem_halfPlaneNeg] at hρ_sec
    have hZ₁ : ‖En₁ / Ep₁‖ ≤ K₁ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₁_pos hm_im hρ_pos him₁ (-1) (Or.inr ⟨rfl, hρ_sec.1⟩)
      simpa [Ep₁, En₁, K₁, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hZ₂ : ‖En₂ / Ep₂‖ ≤ K₂ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₂_pos hm_im hρ_pos him₂ (-1) (Or.inr ⟨rfl, hρ_sec.2⟩)
      simpa [Ep₂, En₂, K₂, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    obtain ⟨hb0, hb1⟩ := hZ_bnd hZ₁ hZ₂
    have hres := weylM_sectorSDelta_branch L hρ_ne hC₀ hC₁ hρ_C₁ (-1) (-1) L.omegaPlusL Ep₁ Ep₂
      (by norm_num : (-1 : ℂ) ^ 2 = 1) (neg_ne_zero.mpr one_ne_zero) hwp hEp₁ hEp₂ ?_ ?_
    · dsimp only [C]; simpa only [neg_mul, one_mul, sub_neg_eq_add] using hres
    · have hid : L.charDeltaZero (ρ ^ 2) /
          ((4 * L.a₁)⁻¹ * (-1) * (-1) * L.omegaPlusL * Ep₁ * Ep₂) - 1 =
          ε₁₁ - (L.omegaMinusL / L.omegaPlusL) * (En₂ / Ep₂) * (1 + ε₁₂) -
          (L.omegaMinusL / L.omegaPlusL) * (En₁ / Ep₁) * (1 + ε₂₁) +
          (En₁ / Ep₁) * (En₂ / Ep₂) * (1 + ε₂₂) := by
        rw [L.charDeltaZero_def, hpsi0, inv_eq_one_div (4 * L.a₁)]
        field_simp [L.ha₁_ne, hwp, hEp₁, hEp₂]; ring
      rw [hid]; exact hb0 ε₁₁ hε₁₁ _ _ hRω1 hRω1 _ _ _ h1ε₁₂ h1ε₂₁ h1ε₂₂
    · have hid : L.charDelta (ρ ^ 2) /
          ((Complex.I * ρ / 4) * (-1) * L.omegaPlusL * Ep₁ * Ep₂) - 1 =
          δ₁₁ + (L.omegaMinusL / L.omegaPlusL) * (En₁ / Ep₁) * (1 + δ₁₂) -
          (L.omegaMinusL / L.omegaPlusL) * (En₂ / Ep₂) * (1 + δ₂₁) -
          (En₁ / Ep₁) * (En₂ / Ep₂) * (1 + δ₂₂) := by
        rw [hΔ]
        field_simp [hρ_ne, hwp, hEp₁, hEp₂]; ring
      rw [hid]; exact hb1 δ₁₁ hδ₁₁ _ _ hRω1 hRω1 _ _ _ h1δ₁₂ h1δ₂₁ h1δ₂₂
  · simp only [Fin.reduceFinMk, Fin.isValue, or_true, ↓reduceIte]
    change ρ ∈ sectorS L.a₁ L.a₂ 3 at hρ_sec
    rw [sectorS_three, Set.mem_inter_iff, mem_halfPlanePos, mem_halfPlaneNeg] at hρ_sec
    have hZ₁ : ‖Ep₁ / En₁‖ ≤ K₁ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₁_pos hm_im hρ_pos him₁ 1 (Or.inl ⟨rfl, hρ_sec.1⟩)
      simpa [Ep₁, En₁, K₁, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hZ₂ : ‖En₂ / Ep₂‖ ≤ K₂ / ‖ρ‖ := by
      have h := norm_exp_ratio_le_inv L.hl₂_pos hm_im hρ_pos him₂ (-1) (Or.inr ⟨rfl, hρ_sec.2⟩)
      simpa [Ep₂, En₂, K₂, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    obtain ⟨hb0, hb1⟩ := hZ_bnd hZ₁ hZ₂
    have hres := weylM_sectorSDelta_branch L hρ_ne hC₀ hC₁ hρ_C₁ 1 (-1) L.omegaMinusL En₁ Ep₂
      (one_pow 2) (neg_ne_zero.mpr one_ne_zero) hwm hEn₁ hEp₂ ?_ ?_
    · dsimp only [C]; simpa only [one_mul] using hres
    · have hid : L.charDeltaZero (ρ ^ 2) /
          ((4 * L.a₁)⁻¹ * 1 * (-1) * L.omegaMinusL * En₁ * Ep₂) - 1 =
          ε₂₁ - (L.omegaPlusL / L.omegaMinusL) * (En₂ / Ep₂) * (1 + ε₂₂) -
          (L.omegaPlusL / L.omegaMinusL) * (Ep₁ / En₁) * (1 + ε₁₁) +
          (Ep₁ / En₁) * (En₂ / Ep₂) * (1 + ε₁₂) := by
        rw [L.charDeltaZero_def, hpsi0, inv_eq_one_div (4 * L.a₁)]
        field_simp [L.ha₁_ne, hwm, hEn₁, hEp₂]; ring
      rw [hid]; exact hb0 ε₂₁ hε₂₁ _ _ hRω2 hRω2 _ _ _ h1ε₂₂ h1ε₁₁ h1ε₁₂
    · have hid : L.charDelta (ρ ^ 2) /
          ((Complex.I * ρ / 4) * (-1) * L.omegaMinusL * En₁ * Ep₂) - 1 =
          δ₁₂ + (L.omegaPlusL / L.omegaMinusL) * (Ep₁ / En₁) * (1 + δ₁₁) -
          (L.omegaPlusL / L.omegaMinusL) * (En₂ / Ep₂) * (1 + δ₂₂) -
          (Ep₁ / En₁) * (En₂ / Ep₂) * (1 + δ₂₁) := by
        rw [hΔ]
        field_simp [hρ_ne, hwm, hEn₁, hEp₂]; ring
      rw [hid]; exact hb1 δ₁₂ hδ₁₂ _ _ hRω2 hRω2 _ _ _ h1δ₁₁ h1δ₂₂ h1δ₂₁

/-- Eq. (2.5) on open half-plane rays: on `sectorS L.a₁ L.a₂ 0` and `sectorS L.a₁ L.a₂ 3`
(contained in `Π₁⁺`), `M(ρ²) → (i ρ a₁)⁻¹` with `O(1/ρ²)` error along every shrunk sector,
and symmetrically `-(i ρ a₁)⁻¹` on `sectorS L.a₁ L.a₂ 1` and `sectorS L.a₁ L.a₂ 2` (`Π₁⁻`). -/
theorem weylM_halfPlane_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∀ {r₁ r₂ φ₁ φ₂ δ : ℝ}, 0 < r₁ → 0 < r₂ → 0 ≤ φ₂ → φ₂ < φ₁ → φ₁ < Real.pi →
      L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) →
      L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) →
      0 < δ →
      ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ),
        (∀ ρ ∈ sectorSDelta φ₁ φ₂ δ 0 ∪ sectorSDelta φ₁ φ₂ δ 3, ρ₀ ≤ ‖ρ‖ →
          ρ ∈ halfPlanePos L.a₁ ∧ L.charDelta (ρ ^ 2) ≠ 0 ∧
          ‖L.weylM (ρ ^ 2) - (Complex.I * ρ * L.a₁)⁻¹‖ ≤ C / ‖ρ‖ ^ 2) ∧
        (∀ ρ ∈ sectorSDelta φ₁ φ₂ δ 1 ∪ sectorSDelta φ₁ φ₂ δ 2, ρ₀ ≤ ‖ρ‖ →
          ρ ∈ halfPlaneNeg L.a₁ ∧ L.charDelta (ρ ^ 2) ≠ 0 ∧
          ‖L.weylM (ρ ^ 2) + (Complex.I * ρ * L.a₁)⁻¹‖ ≤ C / ‖ρ‖ ^ 2) := by
  intro r₁ r₂ φ₁ φ₂ δ hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ
  obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ :=
    weylM_sectorSDelta_asymptotics L F hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ
  refine ⟨ρ₀, hρ₀, C, hC, ?_, ?_⟩
  · rintro ρ (h0 | h3) hρ
    · have hmem := (sectorSDelta_mem_sectorS_and_im hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ 0 h0).2.1
      rw [sectorS_zero] at hmem
      obtain ⟨hΔ, hM⟩ := hsec 0 ρ h0 hρ
      exact ⟨hmem.1, hΔ, by simpa using hM⟩
    · have hmem := (sectorSDelta_mem_sectorS_and_im hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ 3 h3).2.1
      rw [sectorS_three] at hmem
      obtain ⟨hΔ, hM⟩ := hsec 3 ρ h3 hρ
      exact ⟨hmem.1, hΔ, by simpa using hM⟩
  · rintro ρ (h1 | h2) hρ
    · have hmem := (sectorSDelta_mem_sectorS_and_im hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ 1 h1).2.1
      rw [sectorS_one] at hmem
      obtain ⟨hΔ, hM⟩ := hsec 1 ρ h1 hρ
      exact ⟨hmem.1, hΔ, by simpa using hM⟩
    · have hmem := (sectorSDelta_mem_sectorS_and_im hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ 2 h2).2.1
      rw [sectorS_two] at hmem
      obtain ⟨hΔ, hM⟩ := hsec 2 ρ h2 hρ
      exact ⟨hmem.1, hΔ, by simpa using hM⟩

private lemma ray_eventually_in_sectorSDelta {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    {a₁ a₂ u : ℂ} (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    {j : Fin 4} (hu : u ∈ sectorS a₁ a₂ j) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ((t : ℂ) * u) ∈ sectorSDelta φ₁ φ₂ δ j ∧ ‖(t : ℂ) * u‖ = t * r := by
  rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ j] at hu
  obtain ⟨r, hr, θ, ⟨hθ1, hθ2⟩, rfl⟩ := hu
  set δ := min (θ - sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ - θ) / 2
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, r, hr, fun t ht ↦ ?_⟩
  have htu : (t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by push_cast; ring
  have hnorm : ‖(t : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ = t * r := by
    rw [htu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht hr).le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2δ : 2 * δ = min (θ - sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ - θ) := by
    dsimp only [δ]; ring
  refine ⟨⟨t * r, mul_pos ht hr, θ, ⟨?_, ?_⟩, htu⟩, hnorm⟩
  · have := h2δ ▸ min_le_left (θ - sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ - θ)
    linarith
  · have := h2δ ▸ min_le_right (θ - sectorTheta φ₁ φ₂ j.castSucc) (sectorTheta φ₁ φ₂ j.succ - θ)
    linarith

/-- Eq. (2.11): recovery of the leading weight parameter `a₁` from the asymptotic ray limit of
`(i ρ M(ρ²))⁻¹` along any ray `ρ = t u` in `sectorS L.a₁ L.a₂ 0` or `sectorS L.a₁ L.a₂ 3`. -/
theorem recover_a1_from_weylM (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {u : ℂ}
    (hu : u ∈ sectorS L.a₁ L.a₂ 0 ∨ u ∈ sectorS L.a₁ L.a₂ 3) :
    Tendsto (fun t : ℝ ↦ (Complex.I * ((t : ℂ) * u) * L.weylM (((t : ℂ) * u) ^ 2))⁻¹)
      atTop (𝓝 L.a₁) := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  have hrec_j : ∀ j : Fin 4, j = 0 ∨ j = 3 → u ∈ sectorS L.a₁ L.a₂ j →
      Tendsto (fun t : ℝ ↦ (Complex.I * ((t : ℂ) * u) * L.weylM (((t : ℂ) * u) ^ 2))⁻¹)
        atTop (𝓝 L.a₁) := by
    intro j hj hu_j
    obtain ⟨δ, hδ, r, hr, hray⟩ :=
      ray_eventually_in_sectorSDelta hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hu_j
    obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ :=
      weylM_sectorSDelta_asymptotics L F hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ
    have hu_ne : u ≠ 0 := by
      rintro rfl; rcases hj with rfl | rfl <;> simp [mem_halfPlanePos] at hu_j
    have hinv_tend : Tendsto
        (fun t : ℝ ↦ Complex.I * ((t : ℂ) * u) * L.weylM (((t : ℂ) * u) ^ 2))
        atTop (𝓝 (L.a₁)⁻¹) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set N := max (ρ₀ / r) ((C / r) / ε + 1)
      refine ⟨N, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := by
        have h1 : 0 < ρ₀ / r := div_pos (by linarith) hr
        linarith [le_max_left (ρ₀ / r) ((C / r) / ε + 1)]
      obtain ⟨hmem, hnorm⟩ := hray t ht_pos
      have hρ_norm : ρ₀ ≤ ‖(t : ℂ) * u‖ := by
        rw [hnorm]; exact (div_le_iff₀ hr).mp ((le_max_left _ _).trans ht)
      obtain ⟨_, hM⟩ := hsec j ((t : ℂ) * u) hmem hρ_norm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)] at hM
      have htu_ne : (t : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hu_ne
      have hid : Complex.I * ((t : ℂ) * u) * L.weylM (((t : ℂ) * u) ^ 2) - (L.a₁)⁻¹ =
          Complex.I * ((t : ℂ) * u) *
            (L.weylM (((t : ℂ) * u) ^ 2) - (Complex.I * ((t : ℂ) * u) * L.a₁)⁻¹) := by
        have hne : Complex.I * (t : ℂ) * u ≠ 0 :=
          mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')) hu_ne
        rw [mul_sub, mul_inv, ← mul_assoc Complex.I (t : ℂ) u, ← mul_assoc,
          mul_inv_cancel₀ hne, one_mul]
      rw [dist_eq_norm, hid, norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hle1 : ‖(t : ℂ) * u‖ *
          ‖L.weylM (((t : ℂ) * u) ^ 2) - (Complex.I * ((t : ℂ) * u) * L.a₁)⁻¹‖ ≤
          (C / r) / t := by
        calc
          ‖(t : ℂ) * u‖ *
              ‖L.weylM (((t : ℂ) * u) ^ 2) - (Complex.I * ((t : ℂ) * u) * L.a₁)⁻¹‖
              ≤ ‖(t : ℂ) * u‖ * (C / ‖(t : ℂ) * u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hM (norm_nonneg _)
          _ = (C / r) / t := by rw [hnorm]; field_simp [ht_pos.ne', hr.ne']
      have hle2 : (C / r) / t < ε := by
        have hN2 : (C / r) / ε < t := by
          linarith [le_max_right (ρ₀ / r) ((C / r) / ε + 1)]
        rw [div_lt_iff₀ ht_pos]
        rw [div_lt_iff₀ hε] at hN2
        linarith
      exact hle1.trans_lt hle2
    simpa only [inv_inv] using hinv_tend.inv₀ (inv_ne_zero L.ha₁_ne)
  rcases hu with h0 | h3
  · exact hrec_j 0 (Or.inl rfl) h0
  · exact hrec_j 3 (Or.inr rfl) h3

/-- Uniqueness of the first weight parameter `a₁` from equality of the Weyl functions `M`
away from eigenvalues. -/
theorem eq_a1_of_weylM_eq (L₁ L₂ : JumpSturmLiouville)
    [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (F₁ : HasBirkhoffSectorFSS L₁) (F₂ : HasBirkhoffSectorFSS L₂)
    (hM : ∀ lam : ℂ, L₁.charDelta lam ≠ 0 → L₂.charDelta lam ≠ 0 →
      L₁.weylM lam = L₂.weylM lam) :
    L₁.a₁ = L₂.a₁ := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L₁)
  obtain ⟨s₁, s₂, ψ₁, ψ₂, hs₁, hs₂, hψ₂, hψ₁₂, hψ₁, hb₁, hb₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L₂)
  set θ := min (Real.pi - φ₁) (Real.pi - ψ₁) / 2
  have hθ_pos : 0 < θ := lt_div_iff₀ (zero_lt_two) |>.mpr (by
    rw [zero_mul]; exact lt_min (sub_pos.mpr hφ₁) (sub_pos.mpr hψ₁))
  have h2θ : 2 * θ = min (Real.pi - φ₁) (Real.pi - ψ₁) := by dsimp only [θ]; ring
  have hθ₁ : θ ∈ Set.Ioo (sectorTheta φ₁ φ₂ (0 : Fin 4).castSucc)
      (sectorTheta φ₁ φ₂ (0 : Fin 4).succ) := by
    simp only [Fin.castSucc_zero, sectorTheta_zero, Fin.succ_zero_eq_one, sectorTheta_one,
      Set.mem_Ioo]
    have hle := min_le_left (Real.pi - φ₁) (Real.pi - ψ₁)
    exact ⟨by linarith, by linarith⟩
  have hθ₂ : θ ∈ Set.Ioo (sectorTheta ψ₁ ψ₂ (0 : Fin 4).castSucc)
      (sectorTheta ψ₁ ψ₂ (0 : Fin 4).succ) := by
    simp only [Fin.castSucc_zero, sectorTheta_zero, Fin.succ_zero_eq_one, sectorTheta_one,
      Set.mem_Ioo]
    have hle := min_le_right (Real.pi - φ₁) (Real.pi - ψ₁)
    exact ⟨by linarith, by linarith⟩
  set u := Complex.exp (Complex.I * (θ : ℂ))
  have hu₁ : u ∈ sectorS L₁.a₁ L₁.a₂ 0 := by
    rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ 0]
    exact ⟨1, zero_lt_one, θ, hθ₁, by simp [u]⟩
  have hu₂ : u ∈ sectorS L₂.a₁ L₂.a₂ 0 := by
    rw [sectorS_eq_polar hs₁ hs₂ hψ₂ hψ₁₂ hψ₁ hb₁ hb₂ 0]
    exact ⟨1, zero_lt_one, θ, hθ₂, by simp [u]⟩
  obtain ⟨δ₁, hδ₁, r₁', hr₁', hray₁⟩ :=
    ray_eventually_in_sectorSDelta hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hu₁
  obtain ⟨δ₂, hδ₂, r₂', hr₂', hray₂⟩ :=
    ray_eventually_in_sectorSDelta hs₁ hs₂ hψ₂ hψ₁₂ hψ₁ hb₁ hb₂ hu₂
  obtain ⟨ρ₀₁, _, _, _, hsec₁⟩ :=
    weylM_sectorSDelta_asymptotics L₁ F₁ hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ₁
  obtain ⟨ρ₀₂, _, _, _, hsec₂⟩ :=
    weylM_sectorSDelta_asymptotics L₂ F₂ hs₁ hs₂ hψ₂ hψ₁₂ hψ₁ hb₁ hb₂ hδ₂
  have htend₁ := recover_a1_from_weylM L₁ F₁ (Or.inl hu₁)
  have htend₂ := recover_a1_from_weylM L₂ F₂ (Or.inl hu₂)
  have hev : (fun t : ℝ ↦ (Complex.I * ((t : ℂ) * u) * L₁.weylM (((t : ℂ) * u) ^ 2))⁻¹) =ᶠ[atTop]
      (fun t : ℝ ↦ (Complex.I * ((t : ℂ) * u) * L₂.weylM (((t : ℂ) * u) ^ 2))⁻¹) := by
    filter_upwards [eventually_gt_atTop (max (max (ρ₀₁ / r₁') (ρ₀₂ / r₂')) 0)] with t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have ht1 : ρ₀₁ / r₁' < t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht
    have ht2 : ρ₀₂ / r₂' < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
    obtain ⟨hmem₁, hnorm₁⟩ := hray₁ t ht_pos
    obtain ⟨hmem₂, hnorm₂⟩ := hray₂ t ht_pos
    have hΔ₁ : L₁.charDelta (((t : ℂ) * u) ^ 2) ≠ 0 :=
      (hsec₁ 0 ((t : ℂ) * u) hmem₁ (by rw [hnorm₁]; exact ((div_lt_iff₀ hr₁').mp ht1).le)).1
    have hΔ₂ : L₂.charDelta (((t : ℂ) * u) ^ 2) ≠ 0 :=
      (hsec₂ 0 ((t : ℂ) * u) hmem₂ (by rw [hnorm₂]; exact ((div_lt_iff₀ hr₂').mp ht2).le)).1
    rw [hM (((t : ℂ) * u) ^ 2) hΔ₁ hΔ₂]
  exact tendsto_nhds_unique htend₁ (htend₂.congr' hev.symm)

end Papers.arxiv_2402_05697
