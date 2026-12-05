module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2403_14901.Defs
public import Papers.arxiv_2403_14901.ModulusEta

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Upper Concave Envelope of `ω_η` and Uniform Increment Estimate

Construction and analytic properties of the upper concave envelope `ψ` of `ω_η`, together with the
uniform increment bound for concave moduli satisfying a one-step and an origin bound:

1. **Definition and basic bounds for `omegaEtaEnvelope`**: `omegaEtaEnvelope`, unfolding
   (`Papers.arxiv_2403_14901.omegaEtaEnvelope_def`), upper-bound and lower-bound interfaces
   (`le_omegaEtaEnvelope_of_combo`, `omegaEtaEnvelope_le_of_forall_combo`),
   and two-sided equivalence `ω_η ≤ ψ ≤ 2 * ω_η` (`omegaEta_le_omegaEtaEnvelope`,
   `Papers.arxiv_2403_14901.omegaEtaEnvelope_le_two_mul`).
2. **Concavity, modulus property, and step estimate**: concavity on `[0, ∞)` via an elementary
   three-point reduction on `ℝ` (`concaveOn_omegaEtaEnvelope`), modulus property
   (`Papers.arxiv_2403_14901.isModulus_omegaEtaEnvelope`), and the `η`-step increment bound
   `ψ (t + η t) ≤ ψ t + 2 * ω (η t)` for `t > 0`, `η t ≤ t`
   (`Papers.arxiv_2403_14901.omegaEtaEnvelope_add_eta_le`).
3. **Uniform increment estimate for concave moduli**: for positive concave `η` on `(0, ∞)`, concave
   modulus `ψ`, modulus `ω`, and `C > 0` satisfying the `η`-step and origin bounds,
   `ψ (x + h) - ψ x ≤ 2 * C * max 1 (h / η (x + h)) * ω h` for all `x, h > 0`
   (`concave_increment_le_of_step_and_origin`), with the specialization `C = 2` for
   `omegaEtaEnvelope` (`Papers.arxiv_2403_14901.omegaEtaEnvelope_sub_le`).

## Main declarations

* `Papers.arxiv_2403_14901.omegaEtaEnvelope`, `Papers.arxiv_2403_14901.omegaEtaEnvelope_def`,
  `le_omegaEtaEnvelope_of_combo`, `omegaEtaEnvelope_le_of_forall_combo`,
  `omegaEta_le_omegaEtaEnvelope`, `omegaEtaEnvelope_le_two_mul`.
* `concaveOn_omegaEtaEnvelope`, `isModulus_omegaEtaEnvelope`,
  `Papers.arxiv_2403_14901.omegaEtaEnvelope_add_eta_le`.
* `concave_increment_le_of_step_and_origin`, `omegaEtaEnvelope_sub_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`), Section 4:
* `\label{le_envelope}` / `\label{eq_envelope}`: `Papers.arxiv_2403_14901.omegaEtaEnvelope`,
  `concaveOn_omegaEtaEnvelope`, `isModulus_omegaEtaEnvelope`,
  `omegaEta_le_omegaEtaEnvelope`, `omegaEtaEnvelope_le_two_mul`,
  `Papers.arxiv_2403_14901.omegaEtaEnvelope_add_eta_le`.
* `\label{le_g2}` / `\label{eq_g2_1}` / `\label{eq_g2_2}`:
  `Papers.arxiv_2403_14901.concave_increment_le_of_step_and_origin`.
* `\label{pr_main}` / `\label{eq_uniform}` (setup step): `omegaEtaEnvelope_sub_le`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Definition and Basic Bounds for `omegaEtaEnvelope` -/

section EnvelopeBasic

/-- The upper concave envelope of `omegaEta η ω` on `[0, ∞)`, defined as the supremum of all
two-point convex combinations `l * ω_η(x₁) + (1 - l) * ω_η(x₂)` with `x₁, x₂ ≥ 0`, `l ∈ [0, 1]`,
and `x = l * x₁ + (1 - l) * x₂`. -/
noncomputable def omegaEtaEnvelope (η ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
    x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ }

/-- Definitional unfolding of `omegaEtaEnvelope`. -/
theorem omegaEtaEnvelope_def (η ω : ℝ → ℝ) (x : ℝ) :
    omegaEtaEnvelope η ω x =
      sSup { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
        x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ } := by
  rfl

private lemma comboSet_nonempty (η ω : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ }.Nonempty :=
  ⟨omegaEta η ω x, x, x, 1, hx, hx, ⟨zero_le_one, le_rfl⟩, by ring, by ring⟩

private lemma combo_le_concave_majorant {f φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ)
    (hf_le : ∀ t ≥ 0, f t ≤ φ t) {x₁ x₂ l : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    l * f x₁ + (1 - l) * f x₂ ≤ φ (l * x₁ + (1 - l) * x₂) := by
  have h1 : l * f x₁ + (1 - l) * f x₂ ≤ l * φ x₁ + (1 - l) * φ x₂ :=
    add_le_add (mul_le_mul_of_nonneg_left (hf_le x₁ hx₁) hl.1)
      (mul_le_mul_of_nonneg_left (hf_le x₂ hx₂) (sub_nonneg.mpr hl.2))
  have h2 := hφ_conc.2 hx₁ hx₂ hl.1 (sub_nonneg.mpr hl.2) (by ring)
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

private lemma comboSet_bddAbove {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (x : ℝ) :
    BddAbove { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ } := by
  obtain ⟨φ, _, hφ_conc, hφ_btwn⟩ :=
    (isModulus_omegaEta hη hη_conc hω).exists_concave_between_of_subadditive
      (isSubadditiveOnIci_omegaEta hη hη_conc hω)
  refine ⟨φ x, ?_⟩
  rintro v ⟨x₁, x₂, l, hx₁, hx₂, hl, hx_eq, rfl⟩
  rw [hx_eq]
  exact combo_le_concave_majorant hφ_conc (fun t ht ↦ (hφ_btwn t ht).1) hx₁ hx₂ hl

/-- Any two-point convex combination of values of `ω_η` on `[0, ∞)` is bounded above by
`omegaEtaEnvelope` at the combined point. -/
theorem le_omegaEtaEnvelope_of_combo {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) {x₁ x₂ l : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ ≤
      omegaEtaEnvelope η ω (l * x₁ + (1 - l) * x₂) := by
  rw [omegaEtaEnvelope_def]
  exact le_csSup (comboSet_bddAbove hη hη_conc hω _) ⟨x₁, x₂, l, hx₁, hx₂, hl, rfl, rfl⟩

/-- Upper-bound introduction rule for `omegaEtaEnvelope`: if `c` bounds every two-point convex
combination representing `x ≥ 0`, then `omegaEtaEnvelope η ω x ≤ c`. -/
theorem omegaEtaEnvelope_le_of_forall_combo (η ω : ℝ → ℝ) {x c : ℝ} (hx : 0 ≤ x)
    (hc : ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      x = l * x₁ + (1 - l) * x₂ → l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ ≤ c) :
    omegaEtaEnvelope η ω x ≤ c := by
  rw [omegaEtaEnvelope_def]
  refine csSup_le (comboSet_nonempty η ω hx) ?_
  rintro v ⟨x₁, x₂, l, hx₁, hx₂, hl, hx_eq, rfl⟩
  exact hc x₁ hx₁ x₂ hx₂ l hl hx_eq

/-- `ω_η(x) ≤ omegaEtaEnvelope η ω x` for all `x ≥ 0`. -/
theorem omegaEta_le_omegaEtaEnvelope {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) {x : ℝ} (hx : 0 ≤ x) :
    omegaEta η ω x ≤ omegaEtaEnvelope η ω x := by
  have h := le_omegaEtaEnvelope_of_combo hη hη_conc hω hx hx ⟨zero_le_one, le_rfl⟩
  simpa using h

/-- `omegaEtaEnvelope η ω x ≤ 2 * ω_η(x)` for all `x ≥ 0`. -/
theorem omegaEtaEnvelope_le_two_mul {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) {x : ℝ} (hx : 0 ≤ x) :
    omegaEtaEnvelope η ω x ≤ 2 * omegaEta η ω x := by
  obtain ⟨φ, _, hφ_conc, hφ_btwn⟩ :=
    (isModulus_omegaEta hη hη_conc hω).exists_concave_between_of_subadditive
      (isSubadditiveOnIci_omegaEta hη hη_conc hω)
  have hle_φ : omegaEtaEnvelope η ω x ≤ φ x := by
    refine omegaEtaEnvelope_le_of_forall_combo η ω hx fun x₁ hx₁ x₂ hx₂ l hl hx_eq ↦ ?_
    rw [hx_eq]
    exact combo_le_concave_majorant hφ_conc (fun t ht ↦ (hφ_btwn t ht).1) hx₁ hx₂ hl
  exact hle_φ.trans (hφ_btwn x hx).2

end EnvelopeBasic

/-! ### Concavity, Modulus Property, and `η`-Step Estimate -/

section EnvelopeProperties

/-- Elementary 3-point to 2-point convex-combination reduction on `ℝ` for an ordered triple
`u₁ ≤ u₂ ≤ u₃`. -/
private lemma reduce_three_ordered (f : ℝ → ℝ) {u₁ u₂ u₃ w₁ w₂ w₃ : ℝ}
    (hu₁₂ : u₁ ≤ u₂) (hu₂₃ : u₂ ≤ u₃) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ (p q l : ℝ), (p = u₁ ∨ p = u₂ ∨ p = u₃) ∧ (q = u₁ ∨ q = u₂ ∨ q = u₃) ∧
      l ∈ Set.Icc (0 : ℝ) 1 ∧
      w₁ * u₁ + w₂ * u₂ + w₃ * u₃ = l * p + (1 - l) * q ∧
      w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ ≤ l * f p + (1 - l) * f q := by
  rcases eq_or_lt_of_le (hu₁₂.trans hu₂₃) with h13 | h13
  · have h12 : u₁ = u₂ := le_antisymm hu₁₂ (h13 ▸ hu₂₃)
    refine ⟨u₁, u₁, 1, Or.inl rfl, Or.inl rfl, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [← h12, ← h13]
      linear_combination hsum * u₁
    · rw [← h12, ← h13]
      have heq : w₁ * f u₁ + w₂ * f u₁ + w₃ * f u₁ = 1 * f u₁ + (1 - 1) * f u₁ := by
        linear_combination hsum * f u₁
      exact heq.le
  · have hden : 0 < u₃ - u₁ := sub_pos.mpr h13
    let t : ℝ := (u₃ - u₂) / (u₃ - u₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu₂₃) hden.le
    have ht1 : t ≤ 1 := by
      rw [div_le_one hden]
      linarith
    have hu₂_eq : u₂ = t * u₁ + (1 - t) * u₃ := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    rcases le_or_gt (f u₂) (t * f u₁ + (1 - t) * f u₃) with hle | hgt
    · let l : ℝ := w₁ + w₂ * t
      have hl0 : 0 ≤ l := by positivity
      have hl1 : l ≤ 1 := by
        have hwt : w₂ * t ≤ w₂ := mul_le_of_le_one_right hw₂ ht1
        linarith
      refine ⟨u₁, u₃, l, Or.inl rfl, Or.inr (Or.inr rfl), ⟨hl0, hl1⟩, ?_, ?_⟩
      · have h1ml : 1 - l = w₃ + w₂ * (1 - t) := by dsimp only [l]; linarith
        rw [h1ml, hu₂_eq]
        dsimp only [l]
        ring
      · have h1ml : 1 - l = w₃ + w₂ * (1 - t) := by dsimp only [l]; linarith
        rw [h1ml]
        dsimp only [l]
        have hstep : w₂ * f u₂ ≤ w₂ * (t * f u₁ + (1 - t) * f u₃) :=
          mul_le_mul_of_nonneg_left hle hw₂
        linarith
    · rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hu23_eq : u₂ = u₃ := by
          have : (u₃ - u₂) / (u₃ - u₁) = 0 := ht_zero.symm
          have hsub : u₃ - u₂ = 0 := (div_eq_zero_iff.mp this).resolve_right hden.ne'
          linarith
        refine ⟨u₁, u₂, w₁, Or.inl rfl, Or.inr (Or.inl rfl), ⟨hw₁, by linarith⟩, ?_, ?_⟩
        · rw [← hu23_eq]
          have h1mw : 1 - w₁ = w₂ + w₃ := by linarith
          rw [h1mw]
          ring
        · rw [← hu23_eq]
          have h1mw : 1 - w₁ = w₂ + w₃ := by linarith
          rw [h1mw]
          linarith
      · rcases eq_or_lt_of_le ht1 with ht_one | ht_lt1
        · have hu12_eq : u₁ = u₂ := by
            have hdiv : (u₃ - u₂) / (u₃ - u₁) = 1 := ht_one
            have hsub : u₃ - u₂ = u₃ - u₁ := (div_eq_one_iff_eq hden.ne').mp hdiv
            linarith
          refine ⟨u₂, u₃, w₁ + w₂, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
            ⟨by linarith, by linarith⟩, ?_, ?_⟩
          · rw [hu12_eq]
            have h1mw : 1 - (w₁ + w₂) = w₃ := by linarith
            rw [h1mw]
            ring
          · rw [hu12_eq]
            have h1mw : 1 - (w₁ + w₂) = w₃ := by linarith
            rw [h1mw]
            linarith
        · have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
          rcases le_total (w₁ / t) (w₃ / (1 - t)) with hmin | hmin
          · let s : ℝ := w₁ / t
            have hs_nonneg : 0 ≤ s := div_nonneg hw₁ ht_pos.le
            have hst : s * t = w₁ := div_mul_cancel₀ w₁ ht_pos.ne'
            have hs1mt : s * (1 - t) ≤ w₃ := by
              have h1 := mul_le_mul_of_nonneg_right hmin h1mt_pos.le
              rwa [div_mul_cancel₀ w₃ h1mt_pos.ne'] at h1
            let l : ℝ := w₂ + s
            have hl0 : 0 ≤ l := by positivity
            have hl1 : l ≤ 1 := by
              have h1ml : 1 - l = w₃ - s * (1 - t) := by dsimp only [l]; linarith
              linarith
            refine ⟨u₂, u₃, l, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ⟨hl0, hl1⟩, ?_, ?_⟩
            · have h1ml : 1 - l = w₃ - s * (1 - t) := by dsimp only [l]; linarith
              rw [h1ml]
              dsimp only [l]
              linear_combination -s * hu₂_eq - hst * u₁
            · have h1ml : 1 - l = w₃ - s * (1 - t) := by dsimp only [l]; linarith
              rw [h1ml]
              dsimp only [l]
              have hinc : 0 ≤ s * (f u₂ - (t * f u₁ + (1 - t) * f u₃)) :=
                mul_nonneg hs_nonneg (sub_nonneg.mpr hgt.le)
              linear_combination hinc - hst * f u₁
          · let s : ℝ := w₃ / (1 - t)
            have hs_nonneg : 0 ≤ s := div_nonneg hw₃ h1mt_pos.le
            have hs1mt : s * (1 - t) = w₃ := div_mul_cancel₀ w₃ h1mt_pos.ne'
            have hst : s * t ≤ w₁ := by
              have h1 := mul_le_mul_of_nonneg_right hmin ht_pos.le
              rwa [div_mul_cancel₀ w₁ ht_pos.ne'] at h1
            let l : ℝ := w₁ - s * t
            have hl0 : 0 ≤ l := sub_nonneg.mpr hst
            have hl1 : l ≤ 1 := by
              have h1ml : 1 - l = w₂ + s := by dsimp only [l]; linarith
              linarith
            refine ⟨u₁, u₂, l, Or.inl rfl, Or.inr (Or.inl rfl), ⟨hl0, hl1⟩, ?_, ?_⟩
            · have h1ml : 1 - l = w₂ + s := by dsimp only [l]; linarith
              rw [h1ml]
              dsimp only [l]
              linear_combination -s * hu₂_eq - hs1mt * u₃
            · have h1ml : 1 - l = w₂ + s := by dsimp only [l]; linarith
              rw [h1ml]
              dsimp only [l]
              have hinc : 0 ≤ s * (f u₂ - (t * f u₁ + (1 - t) * f u₃)) :=
                mul_nonneg hs_nonneg (sub_nonneg.mpr hgt.le)
              linear_combination hinc - hs1mt * f u₃

/-- Any 3-point convex combination on `[0, ∞)` is dominated by a 2-point convex combination on
`[0, ∞)` with the same barycenter. -/
private lemma reduce_three_nonneg (f : ℝ → ℝ) {u₁ u₂ u₃ w₁ w₂ w₃ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ (p q l : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      w₁ * u₁ + w₂ * u₂ + w₃ * u₃ = l * p + (1 - l) * q ∧
      w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ ≤ l * f p + (1 - l) * f q := by
  have from_ordered : ∀ {a b c wa wb wc : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ≤ b → b ≤ c → 0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = 1 →
      ∃ (p q l : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
        wa * a + wb * b + wc * c = l * p + (1 - l) * q ∧
        wa * f a + wb * f b + wc * f c ≤ l * f p + (1 - l) * f q := by
    intro a b c wa wb wc ha hb hc hab hbc hwa hwb hwc hws
    obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
      reduce_three_ordered f hab hbc hwa hwb hwc hws
    have hp0 : 0 ≤ p := by rcases hp with rfl | rfl | rfl <;> assumption
    have hq0 : 0 ≤ q := by rcases hq with rfl | rfl | rfl <;> assumption
    exact ⟨p, q, l, hp0, hq0, hl, hpos, hval⟩
  rcases le_total u₁ u₂ with h12 | h21
  · rcases le_total u₂ u₃ with h23 | h32
    · exact from_ordered hu₁ hu₂ hu₃ h12 h23 hw₁ hw₂ hw₃ hsum
    · rcases le_total u₁ u₃ with h13 | h31
      · obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
          from_ordered hu₁ hu₃ hu₂ h13 h32 hw₁ hw₃ hw₂ (by linarith)
        exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩
      · obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
          from_ordered hu₃ hu₁ hu₂ h31 h12 hw₃ hw₁ hw₂ (by linarith)
        exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩
  · rcases le_total u₁ u₃ with h13 | h31
    · obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
        from_ordered hu₂ hu₁ hu₃ h21 h13 hw₂ hw₁ hw₃ (by linarith)
      exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩
    · rcases le_total u₂ u₃ with h23 | h32
      · obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
          from_ordered hu₂ hu₃ hu₁ h23 h31 hw₂ hw₃ hw₁ (by linarith)
        exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩
      · obtain ⟨p, q, l, hp, hq, hl, hpos, hval⟩ :=
          from_ordered hu₃ hu₂ hu₁ h32 h21 hw₃ hw₂ hw₁ (by linarith)
        exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩

/-- Any 4-point convex combination on `[0, ∞)` is dominated by a 2-point convex combination on
`[0, ∞)` with the same barycenter. -/
private lemma reduce_four_nonneg (f : ℝ → ℝ) {u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hu₄ : 0 ≤ u₄)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1) :
    ∃ (p q l : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      w₁ * u₁ + w₂ * u₂ + w₃ * u₃ + w₄ * u₄ = l * p + (1 - l) * q ∧
      w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ + w₄ * f u₄ ≤ l * f p + (1 - l) * f q := by
  let S : ℝ := w₁ + w₂ + w₃
  rcases eq_or_lt_of_le (show 0 ≤ S by dsimp only [S]; linarith) with hS0 | hSpos
  · have hw1z : w₁ = 0 := by dsimp only [S] at hS0; linarith
    have hw2z : w₂ = 0 := by dsimp only [S] at hS0; linarith
    have hw3z : w₃ = 0 := by dsimp only [S] at hS0; linarith
    have hw4o : w₄ = 1 := by linarith
    refine ⟨u₄, u₄, 1, hu₄, hu₄, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [hw1z, hw2z, hw3z, hw4o]; ring
    · rw [hw1z, hw2z, hw3z, hw4o]; norm_num
  · obtain ⟨p₁, q₁, l₁, hp₁, hq₁, hl₁, hpos₁, hval₁⟩ :=
      reduce_three_nonneg f hu₁ hu₂ hu₃
        (div_nonneg hw₁ hSpos.le) (div_nonneg hw₂ hSpos.le) (div_nonneg hw₃ hSpos.le)
        (by rw [← add_div, ← add_div]; exact div_self hSpos.ne')
    have hpos₁' : w₁ * u₁ + w₂ * u₂ + w₃ * u₃ = (S * l₁) * p₁ + (S * (1 - l₁)) * q₁ := by
      have hmul := congrArg (S * ·) hpos₁
      have hL : S * (w₁ / S * u₁ + w₂ / S * u₂ + w₃ / S * u₃) =
          w₁ * u₁ + w₂ * u₂ + w₃ * u₃ := by field_simp [hSpos.ne']
      linarith
    have hval₁' : w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ ≤
        (S * l₁) * f p₁ + (S * (1 - l₁)) * f q₁ := by
      have hmul := mul_le_mul_of_nonneg_left hval₁ hSpos.le
      have hL : S * (w₁ / S * f u₁ + w₂ / S * f u₂ + w₃ / S * f u₃) =
          w₁ * f u₁ + w₂ * f u₂ + w₃ * f u₃ := by field_simp [hSpos.ne']
      linarith
    obtain ⟨p, q, l, hp, hq, hl, hpos₂, hval₂⟩ :=
      reduce_three_nonneg f hp₁ hq₁ hu₄
        (mul_nonneg hSpos.le hl₁.1) (mul_nonneg hSpos.le (sub_nonneg.mpr hl₁.2)) hw₄
        (by dsimp only [S]; linarith)
    exact ⟨p, q, l, hp, hq, hl, by linarith, by linarith⟩

/-- `omegaEtaEnvelope η ω` is concave on `[0, ∞)` whenever `η` is positive and concave on
`(0, ∞)` and `ω` is a modulus. -/
theorem concaveOn_omegaEtaEnvelope {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) :
    ConcaveOn ℝ (Set.Ici 0) (omegaEtaEnvelope η ω) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb_nonneg : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    simp
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · have ha1 : a = 1 := by linarith
    rw [ha1]
    simp
  have h1 : ∀ u ∈ { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ },
      ∀ v ∈ { v : ℝ | ∃ (y₁ y₂ m : ℝ), 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ m ∈ Set.Icc (0 : ℝ) 1 ∧
        y = m * y₁ + (1 - m) * y₂ ∧ v = m * omegaEta η ω y₁ + (1 - m) * omegaEta η ω y₂ },
      a * u + b * v ≤ omegaEtaEnvelope η ω (a * x + b * y) := by
    rintro _ ⟨x₁, x₂, l, hx₁, hx₂, hl, hx_eq, rfl⟩ _ ⟨y₁, y₂, m, hy₁, hy₂, hm, hy_eq, rfl⟩
    obtain ⟨p, q, r, hp, hq, hr, hpos, hval⟩ :=
      reduce_four_nonneg (omegaEta η ω) hx₁ hx₂ hy₁ hy₂
        (mul_nonneg ha hl.1) (mul_nonneg ha (sub_nonneg.mpr hl.2))
        (mul_nonneg hb hm.1) (mul_nonneg hb (sub_nonneg.mpr hm.2))
        (by linarith)
    have hxy_eq : a * x + b * y = r * p + (1 - r) * q := by
      rw [hx_eq, hy_eq]
      linarith
    have hval_le : a * (l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂) +
        b * (m * omegaEta η ω y₁ + (1 - m) * omegaEta η ω y₂) ≤
        r * omegaEta η ω p + (1 - r) * omegaEta η ω q := by
      linarith
    rw [hxy_eq]
    exact hval_le.trans (le_omegaEtaEnvelope_of_combo hη hη_conc hω hp hq hr)
  have hstep1 : ∀ u ∈ { v : ℝ | ∃ (x₁ x₂ l : ℝ), 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
      x = l * x₁ + (1 - l) * x₂ ∧ v = l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ },
      a * u + b * omegaEtaEnvelope η ω y ≤ omegaEtaEnvelope η ω (a * x + b * y) := by
    intro u hu
    have hsub : omegaEtaEnvelope η ω y ≤
        (omegaEtaEnvelope η ω (a * x + b * y) - a * u) / b := by
      rw [omegaEtaEnvelope_def]
      refine csSup_le (comboSet_nonempty η ω hy) fun v hv ↦ ?_
      rw [le_div_iff₀ hbpos]
      linarith [h1 u hu v hv]
    have hmul := (le_div_iff₀ hbpos).mp hsub
    linarith
  have hstep2 : omegaEtaEnvelope η ω x ≤
      (omegaEtaEnvelope η ω (a * x + b * y) - b * omegaEtaEnvelope η ω y) / a := by
    rw [omegaEtaEnvelope_def]
    refine csSup_le (comboSet_nonempty η ω hx) fun u hu ↦ ?_
    rw [le_div_iff₀ hapos]
    linarith [hstep1 u hu]
  have hmul := (le_div_iff₀ hapos).mp hstep2
  linarith

/-- If `η` is positive and concave on `(0, ∞)` and `ω` is a modulus, then `omegaEtaEnvelope η ω`
is a modulus. -/
theorem isModulus_omegaEtaEnvelope {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) :
    IsModulus (omegaEtaEnvelope η ω) := by
  have hnonneg : ∀ t ≥ 0, 0 ≤ omegaEtaEnvelope η ω t := fun t ht ↦
    (omegaEta_nonneg η hω t).trans (omegaEta_le_omegaEtaEnvelope hη hη_conc hω ht)
  have hconc : ConcaveOn ℝ (Set.Ici 0) (omegaEtaEnvelope η ω) :=
    concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hmono : MonotoneOn (omegaEtaEnvelope η ω) (Set.Ici 0) :=
    concaveOn_Ici_monotoneOn hconc hnonneg
  have hmod_ωη : IsModulus (omegaEta η ω) := isModulus_omegaEta hη hη_conc hω
  have htendsto : Filter.Tendsto (omegaEtaEnvelope η ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hmod_ωη.tendsto_zero.const_mul 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hnonneg t (le_of_lt ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact omegaEtaEnvelope_le_two_mul hη hη_conc hω (le_of_lt ht)
  exact (isModulus_iff _).mpr ⟨hnonneg, hmono, htendsto⟩

/-- `η`-step increment bound for `omegaEtaEnvelope`: for positive concave `η` on `(0, ∞)`,
concave modulus `ω`, and `t > 0` with `η t ≤ t`,
`omegaEtaEnvelope η ω (t + η t) ≤ omegaEtaEnvelope η ω t + 2 * ω (η t)`. -/
theorem omegaEtaEnvelope_add_eta_le {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω)
    (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω) {t : ℝ} (ht : 0 < t) (hηt_le : η t ≤ t) :
    omegaEtaEnvelope η ω (t + η t) ≤ omegaEtaEnvelope η ω t + 2 * ω (η t) := by
  have hηt_pos : 0 < η t := hη t ht
  have hη_mono : MonotoneOn η (Set.Ioi 0) :=
    concaveOn_Ioi_monotoneOn hη_conc (fun s hs ↦ (hη s hs).le)
  have hω_anti : AntitoneOn (fun s ↦ ω s / s) (Set.Ioi 0) :=
    concaveOn_Ici_div_antitoneOn hω_conc (fun s hs ↦ hω.nonneg hs)
  have hψ_conc : ConcaveOn ℝ (Set.Ici 0) (omegaEtaEnvelope η ω) :=
    concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hbound : ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      x₁ ≤ x₂ → t + η t = l * x₁ + (1 - l) * x₂ →
      l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ ≤
        omegaEtaEnvelope η ω t + 2 * ω (η t) := by
    intro x₁ hx₁ x₂ hx₂ l hl hx₁₂ hcomb
    rcases le_or_gt t x₁ with htx₁ | hx₁t
    · have hstep : ∀ u : ℝ, t ≤ u → omegaEta η ω u ≤ omegaEta η ω (u - η t) + ω (η t) := by
        intro u htu
        have hu_pos : 0 < u := lt_of_lt_of_le ht htu
        have hu_sub : 0 ≤ u - η t := by linarith
        have h1 := omegaEta_add_le_add_max_of_nonneg η hω hu_sub hηt_pos
        rw [sub_add_cancel] at h1
        have hdiv : η t / η u ≤ 1 := by
          rw [div_le_one (hη u hu_pos)]
          exact hη_mono ht hu_pos htu
        rwa [max_eq_left hdiv, one_mul] at h1
      have h1 := hstep x₁ htx₁
      have h2 := hstep x₂ (htx₁.trans hx₁₂)
      have hx₁_sub : 0 ≤ x₁ - η t := by linarith
      have hx₂_sub : 0 ≤ x₂ - η t := by linarith
      have hlin : l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x₂ ≤
          l * omegaEta η ω (x₁ - η t) + (1 - l) * omegaEta η ω (x₂ - η t) + ω (η t) := by
        have hm1 := mul_le_mul_of_nonneg_left h1 hl.1
        have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hl.2)
        linarith
      have hto_ψ : l * omegaEta η ω (x₁ - η t) + (1 - l) * omegaEta η ω (x₂ - η t) ≤
          omegaEtaEnvelope η ω t := by
        have h1' := mul_le_mul_of_nonneg_left
          (omegaEta_le_omegaEtaEnvelope hη hη_conc hω hx₁_sub) hl.1
        have h2' := mul_le_mul_of_nonneg_left
          (omegaEta_le_omegaEtaEnvelope hη hη_conc hω hx₂_sub) (sub_nonneg.mpr hl.2)
        have hc := hψ_conc.2 hx₁_sub hx₂_sub hl.1 (sub_nonneg.mpr hl.2) (by ring)
        simp only [smul_eq_mul] at hc
        rw [show l * (x₁ - η t) + (1 - l) * (x₂ - η t) = t by linarith] at hc
        linarith
      linarith [hω.nonneg hηt_pos.le]
    · have hl_lt1 : l < 1 := by
        by_contra hge
        push Not at hge
        have hl1 : l = 1 := le_antisymm hl.2 hge
        rw [hl1] at hcomb
        linarith
      have h1ml_pos : 0 < 1 - l := sub_pos.mpr hl_lt1
      let h : ℝ := η t / (1 - l)
      let x : ℝ := x₂ - h
      have hh_pos : 0 < h := div_pos hηt_pos h1ml_pos
      have hx_ge_t : t ≤ x := by
        have hmul : (1 - l) * t ≤ (1 - l) * x := by
          have h1 : (1 - l) * x = (1 - l) * x₂ - η t := by
            dsimp only [x, h]
            field_simp [h1ml_pos.ne']
          have h2 : l * x₁ ≤ l * t := mul_le_mul_of_nonneg_left hx₁t.le hl.1
          linarith
        exact le_of_mul_le_mul_left hmul h1ml_pos
      have hx_pos : 0 < x := lt_of_lt_of_le ht hx_ge_t
      have hx_add_h : x + h = x₂ := by dsimp only [x]; ring
      have hcomb_t : l * x₁ + (1 - l) * x = t := by
        have h1 : (1 - l) * x = (1 - l) * x₂ - η t := by
          dsimp only [x, h]
          field_simp [h1ml_pos.ne']
        linarith
      have hto_ψ : l * omegaEta η ω x₁ + (1 - l) * omegaEta η ω x ≤ omegaEtaEnvelope η ω t := by
        have h1' := mul_le_mul_of_nonneg_left
          (omegaEta_le_omegaEtaEnvelope hη hη_conc hω hx₁) hl.1
        have h2' := mul_le_mul_of_nonneg_left
          (omegaEta_le_omegaEtaEnvelope hη hη_conc hω hx_pos.le) h1ml_pos.le
        have hc := hψ_conc.2 hx₁ hx_pos.le hl.1 h1ml_pos.le (by ring)
        simp only [smul_eq_mul] at hc
        rw [hcomb_t] at hc
        linarith
      rcases le_or_gt h (η (x + h)) with hh_le | hh_gt
      · have h1 := omegaEta_add_le_add_max η hω hx_pos hh_pos
        have hdiv : h / η (x + h) ≤ 1 := (div_le_one (hη (x + h) (add_pos hx_pos hh_pos))).mpr hh_le
        rw [max_eq_left hdiv, one_mul, hx_add_h] at h1
        have hωh : ω h ≤ ω (η t) / (1 - l) := by
          have hc1 : 1 ≤ (1 - l)⁻¹ := (one_le_inv₀ h1ml_pos).mpr (by linarith [hl.1])
          have hmul := concaveOn_Ici_mul_le hω_conc (fun s hs ↦ hω.nonneg hs) hηt_pos hc1
          have harg : (1 - l)⁻¹ * η t = h := by dsimp only [h]; ring
          have hrhs : (1 - l)⁻¹ * ω (η t) = ω (η t) / (1 - l) := by ring
          rwa [harg, hrhs] at hmul
        have hmul_x₂ : (1 - l) * omegaEta η ω x₂ ≤ (1 - l) * omegaEta η ω x + ω (η t) := by
          have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right hωh _)) h1ml_pos.le
          have hcalc : (1 - l) * (omegaEta η ω x + ω (η t) / (1 - l)) =
              (1 - l) * omegaEta η ω x + ω (η t) := by field_simp [h1ml_pos.ne']
          linarith
        linarith [hω.nonneg hηt_pos.le]
      · have hge : η x / 2 ≤ h := by
          have hηx_le : η x ≤ η (x + h) := hη_mono hx_pos (add_pos hx_pos hh_pos) (by linarith)
          linarith [hη x hx_pos]
        have h1 := omegaEta_add_le_add_two_mul hη hη_mono hω hx_pos hh_pos hge
        rw [hx_add_h] at h1
        have hratio : ω (η x) / η x ≤ ω (η t) / η t :=
          hω_anti hηt_pos (hη x hx_pos) (hη_mono ht hx_pos hx_ge_t)
        have h2 : 2 * (h * ω (η x) / η x) ≤ 2 * (ω (η t) / (1 - l)) := by
          have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg zero_le_two hh_pos.le)
          have hL : 2 * h * (ω (η x) / η x) = 2 * (h * ω (η x) / η x) := by ring
          have hR : 2 * h * (ω (η t) / η t) = 2 * (ω (η t) / (1 - l)) := by
            dsimp only [h]
            field_simp [hηt_pos.ne', h1ml_pos.ne']
          linarith
        have hmul_x₂ : (1 - l) * omegaEta η ω x₂ ≤ (1 - l) * omegaEta η ω x + 2 * ω (η t) := by
          have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) h1ml_pos.le
          have hcalc : (1 - l) * (omegaEta η ω x + 2 * (ω (η t) / (1 - l))) =
              (1 - l) * omegaEta η ω x + 2 * ω (η t) := by field_simp [h1ml_pos.ne']
          linarith
        linarith
  refine omegaEtaEnvelope_le_of_forall_combo η ω (add_pos ht hηt_pos).le
    fun x₁ hx₁ x₂ hx₂ l hl hcomb ↦ ?_
  rcases le_total x₁ x₂ with hx₁₂ | hx₂₁
  · exact hbound x₁ hx₁ x₂ hx₂ l hl hx₁₂ hcomb
  · have h := hbound x₂ hx₂ x₁ hx₁ (1 - l) ⟨sub_nonneg.mpr hl.2, by linarith [hl.1]⟩ hx₂₁
      (by linarith)
    linarith

end EnvelopeProperties

/-! ### Uniform Increment Estimate for Concave Moduli -/

section UniformIncrement

/-- Secant-slope antitonicity for a concave function `ψ` on `[0, ∞)` in both endpoints:
for `0 ≤ a ≤ b` and `0 < s ≤ r`, `(ψ (b + r) - ψ b) / r ≤ (ψ (a + s) - ψ a) / s`. -/
private lemma concaveOn_Ici_slope_le {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Set.Ici 0) ψ)
    {a b s r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 < s) (hsr : s ≤ r) :
    (ψ (b + r) - ψ b) / r ≤ (ψ (a + s) - ψ a) / s := by
  have hb : 0 ≤ b := ha.trans hab
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have h1 : (ψ (b + r) - ψ b) / r ≤ (ψ (b + s) - ψ b) / s := by
    have hbs : b + s ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
    have hbr : b + r ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
    have hkey := hψ.neg.secant_mono hb hbs hbr (by linarith) (by linarith) (by linarith)
    simp only [Pi.neg_apply, add_sub_cancel_left] at hkey
    have hL : (-ψ (b + s) - -ψ b) / s = -((ψ (b + s) - ψ b) / s) := by ring
    have hR : (-ψ (b + r) - -ψ b) / r = -((ψ (b + r) - ψ b) / r) := by ring
    linarith
  have h2 : (ψ (b + s) - ψ b) / s ≤ (ψ (a + s) - ψ a) / s := by
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · exact le_rfl
    · have hbs : b + s ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
      have hstep1 : (ψ (b + s) - ψ b) / s ≤ (ψ (b + s) - ψ a) / (b + s - a) := by
        have hkey := hψ.neg.secant_mono_aux3 ha hbs hab_lt (by linarith)
        simp only [Pi.neg_apply, add_sub_cancel_left] at hkey
        have hL : (-ψ (b + s) - -ψ a) / (b + s - a) = -((ψ (b + s) - ψ a) / (b + s - a)) := by
          ring
        have hR : (-ψ (b + s) - -ψ b) / s = -((ψ (b + s) - ψ b) / s) := by ring
        linarith
      have hstep2 : (ψ (b + s) - ψ a) / (b + s - a) ≤ (ψ (a + s) - ψ a) / s := by
        have hkey := hψ.neg.secant_mono_aux2 (y := a + s) ha hbs (by linarith) (by linarith)
        simp only [Pi.neg_apply, add_sub_cancel_left] at hkey
        have hL : (-ψ (a + s) - -ψ a) / s = -((ψ (a + s) - ψ a) / s) := by ring
        have hR : (-ψ (b + s) - -ψ a) / (b + s - a) = -((ψ (b + s) - ψ a) / (b + s - a)) := by
          ring
        linarith
      exact hstep1.trans hstep2
  exact h1.trans h2

/-- Uniform increment bound for a concave modulus `ψ` satisfying an `η`-step bound and an origin
bound: if `η` is positive and concave on `(0, ∞)`, `ψ` is a concave modulus, `ω` is a modulus,
`C > 0`, `ψ (t + η t) - ψ t ≤ C * ω (η t)` whenever `t > 0` and `η t ≤ t`, and
`ψ h ≤ C * max 1 (h / η h) * ω h` for all `h > 0`, then
`ψ (x + h) - ψ x ≤ 2 * C * max 1 (h / η (x + h)) * ω h` for all `x, h > 0`. -/
theorem concave_increment_le_of_step_and_origin {η ψ ω : ℝ → ℝ} {C : ℝ}
    (hη : ∀ t > 0, 0 < η t) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hψ : IsModulus ψ) (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ)
    (hω : IsModulus ω) (hC : 0 < C)
    (h1 : ∀ t > 0, η t ≤ t → ψ (t + η t) - ψ t ≤ C * ω (η t))
    (h2 : ∀ h > 0, ψ h ≤ C * max 1 (h / η h) * ω h)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ψ (x + h) - ψ x ≤ 2 * C * max 1 (h / η (x + h)) * ω h := by
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono : MonotoneOn η (Set.Ioi 0) := concaveOn_Ioi_monotoneOn hη_conc hη_nonneg
  have hψ_sub : IsSubadditiveOnIci ψ := hψ.subadditive_of_concaveOn hψ_conc
  have hxh_pos : 0 < x + h := add_pos hx hh
  have hηxh_pos : 0 < η (x + h) := hη (x + h) hxh_pos
  have hηh_pos : 0 < η h := hη h hh
  have hωh_nonneg : 0 ≤ ω h := hω.nonneg hh.le
  by_cases ha : x ≤ h
  · have hη_le : η (x + h) ≤ 2 * η h := by
      have hm1 : η (x + h) ≤ η (2 * h) :=
        hη_mono hxh_pos (mem_Ioi.mpr (by linarith)) (by linarith)
      have hm2 : η (2 * h) ≤ 2 * η h := concaveOn_Ioi_mul_le hη_conc hη_nonneg hh (by norm_num)
      exact hm1.trans hm2
    have hdiv_le : h / η h ≤ 2 * (h / η (x + h)) := by
      rw [show 2 * (h / η (x + h)) = (2 * h) / η (x + h) by ring, div_le_div_iff₀ hηh_pos hηxh_pos]
      nlinarith
    have hmax_le : max 1 (h / η h) ≤ 2 * max 1 (h / η (x + h)) := by
      refine max_le ?_ ?_
      · linarith [le_max_left (1 : ℝ) (h / η (x + h))]
      · exact hdiv_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    have hsub : ψ (x + h) - ψ x ≤ ψ h := by
      linarith [(isSubadditiveOnIci_iff ψ).mp hψ_sub x hx.le h hh.le]
    have hstep := h2 h hh
    have hmul : C * max 1 (h / η h) * ω h ≤ 2 * C * max 1 (h / η (x + h)) * ω h := by
      have hm := mul_le_mul_of_nonneg_left hmax_le hC.le
      have hm' := mul_le_mul_of_nonneg_right hm hωh_nonneg
      linarith
    exact hsub.trans (hstep.trans hmul)
  · by_cases hb : h ≤ η h
    · have hsub : ψ (x + h) - ψ x ≤ ψ h := by
        linarith [(isSubadditiveOnIci_iff ψ).mp hψ_sub x hx.le h hh.le]
      have hdiv : h / η h ≤ 1 := (div_le_one hηh_pos).mpr hb
      have hstep := h2 h hh
      rw [max_eq_left hdiv, mul_one] at hstep
      have hle_rhs : C * ω h ≤ 2 * C * max 1 (h / η (x + h)) * ω h := by
        have hm1 : C ≤ 2 * C * max 1 (h / η (x + h)) := by
          have hge1 : 1 ≤ max 1 (h / η (x + h)) := le_max_left _ _
          nlinarith
        exact mul_le_mul_of_nonneg_right hm1 hωh_nonneg
      exact hsub.trans (hstep.trans hle_rhs)
    · push Not at ha hb
      by_cases hc : η x ≤ h
      · have hηx_pos : 0 < η x := hη x hx
        have hη_le : η (x + h) ≤ 2 * η x := by
          have hm1 : η (x + h) ≤ η (2 * x) :=
            hη_mono hxh_pos (mem_Ioi.mpr (by linarith)) (by linarith)
          have hm2 : η (2 * x) ≤ 2 * η x :=
            concaveOn_Ioi_mul_le hη_conc hη_nonneg hx (by norm_num)
          exact hm1.trans hm2
        have hslope := concaveOn_Ici_slope_le hψ_conc hx.le le_rfl hηx_pos hc
        have hmul1 : ψ (x + h) - ψ x ≤ h * ((ψ (x + η x) - ψ x) / η x) := by
          have hm := mul_le_mul_of_nonneg_left hslope hh.le
          have hL : h * ((ψ (x + h) - ψ x) / h) = ψ (x + h) - ψ x := mul_div_cancel₀ _ hh.ne'
          linarith
        have hstep1 : ψ (x + η x) - ψ x ≤ C * ω (η x) := h1 x hx (hc.trans ha.le)
        have hmul2 : h * ((ψ (x + η x) - ψ x) / η x) ≤ C * (h / η x) * ω (η x) := by
          have hm := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hstep1 hηx_pos.le) hh.le
          have hR : h * (C * ω (η x) / η x) = C * (h / η x) * ω (η x) := by ring
          linarith
        have hdiv_le : h / η x ≤ 2 * (h / η (x + h)) := by
          rw [show 2 * (h / η (x + h)) = (2 * h) / η (x + h) by ring,
            div_le_div_iff₀ hηx_pos hηxh_pos]
          nlinarith
        have hω_le : ω (η x) ≤ ω h := hω.mono hηx_pos.le hh.le hc
        have hmul3 : C * (h / η x) * ω (η x) ≤ 2 * C * (h / η (x + h)) * ω h := by
          have hA : C * (h / η x) ≤ 2 * C * (h / η (x + h)) := by nlinarith
          have hA0 : 0 ≤ C * (h / η x) := by positivity
          exact (mul_le_mul_of_nonneg_left hω_le hA0).trans
            (mul_le_mul_of_nonneg_right hA hωh_nonneg)
        have hmul4 : 2 * C * (h / η (x + h)) * ω h ≤ 2 * C * max 1 (h / η (x + h)) * ω h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hωh_nonneg
        exact hmul1.trans (hmul2.trans (hmul3.trans hmul4))
      · push Not at hc
        have hcont_Ioi : ContinuousOn η (Set.Ioi 0) := hη_conc.continuousOn isOpen_Ioi
        have hsub_Icc : Set.Icc h x ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le hh hs.1
        have hcont_Icc : ContinuousOn η (Set.Icc h x) := hcont_Ioi.mono hsub_Icc
        have hmem_ivt : h ∈ Set.Icc (η h) (η x) := ⟨hb.le, hc.le⟩
        obtain ⟨t, ht_mem, hηt_eq⟩ := intermediate_value_Icc ha.le hcont_Icc hmem_ivt
        have ht_pos : 0 < t := lt_of_lt_of_le hh ht_mem.1
        have hηt_le_t : η t ≤ t := by rw [hηt_eq]; exact ht_mem.1
        have hslope := concaveOn_Ici_slope_le hψ_conc ht_pos.le ht_mem.2 hh le_rfl
        have hdiff_le : ψ (x + h) - ψ x ≤ ψ (t + h) - ψ t := by
          have hm := mul_le_mul_of_nonneg_right hslope hh.le
          rwa [div_mul_cancel₀ _ hh.ne', div_mul_cancel₀ _ hh.ne'] at hm
        have hstep1 : ψ (t + h) - ψ t ≤ C * ω h := by
          have h1' := h1 t ht_pos hηt_le_t
          rwa [hηt_eq] at h1'
        have hle_rhs : C * ω h ≤ 2 * C * max 1 (h / η (x + h)) * ω h := by
          have hm1 : C ≤ 2 * C * max 1 (h / η (x + h)) := by
            have hge1 : 1 ≤ max 1 (h / η (x + h)) := le_max_left _ _
            nlinarith
          exact mul_le_mul_of_nonneg_right hm1 hωh_nonneg
        exact hdiff_le.trans (hstep1.trans hle_rhs)

/-- Combined uniform increment bound for `omegaEtaEnvelope`: for positive concave `η` on `(0, ∞)`
and concave modulus `ω`,
`omegaEtaEnvelope η ω (x + h) - omegaEtaEnvelope η ω x ≤ 4 * max 1 (h / η (x + h)) * ω h`
for all `x, h > 0`. -/
theorem omegaEtaEnvelope_sub_le {η ω : ℝ → ℝ} (hη : ∀ t > 0, 0 < η t)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω)
    (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    omegaEtaEnvelope η ω (x + h) - omegaEtaEnvelope η ω x ≤
      4 * max 1 (h / η (x + h)) * ω h := by
  have h1 : ∀ t > 0, η t ≤ t →
      omegaEtaEnvelope η ω (t + η t) - omegaEtaEnvelope η ω t ≤ 2 * ω (η t) := fun t ht hle ↦ by
    linarith [omegaEtaEnvelope_add_eta_le hη hη_conc hω hω_conc ht hle]
  have h2 : ∀ s > 0, omegaEtaEnvelope η ω s ≤ 2 * max 1 (s / η s) * ω s := fun s hs ↦ by
    have hupper := omegaEtaEnvelope_le_two_mul hη hη_conc hω hs.le
    have htriv := omegaEta_le_trivial η hω hs
    linarith
  have hres := concave_increment_le_of_step_and_origin hη hη_conc
    (isModulus_omegaEtaEnvelope hη hη_conc hω) (concaveOn_omegaEtaEnvelope hη hη_conc hω)
    hω (by norm_num : (0 : ℝ) < 2) h1 h2 hx hh
  linarith

end UniformIncrement

end Papers.arxiv_2403_14901
