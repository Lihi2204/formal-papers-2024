module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan D. Sokal, James Walrad,
   "Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi,
   \infty)$", arXiv:2404.12131, https://arxiv.org/abs/2404.12131. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.StieltjesContinuedFraction
public import Papers.arxiv_2404_12131.Defs

/-!
# Continued-Fraction Characterization of `ξ`-Stieltjes Moment Sequences (Theorem 2)

This module formalizes the contraction identity, the `ξ`-binomial transform on J-fractions,
the inductive bijection `α ↔ g`, the `(c) → (b)` monotone-domination induction, and Theorem 2
of Sokal–Walrad (`arXiv:2404.12131`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_12131.sFraction_contraction_jFraction`: even S-to-J contraction.
- `Papers.arxiv_2404_12131.xiBinomTransform_jFraction`: `ξ`-binomial shift on J-fractions.
- `Papers.arxiv_2404_12131.gToAlpha`, `Papers.arxiv_2404_12131.sokalWalradGSeq_gToAlpha`,
  `Papers.arxiv_2404_12131.xiBinomTransform_sFraction_eq_sokalWalrad`: inductive bijection.
- `Papers.arxiv_2404_12131.exists_sokalWalradG_of_mem_Icc`: `(c) → (b)` parameter induction.
- `Papers.arxiv_2404_12131.main_theorem_a_iff_b`,
  `Papers.arxiv_2404_12131.main_theorem_b_iff_c`,
  `Papers.arxiv_2404_12131.main_theorem_a_iff_c`,
  `Papers.arxiv_2404_12131.main_theorem_tfae`: Theorem 2.

## Source correspondence

- `main.tex` (`arXiv:2404.12131`):
  - Contraction formula: `sFraction_contraction_jFraction`.
  - Binomial transform on J-fractions: `xiBinomTransform_jFraction`.
  - Bijection `α ↔ g`: `gToAlpha`,
    `sokalWalradGSeq_gToAlpha`, `gToAlpha_sokalWalradGSeq`,
    `xiBinomTransform_sFraction_eq_sokalWalrad`.
  - Parameter induction:
    `exists_sokalWalradG_of_mem_Icc`.
  - Theorem 2: `main_theorem_a_iff_b`,
    `main_theorem_b_iff_c`, `main_theorem_a_iff_c`, `main_theorem_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12131

open MeasureTheory PaperLib
open scoped PowerSeries

/-- **Even contraction formula**: an S-fraction with coefficients
`α` equals a J-fraction with `γ 0 = α 0`, `γ (n + 1) = α (2 * n + 1) + α (2 * n + 2)`, and
`β n = α (2 * n) * α (2 * n + 1)`. -/
theorem sFraction_contraction_jFraction {R : Type*} [CommRing R] (α : ℕ → R) :
    PowerSeries.sFraction α =
      PowerSeries.jFraction
        (fun k ↦ match k with
          | 0 => α 0
          | k' + 1 => α (2 * k' + 1) + α (2 * k' + 2))
        (fun k ↦ α (2 * k) * α (2 * k + 1)) :=
  PowerSeries.sFraction_eq_jFraction α

/-- **`ξ`-binomial transform on J-fractions**: applying
`PowerSeries.xiBinomTransform ξ` shifts every diagonal J-fraction coefficient `γ k` to `γ k + ξ`
while fixing `β k`. -/
theorem xiBinomTransform_jFraction {R : Type*} [CommRing R] (ξ : R) (γ β : ℕ → R) :
    PowerSeries.xiBinomTransform ξ (PowerSeries.jFraction γ β) =
      PowerSeries.jFraction (fun k ↦ γ k + ξ) β :=
  PowerSeries.xiBinomTransform_jFraction ξ γ β

/-- Inverse map `g ↦ α` of `sokalWalradGSeq ξ` on nonnegative sequences with `g 0 = 0` (`ξ > 0`):
at even index `2 * k`, `g (2 * k + 1)`; at odd index `2 * k + 1`,
`(ξ * (1 + g (2 * k)) + g (2 * k + 1)) / (1 + g (2 * k)) * g (2 * k + 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def gToAlpha (ξ : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then g (j + 1)
  else (ξ * (1 + g (j - 1)) + g j) / (1 + g (j - 1)) * g (j + 1)

/-- Even-index evaluation of `gToAlpha`. -/
@[simp, grind =]
theorem gToAlpha_two_mul (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    gToAlpha ξ g (2 * k) = g (2 * k + 1) := by
  simp [gToAlpha]

/-- Odd-index evaluation of `gToAlpha`. -/
@[simp, grind =]
theorem gToAlpha_two_mul_add_one (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    gToAlpha ξ g (2 * k + 1) =
      (ξ * (1 + g (2 * k)) + g (2 * k + 1)) / (1 + g (2 * k)) * g (2 * k + 2) := by
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have hadd : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  simp [gToAlpha, hsub, hadd]

/-- Nonnegativity of `gToAlpha ξ g` when `0 ≤ ξ` and `0 ≤ g j` for all `j`. -/
theorem gToAlpha_nonneg {ξ : ℝ} {g : ℕ → ℝ} (hξ : 0 ≤ ξ) (hg : ∀ j, 0 ≤ g j) (k : ℕ) :
    0 ≤ gToAlpha ξ g k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, gToAlpha_two_mul]; exact hg _
  · rw [gToAlpha_two_mul_add_one]
    have hm0 := hg (2 * m)
    have hm1 := hg (2 * m + 1)
    have hm2 := hg (2 * m + 2)
    positivity

/-- Left-inverse identity `sokalWalradGSeq ξ (gToAlpha ξ g) = g` whenever `0 < ξ`, `g 0 = 0`, and
`∀ k, 0 ≤ g k`. -/
theorem sokalWalradGSeq_gToAlpha {ξ : ℝ} (hξ : 0 < ξ) {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hg : ∀ k, 0 ≤ g k) (n : ℕ) :
    sokalWalradGSeq ξ (gToAlpha ξ g) n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [hg0]
    · rw [sokalWalradGSeq_one, show (0 : ℕ) = 2 * 0 by rfl, gToAlpha_two_mul]
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, sokalWalradGSeq_two_mul_add_two,
          ih (2 * m) (by omega), ih (2 * m + 1) (by omega), gToAlpha_two_mul_add_one]
        have hm0 : 1 + g (2 * m) ≠ 0 := by linarith [hg (2 * m)]
        have hden : ξ * (1 + g (2 * m)) + g (2 * m + 1) ≠ 0 := by
          have : 0 < ξ * (1 + g (2 * m)) + g (2 * m + 1) := by
            have := hg (2 * m)
            have := hg (2 * m + 1)
            positivity
          exact this.ne'
        calc
          (1 + g (2 * m)) / (ξ * (1 + g (2 * m)) + g (2 * m + 1)) *
              ((ξ * (1 + g (2 * m)) + g (2 * m + 1)) / (1 + g (2 * m)) * g (2 * m + 2))
            = ((1 + g (2 * m)) / (1 + g (2 * m))) *
                ((ξ * (1 + g (2 * m)) + g (2 * m + 1)) /
                  (ξ * (1 + g (2 * m)) + g (2 * m + 1))) * g (2 * m + 2) := by ring
          _ = g (2 * m + 2) := by rw [div_self hm0, div_self hden, one_mul, one_mul]
      · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, sokalWalradGSeq_two_mul_add_one,
          gToAlpha_two_mul]

/-- Right-inverse identity `gToAlpha ξ (sokalWalradGSeq ξ α) = α` whenever `0 < ξ` and
`∀ k, 0 ≤ α k`. -/
theorem gToAlpha_sokalWalradGSeq {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (k : ℕ) :
    gToAlpha ξ (sokalWalradGSeq ξ α) k = α k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, gToAlpha_two_mul, sokalWalradGSeq_two_mul_add_one]
  · rw [gToAlpha_two_mul_add_one, sokalWalradGSeq_two_mul_add_two]
    have hg_nn : ∀ j, 0 ≤ sokalWalradGSeq ξ α j := sokalWalradGSeq_nonneg hξ.le hα
    have h1g : 1 + sokalWalradGSeq ξ α (2 * m) ≠ 0 := by linarith [hg_nn (2 * m)]
    have hden : ξ * (1 + sokalWalradGSeq ξ α (2 * m)) + sokalWalradGSeq ξ α (2 * m + 1) ≠ 0 := by
      have : 0 < ξ * (1 + sokalWalradGSeq ξ α (2 * m)) + sokalWalradGSeq ξ α (2 * m + 1) := by
        have := hg_nn (2 * m)
        have := hg_nn (2 * m + 1)
        positivity
      exact this.ne'
    field_simp [h1g, hden]

/-- **S-fraction contraction transformation**:
for `0 < ξ` and nonnegative `α : ℕ → ℝ`, applying `PowerSeries.xiBinomTransform ξ` to
`PowerSeries.sFraction α` yields
`PowerSeries.sFraction (sokalWalradAlphaCoeff ξ (sokalWalradGSeq ξ α))`. -/
theorem xiBinomTransform_sFraction_eq_sokalWalrad {ξ : ℝ} (hξ : 0 < ξ) {α : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) :
    PowerSeries.xiBinomTransform ξ (PowerSeries.sFraction α) =
      PowerSeries.sFraction (sokalWalradAlphaCoeff ξ (sokalWalradGSeq ξ α)) := by
  let g := sokalWalradGSeq ξ α
  have hg_nn : ∀ j, 0 ≤ g j := sokalWalradGSeq_nonneg hξ.le hα
  have hg0 : g 0 = 0 := sokalWalradGSeq_zero ξ α
  let α' := sokalWalradAlphaCoeff ξ g
  have h1 : α' 0 = α 0 + ξ := by
    dsimp only [α', g]
    rw [show (0 : ℕ) = 2 * 0 by rfl, sokalWalradAlphaCoeff_two_mul,
      sokalWalradGSeq_zero, sokalWalradGSeq_one]
    ring
  have h2 : ∀ k : ℕ, α' (2 * k + 1) + α' (2 * k + 2) = α (2 * k + 1) + α (2 * k + 2) + ξ := by
    intro k
    have hg2k : 0 ≤ g (2 * k) := hg_nn (2 * k)
    have hg2k1 : 0 ≤ g (2 * k + 1) := hg_nn (2 * k + 1)
    have hden_pos : 0 < ξ * (1 + g (2 * k)) + g (2 * k + 1) := by positivity
    have h1g : 1 + g (2 * k) ≠ 0 := by linarith
    dsimp only [α']
    rw [sokalWalradAlphaCoeff_two_mul_add_one, show 2 * k + 2 = 2 * (k + 1) by omega,
      sokalWalradAlphaCoeff_two_mul, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    have hge : g (2 * k + 1) = α (2 * k) := sokalWalradGSeq_two_mul_add_one ξ α k
    have hgo : g (2 * k + 3) = α (2 * k + 2) := sokalWalradGSeq_two_mul_add_one ξ α (k + 1)
    have hg2 : g (2 * k + 2) =
        (1 + g (2 * k)) / (ξ * (1 + g (2 * k)) + g (2 * k + 1)) * α (2 * k + 1) :=
      sokalWalradGSeq_two_mul_add_two ξ α k
    rw [hg2, hgo, hge]
    have hden_pos' : 0 < ξ * (1 + g (2 * k)) + α (2 * k) := hge ▸ hden_pos
    let d : ℝ := ξ * (1 + g (2 * k)) + α (2 * k)
    have hd_ne : d ≠ 0 := hden_pos'.ne'
    calc
      α (2 * k) * ((1 + g (2 * k)) / d * α (2 * k + 1)) / (1 + g (2 * k)) +
          (ξ * (1 + (1 + g (2 * k)) / d * α (2 * k + 1)) + α (2 * k + 2))
        = (α (2 * k) * α (2 * k + 1) / d) * ((1 + g (2 * k)) / (1 + g (2 * k))) +
            ξ * (1 + g (2 * k)) * α (2 * k + 1) / d + ξ + α (2 * k + 2) := by ring
      _ = (d / d) * α (2 * k + 1) + ξ + α (2 * k + 2) := by
          rw [div_self h1g]
          dsimp only [d]
          ring
      _ = α (2 * k + 1) + α (2 * k + 2) + ξ := by rw [div_self hd_ne]; ring
  have h3 : ∀ k : ℕ, α' (2 * k) * α' (2 * k + 1) = α (2 * k) * α (2 * k + 1) := by
    intro k
    have hg2k : 0 ≤ g (2 * k) := hg_nn (2 * k)
    have hg2k1 : 0 ≤ g (2 * k + 1) := hg_nn (2 * k + 1)
    have hden_pos : 0 < ξ * (1 + g (2 * k)) + g (2 * k + 1) := by positivity
    have h1g : 1 + g (2 * k) ≠ 0 := by linarith
    dsimp only [α']
    rw [sokalWalradAlphaCoeff_two_mul, sokalWalradAlphaCoeff_two_mul_add_one]
    have hge : g (2 * k + 1) = α (2 * k) := sokalWalradGSeq_two_mul_add_one ξ α k
    have hg2 : g (2 * k + 2) =
        (1 + g (2 * k)) / (ξ * (1 + g (2 * k)) + g (2 * k + 1)) * α (2 * k + 1) :=
      sokalWalradGSeq_two_mul_add_two ξ α k
    rw [hg2, hge]
    have hden_pos' : 0 < ξ * (1 + g (2 * k)) + α (2 * k) := hge ▸ hden_pos
    let d : ℝ := ξ * (1 + g (2 * k)) + α (2 * k)
    have hd_ne : d ≠ 0 := hden_pos'.ne'
    calc
      d * (α (2 * k) * ((1 + g (2 * k)) / d * α (2 * k + 1)) / (1 + g (2 * k)))
        = (d / d) * ((1 + g (2 * k)) / (1 + g (2 * k))) * (α (2 * k) * α (2 * k + 1)) := by ring
      _ = α (2 * k) * α (2 * k + 1) := by rw [div_self hd_ne, div_self h1g]; ring
  rw [sFraction_contraction_jFraction α, xiBinomTransform_jFraction,
    sFraction_contraction_jFraction α']
  congr 1
  · funext k
    cases k with
    | zero => exact h1.symm
    | succ k => exact (h2 k).symm
  · funext k
    exact (h3 k).symm

/-- Inductive step of Theorem 2 `(c) → (b)`: given
`ξ ≥ 0`, `g : ℕ → ℝ` (`∀ k, 0 ≤ g k`), and any `g'₀ ∈ [0, g 0]`, there exists `g' : ℕ → ℝ`
with `g' 0 = g'₀`, `0 ≤ g' (2 * k) ≤ g (2 * k)`, `g' (2 * k + 1) ≥ g (2 * k + 1) ≥ 0`, and
`sokalWalradAlphaCoeff ξ g' = sokalWalradAlphaCoeff ξ g`. -/
theorem exists_sokalWalradG_of_mem_Icc {ξ : ℝ} (hξ : 0 ≤ ξ) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    {g'₀ : ℝ} (hg'₀_nn : 0 ≤ g'₀) (hg'₀_le : g'₀ ≤ g 0) :
    ∃ g' : ℕ → ℝ, g' 0 = g'₀ ∧
      (∀ k, 0 ≤ g' (2 * k) ∧ g' (2 * k) ≤ g (2 * k)) ∧
      (∀ k, g (2 * k + 1) ≤ g' (2 * k + 1)) ∧
      (∀ k, 0 ≤ g' k) ∧
      (∀ k, sokalWalradAlphaCoeff ξ g' k = sokalWalradAlphaCoeff ξ g k) := by
  let step : ℕ → ℝ × ℝ := fun k ↦ Nat.rec
    (g'₀, g 1 + ξ * (g 0 - g'₀))
    (fun k prev ↦
      let g2k2 := if prev.2 = 0 then 0 else g (2 * k + 2) * (g (2 * k + 1) / prev.2) *
        ((1 + prev.1) / (1 + g (2 * k)))
      let g2k3 := g (2 * k + 3) + ξ * (g (2 * k + 2) - g2k2)
      (g2k2, g2k3))
    k
  let g' : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (step (n / 2)).1 else (step (n / 2)).2
  have hg'_even : ∀ k, g' (2 * k) = (step k).1 := fun k ↦ by simp [g']
  have hg'_odd : ∀ k, g' (2 * k + 1) = (step k).2 := fun k ↦ by
    simp [g', show (2 * k + 1) / 2 = k by omega]
  have hstep_ind : ∀ k, 0 ≤ (step k).1 ∧ (step k).1 ≤ g (2 * k) ∧
      g (2 * k + 1) ≤ (step k).2 ∧
      ξ * (step k).1 + (step k).2 = ξ * g (2 * k) + g (2 * k + 1) ∧
      (∀ m < k, (step m).2 * (step (m + 1)).1 / (1 + (step m).1) =
        g (2 * m + 1) * g (2 * m + 2) / (1 + g (2 * m))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hg'₀_nn, hg'₀_le, ?_, ?_, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
      · have := mul_nonneg hξ (sub_nonneg.mpr hg'₀_le)
        dsimp [step]; linarith
      · dsimp [step]; ring
    | succ k ih =>
      rcases ih with ⟨h2k_nn, h2k_le, h2k1_ge, _, ih_prod⟩
      have hk1_nn : 0 ≤ (step k).2 := (hg (2 * k + 1)).trans h2k1_ge
      have h1_prev : 0 < 1 + (step k).1 := by linarith
      have h1_g : 0 < 1 + g (2 * k) := by linarith [hg (2 * k)]
      have hstep1 : (step (k + 1)).1 =
          if (step k).2 = 0 then 0 else g (2 * k + 2) * (g (2 * k + 1) / (step k).2) *
            ((1 + (step k).1) / (1 + g (2 * k))) := rfl
      have hstep2 : (step (k + 1)).2 =
          g (2 * k + 3) + ξ * (g (2 * k + 2) - (step (k + 1)).1) := rfl
      have h2k2_nn : 0 ≤ (step (k + 1)).1 := by
        rw [hstep1]
        split_ifs with hz
        · exact le_rfl
        · have := hg (2 * k + 2)
          have := hg (2 * k + 1)
          positivity
      have h2k2_le : (step (k + 1)).1 ≤ g (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep1]
        split_ifs with hz
        · exact hg (2 * k + 2)
        · have hpos : 0 < (step k).2 := lt_of_le_of_ne hk1_nn (Ne.symm hz)
          have hr1 : g (2 * k + 1) / (step k).2 ≤ 1 := (div_le_one hpos).mpr h2k1_ge
          have hr2 : (1 + (step k).1) / (1 + g (2 * k)) ≤ 1 :=
            (div_le_one h1_g).mpr (by linarith)
          have hr1_nn : 0 ≤ g (2 * k + 1) / (step k).2 := div_nonneg (hg (2 * k + 1)) hpos.le
          have hr2_nn : 0 ≤ (1 + (step k).1) / (1 + g (2 * k)) :=
            div_nonneg h1_prev.le h1_g.le
          calc
            g (2 * k + 2) * (g (2 * k + 1) / (step k).2) * ((1 + (step k).1) / (1 + g (2 * k)))
              ≤ g (2 * k + 2) * 1 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hr1 (hg (2 * k + 2))) hr2 hr2_nn ?_
                exact mul_nonneg (hg (2 * k + 2)) zero_le_one
            _ = g (2 * k + 2) := by ring
      have h2k3_ge : g (2 * (k + 1) + 1) ≤ (step (k + 1)).2 := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hstep2]
        have := mul_nonneg hξ (sub_nonneg.mpr
          (by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using h2k2_le))
        linarith
      have hsum_eq : ξ * (step (k + 1)).1 + (step (k + 1)).2 =
          ξ * g (2 * (k + 1)) + g (2 * (k + 1) + 1) := by
        rw [hstep2, show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        ring
      have hprod_new : ∀ m < k + 1,
          (step m).2 * (step (m + 1)).1 / (1 + (step m).1) =
            g (2 * m + 1) * g (2 * m + 2) / (1 + g (2 * m)) := by
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact ih_prod m hlt
        · rw [hstep1]
          split_ifs with hz
          · have hg0' : g (2 * m + 1) = 0 := le_antisymm (hz ▸ h2k1_ge) (hg (2 * m + 1))
            rw [hz, hg0']
            simp
          · field_simp [hz, h1_prev.ne', h1_g.ne']
      exact ⟨h2k2_nn, h2k2_le, h2k3_ge, hsum_eq, hprod_new⟩
  refine ⟨g', by rw [show (0 : ℕ) = 2 * 0 by rfl, hg'_even]; rfl,
    fun k ↦ by rw [hg'_even]; exact ⟨(hstep_ind k).1, (hstep_ind k).2.1⟩,
    fun k ↦ by rw [hg'_odd]; exact (hstep_ind k).2.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, hg'_even]; exact (hstep_ind m).1
    · rw [hg'_odd]; exact (hg (2 * m + 1)).trans (hstep_ind m).2.2.1
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, sokalWalradAlphaCoeff_two_mul, sokalWalradAlphaCoeff_two_mul,
        hg'_even, hg'_odd]
      linear_combination (hstep_ind m).2.2.2.1
    · rw [sokalWalradAlphaCoeff_two_mul_add_one, sokalWalradAlphaCoeff_two_mul_add_one,
        hg'_odd, hg'_even, show 2 * m + 2 = 2 * (m + 1) by omega, hg'_even]
      exact (hstep_ind (m + 1)).2.2.2.2 m (Nat.lt_succ_self m)

/-- **Theorem 2 `(a) ↔ (b)`**: `a : ℕ → ℝ` is a `ξ`-Stieltjes moment sequence (`ξ ≥ 0`) iff
there exist `c ≥ 0` and `g : ℕ → [0, ∞)` with `g 0 = 0` such that
`mk a = C c * sFraction (sokalWalradAlphaCoeff ξ g)`. -/
theorem main_theorem_a_iff_b {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    IsXiStieltjesMomentSeq ξ a ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, 0 ≤ g k) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) := by
  rcases eq_or_lt_of_le hξ with rfl | hξ_pos
  · rw [isXiStieltjesMomentSeq_zero_iff,
      MeasureTheory.exists_representsStieltjesMoment_iff_sFraction]
    constructor
    · rintro ⟨c, α, hc, hα, hα_std, ha_s⟩
      let pair : ℕ → ℝ × ℝ := Nat.rec (0, α 0) fun k prev ↦
        let g_even := if α (2 * k) = 0 then 0 else (1 + prev.1) / α (2 * k) * α (2 * k + 1)
        (g_even, α (2 * (k + 1)))
      let g : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (pair (n / 2)).1 else (pair (n / 2)).2
      have hg_even_0 : g 0 = 0 := by simp [g, pair]
      have hg_odd : ∀ k, g (2 * k + 1) = α (2 * k) := fun k ↦ by
        simp only [g, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * k + 1) / 2 = k by omega]
        cases k <;> rfl
      have hg_even_succ : ∀ k, g (2 * k + 2) =
          if α (2 * k) = 0 then 0 else (1 + g (2 * k)) / α (2 * k) * α (2 * k + 1) := fun k ↦ by
        simp only [g, show (2 * k + 2) % 2 = 0 by omega, ↓reduceIte,
          show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k) % 2 = 0 by omega,
          show (2 * k) / 2 = k by omega]
        rfl
      have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
        suffices hpair : ∀ k, 0 ≤ (pair k).1 ∧ 0 ≤ (pair k).2 by
          dsimp only [g]
          split_ifs
          · exact (hpair _).1
          · exact (hpair _).2
        intro k
        induction k with
        | zero => exact ⟨le_rfl, hα 0⟩
        | succ k ih =>
          refine ⟨?_, hα _⟩
          change 0 ≤ if α (2 * k) = 0 then 0 else (1 + (pair k).1) / α (2 * k) * α (2 * k + 1)
          split_ifs
          · exact le_rfl
          · have h1 := ih.1
            have h2 := hα (2 * k)
            have h3 := hα (2 * k + 1)
            positivity
      have hα_eq : sokalWalradAlphaCoeff 0 g = α := by
        funext k
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [← two_mul, sokalWalradAlphaCoeff_two_mul, zero_mul, zero_add, hg_odd]
        · rw [sokalWalradAlphaCoeff_two_mul_add_one, hg_odd, hg_even_succ]
          by_cases hzm : α (2 * m) = 0
          · have hzm1 : α (2 * m + 1) = 0 :=
              PowerSeries.isStandardSFrac_iff.mp hα_std (Nat.le_succ (2 * m)) hzm
            simp [hzm, hzm1]
          · have h1g : 1 + g (2 * m) ≠ 0 := by linarith [hg_nn (2 * m)]
            simp only [hzm, ↓reduceIte]
            field_simp [hzm, h1g]
      exact ⟨c, g, hc, hg_even_0, hg_nn, by rw [hα_eq, ha_s]⟩
    · rintro ⟨c, g, hc, _, hg, ha_s⟩
      have hα_nn : ∀ k, 0 ≤ sokalWalradAlphaCoeff 0 g k :=
        sokalWalradAlphaCoeff_nonneg le_rfl hg
      refine ⟨c, PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff 0 g), hc,
        fun k ↦ PowerSeries.toStandardSFrac_nonneg hα_nn k,
        PowerSeries.isStandardSFrac_toStandardSFrac _, ?_⟩
      rw [PowerSeries.sFraction_toStandardSFrac, ha_s]
  · rw [isXiStieltjesMomentSeq_iff_exists_xiBinomSeq]
    constructor
    · intro hst
      obtain ⟨c, α, hc, hα_nn, _, hbs⟩ :=
        MeasureTheory.exists_representsStieltjesMoment_iff_sFraction.mp hst
      have hα'_eq := xiBinomTransform_sFraction_eq_sokalWalrad hξ_pos hα_nn
      have hmk_b : PowerSeries.mk (PowerSeries.xiBinomSeq (-ξ) a) =
          PowerSeries.xiBinomTransform (-ξ) (PowerSeries.mk a) := by
        ext n
        simp [PowerSeries.coeff_xiBinomTransform, PowerSeries.xiBinomSeq_apply]
      have hinv := congrArg (PowerSeries.xiBinomTransform ξ) hbs
      rw [hmk_b, PowerSeries.xiBinomTransform_xiBinomTransform_neg] at hinv
      have hsmul : PowerSeries.xiBinomTransform ξ (PowerSeries.C c * PowerSeries.sFraction α) =
          PowerSeries.C c * PowerSeries.xiBinomTransform ξ (PowerSeries.sFraction α) := by
        simpa only [PowerSeries.smul_eq_C_mul] using
          PowerSeries.xiBinomTransform_smul ξ c (PowerSeries.sFraction α)
      rw [hsmul, hα'_eq] at hinv
      exact ⟨c, sokalWalradGSeq ξ α, hc, sokalWalradGSeq_zero ξ α,
        sokalWalradGSeq_nonneg hξ_pos.le hα_nn, hinv⟩
    · rintro ⟨c, g, hc, hg0, hg_nn, ha_s⟩
      let α := gToAlpha ξ g
      have hα_nn : ∀ k, 0 ≤ α k := gToAlpha_nonneg hξ_pos.le hg_nn
      have hg_rec : ∀ n, sokalWalradGSeq ξ α n = g n := sokalWalradGSeq_gToAlpha hξ_pos hg0 hg_nn
      have hα'_eq : sokalWalradAlphaCoeff ξ (sokalWalradGSeq ξ α) = sokalWalradAlphaCoeff ξ g :=
        congrArg (sokalWalradAlphaCoeff ξ) (funext hg_rec)
      have htr := xiBinomTransform_sFraction_eq_sokalWalrad hξ_pos hα_nn
      rw [hα'_eq] at htr
      have hinv := congrArg (PowerSeries.xiBinomTransform (-ξ)) ha_s
      have hmk_b : PowerSeries.xiBinomTransform (-ξ) (PowerSeries.mk a) =
          PowerSeries.mk (PowerSeries.xiBinomSeq (-ξ) a) := by
        ext n
        simp [PowerSeries.coeff_xiBinomTransform, PowerSeries.xiBinomSeq_apply]
      have hsmul : PowerSeries.xiBinomTransform (-ξ)
            (PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)) =
          PowerSeries.C c * PowerSeries.xiBinomTransform (-ξ)
            (PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)) := by
        simpa only [PowerSeries.smul_eq_C_mul] using PowerSeries.xiBinomTransform_smul (-ξ) c
          (PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g))
      rw [hmk_b, hsmul, ← htr, PowerSeries.xiBinomTransform_neg_xiBinomTransform] at hinv
      exact MeasureTheory.exists_representsStieltjesMoment_of_sFraction hc hα_nn hinv

/-- **Theorem 2 `(b) ↔ (c)`**. -/
theorem main_theorem_b_iff_c {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    (∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, 0 ≤ g k) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)) ↔
      (∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, 0 ≤ g k) ∧
        PowerSeries.mk a =
          PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)) := by
  refine ⟨fun ⟨c, g, hc, _, hg, ha⟩ ↦ ⟨c, g, hc, hg, ha⟩, ?_⟩
  rintro ⟨c, g, hc, hg, ha⟩
  obtain ⟨g', hg'0, _, _, hg'_nn, hα_eq⟩ := exists_sokalWalradG_of_mem_Icc hξ hg le_rfl (hg 0)
  have hfun : sokalWalradAlphaCoeff ξ g' = sokalWalradAlphaCoeff ξ g := funext hα_eq
  exact ⟨c, g', hc, hg'0, hg'_nn, by rwa [hfun]⟩

/-- **Theorem 2 `(a) ↔ (c)`**. -/
theorem main_theorem_a_iff_c {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    IsXiStieltjesMomentSeq ξ a ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, 0 ≤ g k) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) :=
  (main_theorem_a_iff_b hξ).trans (main_theorem_b_iff_c hξ)

/-- **Theorem 2 (Sokal–Walrad)**: full three-way equivalence `(a) ↔ (b) ↔ (c)` characterizing
`ξ`-Stieltjes moment sequences for `ξ ≥ 0`. -/
theorem main_theorem_tfae {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ → ℝ) :
    List.TFAE
      [ IsXiStieltjesMomentSeq ξ a
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, 0 ≤ g k) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, 0 ≤ g k) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g)
      ] := by
  tfae_have 1 ↔ 2 := main_theorem_a_iff_b hξ
  tfae_have 2 ↔ 3 := main_theorem_b_iff_c hξ
  tfae_finish

end Papers.arxiv_2404_12131
