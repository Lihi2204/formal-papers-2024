module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import PaperLib.MeasureTheory.Integral.SphericalCoordinates
import all Papers.arxiv_2409_12653.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polar Coordinates, Laplacian, Dunkl–Laplacian, and Separation of Variables

Formalizes Section 2.2 (`main.tex:211-331, 424-435`) of `arXiv:2409.12653v1`: coordinate
identities, bridge to `MeasureTheory.sphericalCoord`, polar Jacobian, reflections, orthonormal
polar frame, `laplacian_polarToCart`, `dunklLaplacian_polarToCart`, and
`polar_separation_of_variables`. Uses exact conventions (`main.tex:224,258,297,308`): `θ_{j-1}`
in `R_j`, `cot θ_j` in `Δ`, purely angular `J_{θ₁}`, and uniform signs in `J_{θ_{d-1}}`.
-/

public section

noncomputable section

open Finset Filter
open scoped InnerProductSpace Laplacian Real Topology

namespace Papers.arxiv_2409_12653

section InternalAPI

private lemma polarJacobian_eq_prod (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarJacobian d r θ = ∏ k : Fin d, polarScale d r θ k := rfl

private lemma angularOpFirstR_eq_expr (μ₀ μ₁ : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    angularOpFirstR μ₀ μ₁ g θ = -deriv (deriv g) θ + 2 * (μ₀ * Real.tan θ - μ₁ / Real.tan θ) *
      deriv g θ + μ₀ * (g θ - g (Real.pi - θ)) / (Real.cos θ) ^ 2 +
      μ₁ * (g θ - g (-θ)) / (Real.sin θ) ^ 2 := rfl

private lemma angularOpHigherR_eq_expr (Mprev μnext : ℝ) (k : ℕ) (g : ℝ → ℝ) (θ : ℝ) :
    angularOpHigherR Mprev μnext k g θ = -deriv (deriv g) θ - (((k : ℝ) + 2 * Mprev) /
      Real.tan θ - 2 * μnext * Real.tan θ) * deriv g θ +
      μnext * (g θ - g (Real.pi - θ)) / (Real.cos θ) ^ 2 := rfl

private lemma partialDunklSum_eq_sum {d : ℕ} (μ : Fin d → ℝ) (k : ℕ) :
    partialDunklSum μ k = ∑ j : Fin d, if j.1 ≤ k then μ j else 0 := rfl

private lemma radialDunklOp_eq_expr (d : ℕ) (ħ m Mtotal ϖsq : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    radialDunklOp d ħ m Mtotal ϖsq V U r = -(ħ ^ 2 / (2 * m)) * (deriv (deriv U) r +
      ((d - 1 + 2 * Mtotal) / r) * deriv U r) + (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r := rfl

private lemma polarToCart_at_zero {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) {j : Fin d}
    (hj : j.1 = 0) : polarToCart d r θ j = r * Real.cos (θ ⟨0, by omega⟩) *
      ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1 := by
  rw [show j = ⟨0, by omega⟩ from Fin.ext hj, polarToCart_zero hd]

private lemma polarToCart_at_one {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) {j : Fin d}
    (hj : j.1 = 1) : polarToCart d r θ j = r * Real.sin (θ ⟨0, by omega⟩) *
      ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1 := by
  rw [show j = ⟨1, by omega⟩ from Fin.ext hj, polarToCart_one hd]

private lemma polarToCart_smul {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) (j : Fin d) :
    polarToCart d r θ j = r * polarToCart d 1 θ j := by
  by_cases hj0 : j.1 = 0
  · rw [polarToCart_at_zero hd r θ hj0, polarToCart_at_zero hd 1 θ hj0]; ring
  · by_cases hj1 : j.1 = 1
    · rw [polarToCart_at_one hd r θ hj1, polarToCart_at_one hd 1 θ hj1]; ring
    · rw [polarToCart_of_two_le r θ (by omega), polarToCart_of_two_le 1 θ (by omega)]; ring

private lemma polarScale_at_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) {k : Fin d}
    (hk : k.1 = 0) : polarScale d r θ k = 1 := by
  rw [show k = ⟨0, hd⟩ from Fin.ext hk, polarScale_zero]

private lemma polarToCart_zero_eq_scale {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ ⟨0, by omega⟩ =
      polarScale d r θ ⟨1, by omega⟩ * Real.cos (θ ⟨0, by omega⟩) := by
  rw [polarToCart_zero hd, polarScale_succ r θ le_rfl]; ring

private lemma polarToCart_one_eq_scale {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ ⟨1, by omega⟩ =
      polarScale d r θ ⟨1, by omega⟩ * Real.sin (θ ⟨0, by omega⟩) := by
  rw [polarToCart_one hd, polarScale_succ r θ le_rfl]; ring

private lemma polarToCart_pos_eq_scale {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ) {m : Fin (d - 1)}
    (hm : 1 ≤ m.1) : polarToCart d r θ ⟨m.1 + 1, by omega⟩ =
      polarScale d r θ ⟨m.1 + 1, by omega⟩ * Real.cos (θ m) := by
  rw [polarToCart_of_two_le r θ (by simp; omega), polarScale_succ r θ (by simp),
    show (⟨m.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp]; ring

private lemma sum_filter_le_eq {d k : ℕ} (hkd : k < d) (f : Fin d → ℝ)
    (hf : ∀ j : Fin d, k < j.1 → f j = 0) :
    ∑ j : Fin d, f j = ∑ j : Fin (k + 1), f ⟨j.1, by omega⟩ := by
  rw [← sum_filter_of_ne (p := fun j : Fin d ↦ j.1 ≤ k)
    fun j _ h ↦ by by_contra hle; exact h (hf j (by omega))]; symm
  exact sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun j _ ↦ mem_filter.mpr ⟨mem_univ _,
      Nat.le_of_lt_succ j.2⟩) (fun _ _ _ _ h ↦ Fin.ext (by injection h))
    (fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_fin_succ_split {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ m : Fin n, f m = f ⟨0, hn⟩ + ∑ m : Fin n, if 1 ≤ m.1 then f m else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.val_zero, show ¬ 1 ≤ 0 by omega,
    ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_le_succ (Nat.zero_le _)]; rfl

private lemma sum_fin_two_split {d : ℕ} (hd : 2 ≤ d) (g : Fin d → ℝ) :
    ∑ j : Fin d, g j = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
      ∑ m : Fin (d - 1), if 1 ≤ m.1 then g ⟨m.1 + 1, by omega⟩ else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ, sum_fin_succ_split (by omega : 1 ≤ n) (fun m : Fin n ↦ g m.succ),
    show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl,
    show (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ from rfl, add_assoc]; rfl

private lemma prod_fin_restrict_eq {n k : ℕ} (hk : k ≤ n) (a : ℕ) (f : Fin n → ℝ) :
    (∏ l : Fin k, if a ≤ l.1 then f ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ else 1) =
      ∏ l : Fin n, if a ≤ l.1 ∧ l.1 < k then f l else 1 := by
  rw [← prod_filter, ← prod_filter]
  exact prod_bij (fun l _ ↦ ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩)
    (fun l hl ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2, l.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by injection h))
    (fun l hl ↦ let h := (mem_filter.mp hl).2
      ⟨⟨l.1, h.2⟩, mem_filter.mpr ⟨mem_univ _, h.1⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_sin_ge_succ {d k : ℕ} (hk : k < d - 1) (θ : Fin (d - 1) → ℝ) :
    (∏ l : Fin (d - 1), if k ≤ l.1 then Real.sin (θ l) else 1) = Real.sin (θ ⟨k, hk⟩) *
      ∏ l : Fin (d - 1), if k + 1 ≤ l.1 then Real.sin (θ l) else 1 := by
  have hs : ∀ l : Fin (d - 1), (if k ≤ l.1 then Real.sin (θ l) else 1) = (if l = ⟨k, hk⟩ then
      Real.sin (θ l) else 1) * (if k + 1 ≤ l.1 then Real.sin (θ l) else 1) := fun l ↦ by
    by_cases h1 : l = ⟨k, hk⟩; · subst h1; simp [show ¬ k + 1 ≤ k by omega]
    · have hne : l.1 ≠ k := fun h ↦ h1 (Fin.ext h)
      by_cases h2 : k ≤ l.1 <;> simp [h1, h2, show k + 1 ≤ l.1 ↔ k ≤ l.1 by omega]
  simp_rw [hs, prod_mul_distrib, prod_ite_eq']; simp

private lemma polarToCart_prefix_factor {k₁ k₂ : ℕ} (hk1 : 2 ≤ k₁) (hk12 : k₁ ≤ k₂)
    {θ₁ : Fin (k₁ - 1) → ℝ} {θ₂ : Fin (k₂ - 1) → ℝ}
    (hθ : ∀ i : Fin (k₁ - 1), θ₂ ⟨i.1, by have := i.isLt; omega⟩ = θ₁ i) (j : Fin k₁) :
    polarToCart k₂ 1 θ₂ ⟨j.1, by have := j.isLt; omega⟩ = polarToCart k₁ 1 θ₁ j *
      ∏ l : Fin (k₂ - 1), if k₁ - 1 ≤ l.1 then Real.sin (θ₂ l) else 1 := by
  have hjlt := j.isLt
  have hsp : ∀ b ≤ k₁ - 1, (∏ l : Fin (k₂ - 1), if b ≤ l.1 then Real.sin (θ₂ l) else 1) =
      (∏ l : Fin (k₁ - 1), if b ≤ l.1 then Real.sin (θ₁ l) else 1) *
        ∏ l : Fin (k₂ - 1), if k₁ - 1 ≤ l.1 then Real.sin (θ₂ l) else 1 := fun b hb ↦ by
    have hθ1 : (∏ l : Fin (k₁ - 1), if b ≤ l.1 then Real.sin (θ₁ l) else 1) = ∏ l : Fin (k₁ - 1),
        if b ≤ l.1 then Real.sin (θ₂ ⟨l.1, Nat.lt_of_lt_of_le l.2 (by omega)⟩) else 1 :=
      prod_congr rfl fun l _ ↦ by by_cases h : b ≤ l.1 <;> simp [h, hθ]
    rw [hθ1, prod_fin_restrict_eq (n := k₂ - 1) (k := k₁ - 1) (by omega) b
      (fun l ↦ Real.sin (θ₂ l)), ← prod_mul_distrib]
    refine prod_congr rfl fun l _ ↦ ?_
    by_cases h1 : b ≤ l.1 <;> by_cases h2 : l.1 < k₁ - 1 <;>
      simp [h1, h2, show k₁ - 1 ≤ l.1 ↔ ¬ l.1 < k₁ - 1 by omega]; omega
  by_cases hj0 : j.1 = 0
  · rw [polarToCart_at_zero (by omega) 1 θ₂ hj0, polarToCart_at_zero hk1 1 θ₁ hj0,
      hsp 1 (by omega), hθ ⟨0, by omega⟩]; ring
  · by_cases hj1 : j.1 = 1
    · rw [polarToCart_at_one (by omega) 1 θ₂ hj1, polarToCart_at_one hk1 1 θ₁ hj1,
        hsp 1 (by omega), hθ ⟨0, by omega⟩]; ring
    · rw [polarToCart_of_two_le 1 θ₂ (j := ⟨j.1, by omega⟩) (by simp; omega),
        polarToCart_of_two_le 1 θ₁ (by omega), hsp j.1 (by omega), hθ ⟨j.1 - 1, by omega⟩]; ring

private lemma polarToCart_prefix_eq_scale {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    {m : Fin (d - 1)} (hm : 1 ≤ m.1) (j : Fin (m.1 + 1)) :
    polarToCart d r θ ⟨j.1, by have := m.isLt; have := j.isLt; omega⟩ =
      polarScale d r θ ⟨m.1 + 1, by omega⟩ * polarToCart (m.1 + 1) 1
        (fun i : Fin m.1 ↦ θ ⟨i.1, by have := i.isLt; omega⟩) j * Real.sin (θ m) := by
  have hmlt := m.isLt; have hjlt := j.isLt
  have h0 := polarToCart_prefix_factor (k₁ := m.1 + 1) (k₂ := d) (by omega) (by omega)
    (θ₁ := fun i : Fin m.1 ↦ θ ⟨i.1, by have := i.isLt; omega⟩) (θ₂ := θ) (fun _ ↦ rfl) j
  rw [show m.1 + 1 - 1 = m.1 by omega, prod_sin_ge_succ hmlt θ] at h0
  rw [polarToCart_smul hd r θ, h0, polarScale_succ r θ (by simp)]
  change _ = (r * ∏ l, if m.1 + 1 ≤ l.1 then Real.sin (θ l) else 1) * _ * Real.sin (θ m); ring

private lemma prod_sin_update_gt {d : ℕ} (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1)) (v : ℝ) {b : ℕ}
    (hb : m.1 < b) : (∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (Function.update θ m v k)
      else 1) = ∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (θ k) else 1 :=
  prod_congr rfl fun k _ ↦ by
    by_cases hk : b ≤ k.1
    · have hne : k ≠ m := fun h ↦ by subst h; omega
      simp [hk, Function.update_of_ne hne]
    · simp [hk]

end InternalAPI

section PolarIdentities

/-- Coordinate permutation sending 0-based `polarToCart` indices `(0, 1, 2, ..., d - 1)` to
`MeasureTheory.sphericalCoord` indices `(d - 2, d - 1, d - 3, ..., 0)` for `2 ≤ d`. -/
def polarCoordPerm {d : ℕ} (hd : 2 ≤ d) : Equiv.Perm (Fin d) where
  toFun j := if j.1 = 0 then ⟨d - 2, by omega⟩ else if j.1 = 1 then ⟨d - 1, by omega⟩
    else ⟨d - 1 - j.1, by omega⟩
  invFun k := if k.1 = d - 2 then ⟨0, by omega⟩ else if k.1 = d - 1 then ⟨1, by omega⟩
    else ⟨d - 1 - k.1, by omega⟩
  left_inv j := by
    ext; have hj := j.isLt; have hne : d - 1 ≠ d - 2 := by omega
    by_cases h0 : j.1 = 0; · simp [h0]
    · by_cases h1 : j.1 = 1; · simp [h1, hne]
      · simp [h0, h1, show d - 1 - j.1 ≠ d - 2 by omega, show d - 1 - j.1 ≠ d - 1 by omega]; omega
  right_inv k := by
    ext; have hk := k.isLt; have hne : d - 1 ≠ d - 2 := by omega
    by_cases h2 : k.1 = d - 2; · simp [h2]
    · by_cases h1 : k.1 = d - 1; · simp [h1, hne]
      · simp [h2, h1, show d - 1 - k.1 ≠ 0 by omega, show d - 1 - k.1 ≠ 1 by omega]; omega

theorem polarCoordPerm_apply {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    polarCoordPerm hd j = if j.1 = 0 then ⟨d - 2, by omega⟩
      else if j.1 = 1 then ⟨d - 1, by omega⟩ else ⟨d - 1 - j.1, by omega⟩ := by rfl

@[simp] theorem polarCoordPerm_zero {d : ℕ} (hd : 2 ≤ d) :
    polarCoordPerm hd ⟨0, by omega⟩ = ⟨d - 2, by omega⟩ := by simp [polarCoordPerm_apply]

@[simp] theorem polarCoordPerm_one {d : ℕ} (hd : 2 ≤ d) :
    polarCoordPerm hd ⟨1, by omega⟩ = ⟨d - 1, by omega⟩ := by simp [polarCoordPerm_apply]

theorem polarCoordPerm_of_two_le {d : ℕ} (hd : 2 ≤ d) {j : Fin d} (hj : 2 ≤ j.1) :
    polarCoordPerm hd j = ⟨d - 1 - j.1, by omega⟩ := by
  simp [polarCoordPerm_apply, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]

private lemma prod_Iio_sin_rev {d : ℕ} (θ : Fin (d - 1) → ℝ) (n : ℕ) (hn : n < d - 1)
    (hge : 1 ≤ d - 1 - n) :
    (∏ i ∈ Iio (⟨n, by omega⟩ : Fin (d - 1)), Real.sin (θ (Fin.rev i))) =
      ∏ k : Fin (d - 1), if d - 1 - n ≤ k.1 then Real.sin (θ k) else 1 := by
  rw [← prod_filter]
  exact prod_bij (fun i _ ↦ Fin.rev i)
    (fun i hi ↦ by rw [mem_Iio, Fin.lt_def] at hi; rw [mem_filter]; exact ⟨mem_univ _, by
      rw [Fin.val_rev]; dsimp at hi; omega⟩) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k hk ↦ ⟨Fin.rev k, (by
      rw [mem_filter] at hk; rw [mem_Iio, Fin.lt_def, Fin.val_rev]; dsimp; omega),
      Fin.rev_rev k⟩) (fun _ _ ↦ rfl)

/-- Coordinate-wise bridge from `polarToCart` to `MeasureTheory.sphericalCoord`. -/
theorem polarToCart_apply_eq_sphericalCoord {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (j : Fin d) : polarToCart d r θ j =
      MeasureTheory.sphericalCoord d r (fun m ↦ θ (Fin.rev m)) (polarCoordPerm hd j) := by
  have hjlt := j.isLt
  by_cases hj0 : j.1 = 0
  · rw [polarToCart_at_zero hd r θ hj0, MeasureTheory.sphericalCoord_apply,
      show j = ⟨0, by omega⟩ from Fin.ext hj0, polarCoordPerm_zero,
      MeasureTheory.sphericalDir_apply_of_lt _ (by simp; omega)]
    have hp := prod_Iio_sin_rev θ (d - 2) (by omega) (by omega)
    rw [show d - 1 - (d - 2) = 1 by omega] at hp; rw [hp, show Fin.rev (⟨d - 2, by omega⟩ :
      Fin (d - 1)) = ⟨0, by omega⟩ from by ext; simp; omega]; ring
  · by_cases hj1 : j.1 = 1
    · rw [polarToCart_at_one hd r θ hj1, MeasureTheory.sphericalCoord_apply,
        show j = ⟨1, by omega⟩ from Fin.ext hj1, polarCoordPerm_one,
        MeasureTheory.sphericalDir_apply_last hd]
      have hc : (∏ i : Fin (d - 1), Real.sin (θ (Fin.rev i))) = ∏ k : Fin (d - 1),
        Real.sin (θ k) := Equiv.prod_comp Fin.revPerm (fun k ↦ Real.sin (θ k))
      have he := prod_sin_ge_succ (d := d) (k := 0) (by omega) θ
      simp only [Nat.zero_le, ↓reduceIte, Nat.zero_add] at he; rw [hc, he]; ring
    · have hj2 : 2 ≤ j.1 := by omega
      rw [polarToCart_of_two_le r θ hj2, MeasureTheory.sphericalCoord_apply,
        polarCoordPerm_of_two_le hd hj2, MeasureTheory.sphericalDir_apply_of_lt _ (by simp; omega)]
      have hp := prod_Iio_sin_rev θ (d - 1 - j.1) (by omega) (by omega)
      rw [show d - 1 - (d - 1 - j.1) = j.1 by omega] at hp; rw [hp, show Fin.rev (⟨d - 1 - j.1,
        by omega⟩ : Fin (d - 1)) = ⟨j.1 - 1, by omega⟩ from by ext; simp; omega]; ring

/-- Explicit angle-reversal and coordinate-permutation bridge between `polarToCart` and
`MeasureTheory.sphericalCoord` (`main.tex:232-241`). -/
theorem polarToCart_eq_sphericalCoord {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ = WithLp.toLp 2 fun j : Fin d ↦
      MeasureTheory.sphericalCoord d r (fun m ↦ θ (Fin.rev m)) (polarCoordPerm hd j) := by
  ext j; exact polarToCart_apply_eq_sphericalCoord hd r θ j

/-- Sum-of-squares identity `∑ j, (polarToCart d r θ j)^2 = r^2` (`main.tex:245`). -/
theorem sum_sq_polarToCart {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    ∑ j : Fin d, (polarToCart d r θ j) ^ 2 = r ^ 2 := by
  simp_rw [polarToCart_apply_eq_sphericalCoord hd r θ]
  rw [Equiv.sum_comp (polarCoordPerm hd) (fun k ↦ (MeasureTheory.sphericalCoord d r
    (fun m ↦ θ (Fin.rev m)) k) ^ 2)]
  simp_rw [MeasureTheory.sphericalCoord_apply, mul_pow, ← mul_sum,
    MeasureTheory.sphericalDir_norm_sq hd, mul_one]

/-- Euclidean norm of `polarToCart d r θ` equals `|r|` for `2 ≤ d`. -/
theorem norm_polarToCart {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    ‖polarToCart d r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, sum_sq_polarToCart hd r θ, Real.sqrt_sq_eq_abs]

private lemma card_fin_filter_lt {n : ℕ} (m : Fin n) :
    (univ.filter fun k : Fin n ↦ k.1 < m.1).card = m.1 := by
  symm; conv_lhs => rw [← card_range m.1]
  exact card_bij (fun a ha ↦ ⟨a, Nat.lt_trans (mem_range.mp ha) m.2⟩)
    (fun _ ha ↦ mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun k hk ↦ ⟨k.1, mem_range.mpr (mem_filter.mp hk).2, Fin.ext rfl⟩)

/-- Polar Jacobian in `Fin (d - 1)` product form:
`polarJacobian d r θ = r^(d-1) * ∏ m : Fin (d - 1), (sin (θ m)) ^ m.1`. -/
theorem polarJacobian_eq_fin {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarJacobian d r θ = r ^ (d - 1) * ∏ m : Fin (d - 1), (Real.sin (θ m)) ^ m.1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [polarJacobian_eq_prod, Fin.prod_univ_succ, polarScale_at_zero (by omega) r θ rfl, one_mul]
  simp_rw [show ∀ k : Fin n, polarScale (n + 1) r θ k.succ = r * ∏ m : Fin n,
      if k.1 + 1 ≤ m.1 then Real.sin (θ m) else 1 from fun k ↦ polarScale_succ r θ (by simp),
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1; rw [Finset.prod_comm]; refine prod_congr rfl fun m _ ↦ ?_
  rw [← prod_filter, prod_const, show (univ.filter fun k : Fin n ↦ k.1 + 1 ≤ m.1) =
    univ.filter fun k : Fin n ↦ k.1 < m.1 by ext k; simp, card_fin_filter_lt m]

/-- Volume Jacobian `h = r^{d-1} ∏_{m=1}^{d-2} sin^m θ_m` (`main.tex:282`). -/
theorem polarJacobian_eq {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarJacobian d r θ = r ^ (d - 1) * ∏ m ∈ (Finset.Ico 1 (d - 1)).attach,
      (Real.sin (θ ⟨m.1, (Finset.mem_Ico.mp m.2).2⟩)) ^ m.1 := by
  rw [polarJacobian_eq_fin hd r θ, ← mul_prod_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin (d - 1)))]
  dsimp only; simp only [pow_zero, one_mul]; congr 1; symm
  exact prod_bij (fun m _ ↦ ⟨m.1, (mem_Ico.mp m.2).2⟩) (fun m _ ↦ mem_erase.mpr
      ⟨by simp [Fin.ext_iff]; have := (mem_Ico.mp m.2).1; omega, mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.1, mem_Ico.mpr ⟨(by
      have := (mem_erase.mp hk).1; simp [Fin.ext_iff] at this; omega), k.2⟩⟩,
      mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Relationship between `polarJacobian` and `MeasureTheory.sphericalJacobian`. -/
theorem polarJacobian_eq_sphericalJacobian {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarJacobian d r θ =
      r ^ (d - 1) * MeasureTheory.sphericalJacobian d (fun m ↦ θ (Fin.rev m)) := by
  rw [polarJacobian_eq hd r θ, MeasureTheory.sphericalJacobian_def]; congr 1
  refine prod_bij (fun m _ ↦ ⟨d - 2 - m.1, by
      have := (mem_Ico.mp m.2).1; have := (mem_Ico.mp m.2).2; omega⟩)
    (fun _ _ ↦ mem_univ _) (fun m₁ _ m₂ _ h ↦ by
      have hm₁ := mem_Ico.mp m₁.2; have hm₂ := mem_Ico.mp m₂.2
      ext; have := congrArg Fin.val h; dsimp at this; omega)
    (fun k _ ↦ ⟨⟨d - 2 - k.1, mem_Ico.mpr ⟨by have := k.isLt; omega, by omega⟩⟩,
      mem_attach _ _, by ext; dsimp; have := k.isLt; omega⟩) (fun m _ ↦ by
      have hm := mem_Ico.mp m.2
      rw [show Fin.rev (⟨d - 2 - m.1, by omega⟩ : Fin (d - 1)) = ⟨m.1, hm.2⟩ from by
        ext; simp; omega, show d - 2 - (d - 2 - m.1) = m.1 by omega])

end PolarIdentities

section PolarReflections

private lemma prod_sin_update_ne_ge {d : ℕ} (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1)) (v : ℝ)
    (hsin : Real.sin v = Real.sin (θ m)) (b : ℕ) :
    (∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (Function.update θ m v k) else 1) =
      ∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (θ k) else 1 :=
  prod_congr rfl fun k _ ↦ by
    by_cases hk : b ≤ k.1; · by_cases hkm : k = m <;> simp [hk, hkm, hsin, Function.update_of_ne]
    · simp [hk]

/-- Reflection `R₁` flips the first polar angle `θ 0 ↦ π - θ 0` (`main.tex:216-218`). -/
theorem coordReflect_zero_polarToCart {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    coordReflect ⟨0, by omega⟩ (polarToCart d r θ) =
      polarToCart d r (Function.update θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩)) := by
  let θ' := Function.update θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩)
  have hp := prod_sin_update_ne_ge θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩) (Real.sin_pi_sub _)
  ext i; have hilt := i.isLt
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, coordReflect_self, polarToCart_zero hd,
      polarToCart_zero hd, hp 1]; dsimp only [θ']; simp only [Function.update_self, Real.cos_pi_sub]
    ring
  · rw [coordReflect_of_ne (fun h ↦ hi0 (congrArg Fin.val h))]
    by_cases hi1 : i.1 = 1
    · rw [polarToCart_at_one hd r θ hi1, polarToCart_at_one hd r θ' hi1, hp 1]
      dsimp only [θ']; simp only [Function.update_self, Real.sin_pi_sub]
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [polarToCart_of_two_le r θ (by omega), polarToCart_of_two_le r θ' (by omega), hp i.1]
      dsimp only [θ']; rw [Function.update_of_ne hne]

/-- Reflection `R₂` negates the first polar angle `θ 0 ↦ -θ 0` (`main.tex:219-221`). -/
theorem coordReflect_one_polarToCart {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    coordReflect ⟨1, by omega⟩ (polarToCart d r θ) =
      polarToCart d r (Function.update θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩)) := by
  let θ' := Function.update θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩)
  have hp : ∀ b, 1 ≤ b → (∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (θ' k) else 1) =
      ∏ k : Fin (d - 1), if b ≤ k.1 then Real.sin (θ k) else 1 :=
    fun b _ ↦ prod_sin_update_gt θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩) (by simp; omega)
  ext i; have hilt := i.isLt
  by_cases hi1 : i.1 = 1
  · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, coordReflect_self, polarToCart_one hd,
      polarToCart_one hd, hp 1 le_rfl]; dsimp only [θ']
    simp only [Function.update_self, Real.sin_neg]; ring
  · rw [coordReflect_of_ne (fun h ↦ hi1 (congrArg Fin.val h))]
    by_cases hi0 : i.1 = 0
    · rw [polarToCart_at_zero hd r θ hi0, polarToCart_at_zero hd r θ' hi0, hp 1 le_rfl]
      dsimp only [θ']; simp only [Function.update_self, Real.cos_neg]
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [polarToCart_of_two_le r θ (by omega), polarToCart_of_two_le r θ' (by omega),
        hp i.1 (by omega)]; dsimp only [θ']; rw [Function.update_of_ne hne]

/-- For `2 ≤ j.1` (1-based `3 ≤ j ≤ d`), reflection `R_{j+1}` flips `θ_{j-1} ↦ π - θ_{j-1}`
(correcting the index typo in `main.tex:224` where `θ_j` was printed for `3 ≤ j ≤ d - 1`). -/
theorem coordReflect_of_two_le_polarToCart {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ) {j : Fin d}
    (hj : 2 ≤ j.1) : coordReflect j (polarToCart d r θ) = polarToCart d r
      (Function.update θ ⟨j.1 - 1, by omega⟩ (Real.pi - θ ⟨j.1 - 1, by omega⟩)) := by
  have hjlt := j.isLt; have hd : 2 ≤ d := by omega
  let m : Fin (d - 1) := ⟨j.1 - 1, by omega⟩; let θ' := Function.update θ m (Real.pi - θ m)
  have hp := prod_sin_update_ne_ge θ m (Real.pi - θ m) (Real.sin_pi_sub _)
  ext i; have hilt := i.isLt
  by_cases hij : i = j
  · subst hij; rw [coordReflect_self, polarToCart_of_two_le r θ hj, polarToCart_of_two_le r θ' hj,
      hp i.1, show (⟨i.1 - 1, by omega⟩ : Fin (d - 1)) = m from rfl]
    dsimp only [θ']; simp only [Function.update_self, Real.cos_pi_sub]; ring
  · rw [coordReflect_of_ne hij]
    have hne0 : (⟨0, by omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp [m] at this; omega
    by_cases hi0 : i.1 = 0
    · rw [polarToCart_at_zero hd r θ hi0, polarToCart_at_zero hd r θ' hi0, hp 1]
      dsimp only [θ']; rw [Function.update_of_ne hne0]
    · by_cases hi1 : i.1 = 1
      · rw [polarToCart_at_one hd r θ hi1, polarToCart_at_one hd r θ' hi1, hp 1]
        dsimp only [θ']; rw [Function.update_of_ne hne0]
      · have hnei : (⟨i.1 - 1, by omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp [m] at this; omega))
        rw [polarToCart_of_two_le r θ (by omega), polarToCart_of_two_le r θ' (by omega), hp i.1]
        dsimp only [θ']; rw [Function.update_of_ne hnei]

end PolarReflections

section PolarFrameAndDeriv

/-- Orthonormal coordinate-direction unit vectors `e_k(θ)` in `EuclideanSpace ℝ (Fin d)`. -/
def polarFrame (d : ℕ) (θ : Fin (d - 1) → ℝ) (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  if hk0 : k.1 = 0 then polarToCart d 1 θ
  else let θk : Fin k.1 → ℝ := fun i ↦
      if i.1 + 1 = k.1 then θ ⟨i.1, by omega⟩ + Real.pi / 2 else θ ⟨i.1, by omega⟩
    WithLp.toLp 2 fun j : Fin d ↦
      if hj : j.1 ≤ k.1 then polarToCart (k.1 + 1) 1 θk ⟨j.1, by omega⟩ else 0

theorem polarFrame_zero {d : ℕ} (hd : 1 ≤ d) (θ : Fin (d - 1) → ℝ) :
    polarFrame d θ ⟨0, hd⟩ = polarToCart d 1 θ := by simp [polarFrame]

theorem polarFrame_of_pos {d : ℕ} (θ : Fin (d - 1) → ℝ) {k : Fin d} (hk : 1 ≤ k.1) (j : Fin d) :
    polarFrame d θ k j = if hj : j.1 ≤ k.1 then polarToCart (k.1 + 1) 1 (fun i : Fin k.1 ↦
      if i.1 + 1 = k.1 then θ ⟨i.1, by omega⟩ + Real.pi / 2 else θ ⟨i.1, by omega⟩)
      ⟨j.1, by omega⟩ else 0 := by simp [polarFrame, show k.1 ≠ 0 by omega]

private lemma inner_eq_sum_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ j : Fin d, u j * v j := by simp [PiLp.inner_apply, mul_comm]

private lemma polarFrame_one_zero {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ) :
    polarFrame d θ ⟨1, by omega⟩ ⟨0, by omega⟩ = -Real.sin (θ ⟨0, by omega⟩) := by
  rw [polarFrame_of_pos θ (by simp) ⟨0, by omega⟩]; simp only [Nat.zero_le, ↓reduceDIte]
  rw [polarToCart_zero (by omega)]; simp [Real.cos_add_pi_div_two]

private lemma polarFrame_one_one {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ) :
    polarFrame d θ ⟨1, by omega⟩ ⟨1, by omega⟩ = Real.cos (θ ⟨0, by omega⟩) := by
  rw [polarFrame_of_pos θ (by simp) ⟨1, by omega⟩]; simp only [le_refl, ↓reduceDIte]
  rw [polarToCart_one (by omega)]; simp [Real.sin_add_pi_div_two]

private lemma polarFrame_pos_eq_factor {d : ℕ} (θ : Fin (d - 1) → ℝ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkd : k < d) {j : ℕ} (hjk : j < k) : polarFrame d θ ⟨k, hkd⟩ ⟨j, by omega⟩ =
      polarToCart k 1 (fun i : Fin (k - 1) ↦ θ ⟨i.1, by omega⟩) ⟨j, hjk⟩ *
        Real.cos (θ ⟨k - 1, by omega⟩) := by
  let θk : Fin k → ℝ := fun i ↦
    if i.1 + 1 = k then θ ⟨i.1, by omega⟩ + Real.pi / 2 else θ ⟨i.1, by omega⟩
  rw [polarFrame_of_pos θ (k := ⟨k, hkd⟩) (by dsimp; omega) ⟨j, by omega⟩]
  simp only [show (⟨j, by omega⟩ : Fin d).1 ≤ k by dsimp; omega, ↓reduceDIte]
  have hpref := polarToCart_prefix_factor (k₁ := k) (k₂ := k + 1) hk2 (by omega)
    (θ₁ := fun i : Fin (k - 1) ↦ θ ⟨i.1, by omega⟩) (θ₂ := θk)
    (fun i ↦ by have := i.isLt; simp [θk, show i.1 + 1 ≠ k by omega]) ⟨j, hjk⟩
  have hprod : (∏ l : Fin (k + 1 - 1), if k - 1 ≤ l.1 then Real.sin (θk l) else 1) =
      Real.cos (θ ⟨k - 1, by omega⟩) := by
    rw [prod_eq_single (⟨k - 1, by omega⟩ : Fin (k + 1 - 1))]
    · simp [θk, show k - 1 + 1 = k by omega, Real.sin_add_pi_div_two]
    · intro l _ hne; have := l.isLt; have hne' : l.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      simp [show ¬ k - 1 ≤ l.1 by omega]
    · intro h; exact absurd (mem_univ _) h
  change polarToCart (k + 1) 1 θk ⟨j, by omega⟩ = _
  rw [show (⟨j, by omega⟩ : Fin (k + 1)) = ⟨(⟨j, hjk⟩ : Fin k).1, by omega⟩ from rfl, hpref, hprod]

private lemma polarFrame_pos_diag {d : ℕ} (θ : Fin (d - 1) → ℝ) {k : ℕ} (hk2 : 2 ≤ k)
    (hkd : k < d) : polarFrame d θ ⟨k, hkd⟩ ⟨k, hkd⟩ = -Real.sin (θ ⟨k - 1, by omega⟩) := by
  rw [polarFrame_of_pos θ (k := ⟨k, hkd⟩) (by dsimp; omega) ⟨k, hkd⟩]
  simp only [le_refl, ↓reduceDIte]; change polarToCart (k + 1) 1 _ ⟨k + 1 - 1, by omega⟩ = _
  rw [polarToCart_last (d := k + 1) (by omega) 1]
  simp [show k + 1 - 2 = k - 1 by omega, show k - 1 + 1 = k by omega, Real.cos_add_pi_div_two]

private lemma inner_polarFrame_zero_pos {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ) {k : Fin d}
    (hk : 1 ≤ k.1) : ⟪polarFrame d θ ⟨0, by omega⟩, polarFrame d θ k⟫_ℝ = 0 := by
  have hklt := k.isLt
  rw [inner_eq_sum_mul, sum_filter_le_eq (k := k.1) hklt _ fun j hj ↦ by
    rw [polarFrame_of_pos θ hk j]; simp only [show ¬ j.1 ≤ k.1 by omega, ↓reduceDIte, mul_zero],
    Fin.sum_univ_castSucc, polarFrame_zero (by omega)]
  by_cases hk1 : k.1 = 1
  · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
    have hsum1 : (∑ j : Fin k.1, polarToCart d 1 θ ⟨j.castSucc.1, by omega⟩ *
        polarFrame d θ k ⟨j.castSucc.1, by omega⟩) =
        polarToCart d 1 θ ⟨0, by omega⟩ * polarFrame d θ k ⟨0, by omega⟩ :=
      sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ absurd (Fin.ext (by
        have := j.isLt; dsimp; omega)) hj) (fun h ↦ absurd (mem_univ _) h)
    rw [hsum1, show (⟨(Fin.last k.1).1, by omega⟩ : Fin d) = ⟨1, by omega⟩ from by ext; simp [hk1],
      hk_eq, polarFrame_one_zero hd, polarFrame_one_one hd, polarToCart_zero hd,
      polarToCart_one hd]; ring
  · have hk2 : 2 ≤ k.1 := by omega
    let θsub : Fin (k.1 - 1) → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
    let P := ∏ l : Fin (d - 1), if k.1 ≤ l.1 then Real.sin (θ l) else 1
    have hterm : ∀ j : Fin k.1, polarToCart d 1 θ ⟨j.castSucc.1, by omega⟩ *
        polarFrame d θ k ⟨j.castSucc.1, by omega⟩ = (polarToCart k.1 1 θsub j) ^ 2 *
          (Real.sin (θ ⟨k.1 - 1, by omega⟩) * P * Real.cos (θ ⟨k.1 - 1, by omega⟩)) := fun j ↦ by
      have h0 := polarToCart_prefix_factor hk2 (by omega) (θ₁ := θsub) (θ₂ := θ) (fun _ ↦ rfl) j
      rw [prod_sin_ge_succ (by omega) θ, show k.1 - 1 + 1 = k.1 by omega] at h0
      have h1 := polarFrame_pos_eq_factor θ hk2 hklt j.2
      change polarToCart d 1 θ ⟨j.1, by omega⟩ * polarFrame d θ k ⟨j.1, by omega⟩ = _
      rw [h0, h1]; ring
    simp_rw [hterm, ← sum_mul, sum_sq_polarToCart hk2 1 θsub, one_pow, one_mul]
    rw [show polarToCart d 1 θ ⟨(Fin.last k.1).1, by omega⟩ = Real.cos (θ ⟨k.1 - 1, by omega⟩) * P
      from by rw [polarToCart_of_two_le 1 θ (by simp; omega), one_mul]; simp [P],
      show polarFrame d θ k ⟨(Fin.last k.1).1, by omega⟩ = -Real.sin (θ ⟨k.1 - 1, by omega⟩)
      from polarFrame_pos_diag θ hk2 hklt]; ring

/-- The polar frame `polarFrame d θ` is orthonormal for all `2 ≤ d` and `θ`. -/
theorem orthonormal_polarFrame {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ) :
    Orthonormal ℝ (polarFrame d θ) := by
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · have hklt := k.isLt
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, polarFrame_zero (by omega), norm_polarToCart hd]
      simp
    · have hk1 : 1 ≤ k.1 := by omega
      let θk : Fin k.1 → ℝ := fun i ↦
        if i.1 + 1 = k.1 then θ ⟨i.1, by omega⟩ + Real.pi / 2 else θ ⟨i.1, by omega⟩
      rw [EuclideanSpace.norm_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ j : Fin d, (polarFrame d θ k j) ^ 2 =
          ∑ j : Fin (k.1 + 1), (polarToCart (k.1 + 1) 1 θk j) ^ 2 := by
        rw [sum_filter_le_eq (k := k.1) hklt _ fun j hj ↦ by
          rw [polarFrame_of_pos θ hk1 j]; simp only [show ¬ j.1 ≤ k.1 by omega, ↓reduceDIte]; simp]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [polarFrame_of_pos θ hk1 ⟨j.1, by omega⟩]
        simp only [show (⟨j.1, by omega⟩ : Fin d).1 ≤ k.1 from Nat.le_of_lt_succ j.2, ↓reduceDIte]
        change (polarToCart (k.1 + 1) 1 θk ⟨j.1, j.2⟩) ^ 2 = _; rw [Fin.eta]
      rw [hsum, sum_sq_polarToCart (d := k.1 + 1) (by omega) 1 θk, one_pow, Real.sqrt_one]
  · wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · rw [real_inner_comm]; exact this k₂ k₁ hne.symm (by omega)
    have hk1lt := k₁.isLt; have hk2lt := k₂.isLt
    by_cases hk0 : k₁.1 = 0
    · rw [show k₁ = ⟨0, by omega⟩ from Fin.ext hk0]; exact inner_polarFrame_zero_pos hd θ (by omega)
    · have hk1 : 1 ≤ k₁.1 := by omega
      have hk2 : 2 ≤ k₂.1 := by omega
      rw [inner_eq_sum_mul, sum_filter_le_eq (k := k₁.1) hk1lt _ fun j hj ↦ by
        rw [polarFrame_of_pos θ hk1 j]
        simp only [show ¬ j.1 ≤ k₁.1 by omega, ↓reduceDIte, zero_mul]]
      let θsub2 : Fin (k₂.1 - 1) → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
      let θsub1 : Fin k₁.1 → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
      let C₂ := Real.cos (θ ⟨k₂.1 - 1, by omega⟩) *
        ∏ l : Fin (k₂.1 - 1), if k₁.1 ≤ l.1 then Real.sin (θsub2 l) else 1
      have hfact : ∀ j : Fin (k₁.1 + 1),
          polarFrame d θ k₂ ⟨j.1, by omega⟩ = polarToCart (k₁.1 + 1) 1 θsub1 j * C₂ := fun j ↦ by
        change polarFrame d θ ⟨k₂.1, hk2lt⟩ ⟨j.1, by omega⟩ = _
        have hp := polarToCart_prefix_factor (k₁ := k₁.1 + 1) (k₂ := k₂.1) (by omega) (by omega)
          (θ₁ := θsub1) (θ₂ := θsub2) (fun _ ↦ rfl) j
        rw [polarFrame_pos_eq_factor θ hk2 hk2lt (by omega)]
        change polarToCart k₂.1 1 θsub2 ⟨j.1, by omega⟩ * Real.cos (θ ⟨k₂.1 - 1, by omega⟩) = _
        rw [hp]; dsimp only [C₂]; simp only [Nat.add_sub_cancel]; ring
      have hleft : ∀ j : Fin (k₁.1 + 1), polarFrame d θ k₁ ⟨j.1, by omega⟩ =
          polarFrame (k₁.1 + 1) θsub1 ⟨k₁.1, by omega⟩ j := fun j ↦ by
        rw [polarFrame_of_pos θ hk1 ⟨j.1, by omega⟩,
          polarFrame_of_pos (d := k₁.1 + 1) θsub1 (k := ⟨k₁.1, by omega⟩) (by dsimp; omega) j]
      simp_rw [hfact, hleft, ← mul_assoc, ← sum_mul]
      have horth := inner_polarFrame_zero_pos (d := k₁.1 + 1) (by omega) θsub1
        (k := ⟨k₁.1, by omega⟩) hk1
      rw [inner_eq_sum_mul, polarFrame_zero (by omega)] at horth
      rw [show (∑ j : Fin (k₁.1 + 1), polarFrame (k₁.1 + 1) θsub1 ⟨k₁.1, by omega⟩ j *
        polarToCart (k₁.1 + 1) 1 θsub1 j) = 0 from by simpa [mul_comm] using horth, zero_mul]

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin d)` given by `polarFrame d θ` (`2 ≤ d`). -/
def polarOrthonormalBasis {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_polarFrame hd θ) (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_polarFrame hd θ)

@[simp] theorem polarOrthonormalBasis_apply {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 1) → ℝ)
    (k : Fin d) : polarOrthonormalBasis hd θ k = polarFrame d θ k := by simp [polarOrthonormalBasis]

/-- Coordinate derivative `∂_{q_k} (polarToCart d)` at `(r, θ)` (`q_0 = r`, `q_{m+1} = θ_m`). -/
def polarCoordDeriv (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) (k : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  if hk0 : k.1 = 0 then deriv (fun r' ↦ polarToCart d r' θ) r else deriv
    (fun t ↦ polarToCart d r (Function.update θ ⟨k.1 - 1, by omega⟩ t)) (θ ⟨k.1 - 1, by omega⟩)

/-- Normalized coordinate-basis tangent frame `(polarScale d r θ k)⁻¹ • ∂_{q_k} (polarToCart d)`. -/
def polarNormalizedFrame (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) (k : Fin d) :
    EuclideanSpace ℝ (Fin d) := (polarScale d r θ k)⁻¹ • polarCoordDeriv d r θ k

theorem polarScale_ne_zero {d : ℕ} (r : ℝ) {θ : Fin (d - 1) → ℝ} (hr : r ≠ 0)
    (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) (k : Fin d) :
    polarScale d r θ k ≠ 0 := by
  by_cases hk0 : k.1 = 0
  · rw [polarScale_at_zero (by have := k.isLt; omega) r θ hk0]; exact one_ne_zero
  · rw [polarScale_succ r θ (by omega)]
    refine mul_ne_zero hr (prod_ne_zero_iff.mpr fun m _ ↦ ?_)
    by_cases hkm : k.1 ≤ m.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]; exact hθ m (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]; exact one_ne_zero

private lemma hasDerivAt_toLp_pi {d : ℕ} {f : ℝ → Fin d → ℝ} {f' : Fin d → ℝ} {t₀ : ℝ}
    (hf : ∀ j : Fin d, HasDerivAt (fun t ↦ f t j) (f' j) t₀) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (f t)) (WithLp.toLp 2 f') t₀ :=
  (PiLp.hasFDerivAt_toLp 2 (f t₀)).comp_hasDerivAt t₀ (hasDerivAt_pi.mpr hf)

/-- Radial derivative `∂_r (polarToCart d r θ) = polarToCart d 1 θ`. -/
theorem hasDerivAt_polarToCart_r {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    HasDerivAt (fun r' ↦ polarToCart d r' θ) (polarToCart d 1 θ) r := by
  rw [show (fun r' ↦ polarToCart d r' θ) = fun r' ↦ r' • polarToCart d 1 θ from
    funext fun r' ↦ by ext j; exact polarToCart_smul hd r' θ j]
  simpa using (hasDerivAt_id r).smul_const (polarToCart d 1 θ)

private def polarSinCoeff {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1))
    (j : Fin d) : ℝ :=
  if m.1 = 0 then if j.1 = 1 then polarScale d r θ ⟨1, by omega⟩ else 0
  else if hj : j.1 ≤ m.1 then polarScale d r θ ⟨m.1 + 1, by have := m.isLt; omega⟩ *
    polarToCart (m.1 + 1) 1 (fun i : Fin m.1 ↦ θ ⟨i.1, by have := i.isLt; omega⟩)
      ⟨j.1, by omega⟩ else 0

private def polarCosCoeff {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1))
    (j : Fin d) : ℝ :=
  if m.1 = 0 then if j.1 = 0 then polarScale d r θ ⟨1, by omega⟩ else 0
  else if j.1 = m.1 + 1 then polarScale d r θ ⟨m.1 + 1, by have := m.isLt; omega⟩ else 0

private def polarSecondRem (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if j.1 ≤ m.1 + 1 then -(polarToCart d r θ j) else 0

private lemma polarToCart_update_eq_sin_cos {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m : Fin (d - 1)) (t : ℝ) (j : Fin d) : polarToCart d r (Function.update θ m t) j =
      polarSinCoeff hd r θ m j * Real.sin t + polarCosCoeff hd r θ m j * Real.cos t +
        if j.1 ≤ m.1 + 1 then 0 else polarToCart d r θ j := by
  have hmlt := m.isLt; have hjlt := j.isLt; let θ' := Function.update θ m t
  have hp := fun b (hb : m.1 < b) ↦ prod_sin_update_gt θ m t hb
  by_cases hm0 : m.1 = 0
  · have hs1 := polarScale_succ r θ (k := ⟨1, by omega⟩) (by dsimp; omega)
    have hθ'0 : θ' ⟨0, by omega⟩ = t := by
      simp [θ', show (⟨0, by omega⟩ : Fin (d - 1)) = m from Fin.ext hm0.symm]
    by_cases hj0 : j.1 = 0
    · rw [polarToCart_at_zero hd r θ' hj0, hp 1 (by omega), hθ'0]
      simp [polarSinCoeff, polarCosCoeff, hm0, hj0, hs1]; ring
    · by_cases hj1 : j.1 = 1
      · rw [polarToCart_at_one hd r θ' hj1, hp 1 (by omega), hθ'0]
        simp [polarSinCoeff, polarCosCoeff, hm0, hj1, hs1]; ring
      · have hne1 : (⟨j.1 - 1, by omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [polarToCart_of_two_le r θ' (j := j) (by omega), polarToCart_of_two_le r θ (j := j)
          (by omega), hp j.1 (by omega)]; dsimp only [θ']; rw [Function.update_of_ne hne1]
        simp [polarSinCoeff, polarCosCoeff, hm0, hj0, hj1, show ¬ j.1 ≤ 1 by omega]
  · have hm1 : 1 ≤ m.1 := by omega
    have hs := polarScale_succ r θ (k := ⟨m.1 + 1, by omega⟩) (by dsimp; omega)
    by_cases hjm : j.1 ≤ m.1
    · have hpref := polarToCart_prefix_factor (k₁ := m.1 + 1) (k₂ := d) (by omega) (by omega)
        (θ₁ := fun i : Fin m.1 ↦ θ ⟨i.1, by have := i.isLt; omega⟩) (θ₂ := θ') (fun i ↦ by
          have hne : (⟨i.1, by have := i.isLt; omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp [θ', Function.update_of_ne hne]) ⟨j.1, by omega⟩
      have hprod : (∏ l : Fin (d - 1), if m.1 + 1 - 1 ≤ l.1 then Real.sin (θ' l) else 1) =
          Real.sin t * ∏ l : Fin (d - 1), if m.1 + 1 ≤ l.1 then Real.sin (θ l) else 1 := by
        rw [show m.1 + 1 - 1 = m.1 by omega, prod_sin_ge_succ m.isLt θ',
          show (⟨m.1, m.isLt⟩ : Fin (d - 1)) = m from rfl]
        dsimp only [θ']; rw [Function.update_self, hp (m.1 + 1) (by omega)]
      simp only [polarSinCoeff, polarCosCoeff, hm0, ↓reduceIte, hjm, ↓reduceDIte,
        show j.1 ≠ m.1 + 1 by omega, show j.1 ≤ m.1 + 1 by omega, zero_mul, add_zero]
      rw [polarToCart_smul hd r θ' j]
      change r * polarToCart d 1 θ' ⟨(⟨j.1, by omega⟩ : Fin (m.1 + 1)).1, by omega⟩ = _
      rw [hpref, hprod, hs]; ring
    · by_cases hjeq : j.1 = m.1 + 1
      · simp only [polarSinCoeff, polarCosCoeff, hm0, ↓reduceIte, hjm, ↓reduceDIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjeq h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_of_eq hjeq) h),
          polarToCart_of_two_le r θ' (j := j) (by omega), hs, hp j.1 (by omega),
          show (⟨j.1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp [hjeq]]
        dsimp only [θ']; rw [Function.update_self, hjeq]; ring
      · have hne : (⟨j.1 - 1, by omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [polarToCart_of_two_le r θ' (j := j) (by omega), polarToCart_of_two_le r θ (j := j)
          (by omega), hp j.1 (by omega)]; dsimp only [θ']; rw [Function.update_of_ne hne]
        simp [polarSinCoeff, polarCosCoeff, hm0, hjm, hjeq, show ¬ j.1 ≤ m.1 + 1 by omega]

private lemma polarFrame_update_eq_sin_cos {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m : Fin (d - 1)) (t : ℝ) (j : Fin d) :
    (polarScale d r θ ⟨m.1 + 1, by have := m.isLt; omega⟩ •
      polarFrame d (Function.update θ m t) ⟨m.1 + 1, by have := m.isLt; omega⟩) j =
      polarSinCoeff hd r θ m j * Real.cos t - polarCosCoeff hd r θ m j * Real.sin t := by
  have hmlt := m.isLt; have hjlt := j.isLt; let θ' := Function.update θ m t
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hm0 : m.1 = 0
  · have hθ'0 : θ' ⟨0, by omega⟩ = t := by
      simp [θ', show (⟨0, by omega⟩ : Fin (d - 1)) = m from Fin.ext hm0.symm]
    rw [show (⟨m.1 + 1, by omega⟩ : Fin d) = ⟨1, by omega⟩ from by ext; simp [hm0]]
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, polarFrame_one_zero hd θ', hθ'0]
      simp [polarSinCoeff, polarCosCoeff, hm0]
    · by_cases hj1 : j.1 = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, polarFrame_one_one hd θ', hθ'0]
        simp [polarSinCoeff, polarCosCoeff, hm0]
      · rw [polarFrame_of_pos θ' (by simp) j]
        simp [polarSinCoeff, polarCosCoeff, hm0, hj0, hj1, show ¬ j.1 ≤ 1 by omega]
  · have hm1 : 1 ≤ m.1 := by omega
    by_cases hjm : j.1 ≤ m.1
    · simp only [polarSinCoeff, polarCosCoeff, hm0, ↓reduceIte, hjm, ↓reduceDIte,
        show j.1 ≠ m.1 + 1 by omega, zero_mul, sub_zero]
      change polarScale d r θ ⟨m.1 + 1, by omega⟩ *
        polarFrame d θ' ⟨m.1 + 1, by omega⟩ ⟨j.1, by omega⟩ = _
      rw [polarFrame_pos_eq_factor θ' (k := m.1 + 1) (by omega) (by omega) (by omega)]
      have hfun : (fun i : Fin (m.1 + 1 - 1) ↦ θ' ⟨i.1, by omega⟩) =
          fun i : Fin m.1 ↦ θ ⟨i.1, by have := i.isLt; omega⟩ := by
        ext i; have hne : (⟨i.1, by have := i.isLt; omega⟩ : Fin (d - 1)) ≠ m := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simp [θ', Function.update_of_ne hne]
      rw [hfun, show (⟨m.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp]
      dsimp only [θ']; rw [Function.update_self]; ring
    · by_cases hjeq : j.1 = m.1 + 1
      · simp only [polarSinCoeff, polarCosCoeff, hm0, ↓reduceIte, hjm, ↓reduceDIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjeq h),
          show j = ⟨m.1 + 1, by omega⟩ from Fin.ext hjeq,
          polarFrame_pos_diag θ' (k := m.1 + 1) (by omega) (by omega),
          show (⟨m.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp]
        dsimp only [θ']; rw [Function.update_self]; ring
      · rw [polarFrame_of_pos θ' (k := ⟨m.1 + 1, by omega⟩) (by dsimp; omega) j]
        simp [polarSinCoeff, polarCosCoeff, hm0, hjm, hjeq,
          show ¬ j.1 ≤ (⟨m.1 + 1, by omega⟩ : Fin d).1 by dsimp; omega]

/-- Angular derivative `∂_{θ_m} (polarToCart d r θ) = h_{m+1} • polarFrame d θ ⟨m + 1, _⟩`. -/
theorem hasDerivAt_polarToCart_theta {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m : Fin (d - 1)) (t : ℝ) : HasDerivAt (fun s ↦ polarToCart d r (Function.update θ m s))
      (polarScale d r θ ⟨m.1 + 1, by omega⟩ •
        polarFrame d (Function.update θ m t) ⟨m.1 + 1, by omega⟩) t := by
  rw [show (fun s ↦ polarToCart d r (Function.update θ m s)) = fun s ↦ WithLp.toLp 2 fun j ↦
      polarSinCoeff hd r θ m j * Real.sin s + polarCosCoeff hd r θ m j * Real.cos s +
        if j.1 ≤ m.1 + 1 then 0 else polarToCart d r θ j from by
      ext s j; exact polarToCart_update_eq_sin_cos hd r θ m s j,
    show polarScale d r θ ⟨m.1 + 1, by omega⟩ • polarFrame d (Function.update θ m t)
      ⟨m.1 + 1, by omega⟩ = WithLp.toLp 2 fun j ↦ polarSinCoeff hd r θ m j * Real.cos t -
        polarCosCoeff hd r θ m j * Real.sin t from by
      ext j; exact polarFrame_update_eq_sin_cos hd r θ m t j]
  refine hasDerivAt_toLp_pi fun j ↦ (((Real.hasDerivAt_sin t).const_mul _).add
    ((Real.hasDerivAt_cos t).const_mul _)).add_const _ |>.congr_deriv (by ring)

private lemma hasDerivAt_polarToCart_theta_deriv {d : ℕ} (hd : 2 ≤ d) (r : ℝ)
    (θ : Fin (d - 1) → ℝ) (m : Fin (d - 1)) : HasDerivAt
      (fun t ↦ polarScale d r θ ⟨m.1 + 1, by omega⟩ •
        polarFrame d (Function.update θ m t) ⟨m.1 + 1, by omega⟩)
      (polarSecondRem d r θ m) (θ m) := by
  have hmlt := m.isLt
  rw [show (fun t ↦ polarScale d r θ ⟨m.1 + 1, by omega⟩ • polarFrame d (Function.update θ m t)
      ⟨m.1 + 1, by omega⟩) = fun t ↦ WithLp.toLp 2 fun j ↦
      polarSinCoeff hd r θ m j * Real.cos t - polarCosCoeff hd r θ m j * Real.sin t from by
    ext t j; exact polarFrame_update_eq_sin_cos hd r θ m t j]
  refine hasDerivAt_toLp_pi fun j ↦ ?_
  have hself := polarToCart_update_eq_sin_cos hd r θ m (θ m) j
  rw [Function.update_eq_self] at hself
  refine (((Real.hasDerivAt_cos (θ m)).const_mul _).sub
    ((Real.hasDerivAt_sin (θ m)).const_mul _)).congr_deriv ?_
  dsimp [polarSecondRem]
  by_cases hj : j.1 ≤ m.1 + 1
  · simp only [hj, ↓reduceIte, add_zero] at hself ⊢; rw [hself]; ring
  · have h0s : polarSinCoeff hd r θ m j = 0 := by
      by_cases hm0 : m.1 = 0 <;> simp [polarSinCoeff, hm0] <;> omega
    have h0c : polarCosCoeff hd r θ m j = 0 := by
      by_cases hm0 : m.1 = 0 <;> simp [polarCosCoeff, hm0] <;> omega
    simp [hj, h0s, h0c]

theorem polarCoordDeriv_eq_smul {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) (k : Fin d) :
    polarCoordDeriv d r θ k = polarScale d r θ k • polarFrame d θ k := by
  have hklt := k.isLt
  by_cases hk0 : k.1 = 0
  · simp only [polarCoordDeriv, hk0, ↓reduceDIte]
    rw [(hasDerivAt_polarToCart_r hd r θ).deriv, polarScale_at_zero (by omega) r θ hk0, one_smul,
      show k = ⟨0, by omega⟩ from Fin.ext hk0, polarFrame_zero (by omega)]
  · let m : Fin (d - 1) := ⟨k.1 - 1, by omega⟩; simp only [polarCoordDeriv, hk0, ↓reduceDIte]
    have hdrv := (hasDerivAt_polarToCart_theta hd r θ m (θ m)).deriv
    rw [Function.update_eq_self] at hdrv
    rw [hdrv, show k = ⟨m.1 + 1, by omega⟩ from by ext; simp [m]; omega]

/-- On the regular locus, `polarNormalizedFrame d r θ k = polarFrame d θ k`. -/
theorem polarNormalizedFrame_eq_polarFrame {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : r ≠ 0) (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) (k : Fin d) :
    polarNormalizedFrame d r θ k = polarFrame d θ k := by
  rw [polarNormalizedFrame, polarCoordDeriv_eq_smul hd r θ k, smul_smul,
    inv_mul_cancel₀ (polarScale_ne_zero r hr hθ k), one_smul]

/-- The normalized coordinate-derivative frame is orthonormal on the regular locus. -/
theorem orthonormal_polarNormalizedFrame {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : r ≠ 0) (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) :
    Orthonormal ℝ (polarNormalizedFrame d r θ) := by
  rw [show polarNormalizedFrame d r θ = polarFrame d θ from
    funext (polarNormalizedFrame_eq_polarFrame hd hr hθ)]
  exact orthonormal_polarFrame hd θ

/-- Orthonormal basis on the regular locus built from `polarNormalizedFrame d r θ`. -/
def polarNormalizedOrthonormalBasis {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : r ≠ 0) (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_polarNormalizedFrame hd hr hθ)
    (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_polarNormalizedFrame hd hr hθ)

@[simp] theorem polarNormalizedOrthonormalBasis_apply {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {θ : Fin (d - 1) → ℝ} (hr : r ≠ 0) (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0)
    (k : Fin d) : polarNormalizedOrthonormalBasis hd hr hθ k = polarNormalizedFrame d r θ k := by
  simp [polarNormalizedOrthonormalBasis]

private lemma deriv_deriv_comp_vector {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ φ' : ℝ → EuclideanSpace ℝ (Fin d)} {φ'' : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hF : ContDiffAt ℝ 2 F (φ t₀)) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' φ'' t₀) : deriv (deriv (fun t ↦ F (φ t))) t₀ =
      iteratedFDeriv ℝ 2 F (φ t₀) ![φ' t₀, φ' t₀] + fderiv ℝ F (φ t₀) φ'' := by
  have hF_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ F (φ t) := by
    filter_upwards [(hφ t₀).continuousAt.tendsto.eventually (hF.eventually (by norm_num))] with t ht
    exact ht.differentiableAt (by norm_num)
  have hderiv1 : (fun t ↦ deriv (fun s ↦ F (φ s)) t) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ F (φ t) (φ' t) := by
    filter_upwards [hF_ev] with t ht; exact (ht.hasFDerivAt.comp_hasDerivAt t (hφ t)).deriv
  rw [Filter.EventuallyEq.deriv_eq hderiv1]
  have hu := ((hF.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀ (hφ t₀)
  let B := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hderiv2 : deriv (fun t ↦ fderiv ℝ F (φ t) (φ' t)) t₀ =
      fderiv ℝ F (φ t₀) φ'' + fderiv ℝ (fderiv ℝ F) (φ t₀) (φ' t₀) (φ' t₀) := by
    simpa [B] using (B.hasDerivAt_of_bilinear (fun _ ↦ hu) (fun _ ↦ hφ')).deriv
  rw [hderiv2, iteratedFDeriv_two_apply]; simp [add_comm]

end PolarFrameAndDeriv

section PolarLaplacian

private lemma polar_deriv_r {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : DifferentiableAt ℝ F (polarToCart d r θ)) :
    deriv (fun r' ↦ F (polarToCart d r' θ)) r =
      fderiv ℝ F (polarToCart d r θ) (polarFrame d θ ⟨0, by omega⟩) := by
  rw [polarFrame_zero (by omega)]
  exact (hF.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarToCart_r hd r θ)).deriv

private lemma polar_deriv_theta {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m : Fin (d - 1)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : DifferentiableAt ℝ F (polarToCart d r θ)) :
    deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m) =
      polarScale d r θ ⟨m.1 + 1, by omega⟩ *
        fderiv ℝ F (polarToCart d r θ) (polarFrame d θ ⟨m.1 + 1, by omega⟩) := by
  have hFd : DifferentiableAt ℝ F (polarToCart d r (Function.update θ m (θ m))) := by
    simpa only [Function.update_eq_self] using hF
  have hcomp := (hFd.hasFDerivAt.comp_hasDerivAt (θ m)
    (hasDerivAt_polarToCart_theta hd r θ m (θ m))).deriv
  change deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m) = _ at hcomp
  simpa only [Function.update_eq_self, ContinuousLinearMap.map_smul, smul_eq_mul] using hcomp

private lemma inner_polarSecondDeriv_zero {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m : Fin (d - 1)) : ⟪polarFrame d θ ⟨0, by omega⟩, polarSecondRem d r θ m⟫_ℝ =
      -r * (∏ l : Fin (d - 1), if m.1 + 1 ≤ l.1 then Real.sin (θ l) else 1) ^ 2 := by
  have hmlt := m.isLt
  rw [inner_eq_sum_mul, sum_filter_le_eq (k := m.1 + 1) (by omega) _ fun j hj ↦ by
    dsimp [polarSecondRem]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero],
    polarFrame_zero (by omega)]
  let P := ∏ l : Fin (d - 1), if m.1 + 1 ≤ l.1 then Real.sin (θ l) else 1
  let θsub : Fin (m.1 + 1) → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
  have hterm : ∀ j : Fin (m.1 + 2), polarToCart d 1 θ ⟨j.1, by omega⟩ *
      polarSecondRem d r θ m ⟨j.1, by omega⟩ =
      -r * P ^ 2 * (polarToCart (m.1 + 2) 1 θsub j) ^ 2 := fun j ↦ by
    have hjlt := j.isLt
    have h0 := polarToCart_prefix_factor (k₁ := m.1 + 2) (k₂ := d) (by omega) (by omega)
      (θ₁ := θsub) (θ₂ := θ) (fun _ ↦ rfl) j
    rw [show m.1 + 2 - 1 = m.1 + 1 by omega] at h0
    dsimp [polarSecondRem]; simp only [show (⟨j.1, by omega⟩ : Fin d).1 ≤ m.1 + 1 by dsimp; omega,
      ↓reduceIte]; rw [polarToCart_smul hd r θ ⟨j.1, by omega⟩, h0]; dsimp only [P]; ring
  simp_rw [hterm, ← mul_sum, sum_sq_polarToCart (d := m.1 + 2) (by omega) 1 θsub]
  dsimp only [P]; ring

private lemma inner_polarSecondDeriv_pos {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (m l : Fin (d - 1)) : ⟪polarFrame d θ ⟨l.1 + 1, by omega⟩, polarSecondRem d r θ m⟫_ℝ =
      if m.1 < l.1 then -r * (∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 then Real.sin (θ s) else 1) *
        (∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 ∧ s.1 < l.1 then Real.sin (θ s) else 1) *
        Real.cos (θ l) else 0 := by
  have hmlt := m.isLt; have hllt := l.isLt
  by_cases hml : m.1 < l.1
  · simp only [hml, ↓reduceIte]; rw [inner_eq_sum_mul, sum_filter_le_eq (k := m.1 + 1) (by omega) _
      fun j hj ↦ by dsimp [polarSecondRem]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]]
    let P_m := ∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 then Real.sin (θ s) else 1
    let Q := ∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 ∧ s.1 < l.1 then Real.sin (θ s) else 1
    let θsub : Fin (m.1 + 1) → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
    let θl : Fin (l.1 + 1 - 1) → ℝ := fun i ↦ θ ⟨i.1, by have := i.isLt; omega⟩
    have hq : (∏ s : Fin (l.1 + 1 - 1), if m.1 + 1 ≤ s.1 then Real.sin (θl s) else 1) = Q := by
      rw [prod_fin_restrict_eq (n := d - 1) (k := l.1 + 1 - 1) (by omega) (m.1 + 1)
        (fun s ↦ Real.sin (θ s)), show l.1 + 1 - 1 = l.1 by omega]
    have hterm : ∀ j : Fin (m.1 + 2), polarFrame d θ ⟨l.1 + 1, by omega⟩ ⟨j.1, by omega⟩ *
        polarSecondRem d r θ m ⟨j.1, by omega⟩ =
        -r * P_m * Q * Real.cos (θ l) * (polarToCart (m.1 + 2) 1 θsub j) ^ 2 := fun j ↦ by
      have hjlt := j.isLt
      have hl_fac : polarFrame d θ ⟨l.1 + 1, by omega⟩ ⟨j.1, by omega⟩ =
          polarToCart (l.1 + 1) 1 θl ⟨j.1, by omega⟩ * Real.cos (θ l) := by
        rw [polarFrame_pos_eq_factor θ (k := l.1 + 1) (by omega) (by omega) (by omega)]; rfl
      have hsub_l := polarToCart_prefix_factor (k₁ := m.1 + 2) (k₂ := l.1 + 1)
        (by omega) (by omega) (θ₁ := θsub) (θ₂ := θl) (fun _ ↦ rfl) j
      have h0_fac := polarToCart_prefix_factor (k₁ := m.1 + 2) (k₂ := d) (by omega) (by omega)
        (θ₁ := θsub) (θ₂ := θ) (fun _ ↦ rfl) j
      rw [show m.1 + 2 - 1 = m.1 + 1 by omega] at hsub_l h0_fac
      dsimp [polarSecondRem]; simp only [show (⟨j.1, by omega⟩ : Fin d).1 ≤ m.1 + 1 by dsimp; omega,
        ↓reduceIte]; rw [hl_fac]
      change polarToCart (l.1 + 1) 1 θl ⟨j.1, by omega⟩ * Real.cos (θ l) * _ = _
      rw [hsub_l, hq, polarToCart_smul hd r θ ⟨j.1, by omega⟩, h0_fac]; dsimp only [P_m]; ring
    simp_rw [hterm, ← mul_sum, sum_sq_polarToCart (d := m.1 + 2) (by omega) 1 θsub]
    dsimp only [P_m, Q]; ring
  · simp only [hml, ↓reduceIte]
    have horth := (orthonormal_polarFrame hd θ).inner_eq_zero
      (i := ⟨l.1 + 1, by omega⟩) (j := ⟨0, by omega⟩) (by intro h; simp [Fin.ext_iff] at h)
    have hf0 := polarFrame_zero (d := d) (by omega) θ
    rw [inner_eq_sum_mul] at horth ⊢
    have hcongr : (∑ j : Fin d, polarFrame d θ ⟨l.1 + 1, by omega⟩ j * polarSecondRem d r θ m j) =
        -r * ∑ j : Fin d, polarFrame d θ ⟨l.1 + 1, by omega⟩ j *
          polarFrame d θ ⟨0, by omega⟩ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; dsimp [polarSecondRem]
      by_cases hjl : j.1 ≤ l.1 + 1
      · simp only [show j.1 ≤ m.1 + 1 by omega, ↓reduceIte]
        rw [show polarFrame d θ ⟨0, by omega⟩ j = polarToCart d 1 θ j from by
          rw [show (⟨0, by omega⟩ : Fin d) = ⟨0, (by omega : 1 ≤ d)⟩ from rfl, hf0],
          polarToCart_smul hd r θ j]; ring
      · rw [polarFrame_of_pos θ (by simp) j]; simp only [hjl, ↓reduceDIte]; ring
    rw [hcongr, horth, mul_zero]

private lemma polar_second_deriv_sum_vec {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : r ≠ 0) (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) :
    (∑ m : Fin (d - 1), (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) •
        polarSecondRem d r θ m) = -(((d : ℝ) - 1) / r) • polarFrame d θ ⟨0, by omega⟩ -
      ∑ l : Fin (d - 1), ((l.1 : ℝ) / Real.tan (θ l) / polarScale d r θ ⟨l.1 + 1, by omega⟩) •
        polarFrame d θ ⟨l.1 + 1, by omega⟩ := by
  let b := polarOrthonormalBasis hd θ
  let sc (m : Fin (d - 1)) := polarScale d r θ ⟨m.1 + 1, by have := m.isLt; omega⟩
  let ef (m : Fin (d - 1)) := polarFrame d θ ⟨m.1 + 1, by have := m.isLt; omega⟩
  rw [← b.sum_repr' (∑ m : Fin (d - 1), _), ← b.sum_repr' (-(((d : ℝ) - 1) / r) • _ - _)]
  refine sum_congr rfl fun k _ ↦ ?_; congr 1
  simp only [b, polarOrthonormalBasis_apply]; have hklt := k.isLt
  by_cases hk0 : k.1 = 0
  · have h00 : ⟪polarFrame d θ ⟨0, by omega⟩, polarFrame d θ ⟨0, by omega⟩⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (orthonormal_polarFrame hd θ).norm_eq_one ⟨0, by omega⟩,
        one_pow]
    rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, inner_sum, inner_sub_right,
      inner_smul_right, inner_sum, h00, mul_one]
    have hzero : (∑ l : Fin (d - 1), ⟪polarFrame d θ ⟨0, by omega⟩,
        ((l.1 : ℝ) / Real.tan (θ l) / sc l) • ef l⟫_ℝ) = 0 := sum_eq_zero fun l _ ↦ by
      rw [inner_smul_right, (orthonormal_polarFrame hd θ).inner_eq_zero
        (by intro h; simp [Fin.ext_iff] at h), mul_zero]
    have hterm : ∀ m : Fin (d - 1), ⟪polarFrame d θ ⟨0, by omega⟩,
        (1 / (sc m) ^ 2) • polarSecondRem d r θ m⟫_ℝ = -1 / r := fun m ↦ by
      rw [inner_smul_right, inner_polarSecondDeriv_zero hd r θ m]
      let P := ∏ l : Fin (d - 1), if m.1 + 1 ≤ l.1 then Real.sin (θ l) else 1
      have hsc : sc m = r * P := polarScale_succ r θ (by simp)
      have hP : P ≠ 0 := right_ne_zero_of_mul
        (show r * P ≠ 0 from hsc ▸ polarScale_ne_zero r hr hθ ⟨m.1 + 1, by omega⟩)
      rw [hsc]; dsimp only [P] at hP ⊢; field_simp [hr, hP]
    dsimp only [sc, ef] at hzero hterm
    rw [hzero, sub_zero, sum_congr rfl fun m _ ↦ hterm m, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  · let l : Fin (d - 1) := ⟨k.1 - 1, by omega⟩
    rw [show k = ⟨l.1 + 1, by omega⟩ from by ext; simp [l]; omega, inner_sum, inner_sub_right,
      inner_smul_right, (orthonormal_polarFrame hd θ).inner_eq_zero
        (by intro h; simp [Fin.ext_iff] at h), mul_zero, zero_sub, inner_sum]
    have hrhs : (∑ l' : Fin (d - 1), ⟪ef l, ((l'.1 : ℝ) / Real.tan (θ l') / sc l') • ef l'⟫_ℝ) =
        (l.1 : ℝ) / Real.tan (θ l) / sc l := by
      rw [sum_eq_single l]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq,
          (orthonormal_polarFrame hd θ).norm_eq_one ⟨l.1 + 1, by omega⟩, one_pow, mul_one]
      · intro l' _ hne; rw [inner_smul_right, (orthonormal_polarFrame hd θ).inner_eq_zero
          (by intro h; apply hne; ext; simp [Fin.ext_iff] at h; omega), mul_zero]
      · intro h; exact absurd (mem_univ l) h
    have hterm : ∀ m : Fin (d - 1), ⟪ef l, (1 / (sc m) ^ 2) • polarSecondRem d r θ m⟫_ℝ =
        if m.1 < l.1 then -(1 / Real.tan (θ l) / sc l) else 0 := fun m ↦ by
      rw [inner_smul_right, inner_polarSecondDeriv_pos hd r θ m l]
      by_cases hml : m.1 < l.1
      · simp only [hml, ↓reduceIte]; have hsinl : Real.sin (θ l) ≠ 0 := hθ l (by omega)
        let Q := ∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 ∧ s.1 < l.1 then Real.sin (θ s) else 1
        let P_l := ∏ s : Fin (d - 1), if l.1 + 1 ≤ s.1 then Real.sin (θ s) else 1
        have hm_split : (∏ s : Fin (d - 1), if m.1 + 1 ≤ s.1 then Real.sin (θ s) else 1) =
            Q * (Real.sin (θ l) * P_l) := by
          rw [show Real.sin (θ l) * P_l = ∏ s : Fin (d - 1), if l.1 ≤ s.1 then
              Real.sin (θ s) else 1 from (prod_sin_ge_succ l.isLt θ).symm, ← prod_mul_distrib]
          refine prod_congr rfl fun s _ ↦ ?_
          by_cases h1 : m.1 + 1 ≤ s.1 <;> by_cases h2 : s.1 < l.1 <;>
            simp [h1, h2, show l.1 ≤ s.1 ↔ ¬ s.1 < l.1 by omega]; omega
        have hsc_l : sc l = r * P_l := polarScale_succ r θ (by simp)
        have hsc_m : sc m = r * (Q * (Real.sin (θ l) * P_l)) := by
          rw [show sc m = polarScale d r θ ⟨m.1 + 1, by omega⟩ from rfl, polarScale_succ r θ
            (by simp)]; exact congrArg (r * ·) hm_split
        have hPl : P_l ≠ 0 :=
          right_ne_zero_of_mul (show r * P_l ≠ 0 from hsc_l ▸ polarScale_ne_zero r hr hθ _)
        have hQ : Q ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul
          (show r * (Q * (Real.sin (θ l) * P_l)) ≠ 0 from hsc_m ▸ polarScale_ne_zero r hr hθ _))
        rw [hsc_m, hsc_l, hm_split, Real.tan_eq_sin_div_cos]
        dsimp only [Q, P_l] at hQ hPl ⊢; field_simp [hr, hsinl, hQ, hPl]
      · simp [hml]
    dsimp only [sc, ef] at hrhs hterm
    rw [hrhs, sum_congr rfl fun m _ ↦ hterm m, ← Finset.sum_filter, sum_const, nsmul_eq_mul,
      card_fin_filter_lt l]; ring

/-- Euclidean Laplacian in `d`-dimensional polar coordinates (`main.tex:254-260`, fixing the
line-258 `tan θ_j` typo to `cot θ_j = 1 / tan θ_j`). -/
theorem laplacian_polarToCart {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ} (hr : r ≠ 0)
    (hθ : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffAt ℝ 2 F (polarToCart d r θ)) :
    (Δ F) (polarToCart d r θ) = deriv (deriv (fun r' ↦ F (polarToCart d r' θ))) r +
      (((d : ℝ) - 1) / r) * deriv (fun r' ↦ F (polarToCart d r' θ)) r +
      ∑ m : Fin (d - 1), (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
        (deriv (deriv (fun t ↦ F (polarToCart d r (Function.update θ m t)))) (θ m) +
          ((m.1 : ℝ) / Real.tan (θ m)) *
            deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m)) := by
  have hd1 : 1 ≤ d := by omega
  let x := polarToCart d r θ; let b := polarOrthonormalBasis hd θ
  have hlap := congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F b) x
  have hsum_d : (∑ k : Fin d, iteratedFDeriv ℝ 2 F x ![b k, b k]) =
      iteratedFDeriv ℝ 2 F x ![polarFrame d θ ⟨0, hd1⟩, polarFrame d θ ⟨0, hd1⟩] +
        ∑ m : Fin (d - 1), iteratedFDeriv ℝ 2 F x
          ![polarFrame d θ ⟨m.1 + 1, by omega⟩, polarFrame d θ ⟨m.1 + 1, by omega⟩] := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Fin.sum_univ_succ]; simp only [b, polarOrthonormalBasis_apply]; rfl
  have hF_diff : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hdr := polar_deriv_r hd r θ hF_diff; have hdm := fun m ↦ polar_deriv_theta hd r θ m hF_diff
  have hdrr : deriv (deriv (fun r' ↦ F (polarToCart d r' θ))) r =
      iteratedFDeriv ℝ 2 F x ![polarFrame d θ ⟨0, hd1⟩, polarFrame d θ ⟨0, hd1⟩] := by
    have h0 := deriv_deriv_comp_vector hF (fun r' ↦ hasDerivAt_polarToCart_r hd r' θ)
      (hasDerivAt_const r (polarToCart d 1 θ))
    rw [polarFrame_zero hd1]; simpa using h0
  have hdmm : ∀ m : Fin (d - 1),
      deriv (deriv (fun t ↦ F (polarToCart d r (Function.update θ m t)))) (θ m) =
        (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2 * iteratedFDeriv ℝ 2 F x
            ![polarFrame d θ ⟨m.1 + 1, by omega⟩, polarFrame d θ ⟨m.1 + 1, by omega⟩] +
          fderiv ℝ F x (polarSecondRem d r θ m) := fun m ↦ by
    have hFc : ContDiffAt ℝ 2 F (polarToCart d r (Function.update θ m (θ m))) := by
      simpa only [Function.update_eq_self] using hF
    have h0 := deriv_deriv_comp_vector hFc (fun t ↦ hasDerivAt_polarToCart_theta hd r θ m t)
      (hasDerivAt_polarToCart_theta_deriv hd r θ m)
    simp only [Function.update_eq_self] at h0; rw [h0]; congr 1
    rw [show ![polarScale d r θ ⟨m.1 + 1, by omega⟩ • polarFrame d θ ⟨m.1 + 1, by omega⟩,
        polarScale d r θ ⟨m.1 + 1, by omega⟩ • polarFrame d θ ⟨m.1 + 1, by omega⟩] =
        fun i : Fin 2 ↦ polarScale d r θ ⟨m.1 + 1, by omega⟩ •
          ![polarFrame d θ ⟨m.1 + 1, by omega⟩, polarFrame d θ ⟨m.1 + 1, by omega⟩] i from by
        ext i; fin_cases i <;> simp,
      ContinuousMultilinearMap.map_smul_univ, prod_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hvec := congrArg (fderiv ℝ F x) (polar_second_deriv_sum_vec hd hr hθ)
  simp only [map_sum, map_sub, map_smul, smul_eq_mul] at hvec; rw [hlap, hsum_d, ← hdrr]
  have hterm : ∀ m : Fin (d - 1), (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
      (deriv (deriv (fun t ↦ F (polarToCart d r (Function.update θ m t)))) (θ m) +
        ((m.1 : ℝ) / Real.tan (θ m)) *
          deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m)) =
      iteratedFDeriv ℝ 2 F x ![polarFrame d θ ⟨m.1 + 1, by omega⟩,
        polarFrame d θ ⟨m.1 + 1, by omega⟩] + (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
        fderiv ℝ F x (polarSecondRem d r θ m) + ((m.1 : ℝ) / Real.tan (θ m) /
          polarScale d r θ ⟨m.1 + 1, by omega⟩) *
        fderiv ℝ F x (polarFrame d θ ⟨m.1 + 1, by omega⟩) := fun m ↦ by
    have hsne := polarScale_ne_zero r hr hθ ⟨m.1 + 1, by omega⟩
    dsimp only [x] at hdmm hdm ⊢; rw [hdmm m, hdm m]; field_simp [hsne]
  simp_rw [hterm, sum_add_distrib, hvec, hdr]; ring

private lemma polarToCart_params_ne_zero {d : ℕ} (hd : 2 ≤ d) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hx : ∀ j : Fin d, polarToCart d r θ j ≠ 0) :
    r ≠ 0 ∧ (∀ m : Fin (d - 1), Real.cos (θ m) ≠ 0) ∧
      (∀ m : Fin (d - 1), Real.sin (θ m) ≠ 0) := by
  have hx0 := hx ⟨0, by omega⟩; rw [polarToCart_zero hd] at hx0
  have hx1 := hx ⟨1, by omega⟩; rw [polarToCart_one hd] at hx1
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hx0), fun m ↦ ?_, fun m ↦ ?_⟩
  · by_cases hm0 : m.1 = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hx0)
    · have hxm := hx ⟨m.1 + 1, by have := m.isLt; omega⟩
      rw [polarToCart_of_two_le r θ (by simp; omega)] at hxm
      simpa [show (⟨m.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = m from by ext; simp] using
        right_ne_zero_of_mul (left_ne_zero_of_mul hxm)
  · by_cases hm0 : m.1 = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hx1)
    · have hne := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hx0)) m (mem_univ m)
      simpa [show 1 ≤ m.1 by omega] using hne

private lemma dunklLaplacian_first_order_polar {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ)
    {r : ℝ} {θ : Fin (d - 1) → ℝ} (hx : ∀ j : Fin d, polarToCart d r θ j ≠ 0)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffAt ℝ 2 F (polarToCart d r θ)) :
    ∑ j : Fin d, (2 * μ j / polarToCart d r θ j) * coordPartialDeriv j F (polarToCart d r θ) =
      ((2 * ∑ j : Fin d, μ j) / r) * deriv (fun r' ↦ F (polarToCart d r' θ)) r -
        (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) *
          (2 * (μ ⟨0, by omega⟩ * Real.tan (θ ⟨0, by omega⟩) -
            μ ⟨1, by omega⟩ / Real.tan (θ ⟨0, by omega⟩)) *
            deriv (fun t ↦ F (polarToCart d r (Function.update θ ⟨0, by omega⟩ t)))
              (θ ⟨0, by omega⟩)) + ∑ m : Fin (d - 1), if 1 ≤ m.1 then
          (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
            (((2 * partialDunklSum μ m.1) / Real.tan (θ m) -
              2 * μ ⟨m.1 + 1, by omega⟩ * Real.tan (θ m)) *
              deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m)) else 0 := by
  have hd1 : 1 ≤ d := by omega
  let x := polarToCart d r θ; obtain ⟨hr, hcos, hsin⟩ := polarToCart_params_ne_zero hd hx
  have hsin1 : ∀ m : Fin (d - 1), 1 ≤ m.1 → Real.sin (θ m) ≠ 0 := fun m _ ↦ hsin m
  have hF_diff : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ 2 * μ j / x j
  have hξ_sum : (∑ j : Fin d, (2 * μ j / x j) * coordPartialDeriv j F x) = fderiv ℝ F x ξ := by
    rw [show ξ = ∑ j : Fin d, (2 * μ j / x j) • EuclideanSpace.single j (1 : ℝ) from by
      ext i; simp [ξ, Pi.single_apply], map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordPartialDeriv_eq_fderiv j hF_diff]
  let b := polarOrthonormalBasis hd θ
  have hξ_repr := congrArg (fderiv ℝ F x) (b.sum_repr' ξ)
  simp only [map_sum, map_smul, smul_eq_mul, b, polarOrthonormalBasis_apply] at hξ_repr
  have hinner0 : ⟪polarFrame d θ ⟨0, hd1⟩, ξ⟫_ℝ = (2 * ∑ j : Fin d, μ j) / r := by
    rw [inner_eq_sum_mul]
    have ht : ∀ j : Fin d, polarFrame d θ ⟨0, hd1⟩ j * ξ j = 2 * μ j / r := fun j ↦ by
      have hsm : x j = r * polarFrame d θ ⟨0, hd1⟩ j := by
        rw [polarFrame_zero hd1]; exact polarToCart_smul hd r θ j
      have hfj : polarFrame d θ ⟨0, hd1⟩ j ≠ 0 := right_ne_zero_of_mul (hsm ▸ hx j)
      dsimp only [ξ]; rw [hsm]; field_simp [hr, hfj]
    simp_rw [ht, ← sum_div, ← mul_sum]
  have hdr := polar_deriv_r hd r θ hF_diff; have hdm := fun m ↦ polar_deriv_theta hd r θ m hF_diff
  have hinner_pos : ∀ m : Fin (d - 1), ⟪polarFrame d θ ⟨m.1 + 1, by omega⟩, ξ⟫_ℝ =
      if m.1 = 0 then -2 * (μ ⟨0, by omega⟩ * Real.tan (θ ⟨0, by omega⟩) -
        μ ⟨1, by omega⟩ / Real.tan (θ ⟨0, by omega⟩)) / polarScale d r θ ⟨1, by omega⟩
      else (2 * partialDunklSum μ m.1 / Real.tan (θ m) -
        2 * μ ⟨m.1 + 1, by omega⟩ * Real.tan (θ m)) / polarScale d r θ ⟨m.1 + 1, by omega⟩ :=
    fun m ↦ by
      have hmlt := m.isLt; have hsne := polarScale_ne_zero r hr hsin1 ⟨m.1 + 1, by omega⟩
      by_cases hm0 : m.1 = 0
      · simp only [hm0, ↓reduceIte, Nat.zero_add]
        rw [inner_eq_sum_mul, sum_filter_le_eq (k := 1) (by omega) _ fun j hj ↦ by
            rw [polarFrame_of_pos θ (by simp) j]; simp only [show ¬ j.1 ≤ 1 by omega, ↓reduceDIte,
              zero_mul], Fin.sum_univ_two]
        change polarFrame d θ ⟨1, by omega⟩ ⟨0, by omega⟩ * (2 * μ ⟨0, by omega⟩ /
            x ⟨0, by omega⟩) + polarFrame d θ ⟨1, by omega⟩ ⟨1, by omega⟩ *
            (2 * μ ⟨1, by omega⟩ / x ⟨1, by omega⟩) = _
        rw [polarFrame_one_zero hd θ, polarFrame_one_one hd θ, polarToCart_zero_eq_scale hd,
          polarToCart_one_eq_scale hd, Real.tan_eq_sin_div_cos]
        have hc0 := hcos ⟨0, by omega⟩; have hs0 := hsin ⟨0, by omega⟩
        have hs1 := polarScale_ne_zero r hr hsin1 ⟨1, by omega⟩; field_simp [hc0, hs0, hs1]; ring
      · simp only [hm0, ↓reduceIte]
        rw [inner_eq_sum_mul, sum_filter_le_eq (k := m.1 + 1) (by omega) _ fun j hj ↦ by
            rw [polarFrame_of_pos θ (by simp) j]
            have hnot : ¬ j.1 ≤ (⟨m.1 + 1, by omega⟩ : Fin d).1 := by dsimp; omega
            simp only [hnot, ↓reduceDIte, zero_mul], Fin.sum_univ_castSucc]
        have hlast : polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨(Fin.last (m.1 + 1)).1, by omega⟩ *
            ξ ⟨(Fin.last (m.1 + 1)).1, by omega⟩ = -(2 * μ ⟨m.1 + 1, by omega⟩ *
              Real.tan (θ m)) / polarScale d r θ ⟨m.1 + 1, by omega⟩ := by
          have hxm := polarToCart_pos_eq_scale r θ (by omega : 1 ≤ m.1)
          have hdiag := polarFrame_pos_diag θ (k := m.1 + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hdiag
          change polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨m.1 + 1, by omega⟩ *
            (2 * μ ⟨m.1 + 1, by omega⟩ / x ⟨m.1 + 1, by omega⟩) = _
          rw [hdiag, hxm, Real.tan_eq_sin_div_cos]; have hcm := hcos m; field_simp [hcm, hsne]
        have hinit : (∑ j : Fin (m.1 + 1),
            polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨j.castSucc.1, by omega⟩ *
              ξ ⟨j.castSucc.1, by omega⟩) = (2 * partialDunklSum μ m.1 / Real.tan (θ m)) /
              polarScale d r θ ⟨m.1 + 1, by omega⟩ := by
          let θsub : Fin m.1 → ℝ := fun i ↦ θ ⟨i.1, by omega⟩
          have hterm : ∀ j : Fin (m.1 + 1),
              polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨j.castSucc.1, by omega⟩ *
                ξ ⟨j.castSucc.1, by omega⟩ = (2 * μ ⟨j.1, by omega⟩ / Real.tan (θ m)) /
                  polarScale d r θ ⟨m.1 + 1, by omega⟩ := fun j ↦ by
            have hfj : polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨j.1, by omega⟩ =
                polarToCart (m.1 + 1) 1 θsub j * Real.cos (θ m) := by
              rw [polarFrame_pos_eq_factor θ (k := m.1 + 1) (by omega) (by omega) j.2]; rfl
            have hxj' := polarToCart_prefix_eq_scale hd r θ (by omega : 1 ≤ m.1) j
            change _ = _ * polarToCart (m.1 + 1) 1 θsub j * _ at hxj'
            have hpc_ne : polarToCart (m.1 + 1) 1 θsub j ≠ 0 :=
              right_ne_zero_of_mul (left_ne_zero_of_mul (hxj' ▸ hx ⟨j.1, by omega⟩))
            change polarFrame d θ ⟨m.1 + 1, by omega⟩ ⟨j.1, by omega⟩ *
              (2 * μ ⟨j.1, by omega⟩ / x ⟨j.1, by omega⟩) = _
            rw [hfj, hxj', Real.tan_eq_sin_div_cos]
            have hsm := hsin m; field_simp [hsm, hsne, hpc_ne]
          simp_rw [hterm, ← sum_div, ← mul_sum]
          rw [partialDunklSum_eq_sum, sum_filter_le_eq (k := m.1) (by omega)
            (fun j : Fin d ↦ if j.1 ≤ m.1 then μ j else 0)
            (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega)]
          rw [sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt_succ j.2) h]
        rw [hinit, hlast]; ring
  rw [hξ_sum, ← hξ_repr]; obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ, show (0 : Fin (n + 1)) = ⟨0, hd1⟩ from rfl, hinner0, ← hdr]
  simp_rw [show ∀ m : Fin n, m.succ = ⟨m.1 + 1, by omega⟩ from fun _ ↦ rfl]
  rw [sum_fin_succ_split (by omega : 1 ≤ n) (fun m : Fin n ↦
    ⟪polarFrame (n + 1) θ ⟨m.1 + 1, by omega⟩, ξ⟫_ℝ *
      fderiv ℝ F x (polarFrame (n + 1) θ ⟨m.1 + 1, by omega⟩))]
  have h0' := hinner_pos ⟨0, by omega⟩; have hm' := hdm ⟨0, by omega⟩
  have hs1 := polarScale_ne_zero r hr hsin1 ⟨1, by omega⟩
  simp only [Nat.zero_add, ↓reduceIte] at h0' hm'
  have h0m : ⟪polarFrame (n + 1) θ ⟨(⟨0, by omega⟩ : Fin n).1 + 1, by omega⟩, ξ⟫_ℝ *
      fderiv ℝ F x (polarFrame (n + 1) θ ⟨(⟨0, by omega⟩ : Fin n).1 + 1, by omega⟩) =
      -(1 / (polarScale (n + 1) r θ ⟨1, by omega⟩) ^ 2) * (2 * (μ ⟨0, by omega⟩ *
        Real.tan (θ ⟨0, by omega⟩) - μ ⟨1, by omega⟩ / Real.tan (θ ⟨0, by omega⟩)) *
          deriv (fun t ↦ F (polarToCart (n + 1) r (Function.update θ ⟨0, by omega⟩ t)))
            (θ ⟨0, by omega⟩)) := by
    change ⟪polarFrame (n + 1) θ ⟨1, by omega⟩, ξ⟫_ℝ *
      fderiv ℝ F x (polarFrame (n + 1) θ ⟨1, by omega⟩) = _
    rw [h0', hm']; field_simp [hs1]; ring
  have hsum_hi : (∑ m : Fin n, if 1 ≤ m.1 then ⟪polarFrame (n + 1) θ ⟨m.1 + 1, by omega⟩, ξ⟫_ℝ *
        fderiv ℝ F x (polarFrame (n + 1) θ ⟨m.1 + 1, by omega⟩) else 0) =
      ∑ m : Fin (n + 1 - 1), if 1 ≤ m.1 then (1 / (polarScale (n + 1) r θ ⟨m.1 + 1, by omega⟩) ^ 2)
        * (((2 * partialDunklSum μ m.1) / Real.tan (θ m) - 2 * μ ⟨m.1 + 1, by omega⟩ *
          Real.tan (θ m)) * deriv (fun t ↦ F (polarToCart (n + 1) r (Function.update θ m t)))
            (θ m)) else 0 := by
    change (∑ m : Fin (n + 1 - 1), _) = _
    exact sum_congr rfl fun m _ ↦ by
      by_cases hm : 1 ≤ m.1
      · have hp := hinner_pos m; have hsne := polarScale_ne_zero r hr hsin1 ⟨m.1 + 1, by omega⟩
        simp only [hm, show m.1 ≠ 0 by omega, ↓reduceIte] at hp ⊢
        rw [hp, hdm m]; field_simp [hsne]; ring
      · simp [hm]
  rw [h0m, hsum_hi]; ring

private lemma dunklLaplacian_reflect_polar {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ) (r : ℝ)
    (θ : Fin (d - 1) → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ j : Fin d, (μ j / (polarToCart d r θ j) ^ 2) *
        (F (polarToCart d r θ) - reflectOp j F (polarToCart d r θ)) =
      (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) *
        (μ ⟨0, by omega⟩ * (F (polarToCart d r θ) - F (polarToCart d r
            (Function.update θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩)))) /
            (Real.cos (θ ⟨0, by omega⟩)) ^ 2 +
          μ ⟨1, by omega⟩ * (F (polarToCart d r θ) - F (polarToCart d r
            (Function.update θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩)))) /
            (Real.sin (θ ⟨0, by omega⟩)) ^ 2) +
        ∑ m : Fin (d - 1), if 1 ≤ m.1 then
          (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) * (μ ⟨m.1 + 1, by omega⟩ *
            (F (polarToCart d r θ) - F (polarToCart d r (Function.update θ m (Real.pi - θ m)))) /
              (Real.cos (θ m)) ^ 2) else 0 := by
  rw [sum_fin_two_split hd]
  simp only [reflectOp_apply, polarToCart_zero_eq_scale hd, polarToCart_one_eq_scale hd,
    coordReflect_zero_polarToCart hd r θ, coordReflect_one_polarToCart hd r θ]
  congr 1; · ring
  · refine sum_congr rfl fun m _ ↦ ?_
    by_cases hm : 1 ≤ m.1
    · have hmlt := m.isLt
      simp only [hm, ↓reduceIte, polarToCart_pos_eq_scale r θ hm,
        coordReflect_of_two_le_polarToCart r θ (j := ⟨m.1 + 1, by omega⟩) (by simp; omega)]
      rw [show (⟨(⟨m.1 + 1, by omega⟩ : Fin d).1 - 1, by omega⟩ : Fin (d - 1)) = m from
        by ext; simp]; ring
    · simp [hm]

private lemma sum_ite_cancel {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (a b c j : α → ℝ) (h : ∀ x, P x → a x + b x - c x + j x = 0) :
    (∑ x, if P x then a x else 0) + (∑ x, if P x then b x else 0) -
      (∑ x, if P x then c x else 0) + (∑ x, if P x then j x else 0) = 0 := by
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_eq_zero fun x _ ↦ by
    by_cases hx : P x; · simp only [hx, ↓reduceIte]; exact h x hx
    · simp [hx]

/-- Dunkl Laplacian in `d`-dimensional polar coordinates (`main.tex:249-309`, fixing the
line-297 spurious `/ r²` in `angularOpFirstR` and line-308 sign flip in `angularOpHigherR`). -/
theorem dunklLaplacian_polarToCart {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ)
    {r : ℝ} {θ : Fin (d - 1) → ℝ} (hx : ∀ j : Fin d, polarToCart d r θ j ≠ 0)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffAt ℝ 2 F (polarToCart d r θ))
    (hF_ref : ∀ j : Fin d, ContDiffAt ℝ 2 F (coordReflect j (polarToCart d r θ))) :
    dunklLaplacian μ F (polarToCart d r θ) =
      deriv (deriv (fun r' ↦ F (polarToCart d r' θ))) r +
        (((d : ℝ) - 1 + 2 * ∑ j : Fin d, μ j) / r) *
          deriv (fun r' ↦ F (polarToCart d r' θ)) r -
        (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) *
          angularOpFirstR (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩)
            (fun t ↦ F (polarToCart d r (Function.update θ ⟨0, by omega⟩ t)))
            (θ ⟨0, by omega⟩) -
        ∑ m : Fin (d - 1), if 1 ≤ m.1 then
          (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
            angularOpHigherR (partialDunklSum μ m.1) (μ ⟨m.1 + 1, by omega⟩) m.1
              (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m) else 0 := by
  obtain ⟨hr, _, hsin⟩ := polarToCart_params_ne_zero hd hx
  rw [dunklLaplacian_eq_laplacian_add μ hx hF hF_ref, sum_sub_distrib,
    laplacian_polarToCart hd hr (fun m _ ↦ hsin m) hF,
    dunklLaplacian_first_order_polar hd μ hx hF,
    dunklLaplacian_reflect_polar hd μ r θ F, angularOpFirstR_eq_expr]
  simp_rw [angularOpHigherR_eq_expr, Function.update_eq_self]
  rw [sum_fin_succ_split (by omega : 1 ≤ d - 1)]
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, Nat.zero_add]
  let s (m : Fin (d - 1)) := 1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2
  let df (m : Fin (d - 1)) := deriv (fun t ↦ F (polarToCart d r (Function.update θ m t))) (θ m)
  let ddf (m : Fin (d - 1)) :=
    deriv (deriv (fun t ↦ F (polarToCart d r (Function.update θ m t)))) (θ m)
  let rf (m : Fin (d - 1)) := F (polarToCart d r (Function.update θ m (Real.pi - θ m)))
  have hc := sum_ite_cancel (fun m : Fin (d - 1) ↦ 1 ≤ m.1)
    (fun m ↦ s m * (ddf m + (m.1 : ℝ) / Real.tan (θ m) * df m))
    (fun m ↦ s m * ((2 * partialDunklSum μ m.1 / Real.tan (θ m) -
      2 * μ ⟨m.1 + 1, by omega⟩ * Real.tan (θ m)) * df m))
    (fun m ↦ s m * (μ ⟨m.1 + 1, by omega⟩ * (F (polarToCart d r θ) - rf m) /
      (Real.cos (θ m)) ^ 2))
    (fun m ↦ s m * (-ddf m - (((m.1 : ℝ) + 2 * partialDunklSum μ m.1) / Real.tan (θ m) -
      2 * μ ⟨m.1 + 1, by omega⟩ * Real.tan (θ m)) * df m +
      μ ⟨m.1 + 1, by omega⟩ * (F (polarToCart d r θ) - rf m) / (Real.cos (θ m)) ^ 2))
    (fun m _ ↦ by ring)
  linear_combination hc

end PolarLaplacian

section SeparationOfVariables

private lemma polarScale_succ_eq_sin_mul {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ) {m : Fin (d - 1)}
    (hm : 1 ≤ m.1) : polarScale d r θ ⟨m.1, by omega⟩ =
      Real.sin (θ m) * polarScale d r θ ⟨m.1 + 1, by omega⟩ := by
  rw [polarScale_succ r θ hm, polarScale_succ r θ (by simp), prod_sin_ge_succ m.isLt θ]
  rw [show (⟨m.1, m.isLt⟩ : Fin (d - 1)) = m from rfl]; ring

private lemma sum_fin_telescope : ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ k : Fin (N + 1), if 1 ≤ k.1 then f k.1 - f (k.1 - 1) else 0) = f N - f 0
  | 0, _ => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [sum_fin_telescope N f]
      simp only [Fin.val_last, show 1 ≤ N + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; ring

private lemma telescope_angular_sum {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (lam : Fin (d - 1) → ℝ) (hr : r ≠ 0) (hsin : ∀ m : Fin (d - 1), Real.sin (θ m) ≠ 0) :
    (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) * lam ⟨0, by omega⟩ +
      ∑ k : Fin (d - 1), (if 1 ≤ k.1 then (1 / (polarScale d r θ ⟨k.1 + 1, by omega⟩) ^ 2) *
        (lam k - lam ⟨k.1 - 1, by omega⟩ / (Real.sin (θ k)) ^ 2) else 0) =
      lam ⟨d - 2, by omega⟩ / r ^ 2 := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < d - 1 then lam ⟨i, hi⟩ / (polarScale d r θ ⟨i + 1, by omega⟩) ^ 2 else 0
  have hg0 : g 0 = (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) * lam ⟨0, by omega⟩ := by
    simp only [g, show 0 < d - 1 by omega, ↓reduceDIte]; ring
  have hgk : ∀ k : Fin (d - 1), 1 ≤ k.1 →
      (1 / (polarScale d r θ ⟨k.1 + 1, by omega⟩) ^ 2) *
        (lam k - lam ⟨k.1 - 1, by omega⟩ / (Real.sin (θ k)) ^ 2) = g k.1 - g (k.1 - 1) := by
    intro k hk; have hklt := k.isLt
    simp only [g, hklt, show k.1 - 1 < d - 1 by omega, ↓reduceDIte]
    rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin d) = ⟨k.1, by omega⟩ from by ext; simp; omega,
      polarScale_succ_eq_sin_mul r θ hk]
    have hsk := hsin k; have hsne := polarScale_ne_zero r hr (fun m _ ↦ hsin m) ⟨k.1 + 1, by omega⟩
    field_simp [hsk, hsne]
  have hsum : (∑ k : Fin (d - 1), if 1 ≤ k.1 then (1 / (polarScale d r θ ⟨k.1 + 1, by omega⟩) ^ 2) *
      (lam k - lam ⟨k.1 - 1, by omega⟩ / (Real.sin (θ k)) ^ 2) else 0) = g (d - 2) - g 0 := by
    rw [show (∑ k : Fin (d - 1), _) = ∑ k : Fin (d - 1), if 1 ≤ k.1 then g k.1 - g (k.1 - 1) else 0
      from sum_congr rfl fun k _ ↦ by by_cases hk : 1 ≤ k.1 <;> simp only [hk, ↓reduceIte, hgk]]
    have hfin : d - 2 + 1 = d - 1 := by omega
    rw [← hfin]; simpa [hfin] using sum_fin_telescope (d - 2) g
  rw [← hg0, hsum, add_sub_cancel]; simp only [g, show d - 2 < d - 1 by omega, ↓reduceDIte]
  rw [show (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ from by ext; simp; omega,
    polarScale_last hd]

private lemma deriv2_eq_const_mul {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} {g : ℝ → ℝ} {t₀ : ℝ}
    (h : (fun s ↦ F (φ s)) =ᶠ[𝓝 t₀] fun s ↦ c * g s) :
    deriv (fun s ↦ F (φ s)) t₀ = c * deriv g t₀ ∧
      deriv (deriv (fun s ↦ F (φ s))) t₀ = c * deriv (deriv g) t₀ := by
  refine ⟨by rw [h.deriv_eq, deriv_const_mul_field], ?_⟩
  have h' : (fun s ↦ deriv (fun u ↦ F (φ u)) s) =ᶠ[𝓝 t₀] fun s ↦ c * deriv g s := by
    filter_upwards [h.deriv] with s hs; rw [hs, deriv_const_mul_field]
  rw [h'.deriv_eq, deriv_const_mul_field]

/-- Full separation of variables for the `d`-dimensional Dunkl–Schrödinger equation in polar
coordinates (`main.tex:286-331, 424-435`). -/
theorem polar_separation_of_variables {d : ℕ} (hd : 2 ≤ d) (ħ mass E : ℝ) (μ : Fin d → ℝ)
    (V U : ℝ → ℝ) (Θ : Fin (d - 1) → ℝ → ℝ) (lam : Fin (d - 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} {θ : Fin (d - 1) → ℝ}
    (hr : 0 < r) (hx : ∀ j : Fin d, polarToCart d r θ j ≠ 0)
    (hF : ContDiffAt ℝ 2 F (polarToCart d r θ))
    (hF_ref : ∀ j : Fin d, ContDiffAt ℝ 2 F (coordReflect j (polarToCart d r θ)))
    (hsep : ∀ᶠ p : ℝ × (Fin (d - 1) → ℝ) in 𝓝 (r, θ),
      F (polarToCart d p.1 p.2) = U p.1 * ∏ k : Fin (d - 1), Θ k (p.2 k))
    (href0 : F (coordReflect ⟨0, by omega⟩ (polarToCart d r θ)) =
      U r * ∏ k : Fin (d - 1),
        Θ k (Function.update θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩) k))
    (href1 : F (coordReflect ⟨1, by omega⟩ (polarToCart d r θ)) =
      U r * ∏ k : Fin (d - 1), Θ k (Function.update θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩) k))
    (href_ge : ∀ (j : Fin d) (hj : 2 ≤ j.1),
      F (coordReflect j (polarToCart d r θ)) =
        U r * ∏ k : Fin (d - 1),
          Θ k (Function.update θ ⟨j.1 - 1, by omega⟩ (Real.pi - θ ⟨j.1 - 1, by omega⟩) k))
    (hang0 : angularOpFirstR (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩)
      (Θ ⟨0, by omega⟩) (θ ⟨0, by omega⟩) = lam ⟨0, by omega⟩ * Θ ⟨0, by omega⟩ (θ ⟨0, by omega⟩))
    (hang_hi : ∀ (k : Fin (d - 1)) (hk : 1 ≤ k.1),
      angularOpHigherR (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) k.1 (Θ k) (θ k) +
        (lam ⟨k.1 - 1, by omega⟩ / (Real.sin (θ k)) ^ 2) * Θ k (θ k) = lam k * Θ k (θ k))
    (hrad : radialDunklOp d ħ mass (∑ j : Fin d, μ j) (lam ⟨d - 2, by omega⟩) V U r = E * U r) :
    dunklSchrodingerOp ħ mass μ (fun y ↦ V ‖y‖) F (polarToCart d r θ) =
      E * F (polarToCart d r θ) := by
  obtain ⟨hr_ne, _, hsin⟩ := polarToCart_params_ne_zero hd hx
  let P := ∏ k : Fin (d - 1), Θ k (θ k)
  let C : Fin (d - 1) → ℝ := fun m ↦ U r * ∏ k ∈ univ.erase m, Θ k (θ k)
  let g (m : Fin (d - 1)) (t : ℝ) := F (polarToCart d r (Function.update θ m t))
  have hF_val : F (polarToCart d r θ) = U r * P := hsep.self_of_nhds
  have hC_mul : ∀ m : Fin (d - 1), C m * Θ m (θ m) = U r * P := fun m ↦ by
    dsimp [C, P]; rw [← mul_prod_erase _ _ (mem_univ m)]; ring
  have hC_upd : ∀ (m : Fin (d - 1)) (t : ℝ),
      U r * (∏ k : Fin (d - 1), Θ k (Function.update θ m t k)) = C m * Θ m t := fun m t ↦ by
    dsimp [C]; rw [← mul_prod_erase _ _ (mem_univ m), Function.update_self,
      prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]]; ring
  have hr_ev : (fun r' ↦ F (polarToCart d r' θ)) =ᶠ[𝓝 r] fun r' ↦ P * U r' := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hsep] with r' hr'
    dsimp only [id_eq] at hr'; rw [hr']; dsimp [P]; ring
  obtain ⟨hUr1, hUr2⟩ := deriv2_eq_const_mul hr_ev
  have hm_ev : ∀ m : Fin (d - 1), g m =ᶠ[𝓝 (θ m)] fun t ↦ C m * Θ m t := fun m ↦ by
    have hupd_cont : Continuous (fun t : ℝ ↦ Function.update θ m t) := continuous_pi fun k ↦ by
      by_cases hk : k = m
      · subst hk; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hk]; exact continuous_const
    have htend : Tendsto (fun t : ℝ ↦ (r, Function.update θ m t)) (𝓝 (θ m)) (𝓝 (r, θ)) := by
      simpa [Function.update_eq_self] using
        (continuous_const.prodMk hupd_cont).continuousAt (x := θ m) |>.tendsto
    filter_upwards [htend.eventually hsep] with t ht; exact ht.trans (hC_upd m t)
  have hm_der := fun m ↦ deriv2_eq_const_mul (hm_ev m)
  have hang0_F : angularOpFirstR (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩) (g ⟨0, by omega⟩)
      (θ ⟨0, by omega⟩) = U r * P * lam ⟨0, by omega⟩ := by
    have href0' : g ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩) =
        C ⟨0, by omega⟩ * Θ ⟨0, by omega⟩ (Real.pi - θ ⟨0, by omega⟩) := by
      dsimp [g]; rw [← coordReflect_zero_polarToCart hd r θ, href0, hC_upd]
    have href1' : g ⟨0, by omega⟩ (-θ ⟨0, by omega⟩) =
        C ⟨0, by omega⟩ * Θ ⟨0, by omega⟩ (-θ ⟨0, by omega⟩) := by
      dsimp [g]; rw [← coordReflect_one_polarToCart hd r θ, href1, hC_upd]
    have hself0 : g ⟨0, by omega⟩ (θ ⟨0, by omega⟩) = C ⟨0, by omega⟩ * Θ ⟨0, by omega⟩
        (θ ⟨0, by omega⟩) := by dsimp [g]; rw [Function.update_eq_self, hF_val, hC_mul]
    rw [angularOpFirstR_eq_expr] at hang0
    rw [angularOpFirstR_eq_expr, (hm_der ⟨0, by omega⟩).2, (hm_der ⟨0, by omega⟩).1, href0',
      href1', hself0, ← hC_mul ⟨0, by omega⟩]; linear_combination C ⟨0, by omega⟩ * hang0
  have hang_hi_F : ∀ (m : Fin (d - 1)) (hm : 1 ≤ m.1),
      angularOpHigherR (partialDunklSum μ m.1) (μ ⟨m.1 + 1, by omega⟩) m.1 (g m) (θ m) =
        U r * P * (lam m - lam ⟨m.1 - 1, by omega⟩ / (Real.sin (θ m)) ^ 2) := fun m hm ↦ by
    have hmlt := m.isLt
    have hrefm' : g m (Real.pi - θ m) = C m * Θ m (Real.pi - θ m) := by
      have hcr := coordReflect_of_two_le_polarToCart r θ (j := ⟨m.1 + 1, by omega⟩) (by simp; omega)
      have hupd_eq : (⟨(⟨m.1 + 1, by omega⟩ : Fin d).1 - 1, by omega⟩ : Fin (d - 1)) = m := by
        ext; simp
      rw [hupd_eq] at hcr
      dsimp [g]; rw [← hcr, href_ge ⟨m.1 + 1, by omega⟩ (by simp; omega)]
      simpa [hupd_eq] using hC_upd m (Real.pi - θ m)
    have hselfm : g m (θ m) = C m * Θ m (θ m) := by
      dsimp [g]; rw [Function.update_eq_self, hF_val, hC_mul]
    have hhi := hang_hi m hm; rw [angularOpHigherR_eq_expr] at hhi
    rw [angularOpHigherR_eq_expr, (hm_der m).2, (hm_der m).1, hrefm', hselfm, ← hC_mul m]
    linear_combination C m * hhi
  rw [dunklSchrodingerOp_def, dunklLaplacian_polarToCart hd μ hx hF hF_ref, hUr2, hUr1, hang0_F]
  have hsum_hi : (∑ m : Fin (d - 1), if 1 ≤ m.1 then
      (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) * angularOpHigherR (partialDunklSum μ m.1)
        (μ ⟨m.1 + 1, by omega⟩) m.1 (g m) (θ m) else 0) =
      U r * P * ∑ m : Fin (d - 1), if 1 ≤ m.1 then
        (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
          (lam m - lam ⟨m.1 - 1, by omega⟩ / (Real.sin (θ m)) ^ 2) else 0 := by
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    by_cases hm : 1 ≤ m.1
    · simp only [hm, ↓reduceIte, hang_hi_F m hm]; ring
    · simp only [hm, ↓reduceIte]; ring
  rw [hsum_hi]
  have htele : (1 / (polarScale d r θ ⟨1, by omega⟩) ^ 2) * (U r * P * lam ⟨0, by omega⟩) +
      U r * P * ∑ m : Fin (d - 1), (if 1 ≤ m.1 then
        (1 / (polarScale d r θ ⟨m.1 + 1, by omega⟩) ^ 2) *
          (lam m - lam ⟨m.1 - 1, by omega⟩ / (Real.sin (θ m)) ^ 2) else 0) =
      U r * P * (lam ⟨d - 2, by omega⟩ / r ^ 2) := by
    linear_combination U r * P * telescope_angular_sum hd r θ lam hr_ne hsin
  rw [show ‖polarToCart d r θ‖ = r from by rw [norm_polarToCart hd, abs_of_pos hr], hF_val]
  rw [radialDunklOp_eq_expr] at hrad; linear_combination P * hrad + (ħ ^ 2 / (2 * mass)) * htele

end SeparationOfVariables

end Papers.arxiv_2409_12653
