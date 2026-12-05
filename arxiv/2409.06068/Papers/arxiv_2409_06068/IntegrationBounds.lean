module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration Bounds and Quadrant Domains

Coordinate-projection integration bounds and quadrant partition of the angular-ratio parameter
space for the nerd snipers problem.

## Main declarations

* `Quadrant`, `Quadrant.Ioo`, `Quadrant.mem`, `Quadrant.validLower`, `Quadrant.validUpper`: open
  quadrant intervals and their intersections with `(π / 3, 5π / 3)`.
* `totalTheta`, `totalT`, `isValidAngleRatio`, `XDomain`, `XQuadDomain`: angular-ratio parameter
  space and quadrant-restricted domains, together with partition and measure-zero boundary lemmas.
* `boundedSumSet`, `boundedSumOpenSet`, `ellBound`, `upperBound`, `proj_slice_eq_inter`,
  `proj_slice_eq_Icc`, `mem_coordinate_projection_slice`, `proj_slice_open_eq_inter`,
  `ellBound_max_lt_upperBound_min`: general coordinate-projection interval theorem (both closed and
  strict open-interval variants) and the four endpoint simplification rules.

## Source correspondence

* `main.tex`, Section 3 (`\label{lem.change of variables}` domain
  `\mathcal{X}`, quadrant decomposition, and `\label{lem.integration bounds}` /
  `\label{eq.coordinate projection}`).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open scoped BigOperators

noncomputable section

section Quadrants

/-- The four open quadrants of the circle `(0, 2π)`. -/
inductive Quadrant | I | II | III | IV
  deriving DecidableEq, Repr

/-- The open angle interval in `(0, 2π)` corresponding to a quadrant. -/
def Quadrant.Ioo : Quadrant → Set ℝ
  | .I => Set.Ioo 0 (Real.pi / 2)
  | .II => Set.Ioo (Real.pi / 2) Real.pi
  | .III => Set.Ioo Real.pi (3 * Real.pi / 2)
  | .IV => Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)

/-- Predicate stating that an angle `θ` lies in the open quadrant `q`. -/
def Quadrant.mem (q : Quadrant) (θ : ℝ) : Prop := θ ∈ q.Ioo

@[simp] lemma Quadrant.Ioo_I : Quadrant.I.Ioo = Set.Ioo 0 (Real.pi / 2) := rfl
@[simp] lemma Quadrant.Ioo_II : Quadrant.II.Ioo = Set.Ioo (Real.pi / 2) Real.pi := rfl
@[simp] lemma Quadrant.Ioo_III : Quadrant.III.Ioo = Set.Ioo Real.pi (3 * Real.pi / 2) := rfl
@[simp] lemma Quadrant.Ioo_IV : Quadrant.IV.Ioo = Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := rfl
lemma Quadrant.mem_def (q : Quadrant) (θ : ℝ) : q.mem θ ↔ θ ∈ q.Ioo := Iff.rfl
@[simp] lemma Quadrant.mem_I (θ : ℝ) : Quadrant.I.mem θ ↔ 0 < θ ∧ θ < Real.pi / 2 := Iff.rfl
@[simp] lemma Quadrant.mem_II (θ : ℝ) :
    Quadrant.II.mem θ ↔ Real.pi / 2 < θ ∧ θ < Real.pi := Iff.rfl
@[simp] lemma Quadrant.mem_III (θ : ℝ) :
    Quadrant.III.mem θ ↔ Real.pi < θ ∧ θ < 3 * Real.pi / 2 := Iff.rfl
@[simp] lemma Quadrant.mem_IV (θ : ℝ) :
    Quadrant.IV.mem θ ↔ 3 * Real.pi / 2 < θ ∧ θ < 2 * Real.pi := Iff.rfl

/-- Lower endpoint of `q.Ioo ∩ Set.Ioo (π / 3) (5π / 3)`. -/
def Quadrant.validLower : Quadrant → ℝ
  | .I => Real.pi / 3 | .II => Real.pi / 2 | .III => Real.pi | .IV => 3 * Real.pi / 2

/-- Upper endpoint of `q.Ioo ∩ Set.Ioo (π / 3) (5π / 3)`. -/
def Quadrant.validUpper : Quadrant → ℝ
  | .I => Real.pi / 2 | .II => Real.pi | .III => 3 * Real.pi / 2 | .IV => 5 * Real.pi / 3

@[simp] lemma Quadrant.validLower_I : Quadrant.I.validLower = Real.pi / 3 := rfl
@[simp] lemma Quadrant.validLower_II : Quadrant.II.validLower = Real.pi / 2 := rfl
@[simp] lemma Quadrant.validLower_III : Quadrant.III.validLower = Real.pi := rfl
@[simp] lemma Quadrant.validLower_IV : Quadrant.IV.validLower = 3 * Real.pi / 2 := rfl
@[simp] lemma Quadrant.validUpper_I : Quadrant.I.validUpper = Real.pi / 2 := rfl
@[simp] lemma Quadrant.validUpper_II : Quadrant.II.validUpper = Real.pi := rfl
@[simp] lemma Quadrant.validUpper_III : Quadrant.III.validUpper = 3 * Real.pi / 2 := rfl
@[simp] lemma Quadrant.validUpper_IV : Quadrant.IV.validUpper = 5 * Real.pi / 3 := rfl

lemma Quadrant.validLower_lt_validUpper (q : Quadrant) : q.validLower < q.validUpper := by
  cases q <;> simp <;> linarith [Real.pi_pos]

lemma Quadrant.Ioo_inter_valid_eq (q : Quadrant) :
    q.Ioo ∩ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) = Set.Ioo q.validLower q.validUpper := by
  cases q <;> ext θ <;> simp only [Quadrant.Ioo, Quadrant.validLower, Quadrant.validUpper,
    Set.mem_inter_iff, Set.mem_Ioo] <;>
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩⟩

lemma Quadrant.mem_and_valid_iff (q : Quadrant) (θ : ℝ) :
    (q.mem θ ∧ θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) ↔
      θ ∈ Set.Ioo q.validLower q.validUpper := by
  simpa [Quadrant.mem_def, Set.mem_inter_iff] using Set.ext_iff.mp q.Ioo_inter_valid_eq θ

lemma Quadrant.Ioo_inter_valid_I : Quadrant.I.Ioo ∩ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) =
    Set.Ioo (Real.pi / 3) (Real.pi / 2) := Quadrant.I.Ioo_inter_valid_eq
lemma Quadrant.Ioo_inter_valid_II : Quadrant.II.Ioo ∩ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) =
    Set.Ioo (Real.pi / 2) Real.pi := Quadrant.II.Ioo_inter_valid_eq
lemma Quadrant.Ioo_inter_valid_III : Quadrant.III.Ioo ∩ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) =
    Set.Ioo Real.pi (3 * Real.pi / 2) := Quadrant.III.Ioo_inter_valid_eq
lemma Quadrant.Ioo_inter_valid_IV : Quadrant.IV.Ioo ∩ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) =
    Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3) := Quadrant.IV.Ioo_inter_valid_eq

lemma Quadrant.disjoint {q₁ q₂ : Quadrant} (h : q₁ ≠ q₂) : Disjoint q₁.Ioo q₂.Ioo := by
  rw [Set.disjoint_left]; intro θ h₁ h₂
  cases q₁ <;> cases q₂ <;> first | exact absurd rfl h | (simp at h₁ h₂; linarith)

lemma mem_Ioo_valid_partition {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    (∃ q : Quadrant, q.mem θ) ∨ θ ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ) := by
  rcases lt_trichotomy θ (Real.pi / 2) with h1 | rfl | h1
  · exact Or.inl ⟨.I, by linarith [hθ.1], h1⟩
  · exact Or.inr (by simp)
  · rcases lt_trichotomy θ Real.pi with h2 | rfl | h2
    · exact Or.inl ⟨.II, h1, h2⟩
    · exact Or.inr (by simp)
    · rcases lt_trichotomy θ (3 * Real.pi / 2) with h3 | rfl | h3
      · exact Or.inl ⟨.III, h2, h3⟩
      · exact Or.inr (by simp)
      · exact Or.inl ⟨.IV, h3, by linarith [hθ.2]⟩

private lemma cos_bounds_I {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    0 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1 := by
  have h0 : (0 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : Real.cos (Real.pi / 2) < Real.cos θ := Real.strictAntiOn_cos
    ⟨h0.trans hθ.1.le, hθ.2.le.trans hpi⟩ ⟨h0.trans (by linarith [Real.pi_pos]), hpi⟩ hθ.2
  have h2 : Real.cos θ < Real.cos (Real.pi / 3) := Real.strictAntiOn_cos
    ⟨h0, by linarith [Real.pi_pos]⟩ ⟨h0.trans hθ.1.le, hθ.2.le.trans hpi⟩ hθ.1
  rw [Real.cos_pi_div_two] at h1; rw [Real.cos_pi_div_three] at h2
  exact ⟨by linarith, by linarith⟩

private lemma cos_bounds_IV {θ : ℝ} (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) :
    0 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1 := by
  have hsub : 2 * Real.pi - θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  simpa [Real.cos_two_pi_sub] using cos_bounds_I hsub

lemma two_cos_bounds_I {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    0 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1 := cos_bounds_I hθ

lemma two_cos_bounds_IV {θ : ℝ} (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) :
    0 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1 := cos_bounds_IV hθ

lemma one_mem_Ioo_two_cos {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
      Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) :
    (1 : ℝ) ∈ Set.Ioo (2 * Real.cos θ) (1 / (2 * Real.cos θ)) := by
  rcases hθ with h | h
  · obtain ⟨h0, h1⟩ := cos_bounds_I h; exact ⟨h1, (lt_div_iff₀ h0).mpr (by linarith)⟩
  · obtain ⟨h0, h1⟩ := cos_bounds_IV h; exact ⟨h1, (lt_div_iff₀ h0).mpr (by linarith)⟩

lemma two_cos_lt_inv_two_cos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < c ∧ c < 1 / c :=
  ⟨hc0, (lt_div_iff₀ hc0).mpr (by nlinarith)⟩

lemma mem_acute_union_iff_of_quad {q : Quadrant} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo q.validLower q.validUpper) :
    (θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
      Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3)) ↔ (q = .I ∨ q = .IV) := by
  cases q
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl hθ⟩
  · refine ⟨fun h => ?_, by rintro (h | h) <;> cases h⟩
    rcases h with h | h <;> simp only [Quadrant.validLower_II, Quadrant.validUpper_II,
      Set.mem_Ioo] at hθ h <;> linarith
  · refine ⟨fun h => ?_, by rintro (h | h) <;> cases h⟩
    rcases h with h | h <;> simp only [Quadrant.validLower_III, Quadrant.validUpper_III,
      Set.mem_Ioo] at hθ h <;> linarith
  · exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr hθ⟩

end Quadrants

section DomainDefs

/-- Extends `(θ_1, ..., θ_{n-1})` to an `n`-tuple by appending `θ_n := 2π - ∑_{i < n-1} θ_i`. -/
def totalTheta {n : ℕ} (θs : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : (i : ℕ) < n - 1 then θs ⟨i, h⟩ else 2 * Real.pi - ∑ j : Fin (n - 1), θs j

/-- Extends `(t_1, ..., t_{n-1})` to an `n`-tuple by appending `t_n := (∏_{i < n-1} t_i)⁻¹`. -/
def totalT {n : ℕ} (ts : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : (i : ℕ) < n - 1 then ts ⟨i, h⟩ else (∏ j : Fin (n - 1), ts j)⁻¹

lemma totalTheta_castSucc {m : ℕ} (θs : Fin m → ℝ) (j : Fin m) :
    totalTheta (n := m + 1) θs (Fin.castSucc j) = θs j := by
  unfold totalTheta
  have hj : ((Fin.castSucc j : Fin (m + 1)) : ℕ) < (m + 1) - 1 := by simp [j.isLt]
  rw [dite_eq_left hj]; rfl

lemma totalTheta_last {m : ℕ} (θs : Fin m → ℝ) :
    totalTheta (n := m + 1) θs (Fin.last m) = 2 * Real.pi - ∑ j : Fin m, θs j := by
  unfold totalTheta
  have hl : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < (m + 1) - 1 := by simp
  rw [dite_eq_right hl]; rfl

lemma totalT_castSucc {m : ℕ} (ts : Fin m → ℝ) (j : Fin m) :
    totalT (n := m + 1) ts (Fin.castSucc j) = ts j := by
  unfold totalT
  have hj : ((Fin.castSucc j : Fin (m + 1)) : ℕ) < (m + 1) - 1 := by simp [j.isLt]
  rw [dite_eq_left hj]; rfl

lemma totalT_last {m : ℕ} (ts : Fin m → ℝ) :
    totalT (n := m + 1) ts (Fin.last m) = (∏ j : Fin m, ts j)⁻¹ := by
  unfold totalT; have hl : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < (m + 1) - 1 := by simp
  rw [dite_eq_right hl]; rfl

lemma sum_totalTheta {n : ℕ} (hn : 1 ≤ n) (θs : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, totalTheta θs i = 2 * Real.pi := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let θs' : Fin m → ℝ := θs
  change ∑ i : Fin (m + 1), totalTheta (n := m + 1) θs' i = 2 * Real.pi
  rw [Fin.sum_univ_castSucc]; simp only [totalTheta_castSucc, totalTheta_last]; ring

lemma prod_totalT {n : ℕ} (hn : 1 ≤ n) {ts : Fin (n - 1) → ℝ} (hts : ∀ j, ts j ≠ 0) :
    ∏ i : Fin n, totalT ts i = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let ts' : Fin m → ℝ := ts
  change ∏ i : Fin (m + 1), totalT (n := m + 1) ts' i = 1
  rw [Fin.prod_univ_castSucc]; simp only [totalT_castSucc, totalT_last]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ => hts j))

lemma totalT_pos_iff {n : ℕ} (hn : 1 ≤ n) (ts : Fin (n - 1) → ℝ) :
    (∀ i : Fin n, 0 < totalT ts i) ↔ ∀ j : Fin (n - 1), 0 < ts j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let ts' : Fin m → ℝ := ts
  change (∀ i : Fin (m + 1), 0 < totalT (n := m + 1) ts' i) ↔ ∀ j : Fin m, 0 < ts' j
  refine ⟨fun h j => by simpa [totalT_castSucc] using h (Fin.castSucc j), fun h i => ?_⟩
  refine Fin.lastCases ?_ (fun j => by simpa [totalT_castSucc] using h j) i
  simpa [totalT_last, inv_pos] using Finset.prod_pos (fun j _ => h j)

/-- Angular and radial-ratio constraints on `(θ_1, ..., θ_{n-1}, t_1, ..., t_{n-1})`. -/
def isValidAngleRatio {n : ℕ} (θs ts : Fin (n - 1) → ℝ) : Prop :=
  ∀ i : Fin n,
    totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ∧ 0 < totalT ts i ∧
    (totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
        Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3) →
      totalT ts i ∈ Set.Ioo (2 * Real.cos (totalTheta θs i))
        (1 / (2 * Real.cos (totalTheta θs i))))

lemma isValidAngleRatio_def {n : ℕ} (θs ts : Fin (n - 1) → ℝ) :
    isValidAngleRatio θs ts ↔ ∀ i : Fin n,
      totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ∧ 0 < totalT ts i ∧
      (totalTheta θs i ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∪
          Set.Ioo (3 * Real.pi / 2) (5 * Real.pi / 3) →
        totalT ts i ∈ Set.Ioo (2 * Real.cos (totalTheta θs i))
          (1 / (2 * Real.cos (totalTheta θs i)))) := Iff.rfl

/-- Full change-of-variables domain `X` in `ℝ × ℝ^{n-1} × ℝ × ℝ^{n-1}`. -/
def XDomain (n : ℕ) : Set ((ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :=
  {p | p.1.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ 0 < p.2.1 ∧ isValidAngleRatio p.1.2 p.2.2}

lemma mem_XDomain_iff {n : ℕ} (p : (ℝ × (Fin (n - 1) → ℝ)) × (ℝ × (Fin (n - 1) → ℝ))) :
    p ∈ XDomain n ↔
      p.1.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ 0 < p.2.1 ∧ isValidAngleRatio p.1.2 p.2.2 := Iff.rfl

/-- Quadrant-restricted domain of angular-ratio parameters `(θs, ts)`. -/
def XQuadDomain (n : ℕ) (qs : Fin n → Quadrant) :
    Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
  {p | isValidAngleRatio p.1 p.2 ∧ ∀ i : Fin n, (qs i).mem (totalTheta p.1 i)}

lemma mem_XQuadDomain_iff {n : ℕ} {qs : Fin n → Quadrant}
    (p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    p ∈ XQuadDomain n qs ↔
      isValidAngleRatio p.1 p.2 ∧ ∀ i : Fin n, (qs i).mem (totalTheta p.1 i) := Iff.rfl

lemma not_isValidAngleRatio_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (θs ts : Fin (n - 1) → ℝ) : ¬ isValidAngleRatio θs ts := by
  intro h; have h1 : 1 ≤ n := by omega
  have hsum := sum_totalTheta h1 θs
  have hlt : ∑ _i : Fin n, (Real.pi / 3) < ∑ i : Fin n, totalTheta θs i :=
    Finset.sum_lt_sum (fun i _ => (h i).1.1.le) ⟨⟨0, h1⟩, Finset.mem_univ _, (h ⟨0, h1⟩).1.1⟩
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlt
  rw [hsum] at hlt; have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

lemma XDomain_eq_empty_of_six_le {n : ℕ} (hn : 6 ≤ n) : XDomain n = ∅ := by
  ext p; simp only [mem_XDomain_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ _ h => not_isValidAngleRatio_of_six_le hn p.1.2 p.2.2 h

lemma XQuadDomain_disjoint {n : ℕ} {qs₁ qs₂ : Fin n → Quadrant}
    (hne : qs₁ ≠ qs₂) : Disjoint (XQuadDomain n qs₁) (XQuadDomain n qs₂) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  have hne' : ∃ i : Fin n, qs₁ i ≠ qs₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hne'; exact (Set.disjoint_left.mp (Quadrant.disjoint hi)) (hp₁.2 i) (hp₂.2 i)

lemma isValidAngleRatio_quad_partition {n : ℕ} {θs ts : Fin (n - 1) → ℝ}
    (h : isValidAngleRatio θs ts) :
    (∃ qs : Fin n → Quadrant, (θs, ts) ∈ XQuadDomain n qs) ∨
      ∃ i : Fin n, totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ) := by
  classical
  by_cases hbd : ∃ i : Fin n,
      totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)
  · exact Or.inr hbd
  · push Not at hbd
    have hq : ∀ i : Fin n, ∃ q : Quadrant, q.mem (totalTheta θs i) := fun i =>
      (mem_Ioo_valid_partition (h i).1).resolve_right (hbd i)
    exact Or.inl ⟨fun i => (hq i).choose, h, fun i => (hq i).choose_spec⟩

lemma mem_XQuadDomain_succ_iff {m : ℕ} (qs : Fin (m + 1) → Quadrant)
    (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    p ∈ XQuadDomain (m + 1) qs ↔
      (∀ j : Fin m, p.1 j ∈ Set.Ioo (qs (Fin.castSucc j)).validLower
        (qs (Fin.castSucc j)).validUpper) ∧
      (2 * Real.pi - ∑ j : Fin m, p.1 j) ∈ Set.Ioo (qs (Fin.last m)).validLower
        (qs (Fin.last m)).validUpper ∧ (∀ j : Fin m, 0 < p.2 j) ∧
      (∀ j : Fin m, (qs (Fin.castSucc j) = .I ∨ qs (Fin.castSucc j) = .IV) →
        p.2 j ∈ Set.Ioo (2 * Real.cos (p.1 j)) (1 / (2 * Real.cos (p.1 j)))) ∧
      ((qs (Fin.last m) = .I ∨ qs (Fin.last m) = .IV) →
        (∏ j : Fin m, p.2 j)⁻¹ ∈
          Set.Ioo (2 * Real.cos (2 * Real.pi - ∑ j : Fin m, p.1 j))
            (1 / (2 * Real.cos (2 * Real.pi - ∑ j : Fin m, p.1 j)))) := by
  constructor
  · rintro ⟨hv, hq⟩
    have hθj : ∀ j, p.1 j ∈ Set.Ioo (qs (Fin.castSucc j)).validLower
        (qs (Fin.castSucc j)).validUpper := fun j => (Quadrant.mem_and_valid_iff _ _).mp
      ⟨by simpa [totalTheta_castSucc] using hq (Fin.castSucc j),
        by simpa [totalTheta_castSucc] using (hv (Fin.castSucc j)).1⟩
    have hθl : (2 * Real.pi - ∑ j : Fin m, p.1 j) ∈ Set.Ioo (qs (Fin.last m)).validLower
        (qs (Fin.last m)).validUpper := (Quadrant.mem_and_valid_iff _ _).mp
      ⟨by simpa [totalTheta_last] using hq (Fin.last m),
        by simpa [totalTheta_last] using (hv (Fin.last m)).1⟩
    refine ⟨hθj, hθl, (totalT_pos_iff (Nat.succ_pos m) p.2).mp (fun i => (hv i).2.1),
      fun j hm => ?_, fun hm => ?_⟩
    · have hac := totalTheta_castSucc p.1 j ▸ (mem_acute_union_iff_of_quad (hθj j)).mpr hm
      simpa [totalTheta_castSucc, totalT_castSucc] using (hv (Fin.castSucc j)).2.2 hac
    · have hac := totalTheta_last p.1 ▸ (mem_acute_union_iff_of_quad hθl).mpr hm
      simpa [totalTheta_last, totalT_last] using (hv (Fin.last m)).2.2 hac
  · rintro ⟨hθj, hθl, htj, htcj, htcl⟩
    refine ⟨fun i => Fin.lastCases ?_ (fun j => ?_) i,
      fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · refine ⟨by simpa [totalTheta_last] using ((Quadrant.mem_and_valid_iff _ _).mpr hθl).2,
        by simpa [totalT_last, inv_pos] using Finset.prod_pos (fun j _ => htj j), fun hac => ?_⟩
      have heq : totalTheta (n := m + 1) p.1 (Fin.last m) = 2 * Real.pi - ∑ j : Fin m, p.1 j :=
        totalTheta_last p.1
      rw [heq] at hac
      simpa [totalTheta_last, totalT_last] using htcl ((mem_acute_union_iff_of_quad hθl).mp hac)
    · refine ⟨by simpa [totalTheta_castSucc] using
          ((Quadrant.mem_and_valid_iff _ _).mpr (hθj j)).2,
        by simpa [totalT_castSucc] using htj j, fun hac => ?_⟩
      have heq : totalTheta (n := m + 1) p.1 (Fin.castSucc j) = p.1 j := totalTheta_castSucc p.1 j
      rw [heq] at hac
      simpa [totalTheta_castSucc, totalT_castSucc] using
        htcj j ((mem_acute_union_iff_of_quad (hθj j)).mp hac)
    · simpa [totalTheta_last] using ((Quadrant.mem_and_valid_iff _ _).mpr hθl).1
    · simpa [totalTheta_castSucc] using ((Quadrant.mem_and_valid_iff _ _).mpr (hθj j)).1

private lemma volume_linear_eq_const_zero {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) : MeasureTheory.volume {x : Fin m → ℝ | f x = c} = 0 := by
  by_cases hne : ∃ x₀ : Fin m → ℝ, f x₀ = c
  · obtain ⟨x₀, rfl⟩ := hne
    have hker : LinearMap.ker f ≠ ⊤ := fun htop =>
      hf (LinearMap.ext fun x => LinearMap.mem_ker.mp (by rw [htop]; trivial))
    have hset : {x : Fin m → ℝ | f x = f x₀} =
        ((fun v => v + (-x₀)) ⁻¹' (LinearMap.ker f : Set (Fin m → ℝ))) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_add, map_neg]
      exact ⟨fun hx => by linarith, fun hx => by linarith⟩
    rw [hset, MeasureTheory.measure_preimage_add_right]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker f) hker
  · push Not at hne
    have hempty : {x : Fin m → ℝ | f x = c} = ∅ := Set.eq_empty_of_forall_notMem hne
    rw [hempty, MeasureTheory.measure_empty]

/-- Any nontrivial affine hyperplane in the first coordinate of `(Fin m → ℝ) × (Fin m → ℝ)` has
zero Lebesgue measure. -/
theorem volume_linear_eq_const_prod_zero {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) :
    MeasureTheory.volume {p : (Fin m → ℝ) × (Fin m → ℝ) | f p.1 = c} = 0 := by
  have hprod : {p : (Fin m → ℝ) × (Fin m → ℝ) | f p.1 = c} =
      {x : Fin m → ℝ | f x = c} ×ˢ (Set.univ : Set (Fin m → ℝ)) := by ext p; simp
  rw [hprod, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    volume_linear_eq_const_zero f hf c, zero_mul]

lemma volume_totalTheta_boundary_eq_zero (n : ℕ) :
    MeasureTheory.volume {θs : Fin (n - 1) → ℝ |
      ∃ i : Fin n, totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} = 0 := by
  rcases n with _ | _ | m
  · have : {θs : Fin (0 - 1) → ℝ | ∃ i : Fin 0,
        totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} = ∅ := by ext; simp
    rw [this, MeasureTheory.measure_empty]
  · have : {θs : Fin (1 - 1) → ℝ | ∃ i : Fin 1,
        totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} = ∅ := by
      ext θs; simp only [Set.mem_ofPred_eq, Fin.exists_fin_one, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have h0 : totalTheta (n := 1) θs 0 = 2 * Real.pi := by simpa using totalTheta_last (m := 0) θs
      rw [h0]; rintro (h | h | h) <;> linarith [Real.pi_pos]
    rw [this, MeasureTheory.measure_empty]
  · have hsub : {θs : Fin (m + 1) → ℝ | ∃ i : Fin (m + 2),
          totalTheta (n := m + 2) θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} =
        ⋃ i, ⋃ c ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Finset ℝ),
          {θs : Fin (m + 1) → ℝ | totalTheta (n := m + 2) θs i = c} := by ext θs; simp
    change MeasureTheory.volume {θs : Fin (m + 1) → ℝ | ∃ i : Fin (m + 2),
      totalTheta (n := m + 2) θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} = 0
    rw [hsub]
    refine MeasureTheory.measure_iUnion_null fun i =>
      (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c _ => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · let fsum : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin (m + 1), LinearMap.proj j
      have hfsum : fsum ≠ 0 := fun h0 => by
        have := congrArg (fun g => g (Pi.single 0 1)) h0; simp [fsum] at this
      have heq : {θs : Fin (m + 1) → ℝ | totalTheta (n := m + 2) θs (Fin.last (m + 1)) = c} =
          {θs : Fin (m + 1) → ℝ | fsum θs = 2 * Real.pi - c} := by
        ext θs; simp only [Set.mem_ofPred_eq, totalTheta_last, fsum, LinearMap.coe_sum,
          Finset.sum_apply, LinearMap.proj_apply]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [heq]; exact volume_linear_eq_const_zero fsum hfsum (2 * Real.pi - c)
    · let pj : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
      have hj : pj ≠ 0 := fun h0 => by
        have := congrArg (fun g => g (Pi.single j 1)) h0; simp [pj] at this
      have heq : {θs : Fin (m + 1) → ℝ | totalTheta (n := m + 2) θs (Fin.castSucc j) = c} =
          {θs : Fin (m + 1) → ℝ | pj θs = c} := by ext θs; simp [totalTheta_castSucc, pj]
      rw [heq]; exact volume_linear_eq_const_zero pj hj c

end DomainDefs

section CoordinateProjection

/-- Bounded hyperplane slice `R = {x : Fin n → ℝ | ∑ k, x k = c ∧ ∀ k, x k ∈ [a k, b k]}`. -/
def boundedSumSet {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ k, x k = c ∧ ∀ k, x k ∈ Set.Icc (a k) (b k)}

/-- Open-box hyperplane slice `R_open = {x : Fin n → ℝ | ∑ k, x k = c ∧ ∀ k, x k ∈ (a k, b k)}`. -/
def boundedSumOpenSet {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ k, x k = c ∧ ∀ k, x k ∈ Set.Ioo (a k) (b k)}

/-- Lower bound `ℓ_k(y) = c - ∑_{i<k} y_i - ∑_{i>k} b_i`. -/
def ellBound {n : ℕ} (_a b : Fin n → ℝ) (c : ℝ) (k : Fin n)
    (y : {i : Fin n // i < k} → ℝ) : ℝ :=
  c - (∑ i : {i : Fin n // i < k}, y i) -
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), b i

/-- Upper bound `u_k(y) = c - ∑_{i<k} y_i - ∑_{i>k} a_i`. -/
def upperBound {n : ℕ} (a _b : Fin n → ℝ) (c : ℝ) (k : Fin n)
    (y : {i : Fin n // i < k} → ℝ) : ℝ :=
  c - (∑ i : {i : Fin n // i < k}, y i) -
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), a i

private lemma sum_subtype_lt_eq {n : ℕ} (k : Fin n) (g : Fin n → ℝ) :
    (∑ i : {i : Fin n // i < k}, g i.1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), g i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => i < k)) (by intro i; simp) g]

private lemma sum_split_at {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i : {i : Fin n // i < k}, f i.1) + f k +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), f i := by
  classical
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i < k) f).symm
  have h2 : Finset.univ.filter (fun i : Fin n => ¬ i < k) =
      insert k (Finset.univ.filter (fun i : Fin n => k < i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact ⟨fun hik => hik.eq_or_lt.imp Eq.symm id, by rintro (rfl | hlt); exacts [le_rfl, hlt.le]⟩
  rw [h1, h2, Finset.sum_insert (by simp), sum_subtype_lt_eq]; ring

private lemma mem_Icc_sum_iff {n : ℕ} (S : Finset (Fin n)) (a b : Fin n → ℝ)
    (hab : ∀ i ∈ S, a i ≤ b i) (s : ℝ) :
    s ∈ Set.Icc (∑ i ∈ S, a i) (∑ i ∈ S, b i) ↔
      ∃ x : Fin n → ℝ, (∀ i ∈ S, x i ∈ Set.Icc (a i) (b i)) ∧ ∑ i ∈ S, x i = s := by
  constructor
  · rintro ⟨hs_lo, hs_hi⟩
    by_cases hsum : ∑ i ∈ S, a i = ∑ i ∈ S, b i
    · exact ⟨a, fun i hi => ⟨le_rfl, hab i hi⟩, (le_antisymm (hsum ▸ hs_hi) hs_lo).symm⟩
    · have hden : 0 < ∑ i ∈ S, b i - ∑ i ∈ S, a i :=
        sub_pos.mpr (lt_of_le_of_ne (Finset.sum_le_sum hab) hsum)
      let lam : ℝ := (s - ∑ i ∈ S, a i) / (∑ i ∈ S, b i - ∑ i ∈ S, a i)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs_lo) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      refine ⟨fun i => (1 - lam) * a i + lam * b i, fun i hi => ?_, ?_⟩
      · have hbi : 0 ≤ b i - a i := sub_nonneg.mpr (hab i hi)
        exact ⟨by linarith [mul_nonneg hlam0 hbi],
          by linarith [mul_nonneg (sub_nonneg.mpr hlam1) hbi]⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [div_mul_cancel₀ (s - ∑ i ∈ S, a i) hden.ne']
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Finset.sum_le_sum (fun i hi => (hx i hi).1), Finset.sum_le_sum (fun i hi => (hx i hi).2)⟩

private lemma mem_Ioo_sum_iff {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (a b : Fin n → ℝ) (hab : ∀ i ∈ S, a i < b i) (s : ℝ) :
    s ∈ Set.Ioo (∑ i ∈ S, a i) (∑ i ∈ S, b i) ↔
      ∃ x : Fin n → ℝ, (∀ i ∈ S, x i ∈ Set.Ioo (a i) (b i)) ∧ ∑ i ∈ S, x i = s := by
  constructor
  · rintro ⟨hs_lo, hs_hi⟩
    have hden : 0 < ∑ i ∈ S, b i - ∑ i ∈ S, a i := sub_pos.mpr (Finset.sum_lt_sum
      (fun i hi => (hab i hi).le) ⟨hS.choose, hS.choose_spec, hab _ hS.choose_spec⟩)
    let lam : ℝ := (s - ∑ i ∈ S, a i) / (∑ i ∈ S, b i - ∑ i ∈ S, a i)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hs_lo) hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨fun i => (1 - lam) * a i + lam * b i, fun i hi => ?_, ?_⟩
    · have hbi : 0 < b i - a i := sub_pos.mpr (hab i hi)
      exact ⟨by linarith [mul_pos hlam0 hbi], by linarith [mul_pos (sub_pos.mpr hlam1) hbi]⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [div_mul_cancel₀ (s - ∑ i ∈ S, a i) hden.ne']
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Finset.sum_lt_sum (fun i hi => (hx i hi).1.le)
        ⟨hS.choose, hS.choose_spec, (hx _ hS.choose_spec).1⟩,
      Finset.sum_lt_sum (fun i hi => (hx i hi).2.le)
        ⟨hS.choose, hS.choose_spec, (hx _ hS.choose_spec).2⟩⟩

private lemma slice_vec_sum {n : ℕ} (k : Fin n) (y : {i : Fin n // i < k} → ℝ) (t c : ℝ)
    (w : Fin n → ℝ)
    (hw : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), w i =
      c - (∑ i : {i : Fin n // i < k}, y i) - t) :
    ∑ i, (fun i => if hi : i < k then y ⟨i, hi⟩ else if i = k then t else w i) i = c := by
  rw [sum_split_at k]
  have h1 : ∑ i : {i : Fin n // i < k},
      (if hi : i.1 < k then y ⟨i.1, hi⟩ else if i.1 = k then t else w i.1) =
      ∑ i : {i : Fin n // i < k}, y i :=
    Finset.sum_congr rfl (fun i _ => by simp [dite_eq_left i.2])
  have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i),
      (if hi : i < k then y ⟨i, hi⟩ else if i = k then t else w i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), w i := Finset.sum_congr rfl fun i hi => by
    have hki : k < i := (Finset.mem_filter.mp hi).2
    rw [dite_eq_right hki.not_gt, ite_eq_right hki.ne']
  have h2 : (if hi : k < k then y ⟨k, hi⟩ else if k = k then t else w k) = t := by simp
  rw [h1, h2, h3, hw]; linarith

theorem proj_slice_eq_inter {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {c : ℝ} {k : Fin n} {y : {i : Fin n // i < k} → ℝ}
    (hz : ∃ z ∈ boundedSumSet a b c, ∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩) :
    {t : ℝ | ∃ x ∈ boundedSumSet a b c,
        x k = t ∧ ∀ (i : Fin n) (hi : i < k), x i = y ⟨i, hi⟩} =
      Set.Icc (ellBound a b c k y) (upperBound a b c k y) ∩ Set.Icc (a k) (b k) := by
  obtain ⟨z, hzR, hzy⟩ := hz
  let gtSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k < i)
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]; constructor
  · rintro ⟨x, hxR, rfl, hxy⟩
    have hsplit := sum_split_at k x; rw [hxR.1] at hsplit
    have hy' : ∑ i : {i : Fin n // i < k}, x i.1 = ∑ i : {i : Fin n // i < k}, y i :=
      Finset.sum_congr rfl (fun i _ => hxy i.1 i.2)
    have hlo := Finset.sum_le_sum (fun i (_ : i ∈ gtSet) => (hxR.2 i).1)
    have hhi := Finset.sum_le_sum (fun i (_ : i ∈ gtSet) => (hxR.2 i).2)
    exact ⟨⟨by unfold ellBound; change c - (∑ i, y i) - ∑ i ∈ gtSet, b i ≤ x k; linarith,
      by unfold upperBound; change x k ≤ c - (∑ i, y i) - ∑ i ∈ gtSet, a i; linarith⟩, hxR.2 k⟩
  · rintro ⟨⟨ht_lo, ht_hi⟩, htak⟩
    have htarget : c - (∑ i : {i : Fin n // i < k}, y i) - t ∈
        Set.Icc (∑ i ∈ gtSet, a i) (∑ i ∈ gtSet, b i) := by
      unfold ellBound at ht_lo; unfold upperBound at ht_hi; exact ⟨by linarith, by linarith⟩
    obtain ⟨w, hw_mem, hw_sum⟩ := (mem_Icc_sum_iff gtSet a b (fun i _ => hab i) _).mp htarget
    let x : Fin n → ℝ := fun i => if hi : i < k then y ⟨i, hi⟩ else if i = k then t else w i
    refine ⟨x, ⟨slice_vec_sum k y t c w hw_sum, fun i => ?_⟩,
      by simp [x], fun i hi => by simp [x, dite_eq_left hi]⟩
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp only [x, dite_eq_left hi, ← hzy i hi]; exact hzR.2 i
    · simp only [x, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact htak
    · dsimp only [x]; rw [dite_eq_right hi.not_gt, ite_eq_right hi.ne']
      exact hw_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

theorem proj_slice_eq_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {c : ℝ} {k : Fin n} {y : {i : Fin n // i < k} → ℝ}
    (hz : ∃ z ∈ boundedSumSet a b c, ∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩) :
    {t : ℝ | ∃ x ∈ boundedSumSet a b c,
        x k = t ∧ ∀ (i : Fin n) (hi : i < k), x i = y ⟨i, hi⟩} =
      Set.Icc (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k)) := by
  rw [proj_slice_eq_inter hab hz, Set.Icc_inter_Icc]

theorem mem_coordinate_projection_slice {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {c : ℝ} {k : Fin n} {y : {i : Fin n // i < k} → ℝ}
    (hz : ∃ z ∈ boundedSumSet a b c, ∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩) :
    ({t : ℝ | ∃ x ∈ boundedSumSet a b c,
        x k = t ∧ ∀ (i : Fin n) (hi : i < k), x i = y ⟨i, hi⟩} =
      Set.Icc (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k))) ∧
      max (ellBound a b c k y) (a k) ≤ min (upperBound a b c k y) (b k) := by
  have heq := proj_slice_eq_Icc hab hz; refine ⟨heq, ?_⟩
  obtain ⟨z, hzR, hzy⟩ := hz
  have hzk : z k ∈ Set.Icc (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k)) := by
    rw [← heq]; exact ⟨z, hzR, rfl, hzy⟩
  exact hzk.1.trans hzk.2

lemma max_ellBound_eq_ellBound {n : ℕ} {a b : Fin n → ℝ} {c : ℝ} {k : Fin n}
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Icc (a i) (b i))
    (h : a k ≤ c - (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), b i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), b i) :
    max (ellBound a b c k y) (a k) = ellBound a b c k y := by
  have hs : (∑ i : {i : Fin n // i < k}, y i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), b i := by
    rw [← sum_subtype_lt_eq k b]; exact Finset.sum_le_sum (fun i _ => (hy i.1 i.2).2)
  exact max_eq_left (by unfold ellBound; linarith)

lemma max_ellBound_eq_a {n : ℕ} {a b : Fin n → ℝ} {c : ℝ} {k : Fin n}
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Icc (a i) (b i))
    (h : c - (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), a i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), b i ≤ a k) :
    max (ellBound a b c k y) (a k) = a k := by
  have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), a i ≤
      ∑ i : {i : Fin n // i < k}, y i := by
    rw [← sum_subtype_lt_eq k a]; exact Finset.sum_le_sum (fun i _ => (hy i.1 i.2).1)
  exact max_eq_right (by unfold ellBound; linarith)

lemma min_upperBound_eq_upperBound {n : ℕ} {a b : Fin n → ℝ} {c : ℝ} {k : Fin n}
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Icc (a i) (b i))
    (h : c - (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), a i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), a i ≤ b k) :
    min (upperBound a b c k y) (b k) = upperBound a b c k y := by
  have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), a i ≤
      ∑ i : {i : Fin n // i < k}, y i := by
    rw [← sum_subtype_lt_eq k a]; exact Finset.sum_le_sum (fun i _ => (hy i.1 i.2).1)
  exact min_eq_left (by unfold upperBound; linarith)

lemma min_upperBound_eq_b {n : ℕ} {a b : Fin n → ℝ} {c : ℝ} {k : Fin n}
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Icc (a i) (b i))
    (h : b k ≤ c - (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), b i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k < i), a i) :
    min (upperBound a b c k y) (b k) = b k := by
  have hs : (∑ i : {i : Fin n // i < k}, y i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < k), b i := by
    rw [← sum_subtype_lt_eq k b]; exact Finset.sum_le_sum (fun i _ => (hy i.1 i.2).2)
  exact min_eq_right (by unfold upperBound; linarith)

theorem proj_slice_open_eq_inter {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} {k : Fin n} (hgt : (Finset.univ.filter (fun i : Fin n => k < i)).Nonempty)
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Ioo (a i) (b i)) :
    {t : ℝ | ∃ x ∈ boundedSumOpenSet a b c,
        x k = t ∧ ∀ (i : Fin n) (hi : i < k), x i = y ⟨i, hi⟩} =
      Set.Ioo (ellBound a b c k y) (upperBound a b c k y) ∩ Set.Ioo (a k) (b k) := by
  let gtSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k < i)
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo]; constructor
  · rintro ⟨x, hxR, rfl, hxy⟩
    have hsplit := sum_split_at k x; rw [hxR.1] at hsplit
    have hy' : ∑ i : {i : Fin n // i < k}, x i.1 = ∑ i : {i : Fin n // i < k}, y i :=
      Finset.sum_congr rfl (fun i _ => hxy i.1 i.2)
    have hlo := Finset.sum_lt_sum (fun i _ => (hxR.2 i).1.le)
      ⟨hgt.choose, hgt.choose_spec, (hxR.2 hgt.choose).1⟩
    have hhi := Finset.sum_lt_sum (fun i _ => (hxR.2 i).2.le)
      ⟨hgt.choose, hgt.choose_spec, (hxR.2 hgt.choose).2⟩
    exact ⟨⟨by unfold ellBound; change c - (∑ i, y i) - ∑ i ∈ gtSet, b i < x k; linarith,
      by unfold upperBound; change x k < c - (∑ i, y i) - ∑ i ∈ gtSet, a i; linarith⟩, hxR.2 k⟩
  · rintro ⟨⟨ht_lo, ht_hi⟩, htak⟩
    have htarget : c - (∑ i : {i : Fin n // i < k}, y i) - t ∈
        Set.Ioo (∑ i ∈ gtSet, a i) (∑ i ∈ gtSet, b i) := by
      unfold ellBound at ht_lo; unfold upperBound at ht_hi; exact ⟨by linarith, by linarith⟩
    obtain ⟨w, hw_mem, hw_sum⟩ :=
      (mem_Ioo_sum_iff gtSet hgt a b (fun i _ => hab i) _).mp htarget
    let x : Fin n → ℝ := fun i => if hi : i < k then y ⟨i, hi⟩ else if i = k then t else w i
    refine ⟨x, ⟨slice_vec_sum k y t c w hw_sum, fun i => ?_⟩,
      by simp [x], fun i hi => by simp [x, dite_eq_left hi]⟩
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp only [x, dite_eq_left hi]; exact hy i hi
    · simp only [x, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact htak
    · dsimp only [x]; rw [dite_eq_right hi.not_gt, ite_eq_right hi.ne']
      exact hw_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

theorem proj_slice_open_eq_Ioo {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} {k : Fin n} (hgt : (Finset.univ.filter (fun i : Fin n => k < i)).Nonempty)
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Ioo (a i) (b i)) :
    {t : ℝ | ∃ x ∈ boundedSumOpenSet a b c,
        x k = t ∧ ∀ (i : Fin n) (hi : i < k), x i = y ⟨i, hi⟩} =
      Set.Ioo (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k)) := by
  rw [proj_slice_open_eq_inter hab hgt hy, Set.Ioo_inter_Ioo]

theorem ellBound_max_lt_upperBound_min {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {c : ℝ} {k : Fin n} (hgt : ∃ i : Fin n, k < i ∧ a i < b i)
    {y : {i : Fin n // i < k} → ℝ}
    (hz : ∃ z ∈ boundedSumSet a b c, ∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩)
    (hzk : ∀ z ∈ boundedSumSet a b c,
      (∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩) → z k ∈ Set.Ioo (a k) (b k)) :
    max (ellBound a b c k y) (a k) < min (upperBound a b c k y) (b k) := by
  obtain ⟨z, hzR, hzy⟩ := hz; have hzk_open := hzk z hzR hzy; obtain ⟨i₀, hki₀, hi₀lt⟩ := hgt
  let gtSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k < i)
  have hsplit := sum_split_at k z; rw [hzR.1] at hsplit
  have hy' : ∑ i : {i : Fin n // i < k}, z i.1 = ∑ i : {i : Fin n // i < k}, y i :=
    Finset.sum_congr rfl (fun i _ => hzy i.1 i.2)
  have hlo := Finset.sum_le_sum (fun i (_ : i ∈ gtSet) => (hzR.2 i).1)
  have hhi := Finset.sum_le_sum (fun i (_ : i ∈ gtSet) => (hzR.2 i).2)
  have hlt : ∑ i ∈ gtSet, a i < ∑ i ∈ gtSet, b i := Finset.sum_lt_sum (fun i _ => hab i)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki₀⟩, hi₀lt⟩
  have hell_le : ellBound a b c k y ≤ z k := by
    unfold ellBound; change c - (∑ i, y i) - ∑ i ∈ gtSet, b i ≤ z k; linarith
  have hu_ge : z k ≤ upperBound a b c k y := by
    unfold upperBound; change z k ≤ c - (∑ i, y i) - ∑ i ∈ gtSet, a i; linarith
  have hell_lt_u : ellBound a b c k y < upperBound a b c k y := by
    unfold ellBound upperBound
    change c - (∑ i, y i) - ∑ i ∈ gtSet, b i < c - (∑ i, y i) - ∑ i ∈ gtSet, a i; linarith
  exact max_lt (lt_min hell_lt_u (hell_le.trans_lt hzk_open.2))
    (lt_min (hzk_open.1.trans_le hu_ge) (hzk_open.1.trans hzk_open.2))

theorem exists_mem_boundedSumOpenSet_iff {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} {k : Fin n} (hgt : (Finset.univ.filter (fun i : Fin n => k < i)).Nonempty)
    {y : {i : Fin n // i < k} → ℝ}
    (hy : ∀ (i : Fin n) (hi : i < k), y ⟨i, hi⟩ ∈ Set.Ioo (a i) (b i)) :
    (∃ z ∈ boundedSumOpenSet a b c, ∀ (i : Fin n) (hi : i < k), z i = y ⟨i, hi⟩) ↔
      max (ellBound a b c k y) (a k) < min (upperBound a b c k y) (b k) := by
  have hslice := @proj_slice_open_eq_Ioo n a b hab c k hgt y hy; constructor
  · rintro ⟨z, hz, hzy⟩
    have hzk : z k ∈ Set.Ioo (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k)) :=
      by rw [← hslice]; exact ⟨z, hz, rfl, hzy⟩
    exact hzk.1.trans hzk.2
  · intro hlt
    have ht : (max (ellBound a b c k y) (a k) + min (upperBound a b c k y) (b k)) / 2 ∈
        Set.Ioo (max (ellBound a b c k y) (a k)) (min (upperBound a b c k y) (b k)) :=
      ⟨by linarith, by linarith⟩
    rw [← hslice] at ht; obtain ⟨x, hx, _, hxy⟩ := ht; exact ⟨x, hx, hxy⟩

lemma mem_boundedSumOpenSet_log_totalT_iff {m : ℕ} {c : Fin (m + 1) → ℝ}
    (hc : ∀ i, 0 < c i ∧ c i < 1) (ts : Fin m → ℝ) :
    ((∀ j : Fin m, 0 < ts j) ∧
        ∀ i : Fin (m + 1), totalT (n := m + 1) ts i ∈ Set.Ioo (c i) (1 / c i)) ↔
      (∀ j : Fin m, 0 < ts j) ∧
        (fun i => Real.log (totalT (n := m + 1) ts i)) ∈
          boundedSumOpenSet (fun i => Real.log (c i)) (fun i => -Real.log (c i)) 0 := by
  constructor
  · rintro ⟨hts, hmem⟩; refine ⟨hts, ?_, fun i => ?_⟩
    · have hprod := prod_totalT (Nat.succ_pos m) (fun j => (hts j).ne')
      have hpos : ∀ i, totalT (n := m + 1) ts i ≠ 0 :=
        fun i => ((totalT_pos_iff (Nat.succ_pos m) ts).mpr hts i).ne'
      rw [← Real.log_prod (fun i _ => hpos i), hprod, Real.log_one]
    · have ht_pos : 0 < totalT (n := m + 1) ts i := (totalT_pos_iff (Nat.succ_pos m) ts).mpr hts i
      dsimp only; rw [Set.mem_Ioo, Real.log_lt_log_iff (hc i).1 ht_pos, ← Real.log_inv,
        Real.log_lt_log_iff ht_pos (inv_pos.mpr (hc i).1), ← one_div]
      exact hmem i
  · rintro ⟨hts, _, hlog⟩; refine ⟨hts, fun i => ?_⟩
    have ht_pos : 0 < totalT (n := m + 1) ts i := (totalT_pos_iff (Nat.succ_pos m) ts).mpr hts i
    obtain ⟨h1, h2⟩ := hlog i; dsimp only at h1 h2
    rw [Real.log_lt_log_iff (hc i).1 ht_pos] at h1
    rw [← Real.log_inv, Real.log_lt_log_iff ht_pos (inv_pos.mpr (hc i).1), ← one_div] at h2
    exact ⟨h1, h2⟩

end CoordinateProjection

end

end Papers.arxiv_2409_06068
