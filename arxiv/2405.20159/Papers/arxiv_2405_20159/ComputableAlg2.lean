module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ComputableMTToM

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Algorithm 2 Dynamic-Programming Discrepancy Table (`ExecM`)

This module implements computable `ExecM`-instrumented lookup, curve-multiplication, and
dynamic-programming subroutines (`execAlg2Table`, `execAlg2Discrepancy`) in `CompSlope R`
and proves exact equivalence to `slopeAlg2Table` / `slopeAlg2Discrepancy` alongside intrinsic
`O((P + 1)^3 (Q + 1)^3)` operation and `O((P + 1)^2 (Q + 1)^2)` space bounds.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

section Helpers

variable {R : Type*} [CommRing R]

lemma halfPlane_toHalfPlane_of_isHalfPlane {a b : ℤ} (h : IsHalfPlane a b) :
    (HalfPlane.toHalfPlane a b).p = a ∧ (HalfPlane.toHalfPlane a b).q = b := by
  have hpq := (HalfPlane.toHalfPlane a b).hpq
  rcases (isHalfPlane_iff a b).mp h with ha | ⟨ha, hb⟩ <;>
    rcases (isHalfPlane_iff _ _).mp hpq with htp | ⟨htp, htq⟩ <;>
    rcases halfPlane_toHalfPlane_cases_cc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by omega, by omega⟩

lemma halfPlane_twPow_inj (k : ℤ) :
    Function.Injective (fun s : HalfPlane ↦ HalfPlane.toHalfPlane s.p (s.q + k * s.p)) := by
  intro s₁ s₂ h
  have hs₁ : IsHalfPlane s₁.p (s₁.q + k * s₁.p) := by
    rw [isHalfPlane_iff]
    rcases (isHalfPlane_iff s₁.p s₁.q).mp s₁.hpq with hp | ⟨hp, hq⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp, by rw [hp, mul_zero, add_zero]; exact hq⟩
  have hs₂ : IsHalfPlane s₂.p (s₂.q + k * s₂.p) := by
    rw [isHalfPlane_iff]
    rcases (isHalfPlane_iff s₂.p s₂.q).mp s₂.hpq with hp | ⟨hp, hq⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp, by rw [hp, mul_zero, add_zero]; exact hq⟩
  obtain ⟨hp₁, hq₁⟩ := halfPlane_toHalfPlane_of_isHalfPlane hs₁
  obtain ⟨hp₂, hq₂⟩ := halfPlane_toHalfPlane_of_isHalfPlane hs₂
  have hp_eq : s₁.p = s₂.p := hp₁.symm.trans ((congrArg HalfPlane.p h).trans hp₂)
  have hq_eq : s₁.q + k * s₁.p = s₂.q + k * s₂.p :=
    hq₁.symm.trans ((congrArg HalfPlane.q h).trans hq₂)
  exact HalfPlane.ext hp_eq (by rw [hp_eq] at hq_eq; omega)

lemma halfPlane_rev_invol (s : HalfPlane) :
    HalfPlane.toHalfPlane (HalfPlane.toHalfPlane s.q s.p).q
      (HalfPlane.toHalfPlane s.q s.p).p = s := by
  rcases halfPlane_toHalfPlane_cases_cc s.q s.p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    obtain ⟨hp, hq⟩ := halfPlane_toHalfPlane_of_isHalfPlane s.hpq
    exact HalfPlane.ext hp hq
  · rw [h1, h2, HalfPlane.toHalfPlane_neg]
    obtain ⟨hp, hq⟩ := halfPlane_toHalfPlane_of_isHalfPlane s.hpq
    exact HalfPlane.ext hp hq

lemma halfPlane_rev_inj :
    Function.Injective (fun s : HalfPlane ↦ HalfPlane.toHalfPlane s.q s.p) := by
  intro s₁ s₂ h
  have h1 := congrArg (fun t : HalfPlane ↦ HalfPlane.toHalfPlane t.q t.p) h
  simpa [halfPlane_rev_invol] using h1

lemma halfPlane_opp_invol (s : HalfPlane) :
    HalfPlane.toHalfPlane (HalfPlane.toHalfPlane s.p (s.p - s.q)).p
      ((HalfPlane.toHalfPlane s.p (s.p - s.q)).p -
        (HalfPlane.toHalfPlane s.p (s.p - s.q)).q) = s := by
  rcases halfPlane_toHalfPlane_cases_cc s.p (s.p - s.q) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, show s.p - (s.p - s.q) = s.q by ring]
    obtain ⟨hp, hq⟩ := halfPlane_toHalfPlane_of_isHalfPlane s.hpq
    exact HalfPlane.ext hp hq
  · rw [h1, h2, show -s.p - -(s.p - s.q) = -s.q by ring, HalfPlane.toHalfPlane_neg]
    obtain ⟨hp, hq⟩ := halfPlane_toHalfPlane_of_isHalfPlane s.hpq
    exact HalfPlane.ext hp hq

lemma halfPlane_opp_inj :
    Function.Injective (fun s : HalfPlane ↦ HalfPlane.toHalfPlane s.p (s.p - s.q)) := by
  intro s₁ s₂ h
  have h1 := congrArg (fun t : HalfPlane ↦ HalfPlane.toHalfPlane t.p (t.p - t.q)) h
  simpa [halfPlane_opp_invol] using h1

lemma halfPlane_sl2_invol (γ : SL(2, ℤ)) (s : HalfPlane) :
    actHalfPlane γ⁻¹ (actHalfPlane γ s) = s := by
  have hmul : (γ⁻¹ : SL(2, ℤ)) * γ = 1 := inv_mul_cancel γ
  have hmat : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hmul, Matrix.SpecialLinearGroup.coe_one]
  have hvec (a b : ℤ) :
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * a) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * b)) +
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * a) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * b)) =
        a ∧
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * a) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * b)) +
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * a) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * b)) =
        b := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmat
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hmat
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmat
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hmat
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero] at h00 h01 h10 h11
    constructor
    · linear_combination a * h00 + b * h01
    · linear_combination a * h10 + b * h11
  rw [actHalfPlane_def, actHalfPlane_def]
  set p1 := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * s.p +
    (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s.q
  set q1 := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * s.p +
    (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s.q
  obtain ⟨hp, hq⟩ := halfPlane_toHalfPlane_of_isHalfPlane s.hpq
  rcases halfPlane_toHalfPlane_cases_cc p1 q1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, (hvec s.p s.q).1, (hvec s.p s.q).2]
    exact HalfPlane.ext hp hq
  · rw [h1, h2, mul_neg, mul_neg, mul_neg, mul_neg, ← neg_add, ← neg_add,
      (hvec s.p s.q).1, (hvec s.p s.q).2, HalfPlane.toHalfPlane_neg]
    exact HalfPlane.ext hp hq

lemma halfPlane_sl2_inj (γ : SL(2, ℤ)) : Function.Injective (actHalfPlane γ) := by
  intro s₁ s₂ h
  have h1 := congrArg (actHalfPlane γ⁻¹) h
  simpa [halfPlane_sl2_invol] using h1

/-- Normalized, duplicate-free box-bounded slope representation invariant. -/
def CompSlopeClean (P Q : ℕ) (c : CompSlope R) : Prop :=
  (c.map Prod.fst).Nodup ∧
    ∀ x ∈ c, inSlopeBox P Q x.1 = true ∧
      compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1

lemma compSlopeClean_nil (P Q : ℕ) : CompSlopeClean (R := R) P Q [] :=
  ⟨List.nodup_nil, fun _ hx ↦ by simp at hx⟩

lemma compSlopeClean_unit [DecidableEq R] (P Q : ℕ) :
    CompSlopeClean (R := R) P Q (if (1 : R) = 0 then [] else [(HalfPlane.zero, [1])]) := by
  split_ifs with h1
  · exact compSlopeClean_nil P Q
  · refine ⟨by simp, fun x hx ↦ ?_⟩
    rw [List.mem_singleton] at hx; subst hx
    refine ⟨by simp [inSlopeBox_iff], ?_, by simp⟩
    intro h0
    have hcoeff : (1 : R) = 0 := by
      simpa using congrArg (fun p : R[X] ↦ p.coeff 0) h0
    exact h1 hcoeff

lemma compSlopeClean_mono {P₁ Q₁ P₂ Q₂ : ℕ} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂)
    {c : CompSlope R} (hc : CompSlopeClean P₁ Q₁ c) :
    CompSlopeClean P₂ Q₂ c := by
  refine ⟨hc.1, fun x hx ↦ ?_⟩
  obtain ⟨hbox, hne, hlen⟩ := hc.2 x hx
  rw [inSlopeBox_iff] at hbox ⊢
  exact ⟨⟨hbox.1, by omega, by omega, by omega⟩, hne, hlen⟩

lemma compSlopeClean_dedup [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    CompSlopeClean P Q (dedupSlopeBox P Q c).1 :=
  ⟨dedupSlopeBox_nodup_fst hc, fun x hx ↦ ⟨(dedupSlopeBox_mem_box hc x hx).1,
    (dedupSlopeBox_poly_spec hc x hx).1, (dedupSlopeBox_poly_spec hc x hx).2⟩⟩

lemma compSlope_mem_support_of_nodup {c : CompSlope R} (hnd : (c.map Prod.fst).Nodup)
    (hne : ∀ x ∈ c, compPolyToPoly x.2 ≠ 0) {x : HalfPlane × List R} (hx : x ∈ c) :
    x.1 ∈ (compSlopeToCoords c).support := by
  rw [Finsupp.mem_support_iff, compSlopeToCoords_apply_of_nodup hnd hx]
  exact hne x hx

lemma compSlopeClean_mem_support {P Q : ℕ} {c : CompSlope R}
    (hc : CompSlopeClean P Q c) {x : HalfPlane × List R} (hx : x ∈ c) :
    x.1 ∈ (compSlopeToCoords c).support :=
  compSlope_mem_support_of_nodup hc.1 (fun y hy ↦ (hc.2 y hy).2.1) hx

lemma compSlopeClean_boundedSlopeCoords {P Q P' Q' : ℕ} {c : CompSlope R}
    (hc : CompSlopeClean P Q c) (hbd : BoundedSlopeCoords P' Q' (compSlopeToCoords c)) :
    ∀ x ∈ c, inSlopeBox P' Q' x.1 = true ∧ x.2.length ≤ min P' Q' / 2 + 1 := by
  intro x hx
  have hmem : x.1 ∈ (compSlopeToCoords c).support :=
    compSlope_mem_support_of_nodup hc.1 (fun y hy ↦ (hc.2 y hy).2.1) hx
  have hbd' := (boundedSlopeCoords_def P' Q' (compSlopeToCoords c)).mp hbd
  have hne : compPolyToPoly x.2 ≠ 0 := (hc.2 x hx).2.1
  have hdeg_mem : (compPolyToPoly x.2).natDegree ∈ ((compSlopeToCoords c) x.1).support := by
    rw [compSlopeToCoords_apply_of_nodup hc.1 hx, Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  obtain ⟨hP', hQ'⟩ := hbd' x.1 hmem _ hdeg_mem
  have hp0 : 0 ≤ x.1.p := by
    rcases (isHalfPlane_iff x.1.p x.1.q).mp x.1.hpq with hp | ⟨hp, _⟩ <;> omega
  refine ⟨?_, ?_⟩
  · rw [inSlopeBox_iff]; exact ⟨hp0, by omega, by omega, by omega⟩
  · have hlen := (hc.2 x hx).2.2; omega

lemma compSlopeClean_length_le {P Q : ℕ} {c : CompSlope R} (hc : CompSlopeClean P Q c) :
    c.length ≤ (P + 1) * (2 * Q + 1) := by
  have hcard : c.length = (c.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.1, List.length_map]
  set f : HalfPlane → ℕ × ℕ := fun s ↦ (s.p.toNat, (s.q + (Q : ℤ)).toNat)
  have hinj : Set.InjOn f ((c.map Prod.fst).toFinset : Set HalfPlane) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hs₁ hs₂
    obtain ⟨x₁, hx₁, rfl⟩ := hs₁
    obtain ⟨x₂, hx₂, rfl⟩ := hs₂
    have hb₁ := (inSlopeBox_iff P Q x₁.1).mp (hc.2 x₁ hx₁).1
    have hb₂ := (inSlopeBox_iff P Q x₂.1).mp (hc.2 x₂ hx₂).1
    have hp : (f x₁.1).1 = (f x₂.1).1 := congrArg Prod.fst heq
    have hq : (f x₁.1).2 = (f x₂.1).2 := congrArg Prod.snd heq
    dsimp [f] at hp hq
    exact HalfPlane.ext (by omega) (by omega)
  have himg : ((c.map Prod.fst).toFinset).image f ⊆
      Finset.range (P + 1) ×ˢ Finset.range (2 * Q + 1) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have hb := (inSlopeBox_iff P Q x.1).mp (hc.2 x hx).1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp [f]; omega
  calc c.length
      = (c.map Prod.fst).toFinset.card := hcard
    _ = (((c.map Prod.fst).toFinset).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (P + 1) ×ˢ Finset.range (2 * Q + 1)).card := Finset.card_le_card himg
    _ = (P + 1) * (2 * Q + 1) := by simp

lemma compSlopeTwPow_map_nodup (k : ℤ) {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup) (hne : ∀ x ∈ c, compPolyToPoly x.2 ≠ 0) :
    ((compSlopeTwPow k c).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compSlopeTwPow k c).1, compPolyToPoly x.2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [compSlopeTwPow_fst]; exact hnd.map (halfPlane_twPow_inj k)
  · intro x hx; obtain ⟨y, hy, rfl⟩ := compSlopeTwPow_mem k hx; exact hne y hy

lemma compSlopeRev_map_nodup {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup) (hne : ∀ x ∈ c, compPolyToPoly x.2 ≠ 0) :
    ((compSlopeRev c).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compSlopeRev c).1, compPolyToPoly x.2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [compSlopeRev_fst]; exact hnd.map halfPlane_rev_inj
  · intro x hx; obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx; exact hne y hy

lemma compSlopeSL2_map_nodup (γ : SL(2, ℤ)) {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup) (hne : ∀ x ∈ c, compPolyToPoly x.2 ≠ 0) :
    ((compSlopeSL2 γ c).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compSlopeSL2 γ c).1, compPolyToPoly x.2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [compSlopeSL2_fst]; exact hnd.map (halfPlane_sl2_inj γ)
  · intro x hx; obtain ⟨y, hy, rfl⟩ := compSlopeSL2_mem γ hx; exact hne y hy

lemma compSlopeTwPow_clean {P Q P' Q' : ℕ} (k : ℤ) {c : CompSlope R}
    (hc : CompSlopeClean P Q c)
    (hbd : BoundedSlopeCoords P' Q' (compSlopeToCoords (compSlopeTwPow k c).1)) :
    CompSlopeClean P' Q' (compSlopeTwPow k c).1 := by
  obtain ⟨hnd, hne⟩ := compSlopeTwPow_map_nodup k hc.1 (fun y hy ↦ (hc.2 y hy).2.1)
  refine ⟨hnd, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := compSlopeTwPow_mem k hx
  have hmem : HalfPlane.toHalfPlane y.1.p (y.1.q + k * y.1.p) ∈
      (compSlopeToCoords (compSlopeTwPow k c).1).support :=
    compSlope_mem_support_of_nodup hnd hne hx
  have hbd' := (boundedSlopeCoords_def P' Q' _).mp hbd
  have hne_y : compPolyToPoly y.2 ≠ 0 := (hc.2 y hy).2.1
  have hdeg_mem : (compPolyToPoly y.2).natDegree ∈
      ((compSlopeToCoords (compSlopeTwPow k c).1)
        (HalfPlane.toHalfPlane y.1.p (y.1.q + k * y.1.p))).support := by
    rw [compSlopeToCoords_apply_of_nodup hnd hx, Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne_y
  obtain ⟨hP', hQ'⟩ := hbd' _ hmem _ hdeg_mem
  have hp0 : 0 ≤ (HalfPlane.toHalfPlane y.1.p (y.1.q + k * y.1.p)).p := by
    rcases (isHalfPlane_iff _ _).mp
      (HalfPlane.toHalfPlane y.1.p (y.1.q + k * y.1.p)).hpq with hp | ⟨hp, _⟩ <;> omega
  refine ⟨?_, hne_y, (hc.2 y hy).2.2⟩
  rw [inSlopeBox_iff]; dsimp only at hP' hQ' ⊢; exact ⟨hp0, by omega, by omega, by omega⟩

lemma compSlopeRev_clean {P Q P' Q' : ℕ} {c : CompSlope R}
    (hc : CompSlopeClean P Q c)
    (hbd : BoundedSlopeCoords P' Q' (compSlopeToCoords (compSlopeRev c).1)) :
    CompSlopeClean P' Q' (compSlopeRev c).1 := by
  obtain ⟨hnd, hne⟩ := compSlopeRev_map_nodup hc.1 (fun y hy ↦ (hc.2 y hy).2.1)
  refine ⟨hnd, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx
  have hmem : HalfPlane.toHalfPlane y.1.q y.1.p ∈
      (compSlopeToCoords (compSlopeRev c).1).support :=
    compSlope_mem_support_of_nodup hnd hne hx
  have hbd' := (boundedSlopeCoords_def P' Q' _).mp hbd
  have hne_y : compPolyToPoly y.2 ≠ 0 := (hc.2 y hy).2.1
  have hdeg_mem : (compPolyToPoly y.2).natDegree ∈
      ((compSlopeToCoords (compSlopeRev c).1) (HalfPlane.toHalfPlane y.1.q y.1.p)).support := by
    rw [compSlopeToCoords_apply_of_nodup hnd hx, Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne_y
  obtain ⟨hP', hQ'⟩ := hbd' _ hmem _ hdeg_mem
  have hp0 : 0 ≤ (HalfPlane.toHalfPlane y.1.q y.1.p).p := by
    rcases (isHalfPlane_iff _ _).mp (HalfPlane.toHalfPlane y.1.q y.1.p).hpq with
      hp | ⟨hp, _⟩ <;> omega
  refine ⟨?_, hne_y, (hc.2 y hy).2.2⟩
  rw [inSlopeBox_iff]; dsimp only at hP' hQ' ⊢; exact ⟨hp0, by omega, by omega, by omega⟩

lemma compSlopeToCoords_opp_uncond [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    compSlopeToCoords (compSlopeOpp σ c).1 = slopeOpp σ (compSlopeToCoords c) :=
  compSlopeToCoords_opp (A := (1 : Rˣ)) (by simp) c

lemma compSlopeToCoords_refl_uncond [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    compSlopeToCoords (compSlopeRefl σ c).1 = slopeRefl σ (compSlopeToCoords c) :=
  compSlopeToCoords_refl (A := (1 : Rˣ)) (by simp) c

lemma compSlopeOfCurve_inBox [DecidableEq R] {P Q : ℕ} {a b : ℤ}
    (ha : a.natAbs ≤ P) (hb : b.natAbs ≤ Q) :
    ∀ x ∈ compSlopeOfCurve (R := R) a b, inSlopeBox P Q x.1 = true := by
  intro x hx
  rw [compSlopeOfCurve_mem a b hx, inSlopeBox_iff]
  have hp0 : 0 ≤ (HalfPlane.toHalfPlane a b).p := by
    rcases (isHalfPlane_iff _ _).mp (HalfPlane.toHalfPlane a b).hpq with hp | ⟨hp, _⟩ <;> omega
  rcases halfPlane_toHalfPlane_cases_cc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨hp0, by omega, by omega, by omega⟩
  · refine ⟨hp0, by omega, by omega, by omega⟩

end Helpers

/-! ### 1. Polynomial Scaling, Slope Sum, and Computable Table Lookups -/

section LookupsAndMul

variable {R : Type*} [CommRing R]

/-- Multiply every term in `c : CompSlope R` by polynomial `p : List R` (treating `R[η]`
arithmetic as unit cost per active slope term, matching Wang--Wong's $O(D^6)$ model). -/
def compPolySmulSlope [DecidableEq R] (p : List R) (c : CompSlope R) : ExecM (CompSlope R) := do
  let p' := compPolyTrim p
  if p'.isEmpty then
    tickOps 1
    pure []
  else
    tickOps (c.length + 1)
    pure (c.map fun x ↦ (x.1, compPolyMul p' x.2))

theorem compSlopeToCoords_polySmulSlope [DecidableEq R] (p : List R) (c : CompSlope R) :
    compSlopeToCoords (compPolySmulSlope p c).1 = compPolyToPoly p • compSlopeToCoords c := by
  rw [compPolySmulSlope]
  split_ifs with hp
  · have hp0 : compPolyToPoly p = 0 := (compPolyTrim_nil_iff p).mp (List.isEmpty_iff.mp hp)
    rw [execBind_fst, execPure_fst, compSlopeToCoords_nil, hp0, zero_smul]
  · rw [execBind_fst, execPure_fst]
    induction c with
    | nil => simp
    | cons x c ih =>
      simp only [List.map_cons, compSlopeToCoords_cons, ih, smul_add,
        Finsupp.smul_single, smul_eq_mul, compPolyToPoly_mul, compPolyToPoly_trim]

theorem compPolySmulSlope_length_le [DecidableEq R] (p : List R) (c : CompSlope R) :
    (compPolySmulSlope p c).1.length ≤ c.length := by
  rw [compPolySmulSlope]
  split_ifs <;> simp only [execBind_fst, execPure_fst, List.length_nil, List.length_map,
    Nat.zero_le, le_refl]

theorem compPolySmulSlope_ops_le [DecidableEq R] (p : List R) (c : CompSlope R) :
    (compPolySmulSlope p c).2.ops ≤ c.length + 1 := by
  rw [compPolySmulSlope]
  split_ifs <;> simp only [execBind_ops, tickOps_ops, execPure_ops, add_zero] <;> omega

theorem compPolySmulSlope_space [DecidableEq R] (p : List R) (c : CompSlope R) :
    (compPolySmulSlope p c).2.space = 0 := by
  rw [compPolySmulSlope]
  split_ifs <;> simp only [execBind_space, tickOps_space, execPure_space, add_zero]

theorem compPolySmulSlope_mem [DecidableEq R] (p : List R) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compPolySmulSlope p c).1) :
    ∃ y ∈ c, x.1 = y.1 := by
  rw [compPolySmulSlope] at hx
  split_ifs at hx
  · rw [execBind_fst, execPure_fst] at hx; simp at hx
  · rw [execBind_fst, execPure_fst, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

/-- Iterate over `(s, p) ∈ c` and accumulate `p • (f s)` in `CompSlope R`. -/
def compSlopeSumScaled [DecidableEq R] (c : CompSlope R) (f : HalfPlane → ExecM (CompSlope R)) :
    ExecM (CompSlope R) :=
  match c with
  | [] => pure []
  | x :: xs => do
    let body ← f x.1
    let term ← compPolySmulSlope x.2 body
    let rest ← compSlopeSumScaled xs f
    pure (term ++ rest)

theorem compSlopeToCoords_sumScaled [DecidableEq R] (c : CompSlope R)
    (f : HalfPlane → ExecM (CompSlope R)) :
    compSlopeToCoords (compSlopeSumScaled c f).1 =
      (compSlopeToCoords c).sum fun s p ↦ p • compSlopeToCoords (f s).1 := by
  induction c with
  | nil => rw [compSlopeSumScaled, execPure_fst, compSlopeToCoords_nil, Finsupp.sum_zero_index]
  | cons x xs ih =>
    rw [compSlopeSumScaled]
    simp only [execBind_fst, execPure_fst]
    rw [compSlopeToCoords_append, compSlopeToCoords_polySmulSlope, ih, compSlopeToCoords_cons]
    symm
    rw [Finsupp.sum_add_index (f := Finsupp.single x.1 (compPolyToPoly x.2))
      (g := compSlopeToCoords xs) (h := fun s p ↦ p • compSlopeToCoords (f s).1)
      (fun _ _ ↦ zero_smul (R[X]) _) (fun _ _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_single_index (by simp)]

private lemma evalSlope_X_smul (A : Rˣ) (u : SlopeCoords R) :
    evalSlope (R := R) A ((Polynomial.X : R[X]) • u) =
      PuncturedTorusSkein.eta A * evalSlope A u := by
  rw [← evalMT_slopeToMTCoords, ← evalMT_slopeToMTCoords, ← evalMT_coordMulEta]
  congr 1
  ext ⟨k, s⟩
  rw [slopeToMTCoords_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, coordMulEta_def]
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero]
    have hnot : (0, s) ∉ Set.range (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2)) := by
      rintro ⟨idx, h⟩; exact Nat.succ_ne_zero idx.1 (congr_arg Prod.fst h)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
  · have hinj : Function.Injective (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    rw [Polynomial.coeff_X_mul,
      Finsupp.mapDomain_apply_of_injective hinj (slopeToMTCoords u) (k, s),
      slopeToMTCoords_apply]

private lemma evalSlope_compPolySmulSlope [DecidableEq R] (A : Rˣ) (p : List R)
    (d : CompSlope R) :
    evalSlope (R := R) A (compSlopeToCoords (compPolySmulSlope p d).1) =
      Polynomial.aeval (PuncturedTorusSkein.eta A) (compPolyToPoly p) *
        evalSlope A (compSlopeToCoords d) := by
  rw [compSlopeToCoords_polySmulSlope]
  induction p generalizing d with
  | nil => simp
  | cons a as ih =>
    rw [compPolyToPoly_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      add_smul, evalSlope_add, evalSlope_C_smul, mul_smul, evalSlope_X_smul A, ih]
    simp only [Algebra.smul_def, add_mul, mul_assoc]

theorem compSlopeSumScaled_props [DecidableEq R] (c : CompSlope R)
    (f : HalfPlane → ExecM (CompSlope R)) (L O : ℕ)
    (hf : ∀ x ∈ c, (f x.1).1.length ≤ L ∧ (f x.1).2.ops ≤ O ∧ (f x.1).2.space = 0) :
    (compSlopeSumScaled c f).1.length ≤ c.length * L ∧
      (compSlopeSumScaled c f).2.ops ≤ c.length * (O + L + 1) ∧
      (compSlopeSumScaled c f).2.space = 0 ∧
      ∀ y ∈ (compSlopeSumScaled c f).1, ∃ x ∈ c, ∃ z ∈ (f x.1).1, y.1 = z.1 := by
  induction c with
  | nil =>
    rw [compSlopeSumScaled]
    simp
  | cons x xs ih =>
    obtain ⟨hL, hO, _⟩ := hf x (by simp)
    obtain ⟨ihL, ihO, ihS, ihM⟩ := ih (fun y hy ↦ hf y (by simp [hy]))
    rw [compSlopeSumScaled]
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
      execPure_space, add_zero, List.length_append, List.length_cons]
    have hsmul_len : (compPolySmulSlope x.2 (f x.1).1).1.length ≤ L :=
      (compPolySmulSlope_length_le _ _).trans hL
    have hsmul_ops : (compPolySmulSlope x.2 (f x.1).1).2.ops ≤ L + 1 :=
      (compPolySmulSlope_ops_le _ _).trans (by omega)
    have hsmul_sp : (compPolySmulSlope x.2 (f x.1).1).2.space = 0 := compPolySmulSlope_space _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (compPolySmulSlope x.2 (f x.1).1).1.length + (compSlopeSumScaled xs f).1.length
          ≤ L + xs.length * L := Nat.add_le_add hsmul_len ihL
        _ = (xs.length + 1) * L := by ring
    · calc (f x.1).2.ops + ((compPolySmulSlope x.2 (f x.1).1).2.ops +
            (compSlopeSumScaled xs f).2.ops)
          ≤ O + ((L + 1) + xs.length * (O + L + 1)) :=
            Nat.add_le_add hO (Nat.add_le_add hsmul_ops ihO)
        _ = (xs.length + 1) * (O + L + 1) := by ring
    · omega
    · intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy1 | hy2
      · obtain ⟨z, hz, hyz⟩ := compPolySmulSlope_mem x.2 hy1
        exact ⟨x, by simp, z, hz, hyz⟩
      · obtain ⟨x', hx', z, hz, hyz⟩ := ihM y hy2
        exact ⟨x', by simp [hx'], z, hz, hyz⟩

/-- Safe 2D table cell lookup into an `Array (Array (CompSlope R))`. -/
def getAlg2Cell (rows : Array (Array (CompSlope R))) (c m : ℕ) : CompSlope R :=
  if hc : c < rows.size then
    let row := rows[c]'hc
    if hm : m < row.size then row[m]'hm else []
  else []

/-- Unit constant slope term `[(HalfPlane.zero, [1])]` (or `[]` in the trivial ring). -/
def compUnitSlope [DecidableEq R] : CompSlope R :=
  if (1 : R) = 0 then [] else [(HalfPlane.zero, [1])]

theorem compSlopeToCoords_unitSlope [DecidableEq R] :
    compSlopeToCoords (compUnitSlope (R := R)) =
      Finsupp.single HalfPlane.zero (Polynomial.C (1 : R)) := by
  rw [compUnitSlope]
  split_ifs with h1
  · simp [h1]
  · simp

theorem compUnitSlope_length_le [DecidableEq R] : (compUnitSlope (R := R)).length ≤ 1 := by
  rw [compUnitSlope]; split_ifs <;> simp

theorem compUnitSlope_clean [DecidableEq R] (P Q : ℕ) :
    CompSlopeClean P Q (compUnitSlope (R := R)) := by
  rw [compUnitSlope]; exact compSlopeClean_unit P Q

theorem compUnitSlope_inBox [DecidableEq R] (P Q : ℕ) :
    ∀ x ∈ compUnitSlope (R := R), inSlopeBox P Q x.1 = true :=
  fun x hx ↦ ((compUnitSlope_clean P Q).2 x hx).1

lemma discrepancy_eq_zero_of_le_one_left {A : Rˣ} {p : ℕ} (hp : p ≤ 1) {q s : ℤ} :
    discrepancy (R := R) A p q 0 s = 0 := by
  rcases p with _ | _ | p
  · exact discrepancy_zero_left A q s
  · exact discrepancy_one_left A q s
  · omega

lemma discrepancy_2_p_eq_zero {A : Rˣ} {q : ℤ} (hq : q % 2 = 0) :
    discrepancy (R := R) A 2 q 0 1 = 0 := by
  rw [discrepancy_2_q_0_1, ite_eq_left (Int.even_iff.mpr hq)]

lemma discrepancy_2_p_eq_one {A : Rˣ} {q : ℤ} (hq : q % 2 ≠ 0) :
    discrepancy (R := R) A 2 q 0 1 = 1 := by
  rw [discrepancy_2_q_0_1, ite_eq_right (mt Int.even_iff.mp hq)]

/-- Computable lookup of $D(p, q; 0, 1)$ from a DP table `rows : Array (Array (CompSlope R))`. -/
def compLookupD01FromRows [DecidableEq R] (rows : Array (Array (CompSlope R)))
    (p : ℕ) (q : ℤ) : ExecM (CompSlope R) :=
  if p ≤ 1 then pure []
  else if p = 2 then
    if q % 2 = 0 then pure [] else pure compUnitSlope
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then pure [] else compSlopeTwPow (q / (p : ℤ)) (getAlg2Cell rows c p)

theorem evalSlope_compLookupD01FromRows [DecidableEq R] {A : Rˣ}
    {rows : Array (Array (CompSlope R))} {p : ℕ} {q : ℤ}
    (hrow : 3 ≤ p → (q % (p : ℤ)).toNat ≠ 0 →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows (q % (p : ℤ)).toNat p)) =
        discrepancy A p (q % (p : ℤ)) 0 1) :
    evalSlope A (compSlopeToCoords (compLookupD01FromRows rows p q).1) =
      discrepancy A p q 0 1 := by
  rw [compLookupD01FromRows]
  dsimp only
  split_ifs with h1 h2 h2m hc
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero]
    exact (discrepancy_eq_zero_of_le_one_left h1).symm
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero, h2]
    exact (discrepancy_2_p_eq_zero h2m).symm
  · rw [execPure_fst, compSlopeToCoords_unitSlope, evalSlope_single_C, mtBasisElem_zero_slope,
      pow_zero, one_smul, h2]
    exact (discrepancy_2_p_eq_one h2m).symm
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero]
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have hmod : q % (p : ℤ) = 0 := by
      have hnn := Int.emod_nonneg q hp0
      omega
    have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
      have := Int.mul_ediv_add_emod q (p : ℤ); linarith
    have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
    rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw; exact htw
  · rw [compSlopeToCoords_twPow, evalSlope_slopeTwPow, hrow (by omega) hc,
      tw_zpow_discrepancy_s, mul_comm (q / (p : ℤ)) (p : ℤ), Int.mul_ediv_add_emod]

theorem compLookupD01FromRows_props [DecidableEq R]
    (rows : Array (Array (CompSlope R))) (p : ℕ) (q : ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hcell : 3 ≤ p → (q % (p : ℤ)).toNat ≠ 0 →
      (getAlg2Cell rows (q % (p : ℤ)).toNat p).length ≤ B) :
    (compLookupD01FromRows rows p q).1.length ≤ B ∧
      (compLookupD01FromRows rows p q).2.ops ≤ B + 1 ∧
      (compLookupD01FromRows rows p q).2.space = 0 := by
  rw [compLookupD01FromRows]
  dsimp only
  split_ifs with h1 h2 h2m hc
  · simp
  · simp
  · exact ⟨compUnitSlope_length_le.trans hB, by simp, rfl⟩
  · simp
  · have hlen := hcell (by omega) hc
    rw [compSlopeTwPow_length, compSlopeTwPow_ops, compSlopeTwPow_space]
    exact ⟨hlen, by omega, rfl⟩

/-- Computable lookup of $D(1, 0; p, q)$ from `rows`. -/
def compLookupD10FromRows [DecidableEq R] (rows : Array (Array (CompSlope R)))
    (p q : ℤ) : ExecM (CompSlope R) := do
  let base ←
    if 0 ≤ q then compLookupD01FromRows rows q.natAbs p
    else compLookupD01FromRows rows q.natAbs (-p)
  compSlopeRev base

theorem evalSlope_compLookupD10FromRows [DecidableEq R] {A : Rˣ}
    {rows : Array (Array (CompSlope R))} {p q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c < q.natAbs →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c q.natAbs)) =
        discrepancy A q.natAbs c 0 1) :
    evalSlope A (compSlopeToCoords (compLookupD10FromRows rows p q).1) =
      discrepancy A 1 0 p q := by
  rw [compLookupD10FromRows]
  split_ifs with hq
  · rw [execBind_fst, compSlopeToCoords_rev, evalSlope_slopeRev]
    have hev : evalSlope A (compSlopeToCoords (compLookupD01FromRows rows q.natAbs p).1) =
        discrepancy A q.natAbs p 0 1 := by
      apply evalSlope_compLookupD01FromRows
      intro h3 hc0
      have hnn := Int.emod_nonneg p (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      rw [← Int.toNat_of_nonneg hnn]
      exact hrow _ (by omega) (by omega)
    rw [hev, Int.natAbs_of_nonneg hq, discrepancy_1_0_p_q_eq_rev]
  · rw [execBind_fst, compSlopeToCoords_rev, evalSlope_slopeRev]
    have hev : evalSlope A (compSlopeToCoords (compLookupD01FromRows rows q.natAbs (-p)).1) =
        discrepancy A q.natAbs (-p) 0 1 := by
      apply evalSlope_compLookupD01FromRows
      intro h3 hc0
      have hnn := Int.emod_nonneg (-p) (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (-p) (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      rw [← Int.toNat_of_nonneg hnn]
      exact hrow _ (by omega) (by omega)
    rw [hev, show (q.natAbs : ℤ) = -q by omega, discrepancy_neg_left,
      discrepancy_1_0_p_q_eq_rev]

theorem compLookupD10FromRows_props [DecidableEq R]
    (rows : Array (Array (CompSlope R))) (p q : ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hrows : ∀ c m, 1 ≤ c → c < q.natAbs → m = q.natAbs →
      (getAlg2Cell rows c m).length ≤ B) :
    (compLookupD10FromRows rows p q).1.length ≤ B ∧
      (compLookupD10FromRows rows p q).2.ops ≤ 2 * B + 2 ∧
      (compLookupD10FromRows rows p q).2.space = 0 := by
  rw [compLookupD10FromRows]
  split_ifs with hq
  · simp only [execBind_fst, execBind_ops, execBind_space, compSlopeRev_length, compSlopeRev_ops,
      compSlopeRev_space]
    have hb := compLookupD01FromRows_props rows q.natAbs p B hB (fun h3 hc ↦ by
      have hlt := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have hnn := Int.emod_nonneg p (by omega : (q.natAbs : ℤ) ≠ 0)
      exact hrows _ _ (by omega) (by omega) rfl)
    omega
  · simp only [execBind_fst, execBind_ops, execBind_space, compSlopeRev_length, compSlopeRev_ops,
      compSlopeRev_space]
    have hb := compLookupD01FromRows_props rows q.natAbs (-p) B hB (fun h3 hc ↦ by
      have hlt := Int.emod_lt_of_pos (-p) (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have hnn := Int.emod_nonneg (-p) (by omega : (q.natAbs : ℤ) ≠ 0)
      exact hrows _ _ (by omega) (by omega) rfl)
    omega

/-- Computable lookup of $D(1, 0; m, n + 1)$ from previous rows `< n`. -/
def compLookupExtraPlus1 [DecidableEq R] (σ : R →+* R) (rows : Array (Array (CompSlope R)))
    (m n : ℕ) : ExecM (CompSlope R) :=
  if n = 1 then do
    let base ← compLookupD01FromRows rows 2 (m : ℤ)
    compSlopeRev base
  else do
    let k : ℕ := n + 1
    let c : ℕ := m % k
    let base ←
      if c = 0 then pure []
      else if c = n then compSlopeOpp σ (getAlg2Cell rows 1 k)
      else pure (getAlg2Cell rows c k)
    let tw ← compSlopeTwPow ((m / k : ℕ) : ℤ) base
    compSlopeRev tw

theorem evalSlope_compLookupExtraPlus1 [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {rows : Array (Array (CompSlope R))} {m n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ c : ℕ, 1 ≤ c → c < n →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c (n + 1))) =
        discrepancy A ((n + 1 : ℕ) : ℤ) c 0 1) :
    evalSlope A (compSlopeToCoords (compLookupExtraPlus1 σ rows m n).1) =
      discrepancy A 1 0 m ((n + 1 : ℕ) : ℤ) := by
  rw [compLookupExtraPlus1]
  split_ifs with hn1
  · subst hn1
    rw [execBind_fst, compSlopeToCoords_rev, evalSlope_slopeRev,
      evalSlope_compLookupD01FromRows (fun h3 _ ↦ by omega), discrepancy_1_0_p_q_eq_rev]
  · dsimp only
    set k : ℕ := n + 1
    set c : ℕ := m % k
    set t : ℤ := ((m / k : ℕ) : ℤ)
    have hdivZ : t * (k : ℤ) + (c : ℤ) = (m : ℤ) := by
      have hdiv : (m / k) * k + c = m := by rw [mul_comm]; exact Nat.div_add_mod m k
      dsimp only [t, c]; exact_mod_cast hdiv
    have hbase : ∀ base : CompSlope R,
        evalSlope A (compSlopeToCoords base) = discrepancy A (k : ℤ) (c : ℤ) 0 1 →
        evalSlope A (compSlopeToCoords
          (do let tw ← compSlopeTwPow t base; compSlopeRev tw).1) =
          discrepancy A 1 0 m (k : ℤ) := by
      intro base hb
      rw [execBind_fst, compSlopeToCoords_rev, evalSlope_slopeRev,
        compSlopeToCoords_twPow, evalSlope_slopeTwPow, hb, tw_zpow_discrepancy_s, hdivZ,
        discrepancy_1_0_p_q_eq_rev]
    split_ifs with hc0 hcn
    · apply hbase
      rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero, hc0, Nat.cast_zero,
        discrepancy_p_0_0_1]
    · rw [execBind_fst]
      apply hbase
      rw [compSlopeToCoords_opp_uncond, evalSlope_slopeOpp σ hσA,
        hprev 1 (le_refl 1) (by omega), opp_discrepancy σ hσA, hcn]
      congr 1; omega
    · have hclt : c < k := Nat.mod_lt m (by omega)
      apply hbase
      rw [execPure_fst, hprev c (by omega) (by omega)]

theorem compLookupExtraPlus1_props [DecidableEq R] (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (m n B : ℕ) (hB : 1 ≤ B) (hn : 1 ≤ n)
    (hrows : ∀ c, 1 ≤ c → c < n → (getAlg2Cell rows c (n + 1)).length ≤ B) :
    (compLookupExtraPlus1 σ rows m n).1.length ≤ B ∧
      (compLookupExtraPlus1 σ rows m n).2.ops ≤ 3 * B + 3 ∧
      (compLookupExtraPlus1 σ rows m n).2.space = 0 := by
  rw [compLookupExtraPlus1]
  split_ifs with hn1
  · simp only [execBind_fst, execBind_ops, execBind_space, compSlopeRev_length,
      compSlopeRev_ops, compSlopeRev_space]
    have hb := compLookupD01FromRows_props rows 2 (m : ℤ) B hB (fun h3 ↦ by omega)
    exact ⟨hb.1, by omega, hb.2.2⟩
  · dsimp only
    have hc_lt : m % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
    split_ifs with hc0 hcn
    · simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, compSlopeRev_length, compSlopeRev_ops, compSlopeRev_space,
        compSlopeTwPow_length, compSlopeTwPow_ops, compSlopeTwPow_space, List.length_nil, add_zero]
      exact ⟨Nat.zero_le B, by omega, trivial⟩
    · have h1 : (getAlg2Cell rows 1 (n + 1)).length ≤ B := hrows 1 (by omega) (by omega)
      simp only [execBind_fst, execBind_ops, execBind_space, compSlopeRev_length, compSlopeRev_ops,
        compSlopeRev_space, compSlopeTwPow_length, compSlopeTwPow_ops, compSlopeTwPow_space,
        compSlopeOpp_length, compSlopeOpp_ops, compSlopeOpp_space]
      have hlen : (getAlg2Cell rows 1 (n + 1)).length ≤ B := h1
      exact ⟨hlen, by omega, trivial⟩
    · have hc1 : 1 ≤ m % (n + 1) := by omega
      have hcn' : m % (n + 1) < n := by omega
      have h2 : (getAlg2Cell rows (m % (n + 1)) (n + 1)).length ≤ B := hrows _ hc1 hcn'
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, compSlopeRev_length, compSlopeRev_ops, compSlopeRev_space,
        compSlopeTwPow_length, compSlopeTwPow_ops, compSlopeTwPow_space, add_zero]
      have hlen : (getAlg2Cell rows (m % (n + 1)) (n + 1)).length ≤ B := h2
      exact ⟨hlen, by omega, trivial⟩

/-- Computable slope-grouped left multiplication `(1, 0)_T * u`. -/
def compMulLeft10 [DecidableEq R] (A : Rˣ) (rows : Array (Array (CompSlope R)))
    (u : CompSlope R) : ExecM (CompSlope R) :=
  compSlopeSumScaled u fun s ↦
    if s = HalfPlane.zero then
      pure (compSlopeOfCurve 1 0)
    else do
      let a := s.p; let b := s.q
      let t1 ← compSlopeCSmul (A ^ b : Rˣ).val (compSlopeOfCurve (1 + a) b)
      let t2 ← compSlopeCSmul (A ^ (-b) : Rˣ).val (compSlopeOfCurve (1 - a) (-b))
      let d10 ← compLookupD10FromRows rows a b
      let t3 ← compSlopeMulEta d10
      pure (t1 ++ t2 ++ t3)

private lemma evalSlope_single_C_one (A : Rˣ) (s : HalfPlane) :
    evalSlope (R := R) A (compSlopeToCoords [(s, [(1 : R)])]) =
      torusCurvePrime A s.p s.q := by
  classical
  have h1 : compSlopeToCoords [(s, [(1 : R)])] = Finsupp.single s (Polynomial.C 1) := by
    simp [compSlopeToCoords_cons, compPolyToPoly_cons]
  rw [h1, evalSlope_single_C, one_smul]
  by_cases h0 : s = HalfPlane.zero
  · subst h0
    rw [mtBasisElem_zero_slope, pow_zero, HalfPlane.zero_p, HalfPlane.zero_q,
      torusCurvePrime_zero_zero]
  · have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; exact h0 (HalfPlane.ext (by simp [h.1]) (by simp [h.2]))
    rw [mtBasisElem_of_ne_zero A 0 h0, pow_zero, one_mul, torusCurvePrime_of_ne hne]

private lemma evalSlope_single_compPoly (A : Rˣ) (s : HalfPlane) (p : List R) :
    evalSlope (R := R) A (Finsupp.single s (compPolyToPoly p)) =
      Polynomial.aeval (PuncturedTorusSkein.eta A) (compPolyToPoly p) *
        torusCurvePrime A s.p s.q := by
  classical
  have hc : compSlopeToCoords (compPolySmulSlope p [(s, [(1 : R)])]).1 =
      Finsupp.single s (compPolyToPoly p) := by
    rw [compSlopeToCoords_polySmulSlope, compSlopeToCoords_cons, compSlopeToCoords_nil,
      add_zero, compPolyToPoly_cons, compPolyToPoly_nil, mul_zero, add_zero,
      Polynomial.C_1, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← hc, evalSlope_compPolySmulSlope, evalSlope_single_C_one]

private lemma commute_aeval_eta (A : Rˣ) (p : R[X]) (y : PuncturedTorusSkein R A) :
    Commute (Polynomial.aeval (PuncturedTorusSkein.eta A) p) y := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  refine Commute.sum_left _ _ _ fun k _ ↦ ?_
  simpa only [Algebra.smul_def] using ((commute_eta A y).pow_left k).smul_left (p.coeff k)

private lemma evalSlope_compMulLeft10_term [DecidableEq R] (A : Rˣ)
    (rows : Array (Array (CompSlope R))) (s : HalfPlane)
    (hrow : s ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c < s.q.natAbs →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c s.q.natAbs)) =
        discrepancy A s.q.natAbs c 0 1) :
    evalSlope (R := R) A (compSlopeToCoords
        (if s = HalfPlane.zero then pure (compSlopeOfCurve 1 0)
         else do
           let a := s.p; let b := s.q
           let t1 ← compSlopeCSmul (A ^ b : Rˣ).val (compSlopeOfCurve (1 + a) b)
           let t2 ← compSlopeCSmul (A ^ (-b) : Rˣ).val (compSlopeOfCurve (1 - a) (-b))
           let d10 ← compLookupD10FromRows rows a b
           let t3 ← compSlopeMulEta d10
           pure (t1 ++ t2 ++ t3)).1) =
      torusCurve A 1 0 * torusCurvePrime A s.p s.q := by
  split_ifs with h0
  · subst h0
    simp only [execPure_fst, compSlopeToCoords_ofCurve, evalSlope_slopeOfCurve,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, mul_one]
  · have hpq_ne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; exact h0 (HalfPlane.ext (by simp [h.1]) (by simp [h.2]))
    rw [torusCurvePrime_of_ne hpq_ne]
    simp only [execBind_fst, execPure_fst, compSlopeToCoords_append, evalSlope_add,
      compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_ofCurve, evalSlope_slopeOfCurve,
      compSlopeToCoords_mulEta, evalSlope_slopeMulEta]
    rw [evalSlope_compLookupD10FromRows (hrow h0),
      torusCurve_mul_eq_add_eta_mul_discrepancy A 1 0 s.p s.q]
    simp [Units.smul_def]

theorem evalSlope_compMulLeft10 [DecidableEq R] {A : Rˣ}
    {rows : Array (Array (CompSlope R))} {u : CompSlope R}
    (hrow : ∀ x ∈ u, x.1 ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c < x.1.q.natAbs →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c x.1.q.natAbs)) =
        discrepancy A x.1.q.natAbs c 0 1) :
    evalSlope A (compSlopeToCoords (compMulLeft10 A rows u).1) =
      torusCurve A 1 0 * evalSlope A (compSlopeToCoords u) := by
  rw [compMulLeft10]
  induction u with
  | nil => simp [compSlopeSumScaled]
  | cons x xs ih =>
    rw [compSlopeSumScaled, execBind_fst, execBind_fst, execBind_fst, execPure_fst,
      compSlopeToCoords_append, evalSlope_add, evalSlope_compPolySmulSlope,
      compSlopeToCoords_cons, evalSlope_add, mul_add, ih (fun y hy ↦ hrow y (by simp [hy]))]
    congr 1
    rw [evalSlope_compMulLeft10_term A rows x.1 (hrow x (by simp))]
    rw [evalSlope_single_compPoly, ← mul_assoc,
      (commute_aeval_eta A (compPolyToPoly x.2) (torusCurve A 1 0)).eq, mul_assoc]

/-- Computable slope-grouped right multiplication `u * (0, 1)_T` using a DP row table `rows`. -/
def compMulRight01Row [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (u : CompSlope R) : ExecM (CompSlope R) :=
  compSlopeSumScaled u fun s ↦
    if s = HalfPlane.zero then
      pure (compSlopeOfCurve 0 1)
    else do
      let a := s.p; let b := s.q
      let dCoords ←
        if 0 ≤ b then compLookupD01FromRows rows a.natAbs b
        else do
          let base ← compLookupD01FromRows rows a.natAbs (-b)
          compSlopeRefl σ base
      let t1 ← compSlopeCSmul (A ^ a : Rˣ).val (compSlopeOfCurve a (b + 1))
      let t2 ← compSlopeCSmul (A ^ (-a) : Rˣ).val (compSlopeOfCurve a (b - 1))
      let t3 ← compSlopeMulEta dCoords
      pure (t1 ++ t2 ++ t3)

private lemma evalSlope_compMulRight01Row_term [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) (rows : Array (Array (CompSlope R))) (s : HalfPlane)
    (hrow : s ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c ≤ s.q.natAbs →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c s.p.natAbs)) =
        discrepancy A s.p.natAbs c 0 1) :
    evalSlope (R := R) A (compSlopeToCoords
        (if s = HalfPlane.zero then pure (compSlopeOfCurve 0 1)
         else do
           let a := s.p; let b := s.q
           let dCoords ←
             if 0 ≤ b then compLookupD01FromRows rows a.natAbs b
             else do
               let base ← compLookupD01FromRows rows a.natAbs (-b)
               compSlopeRefl σ base
           let t1 ← compSlopeCSmul (A ^ a : Rˣ).val (compSlopeOfCurve a (b + 1))
           let t2 ← compSlopeCSmul (A ^ (-a) : Rˣ).val (compSlopeOfCurve a (b - 1))
           let t3 ← compSlopeMulEta dCoords
           pure (t1 ++ t2 ++ t3)).1) =
      torusCurvePrime A s.p s.q * torusCurve A 0 1 := by
  split_ifs with h0
  · subst h0
    simp only [execPure_fst, compSlopeToCoords_ofCurve, evalSlope_slopeOfCurve,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, one_mul]
  · have hpq_ne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; exact h0 (HalfPlane.ext (by simp [h.1]) (by simp [h.2]))
    have hp_nn : 0 ≤ s.p := by
      rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega
    have hp_eq : (s.p.natAbs : ℤ) = s.p := Int.natAbs_of_nonneg hp_nn
    rw [torusCurvePrime_of_ne hpq_ne]
    dsimp only
    have hcont : ∀ dCoords : CompSlope R,
        evalSlope A (compSlopeToCoords dCoords) = discrepancy A s.p s.q 0 1 →
        evalSlope (R := R) A (compSlopeToCoords (do
          let t1 ← compSlopeCSmul (A ^ s.p : Rˣ).val (compSlopeOfCurve s.p (s.q + 1))
          let t2 ← compSlopeCSmul (A ^ (-s.p) : Rˣ).val (compSlopeOfCurve s.p (s.q - 1))
          let t3 ← compSlopeMulEta dCoords
          pure (t1 ++ t2 ++ t3)).1) =
        torusCurve A s.p s.q * torusCurve A 0 1 := by
      intro dCoords hd
      simp only [execBind_fst, execPure_fst, compSlopeToCoords_append, evalSlope_add,
        compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_ofCurve,
        evalSlope_slopeOfCurve, compSlopeToCoords_mulEta, evalSlope_slopeMulEta, hd]
      rw [torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
      simp [Units.smul_def]
    split_ifs with hq
    · rw [execBind_fst]
      apply hcont
      rw [evalSlope_compLookupD01FromRows]
      · rw [hp_eq]
      · intro _ hc0
        have hq_eq : (s.q.natAbs : ℤ) = s.q := Int.natAbs_of_nonneg hq
        have hnn := Int.emod_nonneg s.q (by omega : (s.p.natAbs : ℤ) ≠ 0)
        rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
        exact hrow h0 _ (by omega) (Nat.mod_le _ _)
    · rw [execBind_fst, execBind_fst]
      apply hcont
      rw [compSlopeToCoords_refl hσA, evalSlope_slopeRefl σ hσA,
        evalSlope_compLookupD01FromRows]
      · rw [hp_eq, reflHom_discrepancy_s σ hσA, neg_neg]
      · intro _ hc0
        have hq_eq : (s.q.natAbs : ℤ) = -s.q := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
        exact hrow h0 _ (by omega) (Nat.mod_le _ _)

theorem evalSlope_compMulRight01Row [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {rows : Array (Array (CompSlope R))} {u : CompSlope R}
    (hrow : ∀ x ∈ u, x.1 ≠ HalfPlane.zero → ∀ c : ℕ, 1 ≤ c → c ≤ x.1.q.natAbs →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c x.1.p.natAbs)) =
        discrepancy A x.1.p.natAbs c 0 1) :
    evalSlope A (compSlopeToCoords (compMulRight01Row A σ rows u).1) =
      evalSlope A (compSlopeToCoords u) * torusCurve A 0 1 := by
  rw [compMulRight01Row]
  induction u with
  | nil => simp [compSlopeSumScaled]
  | cons x xs ih =>
    rw [compSlopeSumScaled, execBind_fst, execBind_fst, execBind_fst, execPure_fst,
      compSlopeToCoords_append, evalSlope_add, evalSlope_compPolySmulSlope,
      compSlopeToCoords_cons, evalSlope_add, add_mul, ih (fun y hy ↦ hrow y (by simp [hy]))]
    congr 1
    rw [evalSlope_compMulRight01Row_term hσA rows x.1 (hrow x (by simp))]
    rw [evalSlope_single_compPoly, mul_assoc]

theorem compMulRight01Row_eq [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (u : CompSlope R) :
    compMulRight01Row A σ rows u =
      (compSlopeSumScaled u fun s ↦
        if s = HalfPlane.zero then
          pure (compSlopeOfCurve 0 1)
        else do
          let a := s.p; let b := s.q
          let dCoords ←
            if 0 ≤ b then compLookupD01FromRows rows a.natAbs b
            else do
              let base ← compLookupD01FromRows rows a.natAbs (-b)
              compSlopeRefl σ base
          let t1 ← compSlopeCSmul (A ^ a : Rˣ).val (compSlopeOfCurve a (b + 1))
          let t2 ← compSlopeCSmul (A ^ (-a) : Rˣ).val (compSlopeOfCurve a (b - 1))
          let t3 ← compSlopeMulEta dCoords
          pure (t1 ++ t2 ++ t3)) := by
  rw [compMulRight01Row]

end LookupsAndMul

/-! ### 2. Table Invariants, Box Bounds, and Cleanup Specifications -/

section LookupSpecs

variable {R : Type*} [CommRing R]

/-- Loop invariant for the first `k` built rows of the computable Algorithm 2 table (`[0..k-1]`,
each of size `P + 1` and `CompSlopeClean P Q`). -/
def Alg2TableInv (A : Rˣ) (σ : R →+* R) (P Q k : ℕ)
    (rows : Array (Array (CompSlope R))) : Prop :=
  rows.size = k ∧
    ∀ c (hc : c < rows.size),
      (rows[c]'hc).size = P + 1 ∧
        ∀ m (hm : m < (rows[c]'hc).size),
          compSlopeToCoords ((rows[c]'hc)[m]'hm) = slopeAlg2Table A σ c m ∧
            CompSlopeClean P Q ((rows[c]'hc)[m]'hm)

omit [CommRing R] in
lemma getAlg2Cell_eq {rows : Array (Array (CompSlope R))} {c m k P : ℕ}
    (hsz : rows.size = k) (hc : c < k) (hcsz : (rows[c]'(hsz ▸ hc)).size = P + 1) (hm : m ≤ P) :
    getAlg2Cell rows c m = (rows[c]'(hsz ▸ hc))[m]'(hcsz ▸ Nat.lt_succ_of_le hm) := by
  rw [getAlg2Cell]
  split_ifs with h1
  · dsimp only
    split_ifs with h2
    · rfl
    · omega
  · omega

lemma alg2TableInv_zero (A : Rˣ) (σ : R →+* R) (P Q : ℕ) :
    Alg2TableInv A σ P Q 0 (#[] : Array (Array (CompSlope R))) :=
  ⟨rfl, fun _ hc ↦ by simp at hc⟩

lemma alg2TableInv_cell {A : Rˣ} {σ : R →+* R} {P Q k : ℕ}
    {rows : Array (Array (CompSlope R))} (hinv : Alg2TableInv A σ P Q k rows)
    {c m : ℕ} (hc : c < k) (hm : m ≤ P) :
    compSlopeToCoords (getAlg2Cell rows c m) = slopeAlg2Table A σ c m ∧
      CompSlopeClean P Q (getAlg2Cell rows c m) := by
  have hc' : c < rows.size := hinv.1 ▸ hc
  have hcsz := (hinv.2 c hc').1
  rw [getAlg2Cell_eq hinv.1 hc hcsz hm]
  exact (hinv.2 c hc').2 m (hcsz ▸ Nat.lt_succ_of_le hm)

lemma alg2TableInv_push {A : Rˣ} {σ : R →+* R} {P Q k : ℕ}
    {rows : Array (Array (CompSlope R))} {row : Array (CompSlope R)}
    (hinv : Alg2TableInv A σ P Q k rows) (hsz : row.size = P + 1)
    (hrow : ∀ m (hm : m ≤ P),
      compSlopeToCoords (row[m]'(by omega)) = slopeAlg2Table A σ k m ∧
        CompSlopeClean P Q (row[m]'(by omega))) :
    Alg2TableInv A σ P Q (k + 1) (rows.push row) := by
  refine ⟨by simp [hinv.1], fun c hc ↦ ?_⟩
  rw [Array.size_push] at hc
  by_cases hck : c < rows.size
  · have hp : (rows.push row)[c]'(by rw [Array.size_push]; omega) = rows[c]'hck :=
      Array.getElem_push_lt hck
    refine ⟨by rw [hp]; exact (hinv.2 c hck).1, fun m hm ↦ ?_⟩
    simp only [hp]
    exact (hinv.2 c hck).2 m (by rw [← hp]; exact hm)
  · have hceq : c = rows.size := by omega
    have hck_eq : rows.size = k := hinv.1
    subst hceq
    have hpeq : (rows.push row)[rows.size]'(by rw [Array.size_push]; omega) = row :=
      Array.getElem_push_eq
    refine ⟨by rw [hpeq]; exact hsz, fun m hm ↦ ?_⟩
    have hmP : m ≤ P := by rw [hpeq] at hm; omega
    have hrowm := hrow m hmP
    simp only [hpeq]
    exact ⟨hrowm.1.trans (by rw [hck_eq]), hrowm.2⟩

lemma compSlopeCSmul_inBox [DecidableEq R] {P Q : ℕ} (r : R) {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    ∀ x ∈ (compSlopeCSmul r c).1, inSlopeBox P Q x.1 = true := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst r hx
  rw [hyx]; exact hc y hy

lemma compSlopeMulEta_inBox [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    ∀ x ∈ (compSlopeMulEta c).1, inSlopeBox P Q x.1 = true := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := compSlopeMulEta_mem_fst hx
  rw [hyx]; exact hc y hy

lemma natAbs_toHalfPlane (a b : ℤ) :
    (HalfPlane.toHalfPlane a b).p.natAbs = a.natAbs ∧
      (HalfPlane.toHalfPlane a b).q.natAbs = b.natAbs := by
  rcases halfPlane_toHalfPlane_cases_cc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact ⟨rfl, rfl⟩
  · rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]; exact ⟨rfl, rfl⟩

lemma halfPlane_p_nonneg (s : HalfPlane) : 0 ≤ s.p := by
  rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega

lemma compSlopeClean_of_nodup_poly {P Q : ℕ} {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup)
    (hne : ∀ x ∈ c, compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1)
    (hbd : BoundedSlopeCoords P Q (compSlopeToCoords c)) :
    CompSlopeClean P Q c := by
  refine ⟨hnd, fun x hx ↦ ?_⟩
  have hmem : x.1 ∈ (compSlopeToCoords c).support :=
    compSlope_mem_support_of_nodup hnd (fun y hy ↦ (hne y hy).1) hx
  have hbd' := (boundedSlopeCoords_def P Q _).mp hbd
  have hdeg_mem : (compPolyToPoly x.2).natDegree ∈ ((compSlopeToCoords c) x.1).support := by
    rw [compSlopeToCoords_apply_of_nodup hnd hx, Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (hne x hx).1
  obtain ⟨hP', hQ'⟩ := hbd' x.1 hmem _ hdeg_mem
  have hp0 := halfPlane_p_nonneg x.1
  exact ⟨(inSlopeBox_iff P Q x.1).mpr ⟨hp0, by omega, by omega, by omega⟩, (hne x hx).1,
    (hne x hx).2⟩

lemma compSlopeClean_inBox {P Q : ℕ} {c : CompSlope R} (hc : CompSlopeClean P Q c) :
    ∀ x ∈ c, inSlopeBox P Q x.1 = true :=
  fun x hx ↦ (hc.2 x hx).1

lemma compSlopeClean_nodup {P Q : ℕ} {c : CompSlope R} (hc : CompSlopeClean P Q c) :
    (c.map Prod.fst).Nodup :=
  hc.1

lemma compSlopeClean_of_bounded {P₁ Q₁ P₂ Q₂ : ℕ} {c : CompSlope R}
    (hc : CompSlopeClean P₁ Q₁ c) (hbd : BoundedSlopeCoords P₂ Q₂ (compSlopeToCoords c)) :
    CompSlopeClean P₂ Q₂ c :=
  compSlopeClean_of_nodup_poly hc.1 (fun x hx ↦ (hc.2 x hx).2) hbd

lemma compSlopeTwPow_nodup_poly (k : ℤ) {P Q : ℕ} {c : CompSlope R}
    (hc : CompSlopeClean P Q c) :
    ((compSlopeTwPow k c).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compSlopeTwPow k c).1,
        compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1 := by
  obtain ⟨hnd, hne⟩ := compSlopeTwPow_map_nodup k hc.1 (fun y hy ↦ (hc.2 y hy).2.1)
  refine ⟨hnd, fun x hx ↦ ⟨hne x hx, ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := compSlopeTwPow_mem k hx
  exact (hc.2 y hy).2.2

lemma compSlopeRev_nodup_poly {P Q : ℕ} {c : CompSlope R} (hc : CompSlopeClean P Q c) :
    ((compSlopeRev c).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compSlopeRev c).1,
        compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1 := by
  obtain ⟨hnd, hne⟩ := compSlopeRev_map_nodup hc.1 (fun y hy ↦ (hc.2 y hy).2.1)
  refine ⟨hnd, fun x hx ↦ ⟨hne x hx, ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx
  exact (hc.2 y hy).2.2

private lemma compLookupD01FromRows_nodup_poly [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    {P Q k : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) {a : ℕ} (b : ℤ)
    (haP : a ≤ P) (hak : a ≤ k) :
    ((compLookupD01FromRows rows a b).1.map Prod.fst).Nodup ∧
      ∀ x ∈ (compLookupD01FromRows rows a b).1,
        compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1 := by
  rw [compLookupD01FromRows]
  dsimp only
  split_ifs with h1 h2 h2m hc
  · exact ⟨List.nodup_nil, fun _ hx ↦ by simp at hx⟩
  · exact ⟨List.nodup_nil, fun _ hx ↦ by simp at hx⟩
  · have hu := compUnitSlope_clean (R := R) P Q
    exact ⟨hu.1, fun x hx ↦ (hu.2 x hx).2⟩
  · exact ⟨List.nodup_nil, fun _ hx ↦ by simp at hx⟩
  · have hnn := Int.emod_nonneg b (by omega : (a : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < (a : ℤ))
    have hck : (b % (a : ℤ)).toNat < k := by omega
    exact compSlopeTwPow_nodup_poly (b / (a : ℤ)) (alg2TableInv_cell hinv hck haP).2

theorem compLookupD01FromRows_clean [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q k : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) {a : ℕ} {b : ℤ}
    (haP : a ≤ P) (hb0 : 0 ≤ b) (hbQ : b.natAbs ≤ Q) (hak : a ≤ k ∨ b < (k : ℤ)) :
    CompSlopeClean P Q (compLookupD01FromRows rows a b).1 ∧
      evalSlope A (compSlopeToCoords (compLookupD01FromRows rows a b).1) =
        discrepancy A a b 0 1 := by
  have hev : evalSlope A (compSlopeToCoords (compLookupD01FromRows rows a b).1) =
      discrepancy A a b 0 1 := by
    apply evalSlope_compLookupD01FromRows
    intro h3 _
    have hnn := Int.emod_nonneg b (by omega : (a : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < (a : ℤ))
    have hmod_le : b % (a : ℤ) ≤ b := by
      have := Int.mul_ediv_add_emod b (a : ℤ)
      have := Int.ediv_nonneg hb0 (by omega : (0 : ℤ) ≤ a)
      nlinarith
    have hck : (b % (a : ℤ)).toNat < k := by rcases hak with h | h <;> omega
    have hc := alg2TableInv_cell hinv hck haP
    rw [hc.1, evalSlope_slopeAlg2Table hσA, Int.toNat_of_nonneg hnn]
  refine ⟨?_, hev⟩
  have hbd : BoundedSlopeCoords P Q (compSlopeToCoords (compLookupD01FromRows rows a b).1) := by
    rw [boundedSlopeCoords_iff_mem_coordSpan A, hev]
    have h := discrepancy_mem_coordSpan_int (R := R) A a b 1
    exact coordSpan_mono A (by simp; omega) (by simp; omega) h
  rw [compLookupD01FromRows] at hbd ⊢
  dsimp only at hbd ⊢
  split_ifs at hbd ⊢ with h1 h2 h2m hc
  · exact compSlopeClean_nil P Q
  · exact compSlopeClean_nil P Q
  · exact compUnitSlope_clean P Q
  · exact compSlopeClean_nil P Q
  · have hnn := Int.emod_nonneg b (by omega : (a : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < (a : ℤ))
    have hmod_le : b % (a : ℤ) ≤ b := by
      have := Int.mul_ediv_add_emod b (a : ℤ)
      have := Int.ediv_nonneg hb0 (by omega : (0 : ℤ) ≤ a)
      nlinarith
    have hck : (b % (a : ℤ)).toNat < k := by rcases hak with h | h <;> omega
    have hcell_clean := (alg2TableInv_cell hinv hck haP).2
    have hnp := compSlopeTwPow_nodup_poly (b / (a : ℤ)) hcell_clean
    exact compSlopeClean_of_nodup_poly hnp.1 hnp.2 hbd

theorem compLookupD10FromRows_clean [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q k : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) {a b : ℤ}
    (_ha0 : 0 ≤ a) (haP : a.natAbs ≤ P) (hbk : b.natAbs ≤ k) (hkQ : k ≤ Q) (hQP : Q ≤ P) :
    CompSlopeClean P Q (compLookupD10FromRows rows a b).1 ∧
      (compLookupD10FromRows rows a b).1.length ≤ (P + 1) * (2 * Q + 1) ∧
      evalSlope A (compSlopeToCoords (compLookupD10FromRows rows a b).1) =
        discrepancy A 1 0 a b := by
  have hbQ : b.natAbs ≤ Q := hbk.trans hkQ
  have hbP : b.natAbs ≤ P := hbQ.trans hQP
  have hev : evalSlope A (compSlopeToCoords (compLookupD10FromRows rows a b).1) =
      discrepancy A 1 0 a b := by
    apply evalSlope_compLookupD10FromRows
    intro c hc1 hcb
    have hck : c < k := lt_of_lt_of_le hcb hbk
    rw [(alg2TableInv_cell hinv hck hbP).1, evalSlope_slopeAlg2Table hσA]
  have hbd : BoundedSlopeCoords P Q (compSlopeToCoords (compLookupD10FromRows rows a b).1) := by
    rw [boundedSlopeCoords_iff_mem_coordSpan A, hev, discrepancy_1_0_p_q_eq_rev, rev_def]
    exact coordSpan_mono A (by omega) (by omega)
      (revEquiv_mem_coordSpan A (discrepancy_mem_coordSpan_int A b a 1))
  have hclean : CompSlopeClean P Q (compLookupD10FromRows rows a b).1 := by
    rw [compLookupD10FromRows] at hbd ⊢
    split_ifs at hbd ⊢ with hq
    · rw [execBind_fst] at hbd ⊢
      obtain ⟨hnd, hne⟩ := compLookupD01FromRows_nodup_poly hinv a hbP hbk
      obtain ⟨hnd', hne'⟩ := compSlopeRev_map_nodup hnd (fun y hy ↦ (hne y hy).1)
      refine compSlopeClean_of_nodup_poly hnd' (fun x hx ↦ ⟨hne' x hx, ?_⟩) hbd
      obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx
      exact (hne y hy).2
    · rw [execBind_fst] at hbd ⊢
      obtain ⟨hnd, hne⟩ := compLookupD01FromRows_nodup_poly hinv (-a) hbP hbk
      obtain ⟨hnd', hne'⟩ := compSlopeRev_map_nodup hnd (fun y hy ↦ (hne y hy).1)
      refine compSlopeClean_of_nodup_poly hnd' (fun x hx ↦ ⟨hne' x hx, ?_⟩) hbd
      obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx
      exact (hne y hy).2
  exact ⟨hclean, compSlopeClean_length_le hclean, hev⟩

theorem compLookupExtraPlus1_inBox [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n rows) (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (hn1P : n + 1 ≤ P)
    {p : ℕ} (hpP : p ≤ P) :
    ∀ x ∈ (compLookupExtraPlus1 σ rows p n).1, inSlopeBox P Q x.1 = true := by
  intro x hx
  rw [compLookupExtraPlus1] at hx
  split_ifs at hx with hn1eq
  · rw [execBind_fst] at hx
    obtain ⟨y, hy, rfl⟩ := compSlopeRev_mem hx
    rw [compLookupD01FromRows] at hy
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte] at hy
    split_ifs at hy
    · rw [execPure_fst] at hy; simp at hy
    · rw [execPure_fst] at hy
      have hy0 := (inSlopeBox_iff 0 0 y.1).mp (compUnitSlope_inBox 0 0 y hy)
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane y.1.q y.1.p
      set w := HalfPlane.toHalfPlane y.1.q y.1.p
      have hw1 : w.p.natAbs = 0 := by omega
      have hw2 : w.q.natAbs = 0 := by omega
      dsimp only
      rw [inSlopeBox_iff]
      refine ⟨halfPlane_p_nonneg w, by omega, by omega, by omega⟩
  · dsimp only at hx
    set k : ℕ := n + 1
    set c : ℕ := p % k
    set t : ℤ := ((p / k : ℕ) : ℤ)
    have hdiv : (p / k) * k + c = p := by rw [mul_comm]; exact Nat.div_add_mod p k
    have hfin : ∀ z : HalfPlane × List R, z.1.p.natAbs ≤ k - 2 →
        (z.1.q + t * z.1.p).natAbs ≤ P →
        inSlopeBox P Q (HalfPlane.toHalfPlane (HalfPlane.toHalfPlane z.1.p
          (z.1.q + t * z.1.p)).q (HalfPlane.toHalfPlane z.1.p
          (z.1.q + t * z.1.p)).p) = true := by
      intro z hzp hzq
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane z.1.p (z.1.q + t * z.1.p)
      obtain ⟨h3, h4⟩ := natAbs_toHalfPlane
        (HalfPlane.toHalfPlane z.1.p (z.1.q + t * z.1.p)).q
        (HalfPlane.toHalfPlane z.1.p (z.1.q + t * z.1.p)).p
      rw [inSlopeBox_iff]
      refine ⟨halfPlane_p_nonneg _, ?_, ?_, ?_⟩ <;> omega
    split_ifs at hx with hc0 hcn
    · rw [execBind_fst, execPure_fst, execBind_fst] at hx
      obtain ⟨s', hs', rfl⟩ := compSlopeRev_mem hx
      obtain ⟨z, hz, rfl⟩ := compSlopeTwPow_mem t hs'
      simp at hz
    · rw [execBind_fst, execBind_fst] at hx
      obtain ⟨s', hs', rfl⟩ := compSlopeRev_mem hx
      obtain ⟨z, hz, rfl⟩ := compSlopeTwPow_mem t hs'
      have hcell := alg2TableInv_cell hinv (c := 1) (m := k) (by omega) hn1P
      obtain ⟨y, hy, rfl⟩ := compSlopeOpp_mem σ hz
      have hy_supp : y.1 ∈ (slopeAlg2Table A σ 1 k).support := by
        rw [← hcell.1]
        exact compSlope_mem_support_of_nodup hcell.2.1 (fun w hw ↦ (hcell.2.2 w hw).2.1) hy
      have hbd : BoundedSlopeCoords (k - 2) 0 (slopeAlg2Table A σ 1 k) := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Table hσA]
        simpa using discrepancy_mem_coordSpan_0_1 A k 1
      have hy_bd := (boundedSlopeCoords_def _ _ _).mp hbd y.1 hy_supp
      obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hy_supp)
      have hyp_le : y.1.p.natAbs ≤ k - 2 := by have := (hy_bd m hm).1; omega
      have hyq_le : y.1.q.natAbs = 0 := by have := (hy_bd m hm).2; omega
      obtain ⟨hup, huq⟩ := natAbs_toHalfPlane y.1.p (y.1.p - y.1.q)
      have hzp : (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p.natAbs ≤ k - 2 := by omega
      have hzq0 : (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).q.natAbs ≤ k - 2 := by omega
      have hzq : ((HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).q +
          t * (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p).natAbs ≤ P := by
        have htri : ((HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).q +
            t * (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p).natAbs ≤
            (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).q.natAbs +
              t.natAbs * (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p.natAbs := by
          calc _ ≤ _ + (t * _).natAbs := Int.natAbs_add_le _ _
            _ = _ + t.natAbs * _ := by rw [Int.natAbs_mul]
        have ht_abs : t.natAbs = p / k := Int.natAbs_natCast (p / k)
        have hmul : (p / k) * (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p.natAbs ≤
            (p / k) * (k - 2) := Nat.mul_le_mul_left _ hzp
        have hpk : (p / k) * (k - 2) + (k - 2) ≤ P := by
          have hk2 : 2 ≤ k := by omega
          have h1 : (p / k) * (k - 2) ≤ (p / k) * k := Nat.mul_le_mul_left _ (by omega)
          by_cases hpk0 : p / k = 0
          · rw [hpk0, zero_mul, zero_add]; omega
          · have h2 : (p / k) * (k - 2) + (k - 2) ≤ (p / k) * k + (k - 1) := by
              have h3 : (p / k) * (k - 2) + 2 * (p / k) = (p / k) * k := by
                zify [hk2]; ring
              omega
            omega
        calc _ ≤ _ := htri
          _ = (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).q.natAbs +
              (p / k) * (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)).p.natAbs := by rw [ht_abs]
          _ ≤ (k - 2) + (p / k) * (k - 2) := Nat.add_le_add hzq0 hmul
          _ ≤ P := by omega
      exact hfin _ hzp hzq
    · rw [execBind_fst, execPure_fst, execBind_fst] at hx
      obtain ⟨s', hs', rfl⟩ := compSlopeRev_mem hx
      obtain ⟨z, hz, rfl⟩ := compSlopeTwPow_mem t hs'
      have hclt : c < k := Nat.mod_lt p (by omega)
      have hcell := alg2TableInv_cell hinv (c := c) (m := k) (by omega) hn1P
      have hy_supp : z.1 ∈ (slopeAlg2Table A σ c k).support := by
        rw [← hcell.1]
        exact compSlope_mem_support_of_nodup hcell.2.1 (fun w hw ↦ (hcell.2.2 w hw).2.1) hz
      have hbd : BoundedSlopeCoords (k - 2) (c - 1) (slopeAlg2Table A σ c k) := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Table hσA]
        exact discrepancy_mem_coordSpan_0_1 A k c
      have hy_bd := (boundedSlopeCoords_def _ _ _).mp hbd z.1 hy_supp
      obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hy_supp)
      have hzp : z.1.p.natAbs ≤ k - 2 := by have := (hy_bd m hm).1; omega
      have hzq0 : z.1.q.natAbs ≤ c - 1 := by have := (hy_bd m hm).2; omega
      have hzq : (z.1.q + t * z.1.p).natAbs ≤ P := by
        have htri : (z.1.q + t * z.1.p).natAbs ≤ z.1.q.natAbs + t.natAbs * z.1.p.natAbs := by
          calc _ ≤ _ + (t * _).natAbs := Int.natAbs_add_le _ _
            _ = _ + t.natAbs * _ := by rw [Int.natAbs_mul]
        have ht_abs : t.natAbs = p / k := Int.natAbs_natCast (p / k)
        have hmul : (p / k) * z.1.p.natAbs ≤ (p / k) * k :=
          Nat.mul_le_mul_left _ (hzp.trans (Nat.sub_le k 2))
        calc _ ≤ _ := htri
          _ = z.1.q.natAbs + (p / k) * z.1.p.natAbs := by rw [ht_abs]
          _ ≤ (c - 1) + (p / k) * k := Nat.add_le_add hzq0 hmul
          _ ≤ P := by omega
      exact hfin z hzp hzq

theorem compMulLeft10_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n : ℕ} {prevRows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n prevRows) (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (hQP : Q ≤ P)
    {m : ℕ} (hm3 : 3 ≤ m) (hmP : m ≤ P) {u : CompSlope R}
    (hu_clean : CompSlopeClean P Q u)
    (hu_bd : BoundedSlopeCoords (m - 3) (n - 1) (compSlopeToCoords u)) :
    let B := (P + 1) * (2 * Q + 1)
    (∀ x ∈ (compMulLeft10 A prevRows u).1, inSlopeBox P Q x.1 = true) ∧
      (compMulLeft10 A prevRows u).1.length ≤ B * (B + 2) ∧
      (compMulLeft10 A prevRows u).2.ops ≤ B * (4 * B + 10) ∧
      (compMulLeft10 A prevRows u).2.space = 0 := by
  intro B
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  set f : HalfPlane → ExecM (CompSlope R) := fun s ↦
    if s = HalfPlane.zero then pure (compSlopeOfCurve 1 0)
    else do
      let a := s.p; let b := s.q
      let t1 ← compSlopeCSmul (A ^ b : Rˣ).val (compSlopeOfCurve (1 + a) b)
      let t2 ← compSlopeCSmul (A ^ (-b) : Rˣ).val (compSlopeOfCurve (1 - a) (-b))
      let d10 ← compLookupD10FromRows prevRows a b
      let t3 ← compSlopeMulEta d10
      pure (t1 ++ t2 ++ t3)
  have hf_term : ∀ x ∈ u,
      (f x.1).1.length ≤ B + 2 ∧ (f x.1).2.ops ≤ 3 * B + 7 ∧ (f x.1).2.space = 0 ∧
        ∀ y ∈ (f x.1).1, inSlopeBox P Q y.1 = true := by
    intro x hx
    have hx_box := (inSlopeBox_iff _ _ _).mp
      (compSlopeClean_boundedSlopeCoords hu_clean hu_bd x hx).1
    have hx_p : x.1.p.natAbs ≤ m - 3 := by omega
    have hx_q : x.1.q.natAbs ≤ n - 1 := by omega
    have hx_p_nn : 0 ≤ x.1.p := halfPlane_p_nonneg x.1
    dsimp only [f]
    split_ifs with hs0
    · simp only [execPure_fst, execPure_ops, execPure_space, compSlopeOfCurve_length]
      refine ⟨by omega, by omega, trivial, fun y hy ↦ ?_⟩
      rw [compSlopeOfCurve_mem 1 0 hy, inSlopeBox_iff]
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane 1 0
      have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane 1 0)
      omega
    · have hd10 := compLookupD10FromRows_clean hσA hinv (a := x.1.p) (b := x.1.q)
        hx_p_nn (by omega) (by omega) hnQ hQP
      have hd10p := compLookupD10FromRows_props prevRows x.1.p x.1.q B hB
        (fun c m' hc1 hcm hm_eq ↦ compSlopeClean_length_le
          ((alg2TableInv_cell hinv (by omega) (by subst hm_eq; omega)).2))
      have ht1_len := (compSlopeCSmul_length_le (A ^ x.1.q : Rˣ).val
        (compSlopeOfCurve (R := R) (1 + x.1.p) x.1.q)).trans (by rw [compSlopeOfCurve_length])
      have ht2_len := (compSlopeCSmul_length_le (A ^ (-x.1.q) : Rˣ).val
        (compSlopeOfCurve (R := R) (1 - x.1.p) (-x.1.q))).trans (by rw [compSlopeOfCurve_length])
      have ht1_ops : (compSlopeCSmul (A ^ x.1.q : Rˣ).val
          (compSlopeOfCurve (R := R) (1 + x.1.p) x.1.q)).2.ops = 2 := by
        rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
      have ht2_ops : (compSlopeCSmul (A ^ (-x.1.q) : Rˣ).val
          (compSlopeOfCurve (R := R) (1 - x.1.p) (-x.1.q))).2.ops = 2 := by
        rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, compSlopeCSmul_space, compSlopeMulEta_space, compSlopeMulEta_length,
        compSlopeMulEta_ops, List.length_append, add_zero]
      refine ⟨by omega, by omega, by simp [hd10p.2.2], fun y hy ↦ ?_⟩
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
        rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
        obtain ⟨h1, h2⟩ := natAbs_toHalfPlane (1 + x.1.p) x.1.q
        have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane (1 + x.1.p) x.1.q)
        omega
      · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
        rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
        obtain ⟨h1, h2⟩ := natAbs_toHalfPlane (1 - x.1.p) (-x.1.q)
        have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane (1 - x.1.p) (-x.1.q))
        omega
      · obtain ⟨z, hz, hyz⟩ := compSlopeMulEta_mem_fst hy
        rw [hyz]
        exact compSlopeClean_inBox hd10.1 z hz
  have hf_sub : ∀ x ∈ u, (f x.1).1.length ≤ B + 2 ∧ (f x.1).2.ops ≤ 3 * B + 7 ∧
      (f x.1).2.space = 0 := fun x hx ↦ ⟨(hf_term x hx).1, (hf_term x hx).2.1, (hf_term x hx).2.2.1⟩
  have hsum := compSlopeSumScaled_props u f (B + 2) (3 * B + 7) hf_sub
  have hu_len : u.length ≤ B := compSlopeClean_length_le hu_clean
  rw [compMulLeft10]
  refine ⟨fun y hy ↦ ?_, hsum.1.trans (Nat.mul_le_mul_right (B + 2) hu_len),
    hsum.2.1.trans (by
      calc u.length * (3 * B + 7 + (B + 2) + 1)
          = u.length * (4 * B + 10) := by ring
        _ ≤ B * (4 * B + 10) := Nat.mul_le_mul_right _ hu_len),
    hsum.2.2.1⟩
  obtain ⟨x, hx, z, hz, hyz⟩ := hsum.2.2.2 y hy
  have hz_in := (hf_term x hx).2.2.2 z hz
  rw [inSlopeBox_iff] at hz_in ⊢
  rw [hyz]; exact hz_in

private lemma execFoldlM_append {α β : Type*} (f : α → β → ExecM α) (a : α)
    (l₁ l₂ : List β) :
    (l₁ ++ l₂).foldlM f a = (l₁.foldlM f a >>= fun a' ↦ l₂.foldlM f a') := by
  induction l₁ generalizing a with
  | nil =>
    simp only [List.nil_append, List.foldlM_nil]
    exact Prod.ext (by rw [execBind_fst, execPure_fst])
      (ExecCost.ext (by rw [execBind_ops, execPure_ops, execPure_fst, Nat.zero_add])
        (by rw [execBind_space, execPure_space, execPure_fst, Nat.zero_add]))
  | cons x xs ih =>
    simp only [List.cons_append, List.foldlM_cons]
    have ih' : (fun a' ↦ (xs ++ l₂).foldlM f a') =
        (fun a' ↦ xs.foldlM f a' >>= fun b ↦ l₂.foldlM f b) := funext ih
    change (f a x >>= fun a' ↦ (xs ++ l₂).foldlM f a') =
      ((f a x >>= fun a' ↦ xs.foldlM f a') >>= fun b ↦ l₂.foldlM f b)
    rw [ih']
    exact Prod.ext (by simp only [execBind_fst])
      (ExecCost.ext (by simp only [execBind_ops, execBind_fst, Nat.add_assoc])
        (by simp only [execBind_space, execBind_fst, Nat.add_assoc]))

omit [CommRing R] in
theorem execFoldlM_range_succ {α : Type*} (f : α → ℕ → ExecM α) (init : α) (k : ℕ) :
    (List.range (k + 1)).foldlM f init =
      ((List.range k).foldlM f init >>= fun a ↦ f a k) := by
  rw [List.range_succ, execFoldlM_append]
  congr 1

end LookupSpecs

end Papers.arxiv_2405_20159
