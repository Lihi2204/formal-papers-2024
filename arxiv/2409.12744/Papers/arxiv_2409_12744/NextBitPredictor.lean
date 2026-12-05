module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.Definitions
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pseudo-Deterministic Next-Bit Predictor and Exact Integer Arithmetic Coding

This module formalizes Section 3.1 of Hirahara–Lu–Nanashima (`sec_codingthm.tex`):
1. Exact integer grid rounding `roundToGrid` and the modified pseudo-deterministic next-bit
   predictor `modifiedPredictor` (`tildeP`), proving **Lemma (`next-bit predictor`,
   `sec_codingthm.tex:61`)**.
2. The deterministic exact-integer arithmetic coding engine (`arithEncDetLoop` / `arithDecDetLoop`)
   and its exact recovery, interval nesting, light-list bound, and probability-product lower bound.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Probability Turing.MultiTapeTM

/-! ### Exact integer grid rounding -/

/-- Exact integer rounding of `a / (b + 1) + α / (G * M)` to the nearest grid point `N / G`
with `N ∈ {0, ..., G}` and ties broken downward (`sec_codingthm.tex:79`). -/
@[expose] def roundToGrid (G M α a b : ℕ) : ℕ :=
  let num := G * a * M + α * (b + 1)
  let den := (b + 1) * M
  min ((2 * num + den - 1) / (2 * den)) G

theorem roundToGrid_le (G M α a b : ℕ) : roundToGrid G M α a b ≤ G :=
  Nat.min_le_right _ _

private lemma rawRound_bounds (num den : ℕ) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) - 1 / 2 ≤ ((2 * num + den - 1) / (2 * den) : ℕ) ∧
      (((2 * num + den - 1) / (2 * den) : ℕ) : ℝ) < (num : ℝ) / (den : ℝ) + 1 / 2 := by
  set k := (2 * num + den - 1) / (2 * den)
  have h2d_pos : 0 < 2 * den := by omega
  have h2d_real : (0 : ℝ) < 2 * (den : ℝ) := by positivity
  have hden_real : (0 : ℝ) < (den : ℝ) := by positivity
  have hle_nat : k * (2 * den) ≤ 2 * num + den - 1 := Nat.div_mul_le_self _ _
  have hlt_nat : 2 * num + den - 1 < (k + 1) * (2 * den) := by
    have h := Nat.lt_div_mul_add h2d_pos (a := 2 * num + den - 1)
    simpa [k, Nat.succ_mul] using h
  have hge_nat : 2 * num + den ≤ (k + 1) * (2 * den) := by omega
  have hlt_nat' : k * (2 * den) < 2 * num + den := by omega
  have hge_real : 2 * (num : ℝ) + (den : ℝ) ≤ ((k : ℝ) + 1) * (2 * (den : ℝ)) := by
    exact_mod_cast hge_nat
  have hlt_real : (k : ℝ) * (2 * (den : ℝ)) < 2 * (num : ℝ) + (den : ℝ) := by
    exact_mod_cast hlt_nat'
  constructor
  · have h1 : (num : ℝ) / (den : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 := by
      have : ((num : ℝ) / (den : ℝ) + 1 / 2) * (2 * (den : ℝ)) = 2 * (num : ℝ) + (den : ℝ) := by
        field_simp [hden_real.ne']
      nlinarith
    linarith
  · have h1 : (k : ℝ) < (num : ℝ) / (den : ℝ) + 1 / 2 := by
      have : ((num : ℝ) / (den : ℝ) + 1 / 2) * (2 * (den : ℝ)) = 2 * (num : ℝ) + (den : ℝ) := by
        field_simp [hden_real.ne']
      nlinarith
    exact h1

/-- Accuracy of `roundToGrid`: if `|a / (b + 1) - p| ≤ 1 / (4 * G * M)` with `p ∈ [0, 1]` and
`α < M`, then `|roundToGrid G M α a b / G - p| ≤ 2 / G`. -/
theorem roundToGrid_dist_le {G M α a b : ℕ} {p : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hα : α < M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : |ratOfPair (a, b) - p| ≤ 1 / (4 * (G : ℝ) * (M : ℝ))) :
    |(roundToGrid G M α a b : ℝ) / (G : ℝ) - p| ≤ 2 / (G : ℝ) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : 0 < (b + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
  set num := G * a * M + α * (b + 1)
  set den := (b + 1) * M
  set rawN := (2 * num + den - 1) / (2 * den)
  have hratio : (num : ℝ) / (den : ℝ) = (G : ℝ) * ratOfPair (a, b) + (α : ℝ) / (M : ℝ) := by
    rw [ratOfPair_eq]
    simp only [num, den, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    field_simp [hb_pos.ne', hM_pos.ne']
  obtain ⟨hraw_lo, hraw_hi⟩ := rawRound_bounds num den hden_pos
  rw [hratio] at hraw_lo hraw_hi
  have hα_lt : (α : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hα)
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) / (M : ℝ) := by positivity
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hGerr : |(G : ℝ) * ratOfPair (a, b) - (G : ℝ) * p| ≤ 1 / (4 * (M : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hG_pos]
    have := mul_le_mul_of_nonneg_left herr hG_pos.le
    have hsimp : (G : ℝ) * (1 / (4 * (G : ℝ) * (M : ℝ))) = 1 / (4 * (M : ℝ)) := by
      field_simp [hG_pos.ne']
    linarith
  have hGerr_lo := (abs_sub_le_iff.mp hGerr).2
  have hGerr_hi := (abs_sub_le_iff.mp hGerr).1
  have hinv4M : 1 / (4 * (M : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hupper : (roundToGrid G M α a b : ℝ) ≤ (G : ℝ) * p + 2 := by
    have hle : (roundToGrid G M α a b : ℝ) ≤ (rawN : ℝ) := by
      exact_mod_cast (show roundToGrid G M α a b ≤ rawN from Nat.min_le_left rawN G)
    linarith
  have hlower : (G : ℝ) * p - 2 ≤ (roundToGrid G M α a b : ℝ) := by
    by_cases hle : rawN ≤ G
    · have heq : (roundToGrid G M α a b : ℝ) = (rawN : ℝ) := by
        simp only [roundToGrid, num, den, rawN, Nat.min_eq_left hle]
      linarith
    · have heq : (roundToGrid G M α a b : ℝ) = (G : ℝ) := by
        simp only [roundToGrid, num, den, rawN, Nat.min_eq_right (Nat.le_of_not_le hle)]
      nlinarith
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hG_pos]
    have h1 : (p + 2 / (G : ℝ)) * (G : ℝ) = (G : ℝ) * p + 2 := by field_simp [hG_pos.ne']
    linarith
  · rw [sub_le_iff_le_add]
    have h1 : (p - 2 / (G : ℝ)) ≤ (roundToGrid G M α a b : ℝ) / (G : ℝ) := by
      rw [le_div_iff₀ hG_pos]
      have h2 : (p - 2 / (G : ℝ)) * (G : ℝ) = (G : ℝ) * p - 2 := by field_simp [hG_pos.ne']
      linarith
    linarith

/-- Pseudo-determinism of `roundToGrid`: for any `p ∈ [0, 1]`, at most one shift `α ∈ Fin M` can
fail to make `roundToGrid G M α.1 v.1 v.2` constant over all `v` within `1 / (4 * G * M)` of `p`. -/
theorem roundToGrid_pseudoDet {G M : ℕ} (hG : 0 < G) (hM : 0 < M) (p : ℝ) :
    ∃ bad : Fin M, ∀ α : Fin M, α ≠ bad →
      ∀ v v' : ℕ × ℕ,
        |ratOfPair v - p| ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) →
        |ratOfPair v' - p| ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) →
        roundToGrid G M α.1 v.1 v.2 = roundToGrid G M α.1 v'.1 v'.2 := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let IsBad (α : Fin M) : Prop :=
    ∃ k : ℤ, |(G : ℝ) * p + (α.1 : ℝ) / (M : ℝ) - ((k : ℝ) + 1 / 2)| ≤ 1 / (4 * (M : ℝ))
  have hatmost1 : ∀ α₁ α₂ : Fin M, IsBad α₁ → IsBad α₂ → α₁ = α₂ := by
    rintro α₁ α₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    by_contra hne
    wlog hlt : α₁.1 < α₂.1 generalizing α₁ α₂ k₁ k₂
    · exact this α₂ α₁ k₂ hk₂ k₁ hk₁ (Ne.symm hne) (by omega)
    have hdiff_le :
        |((α₂.1 : ℝ) - (α₁.1 : ℝ)) / (M : ℝ) - ((k₂ - k₁ : ℤ) : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
      have heq : ((α₂.1 : ℝ) - (α₁.1 : ℝ)) / (M : ℝ) - ((k₂ - k₁ : ℤ) : ℝ) =
          ((G : ℝ) * p + (α₂.1 : ℝ) / (M : ℝ) - ((k₂ : ℝ) + 1 / 2)) -
          ((G : ℝ) * p + (α₁.1 : ℝ) / (M : ℝ) - ((k₁ : ℝ) + 1 / 2)) := by
        push_cast; ring
      rw [heq]
      have htri := abs_sub ((G : ℝ) * p + (α₂.1 : ℝ) / (M : ℝ) - ((k₂ : ℝ) + 1 / 2))
        ((G : ℝ) * p + (α₁.1 : ℝ) / (M : ℝ) - ((k₁ : ℝ) + 1 / 2))
      have h14 : 1 / (4 * (M : ℝ)) + 1 / (4 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by ring
      linarith
    have hα_ge1 : (1 : ℝ) ≤ (α₂.1 : ℝ) - (α₁.1 : ℝ) := by
      have : α₁.1 + 1 ≤ α₂.1 := hlt
      have : (α₁.1 : ℝ) + 1 ≤ (α₂.1 : ℝ) := by exact_mod_cast this
      linarith
    have hα_leM : (α₂.1 : ℝ) - (α₁.1 : ℝ) ≤ (M : ℝ) - 1 := by
      have h1 : α₂.1 + 1 ≤ M := α₂.2
      have h2 : (α₂.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ (α₁.1 : ℝ) := by positivity
      linarith
    have hfrac_lo : 1 / (M : ℝ) ≤ ((α₂.1 : ℝ) - (α₁.1 : ℝ)) / (M : ℝ) :=
      div_le_div_of_nonneg_right hα_ge1 hM_pos.le
    have hfrac_hi : ((α₂.1 : ℝ) - (α₁.1 : ℝ)) / (M : ℝ) ≤ 1 - 1 / (M : ℝ) := by
      have : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by field_simp [hM_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right hα_leM hM_pos.le
    have hhalf_lt : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hM_pos]; linarith
    rcases le_or_gt (k₂ - k₁) 0 with hk | hk
    · have hk' : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk
      have := (abs_sub_le_iff.mp hdiff_le).1
      linarith
    · have hk1 : 1 ≤ k₂ - k₁ := by omega
      have hk' : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk1
      have := (abs_sub_le_iff.mp hdiff_le).2
      linarith
  have hconst_of_good : ∀ α : Fin M, ¬ IsBad α →
      ∀ v v' : ℕ × ℕ,
        |ratOfPair v - p| ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) →
        |ratOfPair v' - p| ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) →
        roundToGrid G M α.1 v.1 v.2 = roundToGrid G M α.1 v'.1 v'.2 := by
    intro α hgood v v' hv hv'
    set num1 := G * v.1 * M + α.1 * (v.2 + 1)
    set den1 := (v.2 + 1) * M
    set raw1 := (2 * num1 + den1 - 1) / (2 * den1)
    set num2 := G * v'.1 * M + α.1 * (v'.2 + 1)
    set den2 := (v'.2 + 1) * M
    set raw2 := (2 * num2 + den2 - 1) / (2 * den2)
    have hraw_eq : raw1 = raw2 := by
      have hden1 : 0 < den1 := Nat.mul_pos (Nat.succ_pos _) hM
      have hden2 : 0 < den2 := Nat.mul_pos (Nat.succ_pos _) hM
      obtain ⟨h1_lo, h1_hi⟩ := rawRound_bounds num1 den1 hden1
      obtain ⟨h2_lo, h2_hi⟩ := rawRound_bounds num2 den2 hden2
      have hr1 : (num1 : ℝ) / (den1 : ℝ) = (G : ℝ) * ratOfPair v + (α.1 : ℝ) / (M : ℝ) := by
        rw [ratOfPair_eq]
        have hb : (0 : ℝ) < ((v.2 + 1 : ℕ) : ℝ) := by positivity
        simp only [num1, den1, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        field_simp [hb.ne', hM_pos.ne']
      have hr2 : (num2 : ℝ) / (den2 : ℝ) = (G : ℝ) * ratOfPair v' + (α.1 : ℝ) / (M : ℝ) := by
        rw [ratOfPair_eq]
        have hb : (0 : ℝ) < ((v'.2 + 1 : ℕ) : ℝ) := by positivity
        simp only [num2, den2, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        field_simp [hb.ne', hM_pos.ne']
      rw [hr1] at h1_lo h1_hi
      rw [hr2] at h2_lo h2_hi
      have hd1 : |(G : ℝ) * ratOfPair v - (G : ℝ) * p| ≤ 1 / (4 * (M : ℝ)) := by
        rw [← mul_sub, abs_mul, abs_of_pos hG_pos]
        have := mul_le_mul_of_nonneg_left hv hG_pos.le
        have hsimp : (G : ℝ) * (1 / (4 * (G : ℝ) * (M : ℝ))) = 1 / (4 * (M : ℝ)) := by
          field_simp [hG_pos.ne']
        linarith
      have hd2 : |(G : ℝ) * ratOfPair v' - (G : ℝ) * p| ≤ 1 / (4 * (M : ℝ)) := by
        rw [← mul_sub, abs_mul, abs_of_pos hG_pos]
        have := mul_le_mul_of_nonneg_left hv' hG_pos.le
        have hsimp : (G : ℝ) * (1 / (4 * (G : ℝ) * (M : ℝ))) = 1 / (4 * (M : ℝ)) := by
          field_simp [hG_pos.ne']
        linarith
      by_contra hne
      have hbetween : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
          (G : ℝ) * ratOfPair v + (α.1 : ℝ) / (M : ℝ) < (k₁ : ℝ) + 1 / 2 →
          (k₂ : ℝ) - 1 / 2 ≤ (G : ℝ) * ratOfPair v' + (α.1 : ℝ) / (M : ℝ) →
          |(G : ℝ) * p + (α.1 : ℝ) / (M : ℝ) - ((k₁ : ℤ) + 1 / 2)| ≤ 1 / (4 * (M : ℝ)) →
          False := fun k₁ _ _ _ _ hbad => hgood ⟨(k₁ : ℤ), hbad⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1_le : (raw1 : ℝ) + 1 ≤ (raw2 : ℝ) := by exact_mod_cast hlt
        have hbad : |(G : ℝ) * p + (α.1 : ℝ) / (M : ℝ) - (((raw1 : ℤ) : ℝ) + 1 / 2)| ≤
            1 / (4 * (M : ℝ)) := by
          rw [abs_sub_le_iff]
          have := abs_sub_le_iff.mp hd1
          have := abs_sub_le_iff.mp hd2
          push_cast; constructor <;> linarith
        exact hgood ⟨(raw1 : ℤ), hbad⟩
      · have hk2_le : (raw2 : ℝ) + 1 ≤ (raw1 : ℝ) := by exact_mod_cast hgt
        have hbad : |(G : ℝ) * p + (α.1 : ℝ) / (M : ℝ) - (((raw2 : ℤ) : ℝ) + 1 / 2)| ≤
            1 / (4 * (M : ℝ)) := by
          rw [abs_sub_le_iff]
          have := abs_sub_le_iff.mp hd1
          have := abs_sub_le_iff.mp hd2
          push_cast; constructor <;> linarith
        exact hgood ⟨(raw2 : ℤ), hbad⟩
    simp only [roundToGrid, num1, den1, raw1, num2, den2, raw2] at hraw_eq ⊢
    rw [hraw_eq]
  classical
  by_cases hex : ∃ α : Fin M, IsBad α
  · obtain ⟨bad, hbad⟩ := hex
    exact ⟨bad, fun α hne => hconst_of_good α (fun h => hne (hatmost1 α bad h hbad))⟩
  · push Not at hex
    exact ⟨⟨0, hM⟩, fun α _ => hconst_of_good α (hex α)⟩

/-- Polynomial-time computability of `roundToGrid` in binary `encNat` arithmetic. -/
theorem computableInPolyTime_roundToGrid {γ : Type} {encIn : γ ↪ List Bool}
    {G M α a b : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encNat)
    (hM : ComputableInPolyTime M encIn encNat)
    (hα : ComputableInPolyTime α encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => roundToGrid (G x) (M x) (α x) (a x) (b x)) encIn encNat := by
  have hb1 : ComputableInPolyTime (fun x => b x + 1) encIn encNat :=
    ComputableInPolyTime.binary_add' hb (.const 1)
  have hGa : ComputableInPolyTime (fun x => G x * a x) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp (hG.prod ha)
  have hGaM : ComputableInPolyTime (fun x => G x * a x * M x) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp (hGa.prod hM)
  have hαb1 : ComputableInPolyTime (fun x => α x * (b x + 1)) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp (hα.prod hb1)
  have hnum : ComputableInPolyTime (fun x => G x * a x * M x + α x * (b x + 1)) encIn encNat :=
    ComputableInPolyTime.binary_add' hGaM hαb1
  have hden : ComputableInPolyTime (fun x => (b x + 1) * M x) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp (hb1.prod hM)
  have h2num : ComputableInPolyTime (fun x => 2 * (G x * a x * M x + α x * (b x + 1)))
      encIn encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hnum)
  have h2num_den : ComputableInPolyTime
      (fun x => 2 * (G x * a x * M x + α x * (b x + 1)) + (b x + 1) * M x) encIn encNat :=
    ComputableInPolyTime.binary_add' h2num hden
  have htop : ComputableInPolyTime
      (fun x => 2 * (G x * a x * M x + α x * (b x + 1)) + (b x + 1) * M x - 1) encIn encNat :=
    ComputableInPolyTime.binary_sub' h2num_den (.const 1)
  have hbot : ComputableInPolyTime (fun x => 2 * ((b x + 1) * M x)) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hden)
  have hraw : ComputableInPolyTime
      (fun x => (2 * (G x * a x * M x + α x * (b x + 1)) + (b x + 1) * M x - 1) /
        (2 * ((b x + 1) * M x))) encIn encNat :=
    ComputableInPolyTime.binary_div' htop hbot
  exact ComputableInPolyTime.binary_min' hraw hG

/-! ### Modified pseudo-deterministic next-bit predictor (`sec_codingthm.tex:61`) -/

/-- Modified next-bit predictor `tildeP` returning an integer numerator `N ∈ {0, ..., G(n)}`
representing the probability `N / G(n)` (`sec_codingthm.tex:79`). -/
@[expose] def modifiedPredictor (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (G M : ℕ → ℕ) : ((List Bool × Bool) × (ℕ × ℕ)) → ProbComp ℕ :=
  fun arg =>
    let u := arg.1.1
    let b := arg.1.2
    let α := arg.2.1
    let n := arg.2.2
    (fun v =>
      let N := roundToGrid (G n) (M n) α v.1 v.2
      if b then G n - N else N) <$> P ((u, false), n)

theorem modifiedPredictor_support_le (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (G M : ℕ → ℕ) (arg : (List Bool × Bool) × (ℕ × ℕ)) (N : ℕ)
    (hN : N ∈ (ProbComp.eval (modifiedPredictor P G M arg)).support) :
    N ≤ G arg.2.2 := by
  simp only [modifiedPredictor, ProbComp.eval_map, PMF.mem_support_map_iff] at hN
  rcases hN with ⟨v, _, rfl⟩
  split_ifs
  · exact Nat.sub_le _ _
  · exact roundToGrid_le _ _ _ _ _

/-- `modifiedPredictor` is uniform strict PPT whenever `P` is uniform strict PPT and `G, M` are
polynomial-time computable in binary from unary `n`. -/
theorem isPPTOn_modifiedPredictor
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    {G M : ℕ → ℕ}
    (hP : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P)
    (hG : ComputableInPolyTime G encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encNat) :
    IsPPTOn (encPair (encPair encBits encBool) (encPair encNat encUnary)) encNat
      (modifiedPredictor P G M) := by
  let encIn := encPair (encPair encBits encBool) (encPair encNat encUnary)
  let encStep := encPair encIn (encPair encNat encNat)
  have hpre : ComputableInPolyTime
      (fun arg : (List Bool × Bool) × (ℕ × ℕ) => ((arg.1.1, false), arg.2.2))
      encIn (encPair (encPair encBits encBool) encUnary) := by
    have hu : ComputableInPolyTime (fun arg : (List Bool × Bool) × (ℕ × ℕ) => arg.1.1)
        encIn encBits :=
      (ComputableInPolyTime.fst encBits encBool).comp (ComputableInPolyTime.fst _ _)
    have hn : ComputableInPolyTime (fun arg : (List Bool × Bool) × (ℕ × ℕ) => arg.2.2)
        encIn encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)
    exact (hu.prod (.const false)).prod hn
  have hcall : IsPPTOn encIn (encPair encNat encNat)
      (fun arg => P ((arg.1.1, false), arg.2.2)) :=
    hP.preprocess hpre
  have hpost : ComputableInPolyTime
      (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        let N := roundToGrid (G p.1.2.2) (M p.1.2.2) p.1.2.1 p.2.1 p.2.2
        if p.1.1.2 then G p.1.2.2 - N else N)
      encStep encNat := by
    have harg := ComputableInPolyTime.fst encIn (encPair encNat encNat)
    have hv := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have hb : ComputableInPolyTime (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2)
        encStep encBool :=
      (ComputableInPolyTime.snd encBits encBool).comp
        ((ComputableInPolyTime.fst _ _).comp harg)
    have hα : ComputableInPolyTime (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1)
        encStep encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp
        ((ComputableInPolyTime.snd _ _).comp harg)
    have hn : ComputableInPolyTime (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2)
        encStep encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp
        ((ComputableInPolyTime.snd _ _).comp harg)
    have hGn := hG.comp hn
    have hMn := hM.comp hn
    have hv1 : ComputableInPolyTime (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1)
        encStep encNat := (ComputableInPolyTime.fst encNat encNat).comp hv
    have hv2 : ComputableInPolyTime (fun p : ((List Bool × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2)
        encStep encNat := (ComputableInPolyTime.snd encNat encNat).comp hv
    have hN := computableInPolyTime_roundToGrid hGn hMn hα hv1 hv2
    have hsub := ComputableInPolyTime.binary_sub' hGn hN
    exact ComputableInPolyTime.ite' hb hsub hN
  exact (hcall.map_with hpost).congr fun _ => rfl

/-- **Lemma (`next-bit predictor`, `sec_codingthm.tex:61`)**:
If `D` (supported on `{0, 1}^{ℓ(n)}`) is next-bits-predictable on `S` with error parameter
`32 * max(ℓ(n), 1) * q(n)^3`, then there exists a uniform strict PPT algorithm `tildeP`
returning grid numerators in `{0, ..., 4 * q(n)^2}` (representing multiples of `1 / (4 * q(n)^2)`)
such that for every `n` and `x ∈ S_n ∩ supp(D_n)`, with probability at least `1 - 1 / q(n)` over
uniform advice `α ∈ {0, ..., 2 * max(ℓ(n), 1) * q(n) - 1}` and `2 * ℓ(n)` independent samples
`N_i, N'_i` from `tildeP(x_{[i]}, false, α, n)`:
1. (Pseudo-determinism) `N_i = N'_i` for all `i < ℓ(n)` (and similarly for `b = true`);
2. (Determines a distribution) `N_i / G + (G - N'_i) / G = 1`;
3. (Accuracy) `|N_b / G - D_n^*(b | x_{[i]})| ≤ 1 / q(n)^2`, and if `b` is not `(1 / q(n))`-light
   then `(1 - 1 / q(n)) D_n^*(b | x_{[i]}) ≤ N_b / G ≤ (1 + 1 / q(n)) D_n^*(b | x_{[i]})`. -/
theorem lemma_nextBitPredictor {D : ℕ → PMF (List Bool)} {S : ℕ → Set (List Bool)}
    {ℓ q : ℕ → ℕ}
    (hD_len : ∀ n, ∀ x ∈ (D n).support, x.length = ℓ n)
    (hℓ_poly : ComputableInPolyTime ℓ encUnary encUnary)
    (hq_poly : ComputableInPolyTime q encUnary encUnary)
    (hq_pos : ∀ n, 0 < q n)
    (hNBP : NextBitsPredictable D S (fun n => 32 * max (ℓ n) 1 * (q n) ^ 3)) :
    ∃ tildeP : ((List Bool × Bool) × (ℕ × ℕ)) → ProbComp ℕ,
      IsPPTOn (encPair (encPair encBits encBool) (encPair encNat encUnary)) encNat tildeP ∧
      (∀ n, ∀ x ∈ S n, x ∈ (D n).support →
        let L := max (ℓ n) 1
        let M := 2 * L * q n
        let G := 4 * (q n) ^ 2
        ∃ (goodAlpha : Finset (Fin M)) (canon : ℕ → ℕ → ℕ),
          (1 - 1 / (2 * (q n : ℝ))) * (M : ℝ) ≤ (goodAlpha.card : ℝ) ∧
          ∀ α ∈ goodAlpha, ∀ (i : ℕ), i < ℓ n →
            canon α.1 i ≤ G ∧
            (∀ b : Bool,
              let val := ((if b then G - canon α.1 i else canon α.1 i : ℕ) : ℝ) / (G : ℝ)
              |val - prefixCondProb (D n) [b] (x.take i)| ≤ 1 / ((q n : ℝ) ^ 2) ∧
              (¬ IsLightNextBit (D n) (1 / (q n : ℝ)) (x.take i) b →
                (1 - 1 / (q n : ℝ)) * prefixCondProb (D n) [b] (x.take i) ≤ val ∧
                val ≤ (1 + 1 / (q n : ℝ)) * prefixCondProb (D n) [b] (x.take i))) ∧
            (∀ b : Bool,
              1 - 1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) ≤
                ((ProbComp.eval (tildeP ((x.take i, b), (α.1, n))))
                  (if b then G - canon α.1 i else canon α.1 i)).toReal)) := by
  obtain ⟨P, hP_ppt, hP_acc⟩ := hNBP
  let Lfn : ℕ → ℕ := fun n => max (ℓ n) 1
  let Gfn : ℕ → ℕ := fun n => 4 * (q n) ^ 2
  let Mfn : ℕ → ℕ := fun n => 2 * Lfn n * q n
  have hL_poly : ComputableInPolyTime Lfn encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp (hℓ_poly.prod (.const 1))
  have hG_poly : ComputableInPolyTime Gfn encUnary encNat := by
    have hq_bin := ComputableInPolyTime.unary_to_binary.comp hq_poly
    have hq2 := ComputableInPolyTime.binary_mul.comp (hq_bin.prod hq_bin)
    exact (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod hq2)).of_enc_eq
      fun n => congrArg encNat (by simp [Gfn, sq])
  have hM_poly : ComputableInPolyTime Mfn encUnary encNat := by
    have hL_bin := ComputableInPolyTime.unary_to_binary.comp hL_poly
    have hq_bin := ComputableInPolyTime.unary_to_binary.comp hq_poly
    have h2L := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hL_bin)
    exact ComputableInPolyTime.binary_mul.comp (h2L.prod hq_bin)
  refine ⟨modifiedPredictor P Gfn Mfn, isPPTOn_modifiedPredictor hP_ppt hG_poly hM_poly, ?_⟩
  intro n x hxS hxD
  classical
  have hxlen : x.length = ℓ n := hD_len n x hxD
  set L := max (ℓ n) 1
  set M := 2 * L * q n
  set G := 4 * (q n) ^ 2
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have hq_n_pos : 0 < q n := hq_pos n
  have hG_pos : 0 < G := by positivity
  have hM_pos : 0 < M := by positivity
  have h4GM : 4 * (G : ℝ) * (M : ℝ) = 32 * (L : ℝ) * (q n : ℝ) ^ 3 := by
    simp only [G, M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hbad_exists : ∀ i : Fin (ℓ n), ∃ bad : Fin M, ∀ α : Fin M, α ≠ bad →
      ∀ v v' : ℕ × ℕ,
        |ratOfPair v - prefixCondProb (D n) [false] (x.take i.1)| ≤
          1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) →
        |ratOfPair v' - prefixCondProb (D n) [false] (x.take i.1)| ≤
          1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) →
        roundToGrid G M α.1 v.1 v.2 = roundToGrid G M α.1 v'.1 v'.2 := by
    intro i
    obtain ⟨bad, hbad⟩ := roundToGrid_pseudoDet hG_pos hM_pos
      (prefixCondProb (D n) [false] (x.take i.1))
    refine ⟨bad, fun α hne v v' hv hv' => hbad α hne v v' ?_ ?_⟩
    · rwa [h4GM]
    · rwa [h4GM]
  choose badFn hbadFn using hbad_exists
  let badSet : Finset (Fin M) := Finset.univ.image badFn
  let goodAlpha : Finset (Fin M) := Finset.univ \ badSet
  have hbad_card : badSet.card ≤ ℓ n := by
    calc badSet.card ≤ (Finset.univ : Finset (Fin (ℓ n))).card := Finset.card_image_le
      _ = ℓ n := by simp
  have hgood_card : (1 - 1 / (2 * (q n : ℝ))) * (M : ℝ) ≤ (goodAlpha.card : ℝ) := by
    have hle_M : badSet.card ≤ M := by
      calc badSet.card ≤ ℓ n := hbad_card
        _ ≤ L := Nat.le_max_left _ _
        _ ≤ M := by
          have : 1 ≤ 2 * q n := by omega
          have : L * 1 ≤ L * (2 * q n) := Nat.mul_le_mul_left L this
          have hMeq : M = L * (2 * q n) := by dsimp only [M]; ring
          omega
    have hcard_eq : goodAlpha.card = M - badSet.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq, Nat.cast_sub hle_M]
    have hbad_real : (badSet.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans hbad_card (Nat.le_max_left _ _)
    have hM_real : (M : ℝ) = 2 * (L : ℝ) * (q n : ℝ) := by
      simp only [M, Nat.cast_mul, Nat.cast_ofNat]
    have hq_real : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq_n_pos
    have hsimp : (1 - 1 / (2 * (q n : ℝ))) * (M : ℝ) = (M : ℝ) - (L : ℝ) := by
      rw [hM_real]; field_simp [hq_real.ne']
    linarith
  have hex_good_v : ∀ i : ℕ, i < ℓ n →
      ∃ v : ℕ × ℕ,
        |ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) := by
    intro i hi
    have hacc := hP_acc n x hxS hxD i (by omega) false
    have hq'_ge2 : (2 : ℝ) ≤ ((32 * L * (q n) ^ 3 : ℕ) : ℝ) := by
      have : 2 ≤ 32 * L * (q n) ^ 3 := by
        have h1 : 1 ≤ (q n) ^ 3 := Nat.one_le_pow 3 (q n) hq_n_pos
        nlinarith
      exact_mod_cast this
    have hpos_prob :
        0 < (((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
          decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / ((32 * L * (q n) ^ 3 : ℕ) : ℝ))) true).toReal := by
      have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / ((32 * L * (q n) ^ 3 : ℕ) : ℝ) := by
        have hdiv : 1 / ((32 * L * (q n) ^ 3 : ℕ) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hq'_ge2
        linarith
      linarith
    have hne0 : ((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
        decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / ((32 * L * (q n) ^ 3 : ℕ) : ℝ))) true ≠ 0 := by
      intro hz; rw [hz] at hpos_prob; simp at hpos_prob
    have hmem : true ∈ ((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
        decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / ((32 * L * (q n) ^ 3 : ℕ) : ℝ))).support :=
      Function.mem_support.mpr hne0
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨v, _, hv⟩
    refine ⟨v, ?_⟩
    have hv' := of_decide_eq_true hv
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hv'
  let canonV (i : ℕ) : ℕ × ℕ :=
    if hi : i < ℓ n then Classical.choose (hex_good_v i hi) else (0, 0)
  let canon (α i : ℕ) : ℕ := roundToGrid G M α (canonV i).1 (canonV i).2
  refine ⟨goodAlpha, canon, hgood_card, ?_⟩
  intro α hα i hi
  have hnotbad : α ≠ badFn ⟨i, hi⟩ := by
    intro heq
    have hmem : α ∈ badSet := Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, heq.symm⟩
    exact (Finset.mem_sdiff.mp hα).2 hmem
  have hcanon_v_acc : |ratOfPair (canonV i) - prefixCondProb (D n) [false] (x.take i)| ≤
      1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) := by
    dsimp only [canonV]
    split_ifs
    exact Classical.choose_spec (hex_good_v i hi)
  have hpref_pos : 0 < prefixProb (D n) (x.take i) := by
    rw [prefixProb_eq]
    have hle : D n x ≤ (D n).map (fun z => decide (z.take (x.take i).length = x.take i)) true := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ x)
      simp [List.length_take]
    have hne : D n x ≠ 0 := Function.mem_support.mp hxD
    have hpos : 0 < (D n x).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le hpos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
  have hsum1 : prefixCondProb (D n) [false] (x.take i) +
      prefixCondProb (D n) [true] (x.take i) = 1 :=
    prefixCondProb_add_bits (D n) (x.take i) hpref_pos fun z hz => by
      rw [hD_len n z hz, List.length_take, Nat.min_eq_left (by omega)]; exact hi
  have hp0_nn : 0 ≤ prefixCondProb (D n) [false] (x.take i) := by
    rw [prefixCondProb_eq, prefixProb_eq]; positivity
  have hp1_nn : 0 ≤ prefixCondProb (D n) [true] (x.take i) := by
    rw [prefixCondProb_eq, prefixProb_eq]; positivity
  have hp0_le1 : prefixCondProb (D n) [false] (x.take i) ≤ 1 := by linarith
  refine ⟨roundToGrid_le _ _ _ _ _, ?_, ?_⟩
  · intro b
    have hdist0 : |(canon α.1 i : ℝ) / (G : ℝ) - prefixCondProb (D n) [false] (x.take i)| ≤
        1 / ((q n : ℝ) ^ 2) := by
      have hd := roundToGrid_dist_le hG_pos hM_pos α.2 hp0_nn hp0_le1
        (by rwa [h4GM])
      have h2G : 2 / (G : ℝ) ≤ 1 / ((q n : ℝ) ^ 2) := by
        simp only [G, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hq2 : (0 : ℝ) < (q n : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by positivity) hq2]; linarith
      exact hd.trans h2G
    have hdist : |((if b then G - canon α.1 i else canon α.1 i : ℕ) : ℝ) / (G : ℝ) -
        prefixCondProb (D n) [b] (x.take i)| ≤ 1 / ((q n : ℝ) ^ 2) := by
      cases b
      · simpa using hdist0
      · have hle : canon α.1 i ≤ G := roundToGrid_le _ _ _ _ _
        have hG_real : (0 : ℝ) < (G : ℝ) := by positivity
        have heq : ((G - canon α.1 i : ℕ) : ℝ) / (G : ℝ) -
            prefixCondProb (D n) [true] (x.take i) =
            -(((canon α.1 i : ℝ) / (G : ℝ)) - prefixCondProb (D n) [false] (x.take i)) := by
          rw [Nat.cast_sub hle, sub_div, div_self hG_real.ne']
          linarith
        simp only [↓reduceIte]
        rw [heq, abs_neg]
        exact hdist0
    refine ⟨hdist, fun hnotlight => ?_⟩
    rw [IsLightNextBit_iff] at hnotlight
    have hgt : 1 / (q n : ℝ) < prefixCondProb (D n) [b] (x.take i) := not_le.mp hnotlight
    have hq_real : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq_n_pos
    have hmul : 1 / ((q n : ℝ) ^ 2) ≤
        (1 / (q n : ℝ)) * prefixCondProb (D n) [b] (x.take i) := by
      have : 1 / ((q n : ℝ) ^ 2) = (1 / (q n : ℝ)) * (1 / (q n : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
    have hbounds := abs_sub_le_iff.mp hdist
    constructor <;> nlinarith
  · intro b
    have hacc := hP_acc n x hxS hxD i (by omega) false
    have hacc' : 1 - 1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3) ≤
        (((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
          decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3))) true).toReal := by
      simpa [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hacc
    refine hacc'.trans ?_
    have hle_enn :
        ((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
          decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3))) true ≤
        (ProbComp.eval (modifiedPredictor P Gfn Mfn ((x.take i, b), (α.1, n))))
          (if b then G - canon α.1 i else canon α.1 i) := by
      simp only [modifiedPredictor, ProbComp.eval_map, PMF.map_apply]
      refine tsum_le_tsum (fun v => ?_)
      by_cases hv : |ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3)
      · have heq_round : roundToGrid G M α.1 v.1 v.2 = canon α.1 i :=
          hbadFn ⟨i, hi⟩ α hnotbad v (canonV i) hv hcanon_v_acc
        have heq_out : (if b then G - canon α.1 i else canon α.1 i) =
            (if b then Gfn n - roundToGrid (Gfn n) (Mfn n) α.1 v.1 v.2
             else roundToGrid (Gfn n) (Mfn n) α.1 v.1 v.2) := by
          simp only [Gfn, Mfn, Lfn, G, M, L, heq_round]
        have hdec : (true = decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3))) := (decide_eq_true hv).symm
        simp only [eq_true hdec, eq_true heq_out, ↓reduceIte, le_rfl]
      · have hnotdec : ¬ (true = decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / (32 * (L : ℝ) * (q n : ℝ) ^ 3))) := fun h => hv (of_decide_eq_true h.symm)
        simp only [eq_false hnotdec, ↓reduceIte, zero_le]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn

/-! ### Deterministic exact-integer arithmetic coding engine -/

/-- State of the exact-integer arithmetic encoder loop:
`(idx, num_lt, num_eq, den, lightList)` representing `p_< = num_lt / den` and
`p_= = num_eq / den`. -/
abbrev ArithEncState := (ℕ × ℕ) × (ℕ × (ℕ × List (ℕ × Bool)))

/-- One step of the exact-integer arithmetic encoder using grid denominator `G`, light threshold
parameter `q'`, and grid numerator `N0 ≤ G` for bit `0` at index `idx` with true bit `b`. -/
@[expose] def arithEncStep (G q' : ℕ) (b : Bool) (N0 : ℕ) (st : ArithEncState) : ArithEncState :=
  let idx := st.1.1
  let numLt := st.1.2
  let numEq := st.2.1
  let den := st.2.2.1
  let light := st.2.2.2
  let Nb := if b then G - N0 else N0
  if Nb * q' ≤ 2 * G then
    ((idx + 1, numLt), (numEq, (den, (idx, b) :: light)))
  else if b then
    ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, light)))
  else
    ((idx + 1, numLt * G), (numEq * N0, (den * G, light)))

/-- Deterministic arithmetic encoder loop for `steps` iterations starting at index `k`. -/
@[expose] def arithEncDetLoop (G q' : ℕ) (x : List Bool) (N0 : ℕ → ℕ) (k : ℕ) :
    ℕ → ArithEncState
  | 0 => ((k, 0), (1, (1, [])))
  | m + 1 =>
    let st := arithEncDetLoop G q' x N0 k m
    let idx := st.1.1
    arithEncStep G q' (x.getD idx false) (N0 idx) st

/-- State of the exact-integer arithmetic decoder loop:
`(idx, num_lt, num_eq, den, prefixBits)`. -/
abbrev ArithDecState := (ℕ × ℕ) × (ℕ × (ℕ × List Bool))

/-- One step of the exact-integer arithmetic decoder given target `(vVal, powV)`, light list
`light`, grid denominator `G`, and `N0` for bit `0`. -/
@[expose] def arithDecStep (G vVal powV : ℕ) (light : List (ℕ × Bool)) (N0 : ℕ)
    (st : ArithDecState) : ArithDecState :=
  let idx := st.1.1
  let numLt := st.1.2
  let numEq := st.2.1
  let den := st.2.2.1
  let acc := st.2.2.2
  match light.find? (fun p => p.1 == idx) with
  | some (_, b) => ((idx + 1, numLt), (numEq, (den, acc ++ [b])))
  | none =>
    if (numLt * G + numEq * N0) * powV ≤ vVal * (den * G) then
      ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, acc ++ [true])))
    else
      ((idx + 1, numLt * G), (numEq * N0, (den * G, acc ++ [false])))

/-- Deterministic arithmetic decoder loop for `steps` iterations starting from `y = x.take k`. -/
@[expose] def arithDecDetLoop (G vVal powV : ℕ) (light : List (ℕ × Bool)) (N0 : ℕ → ℕ)
    (k : ℕ) (y : List Bool) : ℕ → ArithDecState
  | 0 => ((k, 0), (1, (1, y)))
  | m + 1 =>
    let st := arithDecDetLoop G vVal powV light N0 k y m
    let idx := st.1.1
    arithDecStep G vVal powV light (N0 idx) st

theorem arithEncStep_eq (G q' : ℕ) (b : Bool) (N0 : ℕ) (st : ArithEncState) :
    arithEncStep G q' b N0 st =
      let idx := st.1.1
      let numLt := st.1.2
      let numEq := st.2.1
      let den := st.2.2.1
      let light := st.2.2.2
      let Nb := if b then G - N0 else N0
      if Nb * q' ≤ 2 * G then
        ((idx + 1, numLt), (numEq, (den, (idx, b) :: light)))
      else if b then
        ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, light)))
      else
        ((idx + 1, numLt * G), (numEq * N0, (den * G, light))) := rfl

theorem arithEncDetLoop_zero (G q' : ℕ) (x : List Bool) (N0 : ℕ → ℕ) (k : ℕ) :
    arithEncDetLoop G q' x N0 k 0 = ((k, 0), (1, (1, []))) := rfl

theorem arithEncDetLoop_succ (G q' : ℕ) (x : List Bool) (N0 : ℕ → ℕ) (k m : ℕ) :
    arithEncDetLoop G q' x N0 k (m + 1) =
      let st := arithEncDetLoop G q' x N0 k m
      arithEncStep G q' (x.getD st.1.1 false) (N0 st.1.1) st := rfl

theorem arithDecStep_eq (G vVal powV : ℕ) (light : List (ℕ × Bool)) (N0 : ℕ)
    (st : ArithDecState) :
    arithDecStep G vVal powV light N0 st =
      let idx := st.1.1
      let numLt := st.1.2
      let numEq := st.2.1
      let den := st.2.2.1
      let acc := st.2.2.2
      match light.find? (fun p => p.1 == idx) with
      | some (_, b) => ((idx + 1, numLt), (numEq, (den, acc ++ [b])))
      | none =>
        if (numLt * G + numEq * N0) * powV ≤ vVal * (den * G) then
          ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, acc ++ [true])))
        else
          ((idx + 1, numLt * G), (numEq * N0, (den * G, acc ++ [false]))) := rfl

theorem arithDecDetLoop_zero (G vVal powV : ℕ) (light : List (ℕ × Bool)) (N0 : ℕ → ℕ)
    (k : ℕ) (y : List Bool) :
    arithDecDetLoop G vVal powV light N0 k y 0 = ((k, 0), (1, (1, y))) := rfl

theorem arithDecDetLoop_succ (G vVal powV : ℕ) (light : List (ℕ × Bool)) (N0 : ℕ → ℕ)
    (k : ℕ) (y : List Bool) (m : ℕ) :
    arithDecDetLoop G vVal powV light N0 k y (m + 1) =
      let st := arithDecDetLoop G vVal powV light N0 k y m
      arithDecStep G vVal powV light (N0 st.1.1) st := rfl

/-- Basic invariants of `arithEncDetLoop`: index tracking, positivity, `num_lt + num_eq ≤ den`,
denominator bound `den ≤ G ^ m`, and light-list consistency. -/
theorem arithEncDetLoop_invariants (G q' : ℕ) (hG : 0 < G) (_hq' : 0 < q')
    (x : List Bool) (N0 : ℕ → ℕ) (hN0 : ∀ i, N0 i ≤ G) (k : ℕ) :
    ∀ m : ℕ,
      let st := arithEncDetLoop G q' x N0 k m
      st.1.1 = k + m ∧
      0 < st.2.1 ∧
      st.1.2 + st.2.1 ≤ st.2.2.1 ∧
      st.2.2.1 ≤ G ^ m ∧
      st.2.2.2.length ≤ m ∧
      (∀ p ∈ st.2.2.2, k ≤ p.1 ∧ p.1 < k + m ∧ p.2 = x.getD p.1 false) ∧
      (∀ j, k ≤ j → j < k + m →
        ((st.2.2.2.find? (fun p => p.1 == j)).isSome ↔
          (if x.getD j false then G - N0 j else N0 j) * q' ≤ 2 * G)) := by
  intro m
  induction m with
  | zero =>
    simp only [arithEncDetLoop, Nat.add_zero, pow_zero, List.length_nil, List.not_mem_nil,
      false_implies, implies_true, true_and, le_refl, zero_lt_one, zero_add]
    intro j hj1 hj2; omega
  | succ m ih =>
    rcases ih with ⟨hidx, heq_pos, hsum_le, hden_le, hllen, hmem, hfind⟩
    set st := arithEncDetLoop G q' x N0 k m
    set b := x.getD st.1.1 false
    set Nb := if b then G - N0 st.1.1 else N0 st.1.1
    have hN0_le : N0 st.1.1 ≤ G := hN0 st.1.1
    have hstep : arithEncDetLoop G q' x N0 k (m + 1) = arithEncStep G q' b (N0 st.1.1) st := rfl
    dsimp only
    rw [hstep]
    unfold arithEncStep
    dsimp only
    by_cases hlight : Nb * q' ≤ 2 * G
    · have hlight' : (if b then G - N0 st.1.1 else N0 st.1.1) * q' ≤ 2 * G := hlight
      rw [ite_eq_left_iff.mpr fun h => absurd hlight' h]
      refine ⟨by dsimp only; omega, heq_pos, hsum_le, ?_, by simp; omega, ?_, ?_⟩
      · calc st.2.2.1 ≤ G ^ m := hden_le
          _ ≤ G ^ m * G := Nat.le_mul_of_pos_right _ hG
          _ = G ^ (m + 1) := by rw [pow_succ]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨by omega, by omega, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem p hp'
          exact ⟨h1, by omega, h3⟩
      · intro j hj1 hj2
        by_cases hjeq : j = k + m
        · subst hjeq
          simp only [List.find?_cons, hidx, beq_self_eq_true, Option.isSome_some, true_iff]
          simpa [b, hidx] using hlight'
        · have hbeq : (st.1.1 == j) = false := beq_false_of_ne (by omega)
          simp only [List.find?_cons, hbeq]
          exact hfind j hj1 (by omega)
    · have hlight' : ¬ ((if b then G - N0 st.1.1 else N0 st.1.1) * q' ≤ 2 * G) := hlight
      rw [ite_eq_right_iff.mpr fun h => absurd h hlight']
      have hNb_pos : 0 < Nb := by
        by_contra h0
        have h0' : Nb = 0 := by omega
        apply hlight; simp [h0']
      have hfind_unch : ∀ j, k ≤ j → j < k + (m + 1) →
          ((st.2.2.2.find? (fun p => p.1 == j)).isSome ↔
            (if x.getD j false then G - N0 j else N0 j) * q' ≤ 2 * G) := by
        intro j hj1 hj2
        by_cases hjeq : j = k + m
        · subst hjeq
          have hnone : st.2.2.2.find? (fun p => p.1 == k + m) = none := by
            rw [List.find?_eq_none]
            intro p hp
            have hp_lt := (hmem p hp).2.1
            simp only [beq_iff_eq]; omega
          rw [hnone]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          simpa [b, hidx] using hlight'
        · exact hfind j hj1 (by omega)
      cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hN0_pos : 0 < N0 st.1.1 := by simpa [Nb, hb] using hNb_pos
        refine ⟨by omega, Nat.mul_pos heq_pos hN0_pos, ?_, ?_, by omega, ?_, hfind_unch⟩
        · calc st.1.2 * G + st.2.1 * N0 st.1.1
              ≤ st.1.2 * G + st.2.1 * G := Nat.add_le_add_left (Nat.mul_le_mul_left _ hN0_le) _
            _ = (st.1.2 + st.2.1) * G := by ring
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum_le
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden_le
        · intro p hp
          obtain ⟨h1, h2, h3⟩ := hmem p hp
          exact ⟨h1, by omega, h3⟩
      · simp only [↓reduceIte]
        have hN1_pos : 0 < G - N0 st.1.1 := by simpa [Nb, hb] using hNb_pos
        refine ⟨by omega, Nat.mul_pos heq_pos hN1_pos, ?_, ?_, by omega, ?_, hfind_unch⟩
        · have hsub_add : st.2.1 * N0 st.1.1 + st.2.1 * (G - N0 st.1.1) = st.2.1 * G := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hN0_le]
          calc st.1.2 * G + st.2.1 * N0 st.1.1 + st.2.1 * (G - N0 st.1.1)
              = (st.1.2 + st.2.1) * G := by rw [add_assoc, hsub_add, ← Nat.add_mul]
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum_le
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden_le
        · intro p hp
          obtain ⟨h1, h2, h3⟩ := hmem p hp
          exact ⟨h1, by omega, h3⟩

/-- Interval nesting of `arithEncDetLoop`: for `m₁ ≤ m₂`, the interval at step `m₂` is contained
in the interval at step `m₁` (expressed in exact `ℕ` cross-multiplied form). -/
theorem arithEncDetLoop_interval_nest (G q' : ℕ) (_hG : 0 < G) (x : List Bool)
    (N0 : ℕ → ℕ) (hN0 : ∀ i, N0 i ≤ G) (k : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    let s₁ := arithEncDetLoop G q' x N0 k m₁
    let s₂ := arithEncDetLoop G q' x N0 k m₂
    s₁.1.2 * s₂.2.2.1 ≤ s₂.1.2 * s₁.2.2.1 ∧
    (s₂.1.2 + s₂.2.1) * s₁.2.2.1 ≤ (s₁.1.2 + s₁.2.1) * s₂.2.2.1 := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := by omega
    subst h0; exact ⟨le_rfl, le_rfl⟩
  | succ m₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨hlo, hhi⟩ := ih (Nat.le_of_lt_succ hlt)
      set s₁ := arithEncDetLoop G q' x N0 k m₁
      set s₂ := arithEncDetLoop G q' x N0 k m₂
      set b := x.getD s₂.1.1 false
      have hN0_le : N0 s₂.1.1 ≤ G := hN0 s₂.1.1
      have hstep : arithEncDetLoop G q' x N0 k (m₂ + 1) = arithEncStep G q' b (N0 s₂.1.1) s₂ := rfl
      dsimp only
      rw [hstep]
      unfold arithEncStep
      dsimp only
      by_cases hlight : (if b then G - N0 s₂.1.1 else N0 s₂.1.1) * q' ≤ 2 * G
      · rw [ite_eq_left_iff.mpr fun h => absurd hlight h]
        exact ⟨hlo, hhi⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlight]
        cases hb : b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · calc s₁.1.2 * (s₂.2.2.1 * G) = s₁.1.2 * s₂.2.2.1 * G := by ring
              _ ≤ s₂.1.2 * s₁.2.2.1 * G := Nat.mul_le_mul_right G hlo
              _ = s₂.1.2 * G * s₁.2.2.1 := by ring
          · calc (s₂.1.2 * G + s₂.2.1 * N0 s₂.1.1) * s₁.2.2.1
                ≤ (s₂.1.2 * G + s₂.2.1 * G) * s₁.2.2.1 :=
                  Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hN0_le) _)
              _ = (s₂.1.2 + s₂.2.1) * s₁.2.2.1 * G := by ring
              _ ≤ (s₁.1.2 + s₁.2.1) * s₂.2.2.1 * G := Nat.mul_le_mul_right G hhi
              _ = (s₁.1.2 + s₁.2.1) * (s₂.2.2.1 * G) := by ring
        · simp only [↓reduceIte]
          constructor
          · calc s₁.1.2 * (s₂.2.2.1 * G) = s₁.1.2 * s₂.2.2.1 * G := by ring
              _ ≤ s₂.1.2 * s₁.2.2.1 * G := Nat.mul_le_mul_right G hlo
              _ = s₂.1.2 * G * s₁.2.2.1 := by ring
              _ ≤ (s₂.1.2 * G + s₂.2.1 * N0 s₂.1.1) * s₁.2.2.1 :=
                Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          · have hsub : s₂.2.1 * N0 s₂.1.1 + s₂.2.1 * (G - N0 s₂.1.1) = s₂.2.1 * G := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hN0_le]
            calc (s₂.1.2 * G + s₂.2.1 * N0 s₂.1.1 + s₂.2.1 * (G - N0 s₂.1.1)) * s₁.2.2.1
                = (s₂.1.2 + s₂.2.1) * s₁.2.2.1 * G := by nlinarith
              _ ≤ (s₁.1.2 + s₁.2.1) * s₂.2.2.1 * G := Nat.mul_le_mul_right G hhi
              _ = (s₁.1.2 + s₁.2.1) * (s₂.2.2.1 * G) := by ring

/-- Exact codeword bit-length `L_v := (den / num_eq).size + 1`. -/
@[expose] def arithCodewordLen (numEq den : ℕ) : ℕ :=
  (den / numEq).size + 1

/-- Exact midpoint integer `vVal := ((2 * num_lt + num_eq) * 2 ^ L_v) / (2 * den)`. -/
@[expose] def arithMidpointVal (numLt numEq den L : ℕ) : ℕ :=
  ((2 * numLt + numEq) * 2 ^ L) / (2 * den)

theorem arithCodewordLen_eq (numEq den : ℕ) :
    arithCodewordLen numEq den = (den / numEq).size + 1 := rfl

theorem arithMidpointVal_eq (numLt numEq den L : ℕ) :
    arithMidpointVal numLt numEq den L = ((2 * numLt + numEq) * 2 ^ L) / (2 * den) := rfl

/-- The midpoint value satisfies `vVal < 2 ^ L` and strictly lies inside
`(num_lt / den, (num_lt + num_eq) / den)` in exact `ℕ` cross-multiplied form. -/
theorem arithMidpointVal_bounds {numLt numEq den : ℕ}
    (heq_pos : 0 < numEq) (hsum_le : numLt + numEq ≤ den) :
    let L := arithCodewordLen numEq den
    let vVal := arithMidpointVal numLt numEq den L
    vVal < 2 ^ L ∧
    numLt * 2 ^ L < vVal * den ∧
    vVal * den < (numLt + numEq) * 2 ^ L := by
  have hden_pos : 0 < den := by omega
  set L := arithCodewordLen numEq den
  set vVal := arithMidpointVal numLt numEq den L
  have hpow_gt : den < 2 ^ (den / numEq).size * numEq := by
    have hlt : den / numEq < 2 ^ (den / numEq).size := Nat.lt_size_self _
    have hge : den / numEq + 1 ≤ 2 ^ (den / numEq).size := hlt
    have hdiv : den < (den / numEq + 1) * numEq := by
      have hmod := Nat.div_add_mod den numEq
      have hlt_mod := Nat.mod_lt den heq_pos
      have : (den / numEq + 1) * numEq = numEq * (den / numEq) + numEq := by ring
      omega
    exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_right numEq hge)
  have h2den_lt : 2 * den < 2 ^ L * numEq := by
    have hL : 2 ^ L = 2 * 2 ^ (den / numEq).size := by
      dsimp only [L, arithCodewordLen]; rw [pow_succ']
    rw [hL, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hpow_gt (by omega)
  have h2d_pos : 0 < 2 * den := by omega
  have hdiv_le : vVal * (2 * den) ≤ (2 * numLt + numEq) * 2 ^ L := Nat.div_mul_le_self _ _
  have hdiv_gt : (2 * numLt + numEq) * 2 ^ L < (vVal + 1) * (2 * den) := by
    have h := Nat.lt_div_mul_add h2d_pos (a := (2 * numLt + numEq) * 2 ^ L)
    simpa [vVal, arithMidpointVal, Nat.succ_mul] using h
  refine ⟨?_, ?_, ?_⟩
  · change vVal < 2 ^ L
    refine Nat.div_lt_of_lt_mul ?_
    have : 2 * numLt + numEq < 2 * den := by omega
    exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos L)
  · change numLt * 2 ^ L < vVal * den
    have h2 : 2 * (numLt * 2 ^ L) < 2 * (vVal * den) := by
      have h1 : (2 * numLt + numEq) * 2 ^ L = 2 * (numLt * 2 ^ L) + 2 ^ L * numEq := by ring
      have h3 : (vVal + 1) * (2 * den) = 2 * (vVal * den) + 2 * den := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  · change vVal * den < (numLt + numEq) * 2 ^ L
    have h2 : 2 * (vVal * den) < 2 * ((numLt + numEq) * 2 ^ L) := by
      have h1 : vVal * (2 * den) = 2 * (vVal * den) := by ring
      have h3 : (2 * numLt + numEq) * 2 ^ L < 2 * ((numLt + numEq) * 2 ^ L) := by
        have hpos : 0 < numEq * 2 ^ L := Nat.mul_pos heq_pos (Nat.two_pow_pos L)
        linarith
      linarith
    exact Nat.lt_of_mul_lt_mul_left h2

/-- Upper bound on `arithCodewordLen numEq den` in terms of `-log₂(numEq / den)`. -/
theorem arithCodewordLen_le_neg_logb {numEq den : ℕ}
    (heq_pos : 0 < numEq) (hle : numEq ≤ den) :
    (arithCodewordLen numEq den : ℝ) ≤
      -Real.logb 2 ((numEq : ℝ) / (den : ℝ)) + 2 := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast lt_of_lt_of_le heq_pos hle
  have heq_real : (0 : ℝ) < (numEq : ℝ) := by exact_mod_cast heq_pos
  have hq_pos : 0 < den / numEq := Nat.div_pos hle heq_pos
  have hsize_pos : 0 < (den / numEq).size := Nat.size_pos.mpr hq_pos
  have h2pow : 2 ^ ((den / numEq).size - 1) ≤ den / numEq :=
    Nat.lt_size.mp (Nat.sub_lt hsize_pos Nat.zero_lt_one)
  have hreal_le : ((2 : ℝ) ^ ((den / numEq).size - 1)) ≤ (den : ℝ) / (numEq : ℝ) := by
    have h1 : 2 ^ ((den / numEq).size - 1) * numEq ≤ den := by
      calc 2 ^ ((den / numEq).size - 1) * numEq ≤ (den / numEq) * numEq :=
            Nat.mul_le_mul_right numEq h2pow
        _ ≤ den := Nat.div_mul_le_self den numEq
    have h2 : ((2 : ℝ) ^ ((den / numEq).size - 1)) * (numEq : ℝ) ≤ (den : ℝ) := by
      exact_mod_cast h1
    exact (le_div_iff₀ heq_real).mpr h2
  have hlog : (((den / numEq).size - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((den : ℝ) / (numEq : ℝ)) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal_le
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hneg : Real.logb 2 ((den : ℝ) / (numEq : ℝ)) = -Real.logb 2 ((numEq : ℝ) / (den : ℝ)) := by
    rw [Real.logb_div hden_pos.ne' heq_real.ne', Real.logb_div heq_real.ne' hden_pos.ne']
    ring
  have hcast : (((den / numEq).size - 1 : ℕ) : ℝ) = ((den / numEq).size : ℝ) - 1 := by
    rw [Nat.cast_sub hsize_pos, Nat.cast_one]
  simp only [arithCodewordLen, Nat.cast_add, Nat.cast_one]
  linarith

/-- **Exact deterministic recovery of `arithDecDetLoop`**: given any consistent grid table
`N0 : ℕ → ℕ` (with `N0 i ≤ G`), running `arithDecDetLoop` on the midpoint `(vVal, 2 ^ L)` and
light list produced by `arithEncDetLoop` recovers `x.take (k + m)` at every step `m ≤ total`,
and in particular recovers `x` completely when `k + total = x.length`. -/
theorem arithDecDetLoop_correct (G q' : ℕ) (hG : 0 < G) (hq' : 0 < q')
    (x : List Bool) (N0 : ℕ → ℕ) (hN0 : ∀ i, N0 i ≤ G) (k total : ℕ)
    (hk : k + total ≤ x.length) :
    let encFinal := arithEncDetLoop G q' x N0 k total
    let L := arithCodewordLen encFinal.2.1 encFinal.2.2.1
    let vVal := arithMidpointVal encFinal.1.2 encFinal.2.1 encFinal.2.2.1 L
    ∀ m ≤ total,
      let encM := arithEncDetLoop G q' x N0 k m
      let decM := arithDecDetLoop G vVal (2 ^ L) encFinal.2.2.2 N0 k (x.take k) m
      decM.1.1 = encM.1.1 ∧
      decM.1.2 = encM.1.2 ∧
      decM.2.1 = encM.2.1 ∧
      decM.2.2.1 = encM.2.2.1 ∧
      decM.2.2.2 = x.take (k + m) := by
  dsimp only
  set encFinal := arithEncDetLoop G q' x N0 k total
  set L := arithCodewordLen encFinal.2.1 encFinal.2.2.1
  set vVal := arithMidpointVal encFinal.1.2 encFinal.2.1 encFinal.2.2.1 L
  obtain ⟨_, hfeq_pos, hfsum_le, _, _, hfmem, hffind⟩ :=
    arithEncDetLoop_invariants G q' hG hq' x N0 hN0 k total
  obtain ⟨_, hv_gt, hv_lt⟩ := arithMidpointVal_bounds hfeq_pos hfsum_le
  have hfden_pos : 0 < encFinal.2.2.1 :=
    lt_of_lt_of_le hfeq_pos (Nat.le_trans (Nat.le_add_left _ _) hfsum_le)
  intro m hm
  induction m with
  | zero =>
    simp [arithEncDetLoop, arithDecDetLoop]
  | succ m ih =>
    obtain ⟨hidx, hlt_eq, heq_eq, hden_eq, hacc_eq⟩ := ih (Nat.le_of_succ_le hm)
    set encM := arithEncDetLoop G q' x N0 k m
    set decM := arithDecDetLoop G vVal (2 ^ L) encFinal.2.2.2 N0 k (x.take k) m
    obtain ⟨hmidx, hmeq_pos, hmsum_le, _, _, _, _⟩ :=
      arithEncDetLoop_invariants G q' hG hq' x N0 hN0 k m
    have hmden_pos : 0 < encM.2.2.1 :=
      lt_of_lt_of_le hmeq_pos (Nat.le_trans (Nat.le_add_left _ _) hmsum_le)
    have hj_lt : k + m < x.length := by omega
    have htake_succ : x.take (k + (m + 1)) = x.take (k + m) ++ [x.getD (k + m) false] := by
      have hgetD : x.getD (k + m) false = x[k + m]'hj_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
      rw [show k + (m + 1) = (k + m) + 1 by omega, List.take_succ_eq_append_getElem hj_lt, hgetD]
    set b := x.getD (k + m) false
    have hdec_step : arithDecDetLoop G vVal (2 ^ L) encFinal.2.2.2 N0 k (x.take k) (m + 1) =
        arithDecStep G vVal (2 ^ L) encFinal.2.2.2 (N0 (k + m)) decM := by
      dsimp only [arithDecDetLoop]
      rw [show decM.1.1 = k + m from hidx.trans hmidx]
    have henc_step : arithEncDetLoop G q' x N0 k (m + 1) =
        arithEncStep G q' b (N0 (k + m)) encM := by
      dsimp only [arithEncDetLoop]
      rw [hmidx]
    rw [hdec_step, henc_step]
    have hfind_iff := hffind (k + m) (by omega) (by omega)
    by_cases hlight : (if b then G - N0 (k + m) else N0 (k + m)) * q' ≤ 2 * G
    · have hisSome : (encFinal.2.2.2.find? (fun p => p.1 == k + m)).isSome = true :=
        hfind_iff.mpr hlight
      rcases Option.isSome_iff_exists.mp hisSome with ⟨⟨j', b'⟩, hfind_eq⟩
      have hmem_p : (j', b') ∈ encFinal.2.2.2 := List.mem_of_find?_eq_some hfind_eq
      have hpred : (j' == k + m) = true :=
        List.find?_some (p := fun p : ℕ × Bool => p.1 == k + m) hfind_eq
      have hj'_eq : j' = k + m := beq_iff_eq.mp hpred
      have hb'_eq : b' = b := by
        have := (hfmem (j', b') hmem_p).2.2
        simpa [hj'_eq, b] using this
      dsimp only [arithDecStep, arithEncStep]
      rw [hidx, hmidx, hfind_eq, hb'_eq]
      rw [ite_eq_left_iff.mpr fun h => absurd hlight h]
      refine ⟨rfl, hlt_eq, heq_eq, hden_eq, ?_⟩
      rw [hacc_eq, htake_succ]
    · have hnone : encFinal.2.2.2.find? (fun p => p.1 == k + m) = none := by
        cases h : encFinal.2.2.2.find? (fun p => p.1 == k + m) with
        | none => rfl
        | some p =>
          exfalso; apply hlight
          exact hfind_iff.mp (by rw [h]; rfl)
      obtain ⟨hnest_lo, hnest_hi⟩ :=
        arithEncDetLoop_interval_nest G q' hG x N0 hN0 k (m₁ := m + 1) (m₂ := total) hm
      dsimp only [arithDecStep, arithEncStep]
      rw [hidx, hmidx, hnone]
      rw [ite_eq_right_iff.mpr fun h => absurd h hlight]
      rw [hlt_eq, heq_eq, hden_eq]
      have hstep_sim : arithEncDetLoop G q' x N0 k (m + 1) =
          if b then ((encM.1.1 + 1, encM.1.2 * G + encM.2.1 * N0 (k + m)),
            (encM.2.1 * (G - N0 (k + m)), (encM.2.2.1 * G, encM.2.2.2)))
          else ((encM.1.1 + 1, encM.1.2 * G),
            (encM.2.1 * N0 (k + m), (encM.2.2.1 * G, encM.2.2.2))) := by
        rw [henc_step]
        dsimp only [arithEncStep]
        exact ite_eq_right_iff.mpr fun h => absurd h hlight
      cases hb : b
      · have hnest_hi' : (encFinal.1.2 + encFinal.2.1) * (encM.2.2.1 * G) ≤
            (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 := by
          simpa [hstep_sim, hb] using hnest_hi
        have hnot_le : ¬ ((encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L ≤
            vVal * (encM.2.2.1 * G)) := by
          intro hcmp
          have h1 : (encFinal.1.2 + encFinal.2.1) * (encM.2.2.1 * G) * 2 ^ L ≤
              (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 * 2 ^ L :=
            Nat.mul_le_mul_right _ hnest_hi'
          have h2 : (encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L * encFinal.2.2.1 ≤
              vVal * (encM.2.2.1 * G) * encFinal.2.2.1 :=
            Nat.mul_le_mul_right _ hcmp
          have h3 : vVal * encFinal.2.2.1 * (encM.2.2.1 * G) <
              (encFinal.1.2 + encFinal.2.1) * 2 ^ L * (encM.2.2.1 * G) :=
            Nat.mul_lt_mul_of_pos_right hv_lt (Nat.mul_pos hmden_pos hG)
          have h12 : (encFinal.1.2 + encFinal.2.1) * (encM.2.2.1 * G) * 2 ^ L ≤
              vVal * (encM.2.2.1 * G) * encFinal.2.2.1 := by
            calc (encFinal.1.2 + encFinal.2.1) * (encM.2.2.1 * G) * 2 ^ L
                ≤ (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 * 2 ^ L := h1
              _ = (encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L * encFinal.2.2.1 :=
                  mul_right_comm _ _ _
              _ ≤ vVal * (encM.2.2.1 * G) * encFinal.2.2.1 := h2
          have hlt' : vVal * (encM.2.2.1 * G) * encFinal.2.2.1 <
              (encFinal.1.2 + encFinal.2.1) * (encM.2.2.1 * G) * 2 ^ L := by
            simpa only [mul_right_comm] using h3
          exact Nat.lt_irrefl _ (lt_of_le_of_lt h12 hlt')
        simp only [hnot_le, ↓reduceIte, Bool.false_eq_true]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        rw [hacc_eq, htake_succ, hb]
      · have hnest_lo' : (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 ≤
            encFinal.1.2 * (encM.2.2.1 * G) := by
          simpa [hstep_sim, hb] using hnest_lo
        have hle_test : (encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L ≤
            vVal * (encM.2.2.1 * G) := by
          have h1 : (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 * 2 ^ L ≤
              encFinal.1.2 * (encM.2.2.1 * G) * 2 ^ L :=
            Nat.mul_le_mul_right _ hnest_lo'
          have h2 : encFinal.1.2 * 2 ^ L * (encM.2.2.1 * G) <
              vVal * encFinal.2.2.1 * (encM.2.2.1 * G) :=
            Nat.mul_lt_mul_of_pos_right hv_gt (Nat.mul_pos hmden_pos hG)
          have h3 : (encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L * encFinal.2.2.1 <
              vVal * (encM.2.2.1 * G) * encFinal.2.2.1 := by
            calc (encM.1.2 * G + encM.2.1 * N0 (k + m)) * 2 ^ L * encFinal.2.2.1
                = (encM.1.2 * G + encM.2.1 * N0 (k + m)) * encFinal.2.2.1 * 2 ^ L :=
                    mul_right_comm _ _ _
              _ ≤ encFinal.1.2 * (encM.2.2.1 * G) * 2 ^ L := h1
              _ = encFinal.1.2 * 2 ^ L * (encM.2.2.1 * G) := mul_right_comm _ _ _
              _ < vVal * encFinal.2.2.1 * (encM.2.2.1 * G) := h2
              _ = vVal * (encM.2.2.1 * G) * encFinal.2.2.1 := mul_right_comm _ _ _
          exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
        simp only [hle_test, ↓reduceIte]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        rw [hacc_eq, htake_succ, hb]

/-- Product-of-conditionals telescoping identity for `prefixCondProb`:
`∏_{i=k}^{k+m-1} D^*(x_i | x_{[i]}) = D^*(x_{[k:k+m]} | x_{[k]})`. -/
theorem prefixCondProb_drop_take_eq_prod (D : PMF (List Bool)) (x : List Bool)
    (hx : x ∈ D.support) (k m : ℕ) (hkm : k + m ≤ x.length) :
    prefixCondProb D ((x.drop k).take m) (x.take k) =
      ∏ j ∈ Finset.range m, prefixCondProb D [x.getD (k + j) false] (x.take (k + j)) := by
  have htake_add : ∀ a b : ℕ, a + b ≤ x.length →
    x.take a ++ (x.drop a).take b = x.take (a + b) := by
    intro a b hab
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hi : i < a
    · have hix : i < x.length := by omega
      simp [hi, hix]
    · have hlen : (x.take a).length = a := by simp; omega
      simp [List.getElem_append, hi, hlen, show a + (i - a) = i by omega]
  have hpref_pos : ∀ r ≤ x.length, 0 < prefixProb D (x.take r) := by
    intro r _
    rw [prefixProb_eq]
    have hle : D x ≤ D.map (fun z => decide (z.take (x.take r).length = x.take r)) true := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ x)
      simp [List.length_take]
    have hpos : 0 < (D x).toReal :=
      ENNReal.toReal_pos (Function.mem_support.mp hx) (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le hpos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
  induction m with
  | zero =>
    simp only [List.take_zero, Finset.prod_range_zero]
    rw [prefixCondProb_eq, List.append_nil, div_self (hpref_pos k (by omega)).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hlt : k + m < x.length := by omega
    have htake_eq : x.take k ++ (x.drop k).take m = x.take (k + m) := htake_add k m (by omega)
    have htake_succ : x.take k ++ (x.drop k).take (m + 1) =
        x.take (k + m) ++ [x.getD (k + m) false] := by
      rw [htake_add k (m + 1) (by omega), show k + (m + 1) = (k + m) + 1 by omega,
        List.take_succ_eq_append_getElem hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [prefixCondProb_eq, prefixCondProb_eq, prefixCondProb_eq, htake_eq, htake_succ]
    have hpos_km := (hpref_pos (k + m) (by omega)).ne'
    have hpos_k := (hpref_pos k (by omega)).ne'
    field_simp [hpos_km, hpos_k]

/-- Lower bound on `num_eq / den` and upper bound on `lightList.length` for `arithEncDetLoop`
when `N0 i / G` approximates `D^*(0 | x_{[i]})` within `1 / q'^2` (`sec_codingthm.tex:195-224`). -/
theorem arithEncDetLoop_prob_and_light_bounds {D : PMF (List Bool)} {x : List Bool}
    (hx : x ∈ D.support) {G q' : ℕ} (hG : 0 < G) (hq' : 2 ≤ q')
    {N0 : ℕ → ℕ} (hN0_le : ∀ i, N0 i ≤ G)
    (hN0_acc : ∀ i < x.length, ∀ b : Bool,
      |((if b then G - N0 i else N0 i : ℕ) : ℝ) / (G : ℝ) -
        prefixCondProb D [b] (x.take i)| ≤ 1 / ((q' : ℝ) ^ 2))
    (k m : ℕ) (hkm : k + m ≤ x.length) :
    let st := arithEncDetLoop G q' x N0 k m
    st.2.2.2.length ≤ lightCountRange D (3 / (q' : ℝ)) x k (k + m) ∧
    (1 - 1 / (q' : ℝ)) ^ m * prefixCondProb D ((x.drop k).take m) (x.take k) ≤
      (st.2.1 : ℝ) / (st.2.2.1 : ℝ) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by positivity
  have hq'_ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (by omega : 1 ≤ q')
  have h1sub_nn : 0 ≤ 1 - 1 / (q' : ℝ) := by
    have : 1 / (q' : ℝ) ≤ 1 := (div_le_one hq'_pos).mpr hq'_ge1
    linarith
  have h1sub_le1 : 1 - 1 / (q' : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (q' : ℝ) := by positivity
    linarith
  have hmain : ∀ r ≤ m,
      let st := arithEncDetLoop G q' x N0 k r
      st.2.2.2.length ≤ lightCountRange D (3 / (q' : ℝ)) x k (k + r) ∧
      (1 - 1 / (q' : ℝ)) ^ r *
        (∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j))) ≤
        (st.2.1 : ℝ) / (st.2.2.1 : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp [arithEncDetLoop, lightCountRange_eq]
    | succ r ih =>
      obtain ⟨hcard_ih, hprod_ih⟩ := ih (Nat.le_of_succ_le hr)
      set st := arithEncDetLoop G q' x N0 k r
      obtain ⟨hidx, heq_pos, _, _, _, _, _⟩ :=
        arithEncDetLoop_invariants G q' hG (by omega) x N0 hN0_le k r
      have hlt_x : k + r < x.length := by omega
      set b := x.getD (k + r) false
      set Nb := if b then G - N0 (k + r) else N0 (k + r)
      have hacc_r := hN0_acc (k + r) hlt_x b
      have hb_eq : b = x[k + r]'hlt_x := by
        simp [b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_x]
      have hcond_nn : 0 ≤ prefixCondProb D [b] (x.take (k + r)) := by
        simp only [prefixCondProb_eq, prefixProb_eq]; positivity
      have hcond_le1 : prefixCondProb D [b] (x.take (k + r)) ≤ 1 := by
        rw [prefixCondProb_eq]
        by_cases h0 : prefixProb D (x.take (k + r)) = 0
        · rw [h0, div_zero]; norm_num
        · have hpos : 0 < prefixProb D (x.take (k + r)) :=
            lt_of_le_of_ne (by rw [prefixProb_eq]; positivity) (Ne.symm h0)
          rw [div_le_one hpos]
          rw [prefixProb_eq, prefixProb_eq]
          refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
          simp only [PMF.map_apply]
          refine tsum_le_tsum fun z => ?_
          rw [List.length_append, List.length_singleton, List.length_take]
          by_cases h1 : z.take (min (k + r) x.length + 1) = x.take (k + r) ++ [b]
          · have h2 : z.take (min (k + r) x.length) = x.take (k + r) := by
              have := congrArg (List.take (min (k + r) x.length)) h1
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)] at this
              calc z.take (min (k + r) x.length)
                  = (x.take (k + r) ++ [b]).take (x.take (k + r)).length := by
                    simpa [List.length_take] using this
                _ = x.take (k + r) := List.take_left
            simp [h1, h2]
          · simp [h1]
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range r,
          prefixCondProb D [x.getD (k + j) false] (x.take (k + j)) :=
        Finset.prod_nonneg fun _ _ => by simp only [prefixCondProb_eq, prefixProb_eq]; positivity
      have hstep_eq : arithEncDetLoop G q' x N0 k (r + 1) =
          arithEncStep G q' b (N0 (k + r)) st := by
        dsimp only [arithEncDetLoop]
        rw [hidx]
      dsimp only
      rw [hstep_eq]
      unfold arithEncStep
      dsimp only
      by_cases hlight : Nb * q' ≤ 2 * G
      · have hlight_bit : IsLightNextBit D (3 / (q' : ℝ)) (x.take (k + r)) (x[k + r]'hlt_x) := by
          rw [IsLightNextBit_iff]
          rw [← hb_eq]
          have hNb_le : (Nb : ℝ) / (G : ℝ) ≤ 2 / (q' : ℝ) := by
            rw [div_le_div_iff₀ hG_pos hq'_pos]
            exact_mod_cast hlight
          have hinv : 1 / ((q' : ℝ) ^ 2) ≤ 1 / (q' : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hq'_pos]
            nlinarith
          have hhi := (abs_sub_le_iff.mp hacc_r).2
          have : (2 : ℝ) / (q' : ℝ) + 1 / (q' : ℝ) = 3 / (q' : ℝ) := by ring
          linarith
        have hcard_succ : lightCountRange D (3 / (q' : ℝ)) x k (k + r) + 1 =
            lightCountRange D (3 / (q' : ℝ)) x k (k + (r + 1)) := by
          classical
          rw [lightCountRange_eq, lightCountRange_eq]
          have hmin1 : min (k + r) x.length = k + r := Nat.min_eq_left (by omega)
          have hmin2 : min (k + (r + 1)) x.length = k + r + 1 := Nat.min_eq_left (by omega)
          have hIco : Finset.Ico k (k + r + 1) = insert (k + r) (Finset.Ico k (k + r)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hmin1, hmin2, hIco, Finset.filter_insert]
          have hpred : ∃ hi : k + r < x.length,
              IsLightNextBit D (3 / (q' : ℝ)) (x.take (k + r)) (x[k + r]'hi) :=
            ⟨hlt_x, hlight_bit⟩
          simp only [hpred, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          intro hmem
          simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
          omega
        have hlight' : (if b then G - N0 (k + r) else N0 (k + r)) * q' ≤ 2 * G := hlight
        rw [ite_eq_left_iff.mpr fun h => absurd hlight' h]
        simp only [List.length_cons]
        refine ⟨by omega, ?_⟩
        rw [pow_succ, Finset.prod_range_succ]
        have hmul_le : (1 - 1 / (q' : ℝ)) * prefixCondProb D [b] (x.take (k + r)) ≤ 1 := by
          nlinarith
        calc (1 - 1 / (q' : ℝ)) ^ r * (1 - 1 / (q' : ℝ)) *
              ((∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j))) *
                prefixCondProb D [b] (x.take (k + r)))
            = ((1 - 1 / (q' : ℝ)) ^ r *
                ∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j))) *
              ((1 - 1 / (q' : ℝ)) * prefixCondProb D [b] (x.take (k + r))) := by ring
          _ ≤ ((1 - 1 / (q' : ℝ)) ^ r *
                ∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k +
                  j))) * 1 :=
              mul_le_mul_of_nonneg_left hmul_le (mul_nonneg (pow_nonneg h1sub_nn r) hprod_nn)
          _ = (1 - 1 / (q' : ℝ)) ^ r *
                ∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j)) :=
              mul_one _
          _ ≤ (st.2.1 : ℝ) / (st.2.2.1 : ℝ) := hprod_ih
      · have hNb_gt : 2 / (q' : ℝ) < (Nb : ℝ) / (G : ℝ) := by
          rw [div_lt_div_iff₀ hq'_pos hG_pos]
          have : 2 * G < Nb * q' := by omega
          exact_mod_cast this
        have hnotlight : 1 / (q' : ℝ) < prefixCondProb D [b] (x.take (k + r)) := by
          have hhi := (abs_sub_le_iff.mp hacc_r).1
          have hinv : 1 / ((q' : ℝ) ^ 2) ≤ 1 / (q' : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hq'_pos]; nlinarith
          have : (2 : ℝ) / (q' : ℝ) - 1 / (q' : ℝ) = 1 / (q' : ℝ) := by ring
          linarith
        have hmult : (1 - 1 / (q' : ℝ)) * prefixCondProb D [b] (x.take (k + r)) ≤
            (Nb : ℝ) / (G : ℝ) := by
          have hlo := (abs_sub_le_iff.mp hacc_r).2
          have hmul : 1 / ((q' : ℝ) ^ 2) ≤
              (1 / (q' : ℝ)) * prefixCondProb D [b] (x.take (k + r)) := by
            have : 1 / ((q' : ℝ) ^ 2) = (1 / (q' : ℝ)) * (1 / (q' : ℝ)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hnotlight.le (by positivity)
          nlinarith
        have hcard_le : lightCountRange D (3 / (q' : ℝ)) x k (k + r) ≤
            lightCountRange D (3 / (q' : ℝ)) x k (k + (r + 1)) :=
          lightCountRange_mono_interval D _ x le_rfl (by omega)
        have hlight' : ¬ ((if b then G - N0 (k + r) else N0 (k + r)) * q' ≤ 2 * G) := hlight
        rw [ite_eq_right_iff.mpr fun h => absurd h hlight']
        have hfrac_eq :
            (((if b then ((st.1.1 + 1, st.1.2 * G + st.2.1 * N0 (k + r)),
                (st.2.1 * (G - N0 (k + r)), (st.2.2.1 * G, st.2.2.2)))
              else ((st.1.1 + 1, st.1.2 * G),
                (st.2.1 * N0 (k + r), (st.2.2.1 * G, st.2.2.2)))).2.1 : ℕ) : ℝ) /
            (((if b then ((st.1.1 + 1, st.1.2 * G + st.2.1 * N0 (k + r)),
                (st.2.1 * (G - N0 (k + r)), (st.2.2.1 * G, st.2.2.2)))
              else ((st.1.1 + 1, st.1.2 * G),
                (st.2.1 * N0 (k + r), (st.2.2.1 * G, st.2.2.2)))).2.2.1 : ℕ) : ℝ) =
            ((st.2.1 : ℝ) / (st.2.2.1 : ℝ)) * ((Nb : ℝ) / (G : ℝ)) := by
          cases hb : b <;> simp only [Nb, hb, ↓reduceIte, Bool.false_eq_true, Nat.cast_mul] <;> ring
        have hlen_eq :
            (if b then ((st.1.1 + 1, st.1.2 * G + st.2.1 * N0 (k + r)),
              (st.2.1 * (G - N0 (k + r)), (st.2.2.1 * G, st.2.2.2)))
            else ((st.1.1 + 1, st.1.2 * G),
              (st.2.1 * N0 (k + r), (st.2.2.1 * G, st.2.2.2)))).2.2.2.length =
            st.2.2.2.length := by cases hb : b <;> rfl
        rw [hlen_eq, hfrac_eq, pow_succ, Finset.prod_range_succ]
        refine ⟨hcard_ih.trans hcard_le, ?_⟩
        have hprod_mul : (1 - 1 / (q' : ℝ)) ^ r * (1 - 1 / (q' : ℝ)) *
            ((∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j))) *
              prefixCondProb D [b] (x.take (k + r))) =
            ((1 - 1 / (q' : ℝ)) ^ r *
              ∏ j ∈ Finset.range r, prefixCondProb D [x.getD (k + j) false] (x.take (k + j))) *
            ((1 - 1 / (q' : ℝ)) * prefixCondProb D [b] (x.take (k + r))) := by ring
        rw [hprod_mul]
        exact mul_le_mul hprod_ih hmult (mul_nonneg h1sub_nn hcond_nn)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨h1, h2⟩ := hmain m le_rfl
  rw [← prefixCondProb_drop_take_eq_prod D x hx k m hkm] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2409_12744
