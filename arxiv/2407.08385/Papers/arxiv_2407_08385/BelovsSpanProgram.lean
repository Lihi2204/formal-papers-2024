module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Paturi
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_08385.ChebyshevMatrixLipschitz

/-!
# Belovs Dual Adversary and Orthogonal-Projection Span Program for `PrMaj_{2 s} ∘ g`

This module proves Link 4 of the proof of Theorem 2.10 (`DavidBGK18`) under standard Lean axioms:

* **Belovs 1D dual adversary** for `PrMaj_{2 s}` against `PrOR_s` queries (`S ⊆ [2s]`,
  `1 ≤ |S| ≤ s`) with exact inner product `1` and uniform witness norm `≤ 2 √(s + 1)`.
* **Canonical orthogonal-projection real symmetric span program** combined with the Chebyshev
  matrix filter from `ChebyshevMatrixLipschitz.lean`, converting any `1/3`-promise approximator
  of `PrOR_s ∘ g` of degree `D` into a `1/3`-promise approximator of `PrMaj_{2 s} ∘ g` of degree
  `O(√s · log(s + 1) · D)` (`prMaj_comp_of_prOR_comp`).
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Matrix Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal Polynomial

/-! ### Part 1: Belovs 1D dual adversary for `PrMaj_{2 s}` vs `PrOR_s` -/

/-- The family of non-empty subsets of `Fin (2 * s)` of size at most `s`. -/
private abbrev QuerySet (s : ℕ) := {S : Finset (Fin (2 * s)) // 1 ≤ #S ∧ #S ≤ s}

private noncomputable def belovsAlpha (s r : ℕ) : ℝ :=
  Real.sqrt ((1 / (s.choose r : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))))

private noncomputable def belovsBeta (s r : ℕ) : ℝ :=
  Real.sqrt ((1 / (s.choose r : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)))

private noncomputable def belovsU (s : ℕ) (x : Finset (Fin (2 * s))) (S : QuerySet s) : ℝ :=
  if Disjoint x S.1 then belovsAlpha s #S.1 else 0

private noncomputable def belovsV (s : ℕ) (y : Finset (Fin (2 * s))) (S : QuerySet s) : ℝ :=
  if #(y ∩ S.1) = 1 then belovsBeta s #S.1 else 0

private theorem belovsAlpha_mul_belovsBeta {s r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    belovsAlpha s r * belovsBeta s r = 1 / ((r : ℝ) * (s.choose r : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hch_pos : (0 : ℝ) < (s.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrs
  unfold belovsAlpha belovsBeta
  rw [← Real.sqrt_mul (by positivity)]
  have hprod_in :
      (1 / (s.choose r : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) *
        ((1 / (s.choose r : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3))) =
      (1 / ((r : ℝ) * (s.choose r : ℝ))) ^ 2 := by
    have hsqrt_prod :
        Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) *
          Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)) = 1 / (r : ℝ) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) *
          ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)) = (1 / (r : ℝ) ^ 2) ^ 2 := by
        have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hs_pos.ne', hr_pos.ne', hs1]
      rw [hsimp, Real.sqrt_sq (by positivity)]
    calc (1 / (s.choose r : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) *
            ((1 / (s.choose r : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)))
        = (1 / (s.choose r : ℝ)) ^ 2 *
            (Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) *
              Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3))) := by ring
      _ = (1 / (s.choose r : ℝ)) ^ 2 * (1 / (r : ℝ) ^ 2) := by rw [hsqrt_prod]
      _ = (1 / ((r : ℝ) * (s.choose r : ℝ))) ^ 2 := by ring
  rw [hprod_in, Real.sqrt_sq (by positivity)]

private theorem sum_choose_div_choose {s t : ℕ} (ht : t < s) :
    ∑ j ∈ range (t + 1), (t.choose j : ℝ) / ((s - 1).choose j : ℝ) =
      (s : ℝ) / ((s - t : ℕ) : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hst_pos : (0 : ℝ) < ((s - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - t by omega)
  have hstep (j : ℕ) (hj : j ∈ range (t + 1)) :
      ((s - t : ℕ) : ℝ) / (s : ℝ) * ((t.choose j : ℝ) / ((s - 1).choose j : ℝ)) =
        (t.choose j : ℝ) / (s.choose j : ℝ) -
          (t.choose (j + 1) : ℝ) / (s.choose (j + 1) : ℝ) := by
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hch_s : (0 : ℝ) < (s.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ s)
    have hch_s1 : (0 : ℝ) < (s.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ s)
    have hch_sm1 : (0 : ℝ) < ((s - 1).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ s - 1)
    have hnat_t : (t.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (t.choose j : ℝ) * ((t - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq t j
    have hnat_s : (s.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq s j
    have hnat_sm1 : (s : ℝ) * ((s - 1).choose j : ℝ) =
        (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) := by
      have h1 : s * (s - 1).choose j = s.choose (j + 1) * (j + 1) := by
        have := Nat.add_one_mul_choose_eq (s - 1) j
        rwa [show s - 1 + 1 = s by omega] at this
      have h2 := Nat.choose_succ_right_eq s j
      exact_mod_cast h1.trans h2
    have hjp1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub_eq : ((s - j : ℕ) : ℝ) - ((t - j : ℕ) : ℝ) = ((s - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ s), Nat.cast_sub hjt, Nat.cast_sub ht.le]; ring
    field_simp [hs_pos.ne', hch_s.ne', hch_s1.ne', hch_sm1.ne']
    have hL : ((s - t : ℕ) : ℝ) * (t.choose j : ℝ) * (s.choose j : ℝ) * (s.choose (j + 1) : ℝ) *
        ((j + 1 : ℕ) : ℝ) =
        ((s - t : ℕ) : ℝ) * (t.choose j : ℝ) * (s.choose j : ℝ) *
          ((s.choose j : ℝ) * ((s - j : ℕ) : ℝ)) := by
      rw [mul_assoc, hnat_s]
    have hR : ((t.choose j : ℝ) * (s.choose (j + 1) : ℝ) -
          (t.choose (j + 1) : ℝ) * (s.choose j : ℝ)) * ((s : ℝ) * ((s - 1).choose j : ℝ)) *
        ((j + 1 : ℕ) : ℝ) =
        ((t.choose j : ℝ) * ((s.choose j : ℝ) * ((s - j : ℕ) : ℝ)) -
          (t.choose j : ℝ) * ((t - j : ℕ) : ℝ) * (s.choose j : ℝ)) *
          ((s.choose j : ℝ) * ((s - j : ℕ) : ℝ)) := by
      rw [hnat_sm1]
      linear_combination (t.choose j : ℝ) * (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) * hnat_s -
        (s.choose j : ℝ) * (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) * hnat_t
    have hEq : ((s - t : ℕ) : ℝ) * (t.choose j : ℝ) * (s.choose j : ℝ) * (s.choose (j + 1) : ℝ) *
        ((j + 1 : ℕ) : ℝ) =
        ((t.choose j : ℝ) * (s.choose (j + 1) : ℝ) -
          (t.choose (j + 1) : ℝ) * (s.choose j : ℝ)) * ((s : ℝ) * ((s - 1).choose j : ℝ)) *
        ((j + 1 : ℕ) : ℝ) := by
      rw [hL, hR, ← hsub_eq]; ring
    exact mul_right_cancel₀ hjp1 (by linear_combination hEq)
  have htel : ((s - t : ℕ) : ℝ) / (s : ℝ) *
      ∑ j ∈ range (t + 1), (t.choose j : ℝ) / ((s - 1).choose j : ℝ) = 1 := by
    rw [mul_sum]
    have hcongr : ∑ j ∈ range (t + 1),
        ((s - t : ℕ) : ℝ) / (s : ℝ) * ((t.choose j : ℝ) / ((s - 1).choose j : ℝ)) =
        ∑ j ∈ range (t + 1), ((t.choose j : ℝ) / (s.choose j : ℝ) -
          (t.choose (j + 1) : ℝ) / (s.choose (j + 1) : ℝ)) :=
      sum_congr rfl hstep
    rw [hcongr, sum_range_sub' (fun j => (t.choose j : ℝ) / (s.choose j : ℝ)) (t + 1)]
    simp
  rw [eq_div_iff hst_pos.ne']
  have := congrArg ((s : ℝ) * ·) htel
  have hL : (s : ℝ) * (((s - t : ℕ) : ℝ) / (s : ℝ) *
      ∑ j ∈ range (t + 1), (t.choose j : ℝ) / ((s - 1).choose j : ℝ)) =
      (∑ j ∈ range (t + 1), (t.choose j : ℝ) / ((s - 1).choose j : ℝ)) * ((s - t : ℕ) : ℝ) := by
    field_simp [hs_pos.ne']
  linarith

private theorem sum_inv_sqrt_le (s : ℕ) :
    ∑ r ∈ Icc 1 s, (1 : ℝ) / Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
  have hterm (r : ℕ) (hr : r ∈ Icc 1 s) :
      (1 : ℝ) / Real.sqrt (r : ℝ) ≤ 2 * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hr_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr1)
    have hdiff : (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) *
        (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ)) = 1 := by
      have hsq1 : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
      have hsq2 : Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 = (r : ℝ) - 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hr1, Nat.cast_one]
      nlinarith only [hsq1, hsq2]
    have hle2 : Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      have : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
      linarith
    rw [div_le_iff₀ hr_pos]
    have hsub_nn : 0 ≤ Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) :=
      sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1))
    nlinarith only [hdiff, hle2, hsub_nn]
  calc ∑ r ∈ Icc 1 s, (1 : ℝ) / Real.sqrt (r : ℝ)
      ≤ ∑ r ∈ Icc 1 s, 2 * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) :=
        sum_le_sum hterm
    _ = 2 * ∑ k ∈ range s, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        rw [← mul_sum]; congr 1
        refine sum_bij (fun r _ => r - 1) (fun r hr => mem_range.2 (by
          have := mem_Icc.1 hr; omega)) (fun a ha b hb h => by
          have := mem_Icc.1 ha; have := mem_Icc.1 hb; omega) (fun k hk =>
          ⟨k + 1, mem_Icc.2 ⟨by omega, by have := mem_range.1 hk; omega⟩, by omega⟩) (fun r hr => by
          have := mem_Icc.1 hr; congr 2; exact_mod_cast (by omega : r = r - 1 + 1))
    _ = 2 * Real.sqrt (s : ℝ) := by
        rw [sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ)) s]; simp

private theorem belovs_inner_eq_one {s : ℕ} (hs : 1 ≤ s)
    {x y : Finset (Fin (2 * s))} (hx : #x = s) (hy : #y = s + 1) :
    ∑ S : QuerySet s, belovsU s x S * belovsV s y S = 1 := by
  classical
  set A : Finset (Fin (2 * s)) := y \ x
  set B : Finset (Fin (2 * s)) := univ \ (x ∪ y)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    have hiy : i ∈ y := (mem_sdiff.1 hiA).1
    exact (mem_sdiff.1 hiB).2 (mem_union_right x hiy)
  have hxy_inter_pos : 1 ≤ #(x ∩ y) := by
    have hu := card_union_add_card_inter x y
    have hle : #(x ∪ y) ≤ 2 * s := (card_le_univ _).trans (by simp)
    omega
  have hxy_inter_le : #(x ∩ y) ≤ s := (card_le_card inter_subset_left).trans hx.le
  set t : ℕ := #(x ∩ y) - 1
  have ht_lt : t < s := by omega
  have hA_card : #A = s - t := by
    have h1 := card_sdiff_add_card_inter y x
    dsimp only [A]; rw [inter_comm] at h1; omega
  have hB_card : #B = t := by
    have h1 : #(x ∪ y) + #(x ∩ y) = 2 * s + 1 := by
      have := card_union_add_card_inter x y; omega
    have h2 : #B = 2 * s - #(x ∪ y) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hsum_active : ∑ S : QuerySet s, belovsU s x S * belovsV s y S =
      ∑ S ∈ univ.filter (fun S : QuerySet s => Disjoint x S.1 ∧ #(y ∩ S.1) = 1),
        1 / ((#S.1 : ℝ) * (s.choose #S.1 : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (QuerySet s)))
      (p := fun S : QuerySet s => Disjoint x S.1 ∧ #(y ∩ S.1) = 1)]
    have hzero : ∑ S ∈ univ.filter (fun S : QuerySet s => ¬(Disjoint x S.1 ∧ #(y ∩ S.1) = 1)),
        belovsU s x S * belovsV s y S = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have hnot := (mem_filter.1 hS).2
      dsimp only [belovsU, belovsV]
      by_cases h1 : Disjoint x S.1
      · have h2 : #(y ∩ S.1) ≠ 1 := fun h => hnot ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    rw [hzero, add_zero]
    refine sum_congr rfl fun S hS => ?_
    have ⟨h1, h2⟩ := (mem_filter.1 hS).2
    dsimp only [belovsU, belovsV]
    simp only [h1, h2, ↓reduceIte]
    exact belovsAlpha_mul_belovsBeta S.2.1 S.2.2
  rw [hsum_active]
  have hbij : ∑ S ∈ univ.filter (fun S : QuerySet s => Disjoint x S.1 ∧ #(y ∩ S.1) = 1),
      (1 : ℝ) / ((#S.1 : ℝ) * (s.choose #S.1 : ℝ)) =
      ∑ p ∈ A ×ˢ B.powerset,
        (1 : ℝ) / (((#p.2 + 1 : ℕ) : ℝ) * (s.choose (#p.2 + 1) : ℝ)) := by
    symm
    refine sum_bij
      (fun p hp =>
        let T := insert p.1 p.2
        have hpA : p.1 ∈ A := (mem_product.1 hp).1
        have hpB : p.2 ⊆ B := mem_powerset.1 (mem_product.1 hp).2
        have hna : p.1 ∉ p.2 := fun h =>
          Finset.disjoint_left.1 hAB_disj hpA (hpB h)
        ⟨T, ⟨by rw [card_insert_of_notMem hna]; omega,
             by rw [card_insert_of_notMem hna]; have := card_le_card hpB; omega⟩⟩)
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun S hS => ?_) (fun p hp => ?_)
    · have hpA : p.1 ∈ A := (mem_product.1 hp).1
      have hpB : p.2 ⊆ B := mem_powerset.1 (mem_product.1 hp).2
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro i hix hiT
        rcases mem_insert.1 hiT with rfl | hi2
        · exact (mem_sdiff.1 hpA).2 hix
        · exact (mem_sdiff.1 (hpB hi2)).2 (mem_union_left y hix)
      · have hinter : y ∩ insert p.1 p.2 = {p.1} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hiy, rfl | hi2⟩
            · rfl
            · exact ((mem_sdiff.1 (hpB hi2)).2 (mem_union_right x hiy)).elim
          · rintro rfl; exact ⟨(mem_sdiff.1 hpA).1, Or.inl rfl⟩
        rw [hinter, card_singleton]
    · have hp₁A : p₁.1 ∈ A := (mem_product.1 hp₁).1
      have hp₁B : p₁.2 ⊆ B := mem_powerset.1 (mem_product.1 hp₁).2
      have hp₂A : p₂.1 ∈ A := (mem_product.1 hp₂).1
      have hp₂B : p₂.2 ⊆ B := mem_powerset.1 (mem_product.1 hp₂).2
      have hset : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Subtype.val heq
      have h1_eq : p₁.1 = p₂.1 := by
        have hmem : p₁.1 ∈ insert p₂.1 p₂.2 := hset ▸ mem_insert_self p₁.1 p₁.2
        rcases mem_insert.1 hmem with h | h
        · exact h
        · exact (Finset.disjoint_left.1 hAB_disj hp₁A (hp₂B h)).elim
      have h2_eq : p₁.2 = p₂.2 := by
        ext i
        have hmem : i ∈ insert p₁.1 p₁.2 ↔ i ∈ insert p₂.1 p₂.2 := by rw [hset]
        simp only [mem_insert] at hmem
        constructor
        · intro hi
          have hne : i ≠ p₂.1 := fun h =>
            Finset.disjoint_left.1 hAB_disj hp₂A (h ▸ hp₁B hi)
          exact (hmem.1 (Or.inr hi)).resolve_left hne
        · intro hi
          have hne : i ≠ p₁.1 := fun h =>
            Finset.disjoint_left.1 hAB_disj hp₁A (h ▸ hp₂B hi)
          exact (hmem.2 (Or.inr hi)).resolve_left hne
      exact Prod.ext h1_eq h2_eq
    · obtain ⟨hdisj, hcard1⟩ := (mem_filter.1 hS).2
      obtain ⟨a, ha_eq⟩ := card_eq_one.1 hcard1
      have ha_mem : a ∈ y ∩ S.1 := ha_eq ▸ mem_singleton_self a
      have haA : a ∈ A := mem_sdiff.2 ⟨(mem_inter.1 ha_mem).1,
        fun h => Finset.disjoint_left.1 hdisj h (mem_inter.1 ha_mem).2⟩
      set T := S.1.erase a
      have hTB : T ⊆ B := by
        intro i hi
        have hne : i ≠ a := (mem_erase.1 hi).1
        have hiS : i ∈ S.1 := (mem_erase.1 hi).2
        refine mem_sdiff.2 ⟨mem_univ i, fun hu => ?_⟩
        rcases mem_union.1 hu with hix | hiy
        · exact Finset.disjoint_left.1 hdisj hix hiS
        · have : i ∈ ({a} : Finset (Fin (2 * s))) := ha_eq ▸ mem_inter.2 ⟨hiy, hiS⟩
          exact hne (mem_singleton.1 this)
      refine ⟨(a, T), mem_product.2 ⟨haA, mem_powerset.2 hTB⟩, ?_⟩
      apply Subtype.ext
      exact insert_erase (mem_inter.1 ha_mem).2
    · have hpA : p.1 ∈ A := (mem_product.1 hp).1
      have hpB : p.2 ⊆ B := mem_powerset.1 (mem_product.1 hp).2
      have hna : p.1 ∉ p.2 := fun h => Finset.disjoint_left.1 hAB_disj hpA (hpB h)
      simp only [card_insert_of_notMem hna]
  rw [hbij, sum_product]; dsimp only; rw [sum_const, hA_card, nsmul_eq_mul]
  have hgroup : ∑ T ∈ B.powerset,
      (1 : ℝ) / (((#T + 1 : ℕ) : ℝ) * (s.choose (#T + 1) : ℝ)) =
      ∑ j ∈ range (t + 1), (t.choose j : ℝ) *
        ((1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (s.choose (j + 1) : ℝ))) := by
    have hpart : B.powerset = (range (t + 1)).biUnion (fun j => B.powersetCard j) := by
      ext T
      simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · intro hT; exact ⟨#T, Nat.lt_succ_of_le ((card_le_card hT).trans hB_card.le), hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    have hdisj_p : Set.PairwiseDisjoint (range (t + 1) : Set ℕ) (fun j => B.powersetCard j) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]; intro T h1 h2
      have := (mem_powersetCard.1 h1).2; have := (mem_powersetCard.1 h2).2; omega
    rw [hpart, sum_biUnion hdisj_p]
    refine sum_congr rfl fun j _ => ?_
    have hconst : ∑ T ∈ B.powersetCard j,
        (1 : ℝ) / (((#T + 1 : ℕ) : ℝ) * (s.choose (#T + 1) : ℝ)) =
        ∑ _T ∈ B.powersetCard j, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (s.choose (j + 1) : ℝ)) :=
      sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).2]
    rw [hconst, sum_const, card_powersetCard, hB_card, nsmul_eq_mul]
  rw [hgroup]
  have hrew : ∑ j ∈ range (t + 1), (t.choose j : ℝ) *
      ((1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (s.choose (j + 1) : ℝ))) =
      ((s : ℝ)⁻¹) * ∑ j ∈ range (t + 1), (t.choose j : ℝ) / ((s - 1).choose j : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hnat : ((j + 1 : ℕ) : ℝ) * (s.choose (j + 1) : ℝ) = (s : ℝ) * ((s - 1).choose j : ℝ) := by
      have h1 := Nat.add_one_mul_choose_eq (s - 1) j
      rw [show s - 1 + 1 = s by omega] at h1
      exact_mod_cast (mul_comm _ _).trans h1.symm
    rw [hnat]; ring
  rw [hrew, sum_choose_div_choose ht_lt]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hst_pos : (0 : ℝ) < ((s - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - t by omega)
  field_simp [hs_pos.ne', hst_pos.ne']

private theorem belovs_u_norm_sq {s : ℕ} (hs : 1 ≤ s)
    {x : Finset (Fin (2 * s))} (hx : #x = s) :
    ∑ S : QuerySet s, belovsU s x S ^ 2 ≤ 2 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
  classical
  set C : Finset (Fin (2 * s)) := univ \ x
  have hC_card : #C = s := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hx]; omega
  have hsum_filt : ∑ S : QuerySet s, belovsU s x S ^ 2 =
      ∑ S ∈ univ.filter (fun S : QuerySet s => Disjoint x S.1),
        (1 / (s.choose #S.1 : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (#S.1 : ℝ))) := by
    rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (QuerySet s)))
      (p := fun S : QuerySet s => Disjoint x S.1)]
    have h0 : ∑ S ∈ univ.filter (fun S : QuerySet s => ¬Disjoint x S.1), belovsU s x S ^ 2 = 0 :=
      sum_eq_zero fun S hS => by simp [belovsU, (mem_filter.1 hS).2]
    rw [h0, add_zero]
    refine sum_congr rfl fun S hS => ?_
    have hdisj := (mem_filter.1 hS).2
    simp only [belovsU, hdisj, ↓reduceIte, belovsAlpha]
    exact Real.sq_sqrt (by positivity)
  rw [hsum_filt]
  have hbij : ∑ S ∈ univ.filter (fun S : QuerySet s => Disjoint x S.1),
      (1 / (s.choose #S.1 : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (#S.1 : ℝ))) =
      ∑ T ∈ C.powerset.erase ∅,
        (1 / (s.choose #T : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (#T : ℝ))) := by
    symm
    refine sum_bij
      (fun T hT =>
        have hTC : T ⊆ C := mem_powerset.1 (mem_erase.1 hT).2
        have hne : T ≠ ∅ := (mem_erase.1 hT).1
        ⟨T, ⟨Nat.succ_le_of_lt (card_pos.2 (nonempty_iff_ne_empty.2 hne)),
             (card_le_card hTC).trans hC_card.le⟩⟩)
      (fun T hT => mem_filter.2 ⟨mem_univ _, by
        rw [Finset.disjoint_left]; intro i hix hiT
        exact (mem_sdiff.1 (mem_powerset.1 (mem_erase.1 hT).2 hiT)).2 hix⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun S hS => by
        have hdisj := (mem_filter.1 hS).2
        have hSC : S.1 ⊆ C := fun i hi => mem_sdiff.2 ⟨mem_univ i, fun h =>
          Finset.disjoint_left.1 hdisj h hi⟩
        have hne : S.1 ≠ ∅ := by intro h0; have := S.2.1; rw [h0, card_empty] at this; omega
        exact ⟨S.1, mem_erase.2 ⟨hne, mem_powerset.2 hSC⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hpart : C.powerset.erase ∅ = (Icc 1 s).biUnion (fun r => C.powersetCard r) := by
    ext T; simp only [mem_erase, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hne, hTC⟩
      exact ⟨#T, ⟨Nat.succ_le_of_lt (card_pos.2 (nonempty_iff_ne_empty.2 hne)),
        (card_le_card hTC).trans hC_card.le⟩, hTC, rfl⟩
    · rintro ⟨r, ⟨hr1, _⟩, hTC, hrT⟩
      exact ⟨by intro h0; rw [h0, card_empty] at hrT; omega, hTC⟩
  have hdisj_p : Set.PairwiseDisjoint (Icc 1 s : Set ℕ) (fun r => C.powersetCard r) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]; intro T h1 h2
    have := (mem_powersetCard.1 h1).2; have := (mem_powersetCard.1 h2).2; omega
  rw [hpart, sum_biUnion hdisj_p]
  have hstep (r : ℕ) (hr : r ∈ Icc 1 s) :
      ∑ T ∈ C.powersetCard r,
        (1 / (s.choose #T : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (#T : ℝ))) =
      Real.sqrt (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * ((1 : ℝ) / Real.sqrt (r : ℝ)) := by
    have hconst : ∑ T ∈ C.powersetCard r,
        (1 / (s.choose #T : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (#T : ℝ))) =
        ∑ _T ∈ C.powersetCard r,
          (1 / (s.choose r : ℝ)) * Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) :=
      sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).2]
    rw [hconst, sum_const, card_powersetCard, hC_card, nsmul_eq_mul]
    have hch : (s.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (mem_Icc.1 hr).2).ne'
    have hsplit_sqrt : Real.sqrt ((s + 1 : ℝ) / ((s : ℝ) * (r : ℝ))) =
        Real.sqrt (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * ((1 : ℝ) / Real.sqrt (r : ℝ)) := by
      have hrew : (s + 1 : ℝ) / ((s : ℝ) * (r : ℝ)) =
          (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * (1 / (r : ℝ)) := by push_cast; ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hsplit_sqrt]; field_simp [hch]
  rw [sum_congr rfl hstep, ← mul_sum]
  have hle := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le s)
    (Real.sqrt_nonneg (((s + 1 : ℕ) : ℝ) / (s : ℝ)))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsimp : Real.sqrt (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * (2 * Real.sqrt (s : ℝ)) =
      2 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hsn : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
    field_simp [hsn]
  linarith

private theorem belovs_v_norm_sq {s : ℕ} (hs : 1 ≤ s)
    {y : Finset (Fin (2 * s))} (hy : #y = s + 1) :
    ∑ S : QuerySet s, belovsV s y S ^ 2 ≤ 2 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
  classical
  set D : Finset (Fin (2 * s)) := univ \ y
  have hD_card : #D = s - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hy]; omega
  have hyD_disj : Disjoint y D := disjoint_sdiff
  have hsum_filt : ∑ S : QuerySet s, belovsV s y S ^ 2 =
      ∑ S ∈ univ.filter (fun S : QuerySet s => #(y ∩ S.1) = 1),
        (1 / (s.choose #S.1 : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (#S.1 : ℝ) ^ 3)) := by
    rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (QuerySet s)))
      (p := fun S : QuerySet s => #(y ∩ S.1) = 1)]
    have h0 : ∑ S ∈ univ.filter (fun S : QuerySet s => ¬#(y ∩ S.1) = 1), belovsV s y S ^ 2 = 0 :=
      sum_eq_zero fun S hS => by simp [belovsV, (mem_filter.1 hS).2]
    rw [h0, add_zero]
    refine sum_congr rfl fun S hS => ?_
    have h1 := (mem_filter.1 hS).2
    simp only [belovsV, h1, ↓reduceIte, belovsBeta]
    exact Real.sq_sqrt (by positivity)
  rw [hsum_filt]
  have hbij : ∑ S ∈ univ.filter (fun S : QuerySet s => #(y ∩ S.1) = 1),
      (1 / (s.choose #S.1 : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (#S.1 : ℝ) ^ 3)) =
      ∑ p ∈ y ×ˢ D.powerset,
        (1 / (s.choose (#p.2 + 1) : ℝ)) *
          Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * ((#p.2 + 1 : ℕ) : ℝ) ^ 3)) := by
    symm
    refine sum_bij
      (fun p hp =>
        have hpy : p.1 ∈ y := (mem_product.1 hp).1
        have hpD : p.2 ⊆ D := mem_powerset.1 (mem_product.1 hp).2
        have hna : p.1 ∉ p.2 := fun h => Finset.disjoint_left.1 hyD_disj hpy (hpD h)
        ⟨insert p.1 p.2, ⟨by rw [card_insert_of_notMem hna]; omega,
          by rw [card_insert_of_notMem hna]; have := card_le_card hpD; omega⟩⟩)
      (fun p hp => by
        have hpy : p.1 ∈ y := (mem_product.1 hp).1
        have hpD : p.2 ⊆ D := mem_powerset.1 (mem_product.1 hp).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hinter : y ∩ insert p.1 p.2 = {p.1} := by
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hiy, rfl | hi2⟩
            · rfl
            · exact (Finset.disjoint_left.1 hyD_disj hiy (hpD hi2)).elim
          · rintro rfl; exact ⟨hpy, Or.inl rfl⟩
        rw [hinter, card_singleton])
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hp₁y : p₁.1 ∈ y := (mem_product.1 hp₁).1
        have hp₁D : p₁.2 ⊆ D := mem_powerset.1 (mem_product.1 hp₁).2
        have hp₂y : p₂.1 ∈ y := (mem_product.1 hp₂).1
        have hp₂D : p₂.2 ⊆ D := mem_powerset.1 (mem_product.1 hp₂).2
        have hset : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Subtype.val heq
        have h1 : p₁.1 = p₂.1 := by
          rcases mem_insert.1 (hset ▸ mem_insert_self p₁.1 p₁.2) with h | h
          · exact h
          · exact (Finset.disjoint_left.1 hyD_disj hp₁y (hp₂D h)).elim
        have h2 : p₁.2 = p₂.2 := by
          ext i
          have hm : i ∈ insert p₁.1 p₁.2 ↔ i ∈ insert p₂.1 p₂.2 := by rw [hset]
          simp only [mem_insert] at hm
          constructor
          · intro hi
            have hne : i ≠ p₂.1 := fun h => Finset.disjoint_left.1 hyD_disj hp₂y (h ▸ hp₁D hi)
            exact (hm.1 (Or.inr hi)).resolve_left hne
          · intro hi
            have hne : i ≠ p₁.1 := fun h => Finset.disjoint_left.1 hyD_disj hp₁y (h ▸ hp₂D hi)
            exact (hm.2 (Or.inr hi)).resolve_left hne
        exact Prod.ext h1 h2)
      (fun S hS => by
        obtain ⟨a, ha_eq⟩ := card_eq_one.1 (mem_filter.1 hS).2
        have ha_mem : a ∈ y ∩ S.1 := ha_eq ▸ mem_singleton_self a
        set T := S.1.erase a
        have hTD : T ⊆ D := fun i hi => mem_sdiff.2 ⟨mem_univ i, fun hiy =>
          (mem_erase.1 hi).1 (mem_singleton.1 (ha_eq ▸ mem_inter.2 ⟨hiy, (mem_erase.1 hi).2⟩))⟩
        refine ⟨(a, T), mem_product.2 ⟨(mem_inter.1 ha_mem).1, mem_powerset.2 hTD⟩,
          Subtype.ext (insert_erase (mem_inter.1 ha_mem).2)⟩)
      (fun p hp => by
        have hpy : p.1 ∈ y := (mem_product.1 hp).1
        have hpD : p.2 ⊆ D := mem_powerset.1 (mem_product.1 hp).2
        have hna : p.1 ∉ p.2 := fun h => Finset.disjoint_left.1 hyD_disj hpy (hpD h)
        simp only [card_insert_of_notMem hna])
  rw [hbij, sum_product]; dsimp only; rw [sum_const, hy, nsmul_eq_mul]
  have hpart : D.powerset = (Icc 1 s).biUnion (fun r => D.powersetCard (r - 1)) := by
    ext T; simp only [mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · intro hTD; exact ⟨#T + 1, ⟨by omega, by have := card_le_card hTD; omega⟩, hTD, by omega⟩
    · rintro ⟨_, _, hTD, _⟩; exact hTD
  have hdisj_p : Set.PairwiseDisjoint (Icc 1 s : Set ℕ) (fun r => D.powersetCard (r - 1)) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]; intro T h1 h2
    have := (mem_powersetCard.1 h1).2; have := (mem_powersetCard.1 h2).2
    have hi1 := (mem_Icc.1 hi).1; have hj1 := (mem_Icc.1 hj).1; omega
  rw [hpart, sum_biUnion hdisj_p, mul_sum]
  have hstep (r : ℕ) (hr : r ∈ Icc 1 s) :
      ((s + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (r - 1),
        (1 / (s.choose (#T + 1) : ℝ)) *
          Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * ((#T + 1 : ℕ) : ℝ) ^ 3)) =
      Real.sqrt (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * ((1 : ℝ) / Real.sqrt (r : ℝ)) := by
    have hr1 := (mem_Icc.1 hr).1; have hrs := (mem_Icc.1 hr).2
    have hconst : ∑ T ∈ D.powersetCard (r - 1),
        (1 / (s.choose (#T + 1) : ℝ)) *
          Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * ((#T + 1 : ℕ) : ℝ) ^ 3)) =
        ∑ _T ∈ D.powersetCard (r - 1),
          (1 / (s.choose r : ℝ)) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)) :=
      sum_congr rfl fun T hT => by
        have hcardT : #T + 1 = r := by have := (mem_powersetCard.1 hT).2; omega
        rw [hcardT]
    rw [hconst, sum_const, card_powersetCard, hD_card, nsmul_eq_mul]
    have hratio : ((s - 1).choose (r - 1) : ℝ) / (s.choose r : ℝ) = (r : ℝ) / (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hch_pos : (0 : ℝ) < (s.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrs
      rw [div_eq_div_iff hch_pos.ne' hs_pos.ne']
      have hnat : (s - 1).choose (r - 1) * s = r * s.choose r := by
        have h1 := Nat.add_one_mul_choose_eq (s - 1) (r - 1)
        rw [show s - 1 + 1 = s by omega, show r - 1 + 1 = r by omega] at h1
        linarith
      exact_mod_cast hnat
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsqrt_simp : Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)) =
        Real.sqrt (s : ℝ) / (Real.sqrt ((s + 1 : ℕ) : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ)) := by
      have hrew : (s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3) =
          (s : ℝ) / (((s + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * (r : ℝ)) := by push_cast; ring
      rw [hrew, Real.sqrt_div (Nat.cast_nonneg s), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr_pos.le]
    have h1 : ((s + 1 : ℕ) : ℝ) * (((s - 1).choose (r - 1) : ℝ) *
        (1 / (s.choose r : ℝ) * Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)))) =
        ((s + 1 : ℕ) : ℝ) * (((s - 1).choose (r - 1) : ℝ) / (s.choose r : ℝ)) *
          Real.sqrt ((s : ℝ) / ((s + 1 : ℝ) * (r : ℝ) ^ 3)) := by ring
    rw [h1, hratio, hsqrt_simp, Real.sqrt_div (Nat.cast_nonneg _)]
    have hss : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
    have hss1 : Real.sqrt ((s + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hr_pos).ne'
    have hsq_s : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
    have hsq_s1 : Real.sqrt ((s + 1 : ℕ) : ℝ) * Real.sqrt ((s + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    field_simp [hs_pos.ne', hr_pos.ne', hss, hss1, hsr]
    nlinarith only [hsq_s, hsq_s1]
  rw [sum_congr rfl hstep, ← mul_sum]
  have hle := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le s)
    (Real.sqrt_nonneg (((s + 1 : ℕ) : ℝ) / (s : ℝ)))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsimp : Real.sqrt (((s + 1 : ℕ) : ℝ) / (s : ℝ)) * (2 * Real.sqrt (s : ℝ)) =
      2 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hsn : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
    field_simp [hsn]
  linarith

/-! ### Part 2: Spectral witness lemmas and orthogonal-projection span program -/

/-- Rejecting promise of `PrOR_s`: Hamming weight `0`. -/
@[expose] def prOR0 (s : ℕ) (z : BitString s) : Prop := weight z = 0

/-- Accepting promise of `PrOR_s`: Hamming weight `1`. -/
@[expose] def prOR1 (s : ℕ) (z : BitString s) : Prop := weight z = 1

theorem prOR0_iff {s : ℕ} {z : BitString s} : prOR0 s z ↔ weight z = 0 := Iff.rfl

theorem prOR1_iff {s : ℕ} {z : BitString s} : prOR1 s z ↔ weight z = 1 := Iff.rfl

/-- Rejecting promise of `PrMaj_{2 s}`: Hamming weight `s`. -/
@[expose] def prMaj0 (s : ℕ) (z : BitString (2 * s)) : Prop := weight z = s

/-- Accepting promise of `PrMaj_{2 s}`: Hamming weight `s + 1`. -/
@[expose] def prMaj1 (s : ℕ) (z : BitString (2 * s)) : Prop := weight z = s + 1

private theorem mat_pow_mem_lowDegree_real {N D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : BitString N → Matrix ι ι ℝ)
    (hM : ∀ i j, (fun x => M x i j) ∈ lowDegree ℝ (Fin N) D) :
    ∀ (k : ℕ) (i j : ι), (fun x => (M x ^ k) i j) ∈ lowDegree ℝ (Fin N) (k * D) := by
  intro k
  induction k with
  | zero =>
    intro i j
    have heq : (fun x : BitString N => (M x ^ 0) i j) = fun _ => if i = j then 1 else 0 := by
      funext x; rw [pow_zero]; exact Matrix.one_apply
    rw [heq, zero_mul]; exact const_mem_lowDegree 0 (if i = j then (1 : ℝ) else 0)
  | succ k ih =>
    intro i j
    have hrew : (fun x : BitString N => (M x ^ (k + 1)) i j) =
        ∑ l : ι, (fun x => (M x ^ k) i l) * (fun x => M x l j) := by
      funext x; rw [pow_succ, Matrix.mul_apply]; simp
    rw [hrew, Nat.add_mul, one_mul]
    exact sum_mem_lowDegree _ fun l _ => mul_mem_lowDegree (ih i l) (hM l j)

private theorem transpose_opNormLe {R C : Type*} [Fintype R] [Fintype C]
    (B : Matrix R C ℝ) {c : ℝ}
    (hB : ∀ v : C → ℝ, ∑ i : R, (B *ᵥ v) i ^ 2 ≤ c ^ 2 * ∑ j : C, v j ^ 2) :
    ∀ w : R → ℝ, ∑ j : C, (Bᵀ *ᵥ w) j ^ 2 ≤ c ^ 2 * ∑ i : R, w i ^ 2 := by
  intro w
  set v : C → ℝ := Bᵀ *ᵥ w
  have hinner : ∑ j : C, v j ^ 2 = ∑ i : R, (B *ᵥ v) i * w i := by
    calc ∑ j : C, v j ^ 2 = v ⬝ᵥ (Bᵀ *ᵥ w) := by
          simp only [dotProduct, sq]; rfl
      _ = (v ᵥ* Bᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec v Bᵀ w
      _ = (B *ᵥ v) ⬝ᵥ w := by
          congr 1; funext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hcs : (∑ i : R, (B *ᵥ v) i * w i) ^ 2 ≤
      (∑ i : R, (B *ᵥ v) i ^ 2) * (∑ i : R, w i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => (B *ᵥ v) i) w
  have hv_nn : 0 ≤ ∑ j : C, v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hvpos
  · rw [← hv0]; positivity
  · have h1 := hcs.trans (mul_le_mul_of_nonneg_right (hB v) (sum_nonneg fun _ _ => sq_nonneg _))
    rw [← hinner] at h1
    nlinarith only [h1, hvpos]

private theorem belovs_degree_bound {s m_c C_red C_log D : ℕ}
    (hm_le_sqrt : m_c ≤ 49 * (Nat.sqrt s + 1))
    (hC_log : C_log = Nat.ceil (Real.log (480 * 10000 * Real.exp 24 + 1)) + 3) :
    4 * m_c * (C_red * (Nat.ceil (Real.log (1 /
        (1 / (480 * ((m_c : ℝ) ^ 2) * Real.exp 24 + 1)))) + 1) * D) ≤
      4 * 49 * C_red * C_log * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D := by
  set ε : ℝ := 1 / (480 * ((m_c : ℝ) ^ 2) * Real.exp 24 + 1)
  have hε_pos : 0 < ε := by positivity
  have hlog_le : Nat.ceil (Real.log (1 / ε)) + 1 ≤ C_log * (Nat.clog 2 (s + 1) + 1) := by
    have hmc_sq : (m_c : ℝ) ^ 2 ≤ 10000 * ((s + 1 : ℕ) : ℝ) := by
      have h1 : (m_c : ℝ) ≤ 49 * ((Nat.sqrt s : ℝ) + 1) := by exact_mod_cast hm_le_sqrt
      have h2 : ((Nat.sqrt s : ℝ) + 1) ^ 2 ≤ 4 * ((s + 1 : ℕ) : ℝ) := by
        have hsq : (Nat.sqrt s : ℝ) ^ 2 ≤ (s : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le s
        have hge0 : (0 : ℝ) ≤ (Nat.sqrt s : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith only [hsq, hge0, sq_nonneg ((Nat.sqrt s : ℝ) - 1)]
      have h1sq : (m_c : ℝ) ^ 2 ≤ (49 * ((Nat.sqrt s : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rw [mul_pow] at h1sq
      nlinarith only [h1sq, h2]
    have h1ε : 1 / ε ≤ (480 * 10000 * Real.exp 24 + 1) * ((s + 1 : ℕ) : ℝ) := by
      have heq : 1 / ε = 480 * (m_c : ℝ) ^ 2 * Real.exp 24 + 1 := by
        dsimp only [ε]; rw [one_div_one_div]
      rw [heq]
      have hs1_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s + 1 by omega)
      nlinarith only [hmc_sq, hs1_ge1, Real.exp_pos 24]
    have hs1_le_pow : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (s + 1) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (s + 1)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
    have hlog_pow : Real.log ((s + 1 : ℕ) : ℝ) ≤ (Nat.clog 2 (s + 1) : ℝ) := by
      calc Real.log ((s + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (s + 1)) :=
            Real.log_le_log (by positivity) hs1_le_pow
        _ = (Nat.clog 2 (s + 1) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ (Nat.clog 2 (s + 1) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
        _ = (Nat.clog 2 (s + 1) : ℝ) := mul_one _
    have hlog_1ε : Real.log (1 / ε) ≤
        Real.log (480 * 10000 * Real.exp 24 + 1) + (Nat.clog 2 (s + 1) : ℝ) := by
      calc Real.log (1 / ε)
          ≤ Real.log ((480 * 10000 * Real.exp 24 + 1) * ((s + 1 : ℕ) : ℝ)) :=
            Real.log_le_log (one_div_pos.2 hε_pos) h1ε
        _ = Real.log (480 * 10000 * Real.exp 24 + 1) + Real.log ((s + 1 : ℕ) : ℝ) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Real.log (480 * 10000 * Real.exp 24 + 1) + (Nat.clog 2 (s + 1) : ℝ) := by linarith
    have hceil_le : Nat.ceil (Real.log (1 / ε)) ≤
        Nat.ceil (Real.log (480 * 10000 * Real.exp 24 + 1)) + Nat.clog 2 (s + 1) := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact hlog_1ε.trans (add_le_add_left (Nat.le_ceil _) _)
    have hC_ge : Nat.ceil (Real.log (480 * 10000 * Real.exp 24 + 1)) + 1 ≤ C_log := by omega
    have hC_pos : 1 ≤ C_log := by omega
    calc Nat.ceil (Real.log (1 / ε)) + 1
        ≤ (Nat.ceil (Real.log (480 * 10000 * Real.exp 24 + 1)) + 1) + Nat.clog 2 (s + 1) := by
          omega
      _ ≤ C_log + C_log * Nat.clog 2 (s + 1) :=
          Nat.add_le_add hC_ge (Nat.le_mul_of_pos_left _ hC_pos)
      _ = C_log * (Nat.clog 2 (s + 1) + 1) := by ring
  calc 4 * m_c * (C_red * (Nat.ceil (Real.log (1 / ε)) + 1) * D)
      = 4 * m_c * C_red * (Nat.ceil (Real.log (1 / ε)) + 1) * D := by ring
    _ ≤ 4 * (49 * (Nat.sqrt s + 1)) * C_red * (C_log * (Nat.clog 2 (s + 1) + 1)) * D := by gcongr
    _ = 4 * 49 * C_red * C_log * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D := by ring

/-! ### Modular Belovs orthogonal-projection span-program operator -/

private noncomputable def belovsUvec (s : ℕ) (x : Finset (Fin (2 * s))) :
    EuclideanSpace ℝ (QuerySet s) :=
  WithLp.toLp 2 (belovsU s x)

private noncomputable def belovsVvec (s : ℕ) (y : Finset (Fin (2 * s))) :
    EuclideanSpace ℝ (QuerySet s) :=
  WithLp.toLp 2 (belovsV s y)

private noncomputable def belovsUsub (s : ℕ) : Submodule ℝ (EuclideanSpace ℝ (QuerySet s)) :=
  Submodule.span ℝ (Set.range fun x : {x : Finset (Fin (2 * s)) // #x = s} => belovsUvec s x.1)

private noncomputable def belovsPU (s : ℕ) :
    EuclideanSpace ℝ (QuerySet s) →L[ℝ] EuclideanSpace ℝ (QuerySet s) :=
  (belovsUsub s).starProjection

private noncomputable def belovsPperp (s : ℕ) :
    EuclideanSpace ℝ (QuerySet s) →L[ℝ] EuclideanSpace ℝ (QuerySet s) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (QuerySet s)) - belovsPU s

private noncomputable def belovsW (s : ℕ) : ℝ :=
  2 * Real.sqrt ((s + 1 : ℕ) : ℝ)

private noncomputable def belovsTau (s : ℕ) : EuclideanSpace ℝ (QuerySet s) :=
  belovsPU s (belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1))

private noncomputable def belovsTauHat (s : ℕ) : EuclideanSpace ℝ (QuerySet s) :=
  ‖belovsTau s‖⁻¹ • belovsTau s

private noncomputable def belovsBetaParam (s : ℕ) : ℝ :=
  ‖belovsTau s‖ / Real.sqrt (6 * belovsW s)

private noncomputable def belovsAMat (s : ℕ) (b : QuerySet s → ℝ) :
    Matrix (Unit ⊕ QuerySet s) (QuerySet s) ℝ := fun r S =>
  match r with
  | Sum.inl () => (belovsBetaParam s / 2) * ((belovsTauHat s).ofLp S) * (1 - b S)
  | Sum.inr S' => (1 / 2) * (belovsPperp s (EuclideanSpace.single S 1)).ofLp S' * (1 - b S)

private noncomputable def belovsHMat (s : ℕ) (b : QuerySet s → ℝ) :
    Matrix ((Unit ⊕ QuerySet s) ⊕ QuerySet s) ((Unit ⊕ QuerySet s) ⊕ QuerySet s) ℝ :=
  Matrix.fromBlocks 0 (belovsAMat s b) (belovsAMat s b)ᵀ 0

private theorem belovsPperp_zero {s : ℕ} {v : EuclideanSpace ℝ (QuerySet s)}
    (hv : v ∈ belovsUsub s) : belovsPperp s v = 0 := by
  change v - (belovsUsub s).starProjection v = 0
  rw [Submodule.starProjection_eq_self_iff.2 hv, sub_self]

private theorem belovsPperp_idem {s : ℕ} (v : EuclideanSpace ℝ (QuerySet s)) :
    belovsPperp s (belovsPperp s v) = belovsPperp s v := by
  change belovsPperp s v - (belovsUsub s).starProjection (belovsPperp s v) = belovsPperp s v
  have horth : belovsPperp s v ∈ (belovsUsub s)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  rw [(belovsUsub s).starProjection_apply_eq_zero_iff.2 horth, sub_zero]

private theorem belovsPperp_symm {s : ℕ} (v w : EuclideanSpace ℝ (QuerySet s)) :
    inner ℝ (belovsPperp s v) w = inner ℝ v (belovsPperp s w) := by
  have h1 := Submodule.inner_starProjection_left_eq_right (belovsUsub s) v w
  change inner ℝ (v - (belovsUsub s).starProjection v) w =
    inner ℝ v (w - (belovsUsub s).starProjection w)
  rw [inner_sub_left, inner_sub_right, h1]

private theorem belovsPperp_norm_sq {s : ℕ} (v : EuclideanSpace ℝ (QuerySet s)) :
    ‖belovsPperp s v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v (belovsUsub s)
  rw [Submodule.starProjection_orthogonal_val] at hpyth
  change ‖v - (belovsUsub s).starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2
  nlinarith only [hpyth, sq_nonneg ‖(belovsUsub s).starProjection v‖]

private theorem belovs_inner_UV {s : ℕ} (hs : 1 ≤ s)
    {x y : Finset (Fin (2 * s))} (hx : #x = s) (hy : #y = s + 1) :
    inner ℝ (belovsUvec s x) (belovsVvec s y) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct, belovsUvec, belovsVvec, mul_comm] using belovs_inner_eq_one hs hx hy

private theorem belovsPU_Vvec {s : ℕ} (hs : 1 ≤ s)
    {y : Finset (Fin (2 * s))} (hy : #y = s + 1) :
    belovsPU s (belovsVvec s y) = belovsTau s := by
  have hy₀ : #(univ.filter fun i : Fin (2 * s) => i.val < s + 1) = s + 1 := by
    simpa [weight] using weight_prefix (n := 2 * s) (w := s + 1) (by omega)
  have hmem : belovsPU s (belovsVvec s y) - belovsTau s ∈ belovsUsub s :=
    Submodule.sub_mem _ ((belovsUsub s).starProjection_apply_mem _)
      ((belovsUsub s).starProjection_apply_mem _)
  have horth : belovsPU s (belovsVvec s y) - belovsTau s ∈ (belovsUsub s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      have hx_mem : belovsUvec s x.1 ∈ belovsUsub s := Submodule.subset_span ⟨x, rfl⟩
      have h1 : inner ℝ (belovsUvec s x.1) (belovsPU s (belovsVvec s y)) =
          inner ℝ (belovsUvec s x.1) (belovsVvec s y) := by
        dsimp only [belovsPU]
        rw [← Submodule.inner_starProjection_left_eq_right (belovsUsub s),
          Submodule.starProjection_eq_self_iff.2 hx_mem]
      have h2 : inner ℝ (belovsUvec s x.1) (belovsTau s) =
          inner ℝ (belovsUvec s x.1)
            (belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1)) := by
        dsimp only [belovsTau, belovsPU]
        rw [← Submodule.inner_starProjection_left_eq_right (belovsUsub s),
          Submodule.starProjection_eq_self_iff.2 hx_mem]
      rw [inner_sub_right, h1, h2, belovs_inner_UV hs x.2 hy, belovs_inner_UV hs x.2 hy₀, sub_self]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
  have hself0 : inner ℝ (belovsPU s (belovsVvec s y) - belovsTau s)
      (belovsPU s (belovsVvec s y) - belovsTau s) = 0 :=
    (Submodule.mem_orthogonal (belovsUsub s) _).1 horth _ hmem
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself0
  exact hself0

private theorem belovs_inner_U_tau {s : ℕ} (hs : 1 ≤ s)
    {x : Finset (Fin (2 * s))} (hx : #x = s) :
    inner ℝ (belovsUvec s x) (belovsTau s) = 1 := by
  have hy₀ : #(univ.filter fun i : Fin (2 * s) => i.val < s + 1) = s + 1 := by
    simpa [weight] using weight_prefix (n := 2 * s) (w := s + 1) (by omega)
  have hx_mem : belovsUvec s x ∈ belovsUsub s := Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  dsimp only [belovsTau, belovsPU]
  rw [← Submodule.inner_starProjection_left_eq_right (belovsUsub s),
    Submodule.starProjection_eq_self_iff.2 hx_mem]
  exact belovs_inner_UV hs hx hy₀

private theorem belovs_params_props {s : ℕ} (hs : 1 ≤ s) :
    2 ≤ belovsW s ∧ 0 < ‖belovsTau s‖ ∧ ‖belovsTau s‖ ^ 2 ≤ belovsW s ∧
      ‖belovsTauHat s‖ = 1 ∧ 0 < belovsBetaParam s ∧ belovsBetaParam s ≤ 1 := by
  have hW_ge2 : 2 ≤ belovsW s := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((s + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ s + 1 by omega))
    dsimp only [belovsW]; linarith
  have hW_pos : 0 < belovsW s := by linarith
  have hx₀ : #(univ.filter fun i : Fin (2 * s) => i.val < s) = s := by
    simpa [weight] using weight_prefix (n := 2 * s) (w := s) (by omega)
  have hy₀ : #(univ.filter fun i : Fin (2 * s) => i.val < s + 1) = s + 1 := by
    simpa [weight] using weight_prefix (n := 2 * s) (w := s + 1) (by omega)
  have htau_pos : 0 < ‖belovsTau s‖ := by
    have hne : belovsTau s ≠ 0 := by
      intro h0
      have h1 := belovs_inner_U_tau hs hx₀
      rw [h0, inner_zero_right] at h1; norm_num at h1
    exact norm_pos_iff.2 hne
  have hV_norm : ‖belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1)‖ ^ 2 ≤
      belovsW s := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [belovsVvec, belovsW, Real.norm_eq_abs, sq_abs] using belovs_v_norm_sq hs hy₀
  have htau_sq : ‖belovsTau s‖ ^ 2 ≤ belovsW s := by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection
      (belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1)) (belovsUsub s)
    have hle : ‖belovsTau s‖ ^ 2 ≤
        ‖belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1)‖ ^ 2 := by
      change ‖(belovsUsub s).starProjection _‖ ^ 2 ≤ _
      nlinarith only [hpyth, sq_nonneg ‖(belovsUsub s)ᗮ.starProjection
        (belovsVvec s (univ.filter fun i : Fin (2 * s) => i.val < s + 1))‖]
    exact hle.trans hV_norm
  have hhat : ‖belovsTauHat s‖ = 1 := by
    dsimp only [belovsTauHat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htau_pos), inv_mul_cancel₀ htau_pos.ne']
  have hβ_pos : 0 < belovsBetaParam s := by dsimp only [belovsBetaParam]; positivity
  have hβ_le1 : belovsBetaParam s ≤ 1 := by
    dsimp only [belovsBetaParam]
    rw [div_le_one (by positivity)]
    have h1 : ‖belovsTau s‖ ^ 2 ≤ Real.sqrt (6 * belovsW s) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith only [h1, htau_pos, Real.sqrt_nonneg (6 * belovsW s)]
  exact ⟨hW_ge2, htau_pos, htau_sq, hhat, hβ_pos, hβ_le1⟩

private theorem belovsAMat_mulVec (s : ℕ) (b : QuerySet s → ℝ) (w : QuerySet s → ℝ) :
    let dw : EuclideanSpace ℝ (QuerySet s) := WithLp.toLp 2 (fun S => (1 - b S) * w S)
    (belovsAMat s b *ᵥ w) (Sum.inl ()) = (belovsBetaParam s / 2) * inner ℝ (belovsTauHat s) dw ∧
    ∀ S', (belovsAMat s b *ᵥ w) (Sum.inr S') = (1 / 2) * (belovsPperp s dw).ofLp S' := by
  intro dw
  constructor
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, belovsAMat, Pi.star_apply, star_trivial, dw, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  · intro S'
    have hdw_eq : dw = ∑ S : QuerySet s, ((1 - b S) * w S) • EuclideanSpace.single S (1 : ℝ) := by
      apply PiLp.ext; intro S₀
      change (1 - b S₀) * w S₀ =
        (∑ S : QuerySet s, ((1 - b S) * w S) • EuclideanSpace.single S (1 : ℝ)).ofLp S₀
      rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single S₀]
      · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_eq_same,
          mul_one]
      · intro S _ hne
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single,
          Pi.single_eq_of_ne hne.symm, mul_zero]
      · simp
    conv_rhs => rw [hdw_eq, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply, mul_sum]
    simp only [Matrix.mulVec, dotProduct, belovsAMat]
    refine sum_congr rfl fun S _ => ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

private theorem belovsAMat_opNorm {s : ℕ} (hs : 1 ≤ s) (b : QuerySet s → ℝ) {M : ℝ}
    (hb : ∀ S, |1 - b S| ≤ M) (w : QuerySet s → ℝ) :
    ∑ r : Unit ⊕ QuerySet s, (belovsAMat s b *ᵥ w) r ^ 2 ≤ M ^ 2 * ∑ S : QuerySet s, w S ^ 2 := by
  have ⟨_, _, _, hτhat_norm, hβ_pos, hβ_le1⟩ := belovs_params_props hs
  let dw : EuclideanSpace ℝ (QuerySet s) := WithLp.toLp 2 (fun S => (1 - b S) * w S)
  have ⟨h1, h2⟩ := belovsAMat_mulVec s b w
  have hdw_sq : ‖dw‖ ^ 2 ≤ M ^ 2 * ∑ S : QuerySet s, w S ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun S _ => ?_
    simp only [dw, Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (abs_nonneg _) (hb S) 2
    simpa [sq_abs] using this
  rw [Fintype.sum_sum_type, Fintype.sum_unique, h1]
  simp_rw [h2]
  have hcs : inner ℝ (belovsTauHat s) dw ^ 2 ≤ ‖dw‖ ^ 2 := by
    have h := abs_real_inner_le_norm (belovsTauHat s) dw
    rw [hτhat_norm, one_mul] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using hsq
  have hpart2 : ∑ S' : QuerySet s, ((1 / 2) * (belovsPperp s dw).ofLp S') ^ 2 =
      (1 / 4) * ‖belovsPperp s dw‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_congr rfl fun S' _ => by simp [Real.norm_eq_abs, sq_abs]; ring
  rw [hpart2]
  have hβ2 : (belovsBetaParam s / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hβ_pos, hβ_le1]
  have hpart1 :
      ((belovsBetaParam s / 2) * inner ℝ (belovsTauHat s) dw) ^ 2 ≤ (1 / 4) * ‖dw‖ ^ 2 := by
    rw [mul_pow]; nlinarith only [hβ2, hcs, sq_nonneg (inner ℝ (belovsTauHat s) dw)]
  have hpp := belovsPperp_norm_sq dw
  nlinarith only [hpart1, hpp, hdw_sq, sq_nonneg ‖dw‖]

private theorem belovsHMat_isHermitian (s : ℕ) (b : QuerySet s → ℝ) :
    (belovsHMat s b).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  rcases i with r₁ | c₁ <;> rcases j with r₂ | c₂ <;> simp [belovsHMat]

private theorem belovsHMat_opNorm_le {s : ℕ} (hs : 1 ≤ s) (b : QuerySet s → ℝ) {M : ℝ}
    (hb : ∀ S, |1 - b S| ≤ M) : OpNormLe (belovsHMat s b) M := by
  have hA := belovsAMat_opNorm hs b hb
  have hAt := transpose_opNormLe (belovsAMat s b) hA
  intro z
  have hmul1 (r : Unit ⊕ QuerySet s) :
      (belovsHMat s b *ᵥ z) (Sum.inl r) = (belovsAMat s b *ᵥ (z ∘ Sum.inr)) r := by
    simp [belovsHMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hmul2 (S : QuerySet s) :
      (belovsHMat s b *ᵥ z) (Sum.inr S) = ((belovsAMat s b)ᵀ *ᵥ (z ∘ Sum.inl)) S := by
    simp [belovsHMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type, mul_add]
  simp_rw [hmul1, hmul2]
  have ha := hA (z ∘ Sum.inr); have hb' := hAt (z ∘ Sum.inl)
  dsimp only [Function.comp_apply] at ha hb'
  linarith only [ha, hb']

private theorem belovsHMat_diff_opNorm {s : ℕ} (hs : 1 ≤ s) (b₁ b₂ : QuerySet s → ℝ) {ε : ℝ}
    (hbd : ∀ S, |b₁ S - b₂ S| ≤ ε) : OpNormLe (belovsHMat s b₁ - belovsHMat s b₂) ε := by
  have hdiff_eq : belovsHMat s b₁ - belovsHMat s b₂ =
      belovsHMat s (fun S => 1 - (b₂ S - b₁ S)) := by
    ext i j
    rcases i with (⟨⟩ | S₁) | S₁ <;> rcases j with (⟨⟩ | S₂) | S₂ <;>
      simp only [Matrix.sub_apply, belovsHMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.transpose_apply, belovsAMat] <;> ring
  rw [hdiff_eq]
  exact belovsHMat_opNorm_le hs _ fun S => by rw [sub_sub_cancel, abs_sub_comm]; exact hbd S

private theorem belovs_exact_0_bound {s : ℕ} (hs : 1 ≤ s) {q : ℝ[X]}
    (hq_le1 : ∀ t, |t| ≤ 1 → |q.eval t| ≤ 1)
    (hq_tail : ∀ t, 1 / (12 * belovsW s) ≤ |t| → |t| ≤ 1 → |q.eval t| ≤ 1 / 4)
    {b : QuerySet s → ℝ} (hb : ∀ S, b S ∈ Set.Icc (0 : ℝ) 1)
    {x : Finset (Fin (2 * s))} (hx : #x = s) (hbx : ∀ S, Disjoint x S.1 → b S = 0) :
    ∑ a, (Polynomial.aeval (belovsHMat s b) q *ᵥ
      (Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ))) a ^ 2 ≤ 11 / 48 := by
  have ⟨hW_ge2, htau_pos, _, _, _, _⟩ := belovs_params_props hs
  have hW_pos : 0 < belovsW s := by linarith
  let e₀ : (Unit ⊕ QuerySet s) ⊕ QuerySet s → ℝ := Pi.single (Sum.inl (Sum.inl ())) 1
  let w : QuerySet s → ℝ := fun S => ‖belovsTau s‖ * belovsU s x S
  let u_full : (Unit ⊕ QuerySet s) ⊕ QuerySet s → ℝ := Sum.elim 0 w
  have he₀_sq : ∑ a, e₀ a ^ 2 = 1 := by
    rw [sum_eq_single (Sum.inl (Sum.inl ()))]
    · simp [e₀]
    · intro a _ ha; simp [e₀, Pi.single_eq_of_ne ha]
    · simp
  have hdw_eq : (WithLp.toLp 2 (fun S => (1 - b S) * w S) : EuclideanSpace ℝ (QuerySet s)) =
      ‖belovsTau s‖ • belovsUvec s x := by
    apply PiLp.ext; intro S
    change (1 - b S) * w S = (‖belovsTau s‖ • belovsUvec s x).ofLp S
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [belovsUvec, w]
    by_cases hd : Disjoint x S.1
    · rw [hbx S hd]; ring
    · simp [belovsU, hd]
  have hHu : belovsHMat s b *ᵥ u_full = (belovsBetaParam s / 2) • e₀ := by
    have ⟨h1, h2⟩ := belovsAMat_mulVec s b w
    funext a
    rcases a with (⟨⟩ | S') | S
    · have hcomp : (belovsHMat s b *ᵥ u_full) (Sum.inl (Sum.inl ())) =
          (belovsAMat s b *ᵥ w) (Sum.inl ()) := by
        simp [belovsHMat, u_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcomp, h1, hdw_eq, inner_smul_right]
      have hinner_val : inner ℝ (belovsTauHat s) (belovsUvec s x) = ‖belovsTau s‖⁻¹ := by
        dsimp only [belovsTauHat]
        rw [inner_smul_left, real_inner_comm, belovs_inner_U_tau hs hx]; simp
      rw [hinner_val, mul_inv_cancel₀ htau_pos.ne', mul_one]
      simp [e₀]
    · have hcomp : (belovsHMat s b *ᵥ u_full) (Sum.inl (Sum.inr S')) =
          (belovsAMat s b *ᵥ w) (Sum.inr S') := by
        simp [belovsHMat, u_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcomp, h2 S', hdw_eq, belovsPperp_zero
        (Submodule.smul_mem _ ‖belovsTau s‖ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩))]
      simp [e₀, Pi.single_eq_of_ne]
    · simp [belovsHMat, u_full, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Pi.single_eq_of_ne]
  have hU_norm : ‖belovsUvec s x‖ ^ 2 ≤ belovsW s := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [belovsUvec, belovsW, Real.norm_eq_abs, sq_abs] using belovs_u_norm_sq hs hx
  have hUfull_sq : ‖(WithLp.toLp 2 u_full : EuclideanSpace ℝ _)‖ ^ 2 ≤
      ‖belovsTau s‖ ^ 2 * belovsW s := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have h0 : ∑ i : Unit ⊕ QuerySet s, ‖u_full (Sum.inl i)‖ ^ 2 = 0 := by simp [u_full]
    rw [h0, zero_add]
    have h1 : ∑ S : QuerySet s, ‖w S‖ ^ 2 = ‖belovsTau s‖ ^ 2 * ‖belovsUvec s x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (belovsUvec s x), mul_sum]
      refine sum_congr rfl fun S _ => by simp [w, belovsUvec, Real.norm_eq_abs, sq_abs, mul_pow]
    change ∑ S : QuerySet s, ‖w S‖ ^ 2 ≤ ‖belovsTau s‖ ^ 2 * belovsW s
    rw [h1]
    exact mul_le_mul_of_nonneg_left hU_norm (sq_nonneg _)
  have hN1 : OpNormLe (belovsHMat s b) 1 := belovsHMat_opNorm_le hs b fun S => by
    rw [abs_le]; constructor <;> linarith [(hb S).1, (hb S).2]
  have hβ2 : (belovsBetaParam s / 2) ^ 2 = ‖belovsTau s‖ ^ 2 / (24 * belovsW s) := by
    dsimp only [belovsBetaParam]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hδ2 : (1 / (12 * belovsW s)) ^ 2 = 1 / (144 * belovsW s ^ 2) := by
    rw [div_pow, one_pow]; ring
  exact spectral_upper_of_primal_witness (belovsHMat_isHermitian s b) hN1 htau_pos hW_pos
    hβ2 hδ2 he₀_sq hq_le1 hq_tail hHu hUfull_sq

private theorem belovs_exact_1_bound {s : ℕ} (hs : 1 ≤ s) {q : ℝ[X]} (hq_zero : q.eval 0 = 1)
    {b : QuerySet s → ℝ} {y : Finset (Fin (2 * s))} (hy : #y = s + 1)
    (hby : ∀ S, #(y ∩ S.1) = 1 → b S = 1) :
    6 / 7 ≤ ∑ a, (Polynomial.aeval (belovsHMat s b) q *ᵥ
      (Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ))) a ^ 2 := by
  have ⟨hW_ge2, htau_pos, _, _, hβ_pos, _⟩ := belovs_params_props hs
  have hW_pos : 0 < belovsW s := by linarith
  let e₀ : (Unit ⊕ QuerySet s) ⊕ QuerySet s → ℝ := Pi.single (Sum.inl (Sum.inl ())) 1
  let uR : Unit ⊕ QuerySet s → ℝ := fun r =>
    match r with
    | Sum.inl () => (belovsBetaParam s)⁻¹
    | Sum.inr S' => (‖belovsTau s‖⁻¹ • belovsPperp s (belovsVvec s y)).ofLp S'
  let u_full : (Unit ⊕ QuerySet s) ⊕ QuerySet s → ℝ := Sum.elim uR 0
  have hHu : belovsHMat s b *ᵥ u_full = 0 := by
    funext a
    rcases a with r | S
    · simp [belovsHMat, u_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · have hcomp : (belovsHMat s b *ᵥ u_full) (Sum.inr S) = ((belovsAMat s b)ᵀ *ᵥ uR) S := by
        simp [belovsHMat, u_full, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcomp, Pi.zero_apply]
      dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_unique]
      dsimp only [belovsAMat, uR]
      have hinner_p : ∑ S' : QuerySet s,
          (belovsPperp s (EuclideanSpace.single S 1)).ofLp S' *
            (belovsPperp s (belovsVvec s y)).ofLp S' =
          (belovsPperp s (belovsVvec s y)).ofLp S := by
        have h1 : inner ℝ (belovsPperp s (EuclideanSpace.single S 1))
              (belovsPperp s (belovsVvec s y)) =
            inner ℝ (EuclideanSpace.single S 1) (belovsPperp s (belovsVvec s y)) := by
          rw [belovsPperp_symm, belovsPperp_idem]
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct, Pi.star_apply, star_trivial, mul_comm] using h1
      have hpart2 : ∑ S' : QuerySet s,
          (1 / 2 * (belovsPperp s (EuclideanSpace.single S 1)).ofLp S' * (1 - b S)) *
            (‖belovsTau s‖⁻¹ • belovsPperp s (belovsVvec s y)).ofLp S' =
          (1 - b S) * (1 / 2) * (‖belovsTau s‖⁻¹ * (belovsPperp s (belovsVvec s y)).ofLp S) := by
        calc ∑ S' : QuerySet s,
              (1 / 2 * (belovsPperp s (EuclideanSpace.single S 1)).ofLp S' * (1 - b S)) *
                (‖belovsTau s‖⁻¹ • belovsPperp s (belovsVvec s y)).ofLp S'
            = (1 - b S) * (1 / 2) * ‖belovsTau s‖⁻¹ *
                ∑ S' : QuerySet s,
                  (belovsPperp s (EuclideanSpace.single S 1)).ofLp S' *
                    (belovsPperp s (belovsVvec s y)).ofLp S' := by
              rw [mul_sum]; refine sum_congr rfl fun S' _ => by
                rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
          _ = (1 - b S) * (1 / 2) *
                (‖belovsTau s‖⁻¹ * (belovsPperp s (belovsVvec s y)).ofLp S) := by
              rw [hinner_p]; ring
      rw [hpart2]
      have hpart1 : belovsBetaParam s / 2 * (belovsTauHat s).ofLp S * (1 - b S) *
            (belovsBetaParam s)⁻¹ =
          (1 - b S) * (1 / 2) * (‖belovsTau s‖⁻¹ * (belovsTau s).ofLp S) := by
        dsimp only [belovsTauHat]
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hβ_pos.ne']
      rw [hpart1]
      have hdecomp : (belovsTau s).ofLp S + (belovsPperp s (belovsVvec s y)).ofLp S =
          belovsV s y S := by
        have hv : belovsPU s (belovsVvec s y) + belovsPperp s (belovsVvec s y) =
            belovsVvec s y := by
          change belovsPU s (belovsVvec s y) +
            (belovsVvec s y - belovsPU s (belovsVvec s y)) = belovsVvec s y
          abel
        rw [belovsPU_Vvec hs hy] at hv
        exact congrArg (fun v : EuclideanSpace ℝ (QuerySet s) => v.ofLp S) hv
      have hsum_eq : (1 - b S) * (1 / 2) * (‖belovsTau s‖⁻¹ * (belovsTau s).ofLp S) +
          (1 - b S) * (1 / 2) * (‖belovsTau s‖⁻¹ * (belovsPperp s (belovsVvec s y)).ofLp S) =
          (1 - b S) * (1 / 2) * ‖belovsTau s‖⁻¹ * belovsV s y S := by
        rw [← hdecomp]; ring
      rw [hsum_eq]
      by_cases h1 : #(y ∩ S.1) = 1
      · rw [hby S h1]; ring
      · simp [belovsV, h1]
  have hV_norm : ‖belovsVvec s y‖ ^ 2 ≤ belovsW s := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [belovsVvec, belovsW, Real.norm_eq_abs, sq_abs] using belovs_v_norm_sq hs hy
  have hUfull_sq : ‖(WithLp.toLp 2 u_full : EuclideanSpace ℝ _)‖ ^ 2 ≤
      7 * belovsW s / ‖belovsTau s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have h0 : ∑ S : QuerySet s, ‖u_full (Sum.inr S)‖ ^ 2 = 0 := by simp [u_full]
    rw [h0, add_zero]
    have h1 : ‖u_full (Sum.inl (Sum.inl ()))‖ ^ 2 = 6 * belovsW s / ‖belovsTau s‖ ^ 2 := by
      simp only [u_full, Sum.elim_inl, uR, belovsBetaParam, Real.norm_eq_abs, sq_abs, inv_pow,
        div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * belovsW s)]
      field_simp [htau_pos.ne', hW_pos.ne']
    have h2 : ∑ S' : QuerySet s, ‖u_full (Sum.inl (Sum.inr S'))‖ ^ 2 ≤
        belovsW s / ‖belovsTau s‖ ^ 2 := by
      have heq : ∑ S' : QuerySet s, ‖u_full (Sum.inl (Sum.inr S'))‖ ^ 2 =
          ‖belovsTau s‖⁻¹ ^ 2 * ‖belovsPperp s (belovsVvec s y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (belovsPperp s (belovsVvec s y)), mul_sum]
        refine sum_congr rfl fun S' _ => ?_
        change ‖(‖belovsTau s‖⁻¹ • belovsPperp s (belovsVvec s y)).ofLp S'‖ ^ 2 = _
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, mul_pow]
      rw [heq, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right ((belovsPperp_norm_sq _).trans hV_norm) (sq_nonneg _)
    rw [h1]
    calc 6 * belovsW s / ‖belovsTau s‖ ^ 2 + ∑ S' : QuerySet s, ‖u_full (Sum.inl (Sum.inr S'))‖ ^ 2
        ≤ 6 * belovsW s / ‖belovsTau s‖ ^ 2 + belovsW s / ‖belovsTau s‖ ^ 2 :=
          add_le_add le_rfl h2
      _ = 7 * belovsW s / ‖belovsTau s‖ ^ 2 := by ring
  have hoverlap : inner ℝ (WithLp.toLp 2 e₀ : EuclideanSpace ℝ _) (WithLp.toLp 2 u_full) =
      (belovsBetaParam s)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, e₀, Pi.star_apply, star_trivial]
    rw [sum_eq_single (Sum.inl (Sum.inl ()))]
    · simp [u_full, uR]
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · simp
  have hβinv_sq : ((belovsBetaParam s)⁻¹) ^ 2 = 6 * belovsW s / ‖belovsTau s‖ ^ 2 := by
    dsimp only [belovsBetaParam]; rw [inv_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [htau_pos.ne', hW_pos.ne']
  exact spectral_lower_of_kernel_witness (belovsHMat_isHermitian s b) htau_pos hW_pos hβinv_sq
    hq_zero hHu hoverlap hUfull_sq

/-- **Link 4 (Belovs span program + Chebyshev matrix perturbation)**:
There exists a universal constant `C_bel > 0` such that for all `s ≥ 1`, all `m`, every
`g : BooleanFunction m` with at least one `0`-input, and every `D`, if `PrOR_s ∘ g` has a
degree-`D` `1/3`-promise approximator, then `PrMaj_{2 s} ∘ g` has a `1/3`-promise approximator
of degree at most `C_bel * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D`. -/
theorem prMaj_comp_of_prOR_comp :
    ∃ C_bel : ℕ, 0 < C_bel ∧ ∀ {s m D : ℕ} (g : BooleanFunction m),
      1 ≤ s → (∃ y₀ : BitString m, g y₀ = false) →
      (∃ P ∈ lowDegree ℝ (Fin (s * m)) D,
        IsPromiseApprox (fun x => prOR0 s fun i => g (splitBlock x i))
          (fun x => prOR1 s fun i => g (splitBlock x i)) (1 / 3) P) →
      ∃ Q ∈ lowDegree ℝ (Fin ((2 * s) * m))
          (C_bel * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D),
        IsPromiseApprox (fun x => prMaj0 s fun i => g (splitBlock x i))
          (fun x => prMaj1 s fun i => g (splitBlock x i)) (1 / 3) Q := by
  classical
  obtain ⟨C_red, hC_red, hred⟩ := promise_error_reduction_log (ε₁ := 1 / 3)
    (by norm_num) (by norm_num)
  set C_log : ℕ := Nat.ceil (Real.log (480 * 10000 * Real.exp 24 + 1)) + 3
  refine ⟨4 * 49 * C_red * C_log, by positivity,
    fun {s m D} g hs ⟨y₀, hy₀⟩ ⟨P, hP_mem, hP_pa⟩ => ?_⟩
  have ⟨hW_ge2, _, _, _, _, _⟩ := belovs_params_props hs
  have hW_pos : 0 < belovsW s := by linarith
  set δ : ℝ := 1 / (12 * belovsW s)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 24 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set m_c : ℕ := Nat.ceil (2 / δ)
  have hm_lo : 2 / δ ≤ (m_c : ℝ) := Nat.le_ceil _
  have hm_hi : (m_c : ℝ) * δ ≤ 3 := by
    have hlt : (m_c : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (2 / δ + 1) * δ = 2 + δ := by field_simp [hδ_pos.ne']
    nlinarith only [mul_lt_mul_of_pos_right hlt hδ_pos, h1, hδ_le]
  have hm_le_sqrt : m_c ≤ 49 * (Nat.sqrt s + 1) := by
    have hsqrt_le : Real.sqrt ((s + 1 : ℕ) : ℝ) ≤ (Nat.sqrt s + 1 : ℝ) := by
      have hlt : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
      have hle : s + 1 ≤ (Nat.sqrt s + 1) ^ 2 := by rw [sq]; omega
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt s : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
    have h2δ : 2 / δ = 48 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
      dsimp only [δ, belovsW]; field_simp; ring
    have hbound : 2 / δ ≤ (49 * (Nat.sqrt s + 1) : ℕ) := by
      have hcast : ((49 * (Nat.sqrt s + 1) : ℕ) : ℝ) = 49 * ((Nat.sqrt s : ℝ) + 1) := by
        push_cast; ring
      rw [h2δ, hcast]; linarith only [hsqrt_le, show (0 : ℝ) ≤ (Nat.sqrt s : ℝ) by positivity]
    exact Nat.ceil_le.2 hbound
  obtain ⟨q, hq_deg, hq_zero, hq_le1, hq_tail, hq_lip⟩ :=
    chebyshev_filter_mat_spec hδ_pos (by linarith) m_c hm_lo hm_hi
  let e₀ : (Unit ⊕ QuerySet s) ⊕ QuerySet s → ℝ := Pi.single (Sum.inl (Sum.inl ())) 1
  let Q_span (b : QuerySet s → ℝ) : ℝ :=
    ∑ a, (Polynomial.aeval (belovsHMat s b) q *ᵥ e₀) a ^ 2
  have he₀_sq : ∑ a, e₀ a ^ 2 = 1 := by
    rw [sum_eq_single (Sum.inl (Sum.inl ()))]
    · simp [e₀]
    · intro a _ ha; simp [e₀, Pi.single_eq_of_ne ha]
    · simp
  have hH_opNorm (b : QuerySet s → ℝ) (hb : ∀ S, b S ∈ Set.Icc (0 : ℝ) 1) :
      OpNormLe (belovsHMat s b) 1 := belovsHMat_opNorm_le hs b fun S => by
    rw [abs_le]; constructor <;> linarith [(hb S).1, (hb S).2]
  have hQ_Icc (b : QuerySet s → ℝ) (hb : ∀ S, b S ∈ Set.Icc (0 : ℝ) 1) :
      Q_span b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    have hq_op : OpNormLe (Polynomial.aeval (belovsHMat s b) q) 1 :=
      opNormLe_aeval_of_hermitian (belovsHMat_isHermitian s b) q fun a =>
        hq_le1 _ (hermitian_abs_eigenvalue_le_of_opNormLe (belovsHMat_isHermitian s b)
          zero_le_one (hH_opNorm b hb) a)
    simpa [Q_span, he₀_sq] using hq_op e₀
  set ε : ℝ := 1 / (480 * ((m_c : ℝ) ^ 2) * Real.exp 24 + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨P', hP'_mem, hP'_pa⟩ := hred hε_pos hP_mem hP_pa
  set D' : ℕ := C_red * (Nat.ceil (Real.log (1 / ε)) + 1) * D
  let emb (S : QuerySet s) (x : BitString ((2 * s) * m)) : BitString (s * m) :=
    joinBlock fun j : Fin s =>
      if h : j.val < #S.1 then splitBlock x (S.1.orderEmbOfFin rfl ⟨j.val, h⟩) else y₀
  let b_fn (x : BitString ((2 * s) * m)) (S : QuerySet s) : ℝ := P' (emb S x)
  have hb_deg (S : QuerySet s) : (fun x => b_fn x S) ∈ lowDegree ℝ (Fin ((2 * s) * m)) D' := by
    refine comp_mem_lowDegree (fun k => ?_) hP'_mem
    set p := finProdFinEquiv.symm k
    by_cases hp : p.1.val < #S.1
    · set idx : Fin (2 * s) := S.1.orderEmbOfFin rfl ⟨p.1.val, hp⟩
      have heq : (fun x : BitString ((2 * s) * m) => bitVal ℝ (emb S x k)) =
          monomial ℝ {finProdFinEquiv (idx, p.2)} := by
        funext x
        have hk : emb S x k = splitBlock x idx p.2 := by
          change (if h : p.1.val < #S.1 then splitBlock x (S.1.orderEmbOfFin rfl ⟨p.1.val, h⟩)
            else y₀) p.2 = _
          simp only [hp, ↓reduceDIte, idx]
        rw [hk, monomial_singleton]; rfl
      rw [heq]; exact monomial_mem_lowDegree (by simp)
    · have heq : (fun x : BitString ((2 * s) * m) => bitVal ℝ (emb S x k)) =
          fun _ => bitVal ℝ (y₀ p.2) := by
        funext x
        have hk : emb S x k = y₀ p.2 := by
          change (if h : p.1.val < #S.1 then splitBlock x (S.1.orderEmbOfFin rfl ⟨p.1.val, h⟩)
            else y₀) p.2 = _
          simp only [hp, ↓reduceDIte]
        rw [hk]
      rw [heq]; exact const_mem_lowDegree 1 _
  have hb_Icc (x : BitString ((2 * s) * m)) (S : QuerySet s) : b_fn x S ∈ Set.Icc (0 : ℝ) 1 :=
    hP'_pa.1 (emb S x)
  have hemb_weight (S : QuerySet s) (x : BitString ((2 * s) * m)) :
      weight (fun j : Fin s => g (splitBlock (emb S x) j)) =
        #((univ.filter fun i : Fin (2 * s) => g (splitBlock x i) = true) ∩ S.1) := by
    have hsplit_j (j : Fin s) :
        splitBlock (emb S x) j =
          if h : j.val < #S.1 then splitBlock x (S.1.orderEmbOfFin rfl ⟨j.val, h⟩) else y₀ :=
      splitBlock_joinBlock _ j
    simp only [weight, hsplit_j]
    refine card_bij
      (fun j hj =>
        have hlt : j.val < #S.1 := by
          by_contra hnot
          have hmem := (mem_filter.1 hj).2
          simp only [hnot, ↓reduceDIte, hy₀] at hmem; cases hmem
        S.1.orderEmbOfFin rfl ⟨j.val, hlt⟩)
      (fun j hj => by
        have hlt : j.val < #S.1 := by
          by_contra hnot
          have hmem := (mem_filter.1 hj).2
          simp only [hnot, ↓reduceDIte, hy₀] at hmem; cases hmem
        have hmem := (mem_filter.1 hj).2
        simp only [hlt, ↓reduceDIte] at hmem
        exact mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hmem⟩,
          Finset.orderEmbOfFin_mem S.1 rfl ⟨j.val, hlt⟩⟩)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 : j₁.val < #S.1 := by
          by_contra hnot; have hm := (mem_filter.1 hj₁).2
          simp only [hnot, ↓reduceDIte, hy₀] at hm; cases hm
        have h2 : j₂.val < #S.1 := by
          by_contra hnot; have hm := (mem_filter.1 hj₂).2
          simp only [hnot, ↓reduceDIte, hy₀] at hm; cases hm
        have hinj := (S.1.orderEmbOfFin rfl).injective h
        exact Fin.ext (Fin.mk.inj hinj))
      (fun i hi => by
        have hiS : i ∈ S.1 := (mem_inter.1 hi).2
        have hig : g (splitBlock x i) = true := (mem_filter.1 (mem_inter.1 hi).1).2
        have hmem_range : i ∈ Set.range (S.1.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hiS
        obtain ⟨k, hk⟩ := hmem_range
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt S.2.2⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · simp only [k.isLt, ↓reduceDIte, hk, hig]
        · exact hk)
  let Q : BitString ((2 * s) * m) → ℝ := fun x => Q_span (b_fn x)
  have hQ_deg : Q ∈ lowDegree ℝ (Fin ((2 * s) * m)) (4 * m_c * D') := by
    have hH_deg (i j : (Unit ⊕ QuerySet s) ⊕ QuerySet s) :
        (fun x => belovsHMat s (b_fn x) i j) ∈ lowDegree ℝ (Fin ((2 * s) * m)) D' := by
      have h1mb (S : QuerySet s) :
          (fun x => 1 - b_fn x S) ∈ lowDegree ℝ (Fin ((2 * s) * m)) D' :=
        Submodule.sub_mem _ (const_mem_lowDegree D' 1) (hb_deg S)
      rcases i with (⟨⟩ | S₁) | S₁ <;> rcases j with (⟨⟩ | S₂) | S₂
      · simpa [belovsHMat] using const_mem_lowDegree D' (0 : ℝ)
      · simpa [belovsHMat] using const_mem_lowDegree D' (0 : ℝ)
      · have : (fun x => belovsHMat s (b_fn x) (Sum.inl (Sum.inl ())) (Sum.inr S₂)) =
            ((belovsBetaParam s / 2) * (belovsTauHat s).ofLp S₂) • (fun x => 1 - b_fn x S₂) := by
          funext x; simp [belovsHMat, belovsAMat, Matrix.fromBlocks, mul_assoc]
        rw [this]; exact Submodule.smul_mem _ _ (h1mb S₂)
      · simpa [belovsHMat] using const_mem_lowDegree D' (0 : ℝ)
      · simpa [belovsHMat] using const_mem_lowDegree D' (0 : ℝ)
      · have : (fun x => belovsHMat s (b_fn x) (Sum.inl (Sum.inr S₁)) (Sum.inr S₂)) =
            ((1 / 2) * (belovsPperp s (EuclideanSpace.single S₂ 1)).ofLp S₁) •
              (fun x => 1 - b_fn x S₂) := by
          funext x; simp [belovsHMat, belovsAMat, Matrix.fromBlocks, mul_assoc]
        rw [this]; exact Submodule.smul_mem _ _ (h1mb S₂)
      · have : (fun x => belovsHMat s (b_fn x) (Sum.inr S₁) (Sum.inl (Sum.inl ()))) =
            ((belovsBetaParam s / 2) * (belovsTauHat s).ofLp S₁) • (fun x => 1 - b_fn x S₁) := by
          funext x; simp [belovsHMat, belovsAMat, Matrix.fromBlocks, mul_assoc]
        rw [this]; exact Submodule.smul_mem _ _ (h1mb S₁)
      · have : (fun x => belovsHMat s (b_fn x) (Sum.inr S₁) (Sum.inl (Sum.inr S₂))) =
            ((1 / 2) * (belovsPperp s (EuclideanSpace.single S₁ 1)).ofLp S₂) •
              (fun x => 1 - b_fn x S₁) := by
          funext x; simp [belovsHMat, belovsAMat, Matrix.fromBlocks, mul_assoc]
        rw [this]; exact Submodule.smul_mem _ _ (h1mb S₁)
      · simpa [belovsHMat] using const_mem_lowDegree D' (0 : ℝ)
    have hpow := mat_pow_mem_lowDegree_real (fun x => belovsHMat s (b_fn x)) hH_deg
    have hvec (a : (Unit ⊕ QuerySet s) ⊕ QuerySet s) :
        (fun x => (Polynomial.aeval (belovsHMat s (b_fn x)) q *ᵥ e₀) a) ∈
          lowDegree ℝ (Fin ((2 * s) * m)) (2 * m_c * D') := by
      have hrew : (fun x => (Polynomial.aeval (belovsHMat s (b_fn x)) q *ᵥ e₀) a) =
          ∑ k ∈ range (q.natDegree + 1),
            q.coeff k • fun x => (belovsHMat s (b_fn x) ^ k) a (Sum.inl (Sum.inl ())) := by
        funext x
        rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
        refine sum_congr rfl fun k _ => ?_
        simp [e₀]
      rw [hrew]
      refine sum_mem_lowDegree _ fun k hk => Submodule.smul_mem _ _ ?_
      have hk_le : k ≤ 2 * m_c := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hq_deg
      exact lowDegree_mono (Nat.mul_le_mul_right D' hk_le) (hpow k a (Sum.inl (Sum.inl ())))
    have hQ_rew : Q = ∑ a, (fun x => (Polynomial.aeval (belovsHMat s (b_fn x)) q *ᵥ e₀) a) *
        (fun x => (Polynomial.aeval (belovsHMat s (b_fn x)) q *ᵥ e₀) a) := by
      funext x; simp [Q, Q_span, sq]
    rw [hQ_rew, show 4 * m_c * D' = 2 * m_c * D' + 2 * m_c * D' by ring]
    exact sum_mem_lowDegree _ fun a _ => mul_mem_lowDegree (hvec a) (hvec a)
  have hdeg_final : 4 * m_c * D' ≤
      4 * 49 * C_red * C_log * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D :=
    belovs_degree_bound hm_le_sqrt rfl
  have hQ_lip (b₁ b₂ : QuerySet s → ℝ)
      (hb₁ : ∀ S, b₁ S ∈ Set.Icc (0 : ℝ) 1) (hb₂ : ∀ S, b₂ S ∈ Set.Icc (0 : ℝ) 1)
      (hbd : ∀ S, |b₁ S - b₂ S| ≤ ε) : |Q_span b₁ - Q_span b₂| ≤ 1 / 10 := by
    let v₁ : EuclideanSpace ℝ _ := WithLp.toLp 2 (Polynomial.aeval (belovsHMat s b₁) q *ᵥ e₀)
    let v₂ : EuclideanSpace ℝ _ := WithLp.toLp 2 (Polynomial.aeval (belovsHMat s b₂) q *ᵥ e₀)
    have hv₁_sq : Q_span b₁ = ‖v₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Q_span, v₁, Real.norm_eq_abs, sq_abs]
    have hv₂_sq : Q_span b₂ = ‖v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Q_span, v₂, Real.norm_eq_abs, sq_abs]
    have hv₁_le1 : ‖v₁‖ ≤ 1 := by
      have h := (hQ_Icc b₁ hb₁).2; rw [hv₁_sq] at h; nlinarith only [h, norm_nonneg v₁]
    have hv₂_le1 : ‖v₂‖ ≤ 1 := by
      have h := (hQ_Icc b₂ hb₂).2; rw [hv₂_sq] at h; nlinarith only [h, norm_nonneg v₂]
    have hdiff_op := hq_lip hε_pos.le (belovsHMat_isHermitian s b₁) (belovsHMat_isHermitian s b₂)
      (hH_opNorm b₁ hb₁) (hH_opNorm b₂ hb₂) (belovsHMat_diff_opNorm hs b₁ b₂ hbd)
    have hdiff_norm : ‖v₁ - v₂‖ ≤ 24 * (m_c : ℝ) ^ 2 * Real.exp 24 * ε := by
      have h1 := (opNormLe_iff_norm (by positivity)).1 hdiff_op e₀
      have hsub : v₁ - v₂ = WithLp.toLp 2 ((Polynomial.aeval (belovsHMat s b₁) q -
          Polynomial.aeval (belovsHMat s b₂) q) *ᵥ e₀) := by
        apply PiLp.ext; intro i; simp [v₁, v₂, Matrix.sub_mulVec]
      have he₀_norm : ‖(WithLp.toLp 2 e₀ : EuclideanSpace ℝ _)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 e₀ : EuclideanSpace ℝ _)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using he₀_sq
        nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 e₀ : EuclideanSpace ℝ _)]
      rw [← hsub, he₀_norm, mul_one] at h1
      exact h1
    have hsq_diff : |‖v₁‖ ^ 2 - ‖v₂‖ ^ 2| ≤ 2 * ‖v₁ - v₂‖ := by
      have h1 : |‖v₁‖ - ‖v₂‖| ≤ ‖v₁ - v₂‖ := abs_norm_sub_norm_le v₁ v₂
      rw [show ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 = (‖v₁‖ + ‖v₂‖) * (‖v₁‖ - ‖v₂‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg v₁) (norm_nonneg v₂))]
      nlinarith only [h1, hv₁_le1, hv₂_le1, norm_nonneg v₁, norm_nonneg v₂,
        abs_nonneg (‖v₁‖ - ‖v₂‖)]
    have h48_lt : 48 * (m_c : ℝ) ^ 2 * Real.exp 24 * ε ≤ 1 / 10 := by
      dsimp only [ε]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    rw [hv₁_sq, hv₂_sq]
    linarith only [hsq_diff, hdiff_norm, h48_lt]
  refine ⟨Q, lowDegree_mono hdeg_final hQ_deg, fun x => hQ_Icc (b_fn x) (hb_Icc x),
    fun x hx0 => ?_, fun x hx1 => ?_⟩
  · set Xz : Finset (Fin (2 * s)) := univ.filter fun i : Fin (2 * s) => g (splitBlock x i) = true
    have hXz_card : #Xz = s := hx0
    let b_ex : QuerySet s → ℝ := fun S => if Disjoint Xz S.1 then 0 else b_fn x S
    have hbex_Icc (S : QuerySet s) : b_ex S ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [b_ex]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hb_Icc x S
    have hdist (S : QuerySet s) : |b_fn x S - b_ex S| ≤ ε := by
      dsimp only [b_ex]
      by_cases hd : Disjoint Xz S.1
      · simp only [hd, ↓reduceIte, sub_zero, abs_of_nonneg (hb_Icc x S).1]
        refine hP'_pa.2.1 (emb S x) ?_
        change weight (fun j : Fin s => g (splitBlock (emb S x) j)) = 0
        rw [hemb_weight S x, Finset.disjoint_iff_inter_eq_empty.1 hd, card_empty]
      · simp only [hd, ↓reduceIte, sub_self, abs_zero]; exact hε_pos.le
    have h1 := hQ_lip (b_fn x) b_ex (hb_Icc x) hbex_Icc hdist
    have h2 := belovs_exact_0_bound hs hq_le1 hq_tail hbex_Icc hXz_card (fun S hd => by
      simp [b_ex, hd])
    dsimp only [Q]; linarith only [(abs_le.1 h1).2, h2]
  · set Yz : Finset (Fin (2 * s)) := univ.filter fun i : Fin (2 * s) => g (splitBlock x i) = true
    have hYz_card : #Yz = s + 1 := hx1
    let b_ex : QuerySet s → ℝ := fun S => if #(Yz ∩ S.1) = 1 then 1 else b_fn x S
    have hbex_Icc (S : QuerySet s) : b_ex S ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [b_ex]; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hb_Icc x S
    have hdist (S : QuerySet s) : |b_fn x S - b_ex S| ≤ ε := by
      dsimp only [b_ex]
      by_cases h1 : #(Yz ∩ S.1) = 1
      · simp only [h1, ↓reduceIte, abs_of_nonpos (sub_nonpos.2 (hb_Icc x S).2)]
        have hge := hP'_pa.2.2 (emb S x) (by
          change weight (fun j : Fin s => g (splitBlock (emb S x) j)) = 1
          rw [hemb_weight S x]; exact h1)
        linarith
      · simp only [h1, ↓reduceIte, sub_self, abs_zero]; exact hε_pos.le
    have h1 := hQ_lip (b_fn x) b_ex (hb_Icc x) hbex_Icc hdist
    have h2 := belovs_exact_1_bound (b := b_ex) hs hq_zero hYz_card
      (fun S h => by simp [b_ex, h])
    dsimp only [Q]; linarith only [(abs_le.1 h1).1, h2]

end Papers.arxiv_2407_08385
