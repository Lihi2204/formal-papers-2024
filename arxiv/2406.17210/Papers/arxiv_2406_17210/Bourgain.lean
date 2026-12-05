module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bourgain's Embedding Theorem into Euclidean Space

This module proves Theorem 1.1 (`main.tex:255-257`, citing Bourgain 1985) unconditionally under
standard Lean axioms: every finite metric space on `n ≥ 2` points embeds into Euclidean space
`LpSpace 2 N` (`PiLp 2 (fun _ : Fin N ↦ ℝ)`) with distortion at most `7 * Nat.clog 2 n`
(`O(log n)`).

## Main definitions

* `bourgainEmbedding`: explicit Fréchet-expectation embedding into Euclidean space `LpSpace 2 N`.

## Main results

* `bourgain_euclidean_embedding`: Theorem 1.1 (`main.tex:255-257`), every `n`-point finite metric
  space (`2 ≤ n`) admits an embedding into Euclidean space with distortion `≤ 7 * Nat.clog 2 n`
  (and hence `≤ 14 * Real.logb 2 n`).
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

private def subsetWeight {X : Type*} [Fintype X] (p : ℝ) (S : X → Bool) : ℝ :=
  ∏ x : X, if S x then p else 1 - p

private theorem subsetWeight_nonneg {X : Type*} [Fintype X] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : X → Bool) : 0 ≤ subsetWeight p S := by
  unfold subsetWeight
  refine Finset.prod_nonneg fun x _ ↦ ?_
  cases S x <;> simp <;> linarith

private theorem sum_subsetWeight {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) :
    ∑ S : X → Bool, subsetWeight p S = 1 := by
  unfold subsetWeight
  have h := Fintype.prod_sum (fun (_ : X) (b : Bool) ↦ if b then p else 1 - p)
  rw [← h]
  simp

private theorem sum_subsetWeight_filter_false {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (B : Finset X) :
    ∑ S : X → Bool, (if ∀ y ∈ B, S y = false then subsetWeight p S else 0) =
      (1 - p) ^ B.card := by
  have hfun : ∀ S : X → Bool,
      (if ∀ y ∈ B, S y = false then subsetWeight p S else 0) =
        ∏ x : X, if x ∈ B then (if S x = false then 1 - p else 0)
                 else (if S x then p else 1 - p) := by
    intro S
    split_ifs with hB
    · unfold subsetWeight
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ B
      · simp [hx, hB x hx]
      · simp [hx]
    · push Not at hB
      obtain ⟨y, hyB, hyT⟩ := hB
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
      simp [hyB, hyT]
  simp_rw [hfun]
  have h := Fintype.prod_sum (fun (x : X) (b : Bool) ↦
    if x ∈ B then (if b = false then 1 - p else 0) else (if b then p else 1 - p))
  rw [← h]
  calc
    ∏ x : X, ∑ b : Bool,
        (if x ∈ B then (if b = false then 1 - p else 0) else (if b then p else 1 - p))
        = ∏ x : X, if x ∈ B then (1 - p) else 1 := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ B <;> simp [hx]
    _ = (1 - p) ^ B.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2
          ext x
          simp

private theorem sum_subsetWeight_hit_miss {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (A B : Finset X) (hdisj : Disjoint A B) :
    ∑ S : X → Bool,
      (if (∃ x ∈ A, S x = true) ∧ (∀ y ∈ B, S y = false) then subsetWeight p S else 0) =
      (1 - (1 - p) ^ A.card) * (1 - p) ^ B.card := by
  have hsplit : ∀ S : X → Bool,
      (if (∃ x ∈ A, S x = true) ∧ (∀ y ∈ B, S y = false) then subsetWeight p S else 0) +
      (if ∀ y ∈ A ∪ B, S y = false then subsetWeight p S else 0) =
      (if ∀ y ∈ B, S y = false then subsetWeight p S else 0) := by
    intro S
    by_cases h3 : ∀ y ∈ B, S y = false
    · by_cases h1 : ∃ x ∈ A, S x = true
      · have h2 : ¬ ∀ y ∈ A ∪ B, S y = false := by
          obtain ⟨x, hxA, hxT⟩ := h1
          intro hall
          have := hall x (Finset.mem_union_left B hxA)
          simp [hxT] at this
        simp only [
          show (∃ x ∈ A, S x = true) ↔ True from iff_true_intro h1,
          show (∀ y ∈ B, S y = false) ↔ True from iff_true_intro h3,
          show (∀ y ∈ A ∪ B, S y = false) ↔ False from iff_false_intro h2,
          and_true, ↓reduceIte, add_zero]
      · have h2 : ∀ y ∈ A ∪ B, S y = false := by
          intro y hy
          rcases Finset.mem_union.mp hy with hyA | hyB
          · cases hSy : S y
            · rfl
            · exact absurd ⟨y, hyA, hSy⟩ h1
          · exact h3 y hyB
        simp only [
          show (∃ x ∈ A, S x = true) ↔ False from iff_false_intro h1,
          show (∀ y ∈ B, S y = false) ↔ True from iff_true_intro h3,
          show (∀ y ∈ A ∪ B, S y = false) ↔ True from iff_true_intro h2,
          false_and, ↓reduceIte, zero_add]
    · have h2 : ¬ ∀ y ∈ A ∪ B, S y = false :=
        fun hall ↦ h3 fun y hy ↦ hall y (Finset.mem_union_right A hy)
      simp only [
        show (∀ y ∈ B, S y = false) ↔ False from iff_false_intro h3,
        show (∀ y ∈ A ∪ B, S y = false) ↔ False from iff_false_intro h2,
        and_false, ↓reduceIte, add_zero]
  have hsum : (∑ S : X → Bool,
        if (∃ x ∈ A, S x = true) ∧ (∀ y ∈ B, S y = false) then subsetWeight p S else 0) +
      (∑ S : X → Bool, if ∀ y ∈ A ∪ B, S y = false then subsetWeight p S else 0) =
      ∑ S : X → Bool, if ∀ y ∈ B, S y = false then subsetWeight p S else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ hsplit S
  rw [sum_subsetWeight_filter_false, sum_subsetWeight_filter_false,
    Finset.card_union_of_disjoint hdisj, pow_add] at hsum
  linarith

/-- Point-to-subset distance `d(x, S)` (with `0` when `S` is empty). -/
private noncomputable def distToBoolSet {X : Type*} [Fintype X] [MetricSpace X]
    (x : X) (S : X → Bool) : ℝ :=
  if h : (Finset.univ.filter fun y : X ↦ S y = true).Nonempty then
    (Finset.univ.filter fun y : X ↦ S y = true).inf' h (fun y ↦ dist x y)
  else 0

private theorem abs_distToBoolSet_sub_le {X : Type*} [Fintype X] [MetricSpace X]
    (x y : X) (S : X → Bool) :
    |distToBoolSet x S - distToBoolSet y S| ≤ dist x y := by
  unfold distToBoolSet
  split_ifs with h
  · have hle : ∀ a b : X,
        (Finset.univ.filter fun z : X ↦ S z = true).inf' h (fun z ↦ dist a z) -
        (Finset.univ.filter fun z : X ↦ S z = true).inf' h (fun z ↦ dist b z) ≤ dist a b := by
      intro a b
      obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_mem_eq_inf' h (fun z ↦ dist b z)
      rw [hmin]
      have h1 : (Finset.univ.filter fun z : X ↦ S z = true).inf' h (fun z ↦ dist a z) ≤
          dist a z₀ := Finset.inf'_le _ hz₀
      linarith [dist_triangle a b z₀]
    rw [abs_sub_le_iff]
    exact ⟨hle x y, by rw [dist_comm]; exact hle y x⟩
  · simp [dist_nonneg]

private theorem distToBoolSet_sep {X : Type*} [Fintype X] [MetricSpace X]
    {x y : X} {S : X → Bool} {r₁ r₂ : ℝ}
    (hhit : ∃ z : X, dist x z ≤ r₁ ∧ S z = true)
    (hmiss : ∀ z : X, dist y z < r₂ → S z = false) :
    r₂ - r₁ ≤ |distToBoolSet x S - distToBoolSet y S| := by
  obtain ⟨z₁, hz₁d, hz₁S⟩ := hhit
  have hne : (Finset.univ.filter fun z : X ↦ S z = true).Nonempty :=
    ⟨z₁, by simp [hz₁S]⟩
  have hx : distToBoolSet x S ≤ r₁ := by
    unfold distToBoolSet
    simp only [hne, ↓reduceDIte]
    exact (Finset.inf'_le (fun z ↦ dist x z) (by simp [hz₁S])).trans hz₁d
  have hy : r₂ ≤ distToBoolSet y S := by
    unfold distToBoolSet
    simp only [hne, ↓reduceDIte]
    refine Finset.le_inf' hne _ fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_contra hlt
    push Not at hlt
    have := hmiss z hlt
    simp [hz] at this
  have hsub : r₂ - r₁ ≤ distToBoolSet y S - distToBoolSet x S := by linarith
  calc
    r₂ - r₁ ≤ distToBoolSet y S - distToBoolSet x S := hsub
    _ ≤ |distToBoolSet y S - distToBoolSet x S| := le_abs_self _
    _ = |distToBoolSet x S - distToBoolSet y S| := abs_sub_comm _ _

private theorem one_sub_pow_bound (m : ℕ) (hm : 1 ≤ m) :
    (1 / 12 : ℝ) ≤ (1 - (1 - (1 : ℝ) / (2 * m)) ^ m) * (1 - (1 : ℝ) / (2 * m)) ^ (2 * m) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  set p : ℝ := (1 : ℝ) / (2 * m)
  have hp0 : 0 ≤ p := by positivity
  have hp_le : p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 : (1 - p) ^ m ≤ 2 / 3 := by
    have hprod : (1 - p) ^ m * (1 + (m : ℝ) * p) ≤ 1 := by
      have hbern : 1 + (m : ℝ) * p ≤ (1 + p) ^ m := one_add_mul_le_pow (by linarith) m
      have hmul_le : (1 - p) ^ m * (1 + (m : ℝ) * p) ≤ (1 - p) ^ m * (1 + p) ^ m :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) m)
      have hsq : (1 - p) ^ m * (1 + p) ^ m = (1 - p ^ 2) ^ m := by
        rw [← mul_pow]; ring_nf
      have hle1 : (1 - p ^ 2) ^ m ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
      linarith
    have hmp : (m : ℝ) * p = 1 / 2 := by
      unfold p
      field_simp
    rw [hmp] at hprod
    linarith
  have h2 : (1 / 4 : ℝ) ≤ (1 - p) ^ (2 * m) := by
    have hbern : 1 + (m : ℝ) * (-p) ≤ (1 + (-p)) ^ m := one_add_mul_le_pow (by linarith) m
    rw [← sub_eq_add_neg] at hbern
    have hhalf : (1 / 2 : ℝ) ≤ (1 - p) ^ m := by
      have hmp : (m : ℝ) * p = 1 / 2 := by unfold p; field_simp
      linarith
    have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ ((1 - p) ^ m) ^ 2 := by nlinarith
    rw [← pow_mul, mul_comm m 2] at hsq
    linarith
  nlinarith

/-- Explicit Euclidean Bourgain embedding `X → LpSpace 2 N` (`N = Nat.clog 2 |X| * 2^|X|`)
using exact coordinate expectations over random subsets at scales `2^{-(j+1)}`. -/
noncomputable def bourgainEmbedding {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]
    (x : X) :
    LpSpace 2 (Fintype.card (Fin (Nat.clog 2 (Fintype.card X)) × (X → Bool))) :=
  WithLp.toLp 2 fun idx ↦
    let e := (Fintype.equivFin (Fin (Nat.clog 2 (Fintype.card X)) × (X → Bool))).symm idx
    Real.sqrt (subsetWeight ((2 : ℝ)⁻¹ ^ (e.1.val + 1)) e.2) * distToBoolSet x e.2

private noncomputable def bourgainRadius {X : Type*} [Fintype X] [MetricSpace X]
    (x y : X) (t : ℕ) : ℝ :=
  let L := Nat.clog 2 (Fintype.card X)
  if L ≤ t then dist x y / 2
  else
    let cand : Finset ℝ :=
      insert (dist x y / 2)
        ((Finset.univ.image fun z : X ↦ dist x z) ∪ (Finset.univ.image fun z : X ↦ dist y z))
    let good := cand.filter fun r ↦
      2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ r).card ∧
      2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ r).card
    if h : good.Nonempty then min (dist x y / 2) (good.min' h) else dist x y / 2

private theorem bourgainRadius_zero {X : Type*} [Fintype X] [MetricSpace X]
    {x y : X} (hL : 1 ≤ Nat.clog 2 (Fintype.card X)) :
    bourgainRadius x y 0 = 0 := by
  classical
  dsimp only [bourgainRadius]
  have hnot : ¬ Nat.clog 2 (Fintype.card X) ≤ 0 := by omega
  simp only [hnot, ↓reduceIte]
  set cand : Finset ℝ :=
    insert (dist x y / 2)
      ((Finset.univ.image fun z : X ↦ dist x z) ∪ (Finset.univ.image fun z : X ↦ dist y z))
  set good := cand.filter fun r ↦
    2 ^ 0 ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ r).card ∧
    2 ^ 0 ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ r).card
  have h0cand : (0 : ℝ) ∈ cand := by
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, dist_self x⟩
  have h0good : (0 : ℝ) ∈ good := by
    refine Finset.mem_filter.mpr ⟨h0cand, ?_, ?_⟩
    · exact Finset.one_le_card.mpr ⟨x, by simp⟩
    · exact Finset.one_le_card.mpr ⟨y, by simp⟩
  have hne : good.Nonempty := ⟨0, h0good⟩
  simp only [hne, ↓reduceDIte]
  have hmin0 : good.min' hne ≤ 0 := Finset.min'_le _ _ h0good
  have hmin_nonneg : 0 ≤ good.min' hne := by
    have hmem := Finset.min'_mem good hne
    have hcand := (Finset.mem_filter.mp hmem).1
    rcases Finset.mem_insert.mp hcand with heq | hu
    · rw [heq]; exact div_nonneg dist_nonneg zero_le_two
    · rcases Finset.mem_union.mp hu with hx | hy
      · rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩; rw [← hz]; exact dist_nonneg
      · rcases Finset.mem_image.mp hy with ⟨z, _, hz⟩; rw [← hz]; exact dist_nonneg
  have hmin_eq : good.min' hne = 0 := le_antisymm hmin0 hmin_nonneg
  rw [hmin_eq, min_eq_right (div_nonneg dist_nonneg zero_le_two)]

private theorem bourgainRadius_top {X : Type*} [Fintype X] [MetricSpace X] (x y : X) :
    bourgainRadius x y (Nat.clog 2 (Fintype.card X)) = dist x y / 2 := by
  dsimp only [bourgainRadius]
  simp only [le_refl, ↓reduceIte]

private theorem bourgainRadius_le_half {X : Type*} [Fintype X] [MetricSpace X] (x y : X) (t : ℕ) :
    bourgainRadius x y t ≤ dist x y / 2 := by
  dsimp only [bourgainRadius]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact le_rfl

private theorem card_ball_ge_of_bourgainRadius_lt {X : Type*} [Fintype X] [MetricSpace X]
    {x y : X} {t : ℕ} (ht : t < Nat.clog 2 (Fintype.card X))
    (hlt : bourgainRadius x y t < dist x y / 2) :
    2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ bourgainRadius x y t).card ∧
    2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ bourgainRadius x y t).card := by
  classical
  dsimp only [bourgainRadius] at hlt ⊢
  have hnot : ¬ Nat.clog 2 (Fintype.card X) ≤ t := Nat.not_le.mpr ht
  simp only [hnot, ↓reduceIte] at hlt ⊢
  set cand : Finset ℝ :=
    insert (dist x y / 2)
      ((Finset.univ.image fun z : X ↦ dist x z) ∪ (Finset.univ.image fun z : X ↦ dist y z))
  set good := cand.filter fun r ↦
    2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ r).card ∧
    2 ^ t ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ r).card
  by_cases hne : good.Nonempty
  · simp only [hne, ↓reduceDIte] at hlt ⊢
    have hmin_lt : good.min' hne < dist x y / 2 := by
      by_contra hge
      push Not at hge
      rw [min_eq_left hge] at hlt
      exact lt_irrefl _ hlt
    rw [min_eq_right hmin_lt.le]
    exact (Finset.mem_filter.mp (Finset.min'_mem good hne)).2
  · simp only [hne, ↓reduceDIte] at hlt
    exact absurd hlt (lt_irrefl _)

private theorem exists_openBall_lt_pow {X : Type*} [Fintype X] [MetricSpace X]
    {x y : X} {t : ℕ} :
    (Finset.univ.filter fun z : X ↦ dist x z < bourgainRadius x y (t + 1)).card < 2 ^ (t + 1) ∨
    (Finset.univ.filter fun z : X ↦ dist y z < bourgainRadius x y (t + 1)).card < 2 ^ (t + 1) := by
  classical
  set r := bourgainRadius x y (t + 1)
  by_cases htop : Nat.clog 2 (Fintype.card X) ≤ t + 1
  · have hr_eq : r = dist x y / 2 := by
      change bourgainRadius x y (t + 1) = dist x y / 2
      dsimp only [bourgainRadius]
      simp only [htop, ↓reduceIte]
    set Bx := Finset.univ.filter fun z : X ↦ dist x z < r
    set By := Finset.univ.filter fun z : X ↦ dist y z < r
    have hdisj : Disjoint Bx By := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [Bx, By, Finset.mem_filter, Finset.mem_univ, true_and, hr_eq] at hzx hzy
      linarith [dist_triangle x z y, dist_comm z y]
    have hsum : Bx.card + By.card ≤ Fintype.card X := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hle_pow : Fintype.card X ≤ 2 ^ (t + 1) := by
      have h1 : Fintype.card X ≤ 2 ^ Nat.clog 2 (Fintype.card X) :=
        Nat.le_pow_clog (by omega) _
      exact h1.trans (Nat.pow_le_pow_right (by omega) htop)
    have hpos_pow : 0 < 2 ^ (t + 1) := by positivity
    by_contra hboth
    push Not at hboth
    omega
  · by_contra hboth
    push Not at hboth
    obtain ⟨hx_ge, hy_ge⟩ := hboth
    set Bx := Finset.univ.filter fun z : X ↦ dist x z < r
    set By := Finset.univ.filter fun z : X ↦ dist y z < r
    have hBxne : Bx.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hx_ge)
    have hByne : By.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hy_ge)
    let rx := Bx.sup' hBxne (fun z ↦ dist x z)
    let ry := By.sup' hByne (fun z ↦ dist y z)
    let r' := max rx ry
    have hrx_lt : rx < r := (Finset.sup'_lt_iff hBxne).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hry_lt : ry < r := (Finset.sup'_lt_iff hByne).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hr'_lt : r' < r := max_lt hrx_lt hry_lt
    have hr'_cand : r' ∈ insert (dist x y / 2)
        ((Finset.univ.image fun z : X ↦ dist x z) ∪ (Finset.univ.image fun z : X ↦ dist y z)) := by
      rcases le_total rx ry with hle | hle
      · rw [show r' = ry from max_eq_right hle]
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' hByne (fun z ↦ dist y z)
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz.symm⟩))
      · rw [show r' = rx from max_eq_left hle]
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' hBxne (fun z ↦ dist x z)
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz.symm⟩))
    have hr'_good_x : 2 ^ (t + 1) ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ r').card := by
      refine hx_ge.trans (Finset.card_le_card fun z hz ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.le_sup' (fun z ↦ dist x z) hz).trans (le_max_left rx ry)
    have hr'_good_y : 2 ^ (t + 1) ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ r').card := by
      refine hy_ge.trans (Finset.card_le_card fun z hz ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.le_sup' (fun z ↦ dist y z) hz).trans (le_max_right rx ry)
    have hr_le : r ≤ r' := by
      change bourgainRadius x y (t + 1) ≤ r'
      dsimp only [bourgainRadius]
      simp only [htop, ↓reduceIte]
      set cand : Finset ℝ :=
        insert (dist x y / 2)
          ((Finset.univ.image fun z : X ↦ dist x z) ∪ (Finset.univ.image fun z : X ↦ dist y z))
      set good := cand.filter fun s ↦
        2 ^ (t + 1) ≤ (Finset.univ.filter fun z : X ↦ dist x z ≤ s).card ∧
        2 ^ (t + 1) ≤ (Finset.univ.filter fun z : X ↦ dist y z ≤ s).card
      have hr'_mem : r' ∈ good := Finset.mem_filter.mpr ⟨hr'_cand, hr'_good_x, hr'_good_y⟩
      have hne : good.Nonempty := ⟨r', hr'_mem⟩
      simp only [hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.min'_le _ _ hr'_mem)
    linarith

/-- Theorem 1.1 (`main.tex:255-257`, Bourgain 1985): every finite metric space `X` on `n ≥ 2`
points admits an embedding into Euclidean space (`LpSpace 2 N`) with distortion at most
`7 * Nat.clog 2 n` (`O(log n)`). -/
theorem bourgain_euclidean_embedding {X : Type*} [Fintype X] [MetricSpace X]
    (hn : 2 ≤ Fintype.card X) :
    ∃ (N : ℕ) (f : X → LpSpace 2 N),
      HasDistortion (dist : X → X → ℝ) f (7 * (Nat.clog 2 (Fintype.card X) : ℝ)) := by
  classical
  set L : ℕ := Nat.clog 2 (Fintype.card X)
  have hL1 : 1 ≤ L := by
    have : 0 < Nat.clog 2 (Fintype.card X) := Nat.clog_pos (by omega) (by omega)
    omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set N := Fintype.card (Fin L × (X → Bool))
  refine ⟨N, bourgainEmbedding, (hasDistortion_iff _ _ _).mpr
    ⟨Real.sqrt (48 * (L : ℝ)), Real.sqrt (L : ℝ), (hasDistortionBounds_iff _ _ _ _).mpr ?_, ?_⟩⟩
  · refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr hLpos, fun x y ↦ ?_⟩
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hdist_sq : dist (bourgainEmbedding x) (bourgainEmbedding y) ^ 2 =
        ∑ j : Fin L, ∑ S : X → Bool,
          subsetWeight ((2 : ℝ)⁻¹ ^ (j.val + 1)) S *
            |distToBoolSet x S - distToBoolSet y S| ^ 2 := by
      rw [dist_lpSpace_eq_sum (by simp), h2, one_div]
      have hnonneg : 0 ≤ ∑ idx : Fin N,
          |bourgainEmbedding x idx - bourgainEmbedding y idx| ^ (2 : ℝ) :=
        Finset.sum_nonneg fun idx _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num,
        Real.rpow_one]
      have hcast2 : (∑ idx : Fin N, |bourgainEmbedding x idx - bourgainEmbedding y idx| ^ (2 : ℝ)) =
          ∑ idx : Fin N, |bourgainEmbedding x idx - bourgainEmbedding y idx| ^ 2 := by
        refine Finset.sum_congr rfl fun idx _ ↦ Real.rpow_two _
      rw [hcast2]
      have hre := Fintype.sum_equiv
        (Fintype.equivFin (Fin L × (X → Bool))).symm
        (fun idx : Fin N ↦ |bourgainEmbedding x idx - bourgainEmbedding y idx| ^ 2)
        (fun e : Fin L × (X → Bool) ↦
          subsetWeight ((2 : ℝ)⁻¹ ^ (e.1.val + 1)) e.2 *
            |distToBoolSet x e.2 - distToBoolSet y e.2| ^ 2)
        (fun idx ↦ by
          set e := (Fintype.equivFin (Fin L × (X → Bool))).symm idx
          have hsub : bourgainEmbedding x idx - bourgainEmbedding y idx =
              Real.sqrt (subsetWeight ((2 : ℝ)⁻¹ ^ (e.1.val + 1)) e.2) *
                (distToBoolSet x e.2 - distToBoolSet y e.2) := by
            simp only [bourgainEmbedding, PiLp.toLp_apply, e]
            ring
          rw [hsub, abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
          exact subsetWeight_nonneg (by positivity)
            (pow_le_one₀ (by positivity) (by norm_num)) e.2)
      rw [hre, Fintype.sum_prod_type]
    constructor
    · -- Lower bound: `dist x y / √(48 L) ≤ dist (f x) (f y)`.
      have hstep : ∀ j : Fin L,
          (1 / 12 : ℝ) * max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val) ^ 2 ≤
          ∑ S : X → Bool, subsetWeight ((2 : ℝ)⁻¹ ^ (j.val + 1)) S *
            |distToBoolSet x S - distToBoolSet y S| ^ 2 := by
        intro j
        set r₁ := bourgainRadius x y j.val
        set r₂ := bourgainRadius x y (j.val + 1)
        by_cases hlt : r₁ < r₂
        · have hr1_lt_half : r₁ < dist x y / 2 :=
            lt_of_lt_of_le hlt (bourgainRadius_le_half x y (j.val + 1))
          have hr1_nonneg : 0 ≤ r₁ := by
            dsimp only [r₁, bourgainRadius]
            split_ifs with h1 h2
            · exact div_nonneg dist_nonneg zero_le_two
            · refine le_min (div_nonneg dist_nonneg zero_le_two) ?_
              have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h2)).1
              rcases Finset.mem_insert.mp hmem with heq | hu
              · rw [heq]; exact div_nonneg dist_nonneg zero_le_two
              · rcases Finset.mem_union.mp hu with hx | hy
                · rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩; rw [← hz]; exact dist_nonneg
                · rcases Finset.mem_image.mp hy with ⟨z, _, hz⟩; rw [← hz]; exact dist_nonneg
            · exact div_nonneg dist_nonneg zero_le_two
          obtain ⟨hx_ge, hy_ge⟩ := card_ball_ge_of_bourgainRadius_lt j.isLt hr1_lt_half
          have hopen := exists_openBall_lt_pow (x := x) (y := y) (t := j.val)
          set p : ℝ := (2 : ℝ)⁻¹ ^ (j.val + 1)
          have hp0 : 0 ≤ p := by positivity
          have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have hkey : ∀ (u v : X),
              2 ^ j.val ≤ (Finset.univ.filter fun z : X ↦ dist u z ≤ r₁).card →
              (Finset.univ.filter fun z : X ↦ dist v z < r₂).card < 2 ^ (j.val + 1) →
              r₁ + r₂ ≤ dist u v →
              (1 / 12 : ℝ) * (r₂ - r₁) ^ 2 ≤
                ∑ S : X → Bool, subsetWeight p S *
                  |distToBoolSet u S - distToBoolSet v S| ^ 2 := by
            intro u v hAge hBlt hsumr
            set A := Finset.univ.filter fun z : X ↦ dist u z ≤ r₁
            set B := Finset.univ.filter fun z : X ↦ dist v z < r₂
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro z hzA hzB
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hzA hzB
              linarith [dist_triangle u z v, dist_comm z v]
            have hprob_ge : (1 / 12 : ℝ) ≤ (1 - (1 - p) ^ A.card) * (1 - p) ^ B.card := by
              have h1m : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
              have hp_eq : p = (1 : ℝ) / (2 * ((2 ^ j.val : ℕ) : ℝ)) := by
                simp only [p, pow_succ, Nat.cast_pow, Nat.cast_ofNat]
                rw [inv_pow]
                field_simp
              have hbase := one_sub_pow_bound (2 ^ j.val) h1m
              rw [← hp_eq] at hbase
              have hA : (1 - p) ^ A.card ≤ (1 - p) ^ (2 ^ j.val) :=
                pow_le_pow_of_le_one (by linarith) (by linarith) hAge
              have hB : (1 - p) ^ (2 * 2 ^ j.val) ≤ (1 - p) ^ B.card := by
                have hBle : B.card ≤ 2 * 2 ^ j.val := by
                  have : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by ring
                  omega
                exact pow_le_pow_of_le_one (by linarith) (by linarith) hBle
              have hA' : 1 - (1 - p) ^ (2 ^ j.val) ≤ 1 - (1 - p) ^ A.card := by linarith
              have hposA : 0 ≤ 1 - (1 - p) ^ (2 ^ j.val) := by
                have : (1 - p) ^ (2 ^ j.val) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
                linarith
              have hposB : 0 ≤ (1 - p) ^ (2 * 2 ^ j.val) := pow_nonneg (by linarith) _
              exact hbase.trans (mul_le_mul hA' hB hposB (by linarith))
            calc
              (1 / 12 : ℝ) * (r₂ - r₁) ^ 2
                  ≤ ((1 - (1 - p) ^ A.card) * (1 - p) ^ B.card) * (r₂ - r₁) ^ 2 :=
                    mul_le_mul_of_nonneg_right hprob_ge (sq_nonneg _)
              _ = (∑ S : X → Bool,
                    if (∃ z ∈ A, S z = true) ∧ (∀ z ∈ B, S z = false) then subsetWeight p S else 0)
                    * (r₂ - r₁) ^ 2 := by rw [sum_subsetWeight_hit_miss p A B hdisj]
              _ = ∑ S : X → Bool,
                    (if (∃ z ∈ A, S z = true) ∧ (∀ z ∈ B, S z = false) then subsetWeight p S else 0)
                    * (r₂ - r₁) ^ 2 := by rw [Finset.sum_mul]
              _ ≤ ∑ S : X → Bool,
                    subsetWeight p S * |distToBoolSet u S - distToBoolSet v S| ^ 2 := by
                  refine Finset.sum_le_sum fun S _ ↦ ?_
                  split_ifs with hhm
                  · obtain ⟨⟨z, hzA, hzT⟩, hmiss⟩ := hhm
                    have hsep : r₂ - r₁ ≤ |distToBoolSet u S - distToBoolSet v S| :=
                      distToBoolSet_sep
                        ⟨z, (Finset.mem_filter.mp hzA).2, hzT⟩
                        (fun w hw ↦ hmiss w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩))
                    have hsq : (r₂ - r₁) ^ 2 ≤ |distToBoolSet u S - distToBoolSet v S| ^ 2 := by
                      nlinarith [hlt]
                    exact mul_le_mul_of_nonneg_left hsq (subsetWeight_nonneg hp0 hp1 S)
                  · rw [zero_mul]
                    exact mul_nonneg (subsetWeight_nonneg hp0 hp1 S) (sq_nonneg _)
          have hsum_half : r₁ + r₂ ≤ dist x y := by
            linarith [bourgainRadius_le_half x y j.val, bourgainRadius_le_half x y (j.val + 1)]
          rw [max_eq_right (sub_nonneg.mpr hlt.le)]
          rcases hopen with hx_lt | hy_lt
          · have hres := hkey y x hy_ge hx_lt (by rw [dist_comm]; exact hsum_half)
            simpa only [abs_sub_comm] using hres
          · exact hkey x y hx_ge hy_lt hsum_half
        · have hmax0 : max (0 : ℝ) (r₂ - r₁) = 0 := max_eq_left (by linarith)
          rw [hmax0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          refine Finset.sum_nonneg fun S _ ↦ mul_nonneg ?_ (sq_nonneg _)
          exact subsetWeight_nonneg (by positivity)
            (pow_le_one₀ (by positivity) (by norm_num)) S
      have hsum_step : (1 / 12 : ℝ) * ∑ j : Fin L,
            max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val) ^ 2 ≤
          dist (bourgainEmbedding x) (bourgainEmbedding y) ^ 2 := by
        rw [hdist_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hstep j
      have htelesc : dist x y / 2 ≤
          ∑ j : Fin L, max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val) := by
        have hsum_raw : ∑ j : Fin L,
            (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val) = dist x y / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ bourgainRadius x y (k + 1) - bourgainRadius x y k),
            Finset.sum_range_sub (fun k ↦ bourgainRadius x y k) L,
            bourgainRadius_top, bourgainRadius_zero hL1, sub_zero]
        rw [← hsum_raw]
        exact Finset.sum_le_sum fun j _ ↦ le_max_right _ _
      have hcs : (∑ j : Fin L,
            max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val)) ^ 2 ≤
          (L : ℝ) * ∑ j : Fin L,
            max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val) ^ 2 := by
        set a : Fin L → ℝ :=
          fun j ↦ max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val)
        have h0 : (0 : ℝ) ≤ ∑ i : Fin L, ∑ j : Fin L, (a i - a j) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have hexp : (∑ i : Fin L, ∑ j : Fin L, (a i - a j) ^ 2) =
            2 * ((L : ℝ) * ∑ i : Fin L, a i ^ 2 - (∑ i : Fin L, a i) ^ 2) := by
          have hsub : ∀ i j : Fin L, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 :=
            fun i j ↦ by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
          have h2sum : (∑ x : Fin L, 2 * a x) = 2 * ∑ x : Fin L, a x :=
            (Finset.mul_sum ..).symm
          rw [h2sum]
          ring
        linarith
      have hsq_low : ((1 / Real.sqrt (48 * (L : ℝ))) * dist x y) ^ 2 ≤
          dist (bourgainEmbedding x) (bourgainEmbedding y) ^ 2 := by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity)]
        have hnonneg_t : 0 ≤ dist x y / 2 := div_nonneg dist_nonneg zero_le_two
        have htelesc_sq : (dist x y / 2) ^ 2 ≤
            (∑ j : Fin L, max 0 (bourgainRadius x y (j.val + 1) - bourgainRadius x y j.val)) ^ 2 :=
          by nlinarith
        have h1 : (dist x y / 2) ^ 2 / (12 * (L : ℝ)) ≤
            dist (bourgainEmbedding x) (bourgainEmbedding y) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have heq : (48 * (L : ℝ))⁻¹ * dist x y ^ 2 = (dist x y / 2) ^ 2 / (12 * (L : ℝ)) := by
          field_simp
          ring
        linarith
      have hnonneg_l : 0 ≤ (1 / Real.sqrt (48 * (L : ℝ))) * dist x y := by positivity
      have hnonneg_r : 0 ≤ dist (bourgainEmbedding x) (bourgainEmbedding y) :=
        dist_lpSpace_nonneg (by simp) _ _
      nlinarith
    · -- Upper bound: `dist (f x) (f y) ≤ √L * dist x y`.
      have hsq_high : dist (bourgainEmbedding x) (bourgainEmbedding y) ^ 2 ≤
          (Real.sqrt (L : ℝ) * dist x y) ^ 2 := by
        rw [hdist_sq, mul_pow, Real.sq_sqrt hLpos.le]
        calc
          ∑ j : Fin L, ∑ S : X → Bool,
              subsetWeight ((2 : ℝ)⁻¹ ^ (j.val + 1)) S *
                |distToBoolSet x S - distToBoolSet y S| ^ 2
              ≤ ∑ j : Fin L, ∑ S : X → Bool,
                  subsetWeight ((2 : ℝ)⁻¹ ^ (j.val + 1)) S * dist x y ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun S _ ↦ ?_
                have habs := abs_distToBoolSet_sub_le x y S
                have hsq : |distToBoolSet x S - distToBoolSet y S| ^ 2 ≤ dist x y ^ 2 := by
                  nlinarith [abs_nonneg (distToBoolSet x S - distToBoolSet y S),
                    dist_nonneg (x := x) (y := y)]
                exact mul_le_mul_of_nonneg_left hsq
                  (subsetWeight_nonneg (by positivity)
                    (pow_le_one₀ (by positivity) (by norm_num)) S)
          _ = ∑ j : Fin L, (∑ S : X → Bool, subsetWeight ((2 : ℝ)⁻¹ ^ (j.val + 1)) S) *
                dist x y ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
          _ = (L : ℝ) * dist x y ^ 2 := by
                simp [sum_subsetWeight]
      have hnonneg_l : 0 ≤ dist (bourgainEmbedding x) (bourgainEmbedding y) :=
        dist_lpSpace_nonneg (by simp) _ _
      have hnonneg_r : 0 ≤ Real.sqrt (L : ℝ) * dist x y := by positivity
      nlinarith
  · rw [← Real.sqrt_mul (by positivity)]
    have h48 : Real.sqrt (48 * (L : ℝ) * (L : ℝ)) ≤ 7 * (L : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact h48

end Papers.arxiv_2406_17210
