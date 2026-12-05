module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ali, Mohamad Nazri Bin Husin,
   Muhammad Faisal Nadeem, "Extremal Values of the Atom-Bond Connectivity Index for Trees with
   Given Roman Domination Numbers", arXiv:2411.11850 (v1), https://arxiv.org/abs/2411.11850.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11850.InductiveMargins
public import Papers.arxiv_2411_11850.TreeSurgery
public import Papers.arxiv_2411_11850.Errata

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal ABC Bounds and Tree Characterizations (`arXiv:2411.11850v1`)

This module formalizes all main theorems from Sections 2 and 3 of Ali, Husin, and Nadeem
(`arXiv:2411.11850v1`):

1. **Section 2 Theorem 1 (`th1`)**: $\Gamma_R(P_n) = \lceil 2n / 3 \rceil$ (Cockayne et al. 2004).
2. **Section 3 Lemma 3.1 (`lem4_recursion`, `lem4_step`)**: leaf-deletion recursion and inductive
   lower-bound step for end-stem vertices of degree $m \ge 3$.
3. **Section 3 Theorems 3.3 & 3.5 (`them3_strict_of_ne_starGraph`, `them3`, `them5`)**: complete
   inductive proof of $ABC(T) \le f_{\max}(n, \Gamma_R(T))$ for all finite trees of order
   $n \ge 2$, with equality if and only if $T$ is a star graph $S_n$.

See `LowerExtremal.lean` for Section 3 Theorems 3.2 and 3.4 (`them2_*`, `them4_*`).
-/

public section

open scoped Finset

universe u

namespace Papers.arxiv_2411_11850

/-! ### 1. Private Algebraic, Ceiling, and Graph Helpers -/

private lemma dite_val_of_pos {α : Sort*} {p : Prop} [Decidable p]
    {a : p → α} {b : α} (hp : p) : (if h : p then a h else b) = a hp :=
  @dite_eq_left_of_eq_true _ _ _ _ _ (eq_true hp)

private lemma dite_val_of_neg {α : Sort*} {p : Prop} [Decidable p]
    {a : p → α} {b : α} (hp : ¬p) : (if h : p then a h else b) = b :=
  @dite_eq_right_of_eq_false _ _ _ _ _ (eq_false hp)

private lemma ite_val_of_pos {α : Sort*} {p : Prop} [Decidable p]
    {a b : α} (hp : p) : (if p then a else b) = a :=
  @ite_eq_left_of_eq_true _ _ _ _ _ (eq_true hp)

private lemma ite_val_of_neg {α : Sort*} {p : Prop} [Decidable p]
    {a b : α} (hp : ¬p) : (if p then a else b) = b :=
  @ite_eq_right_of_eq_false _ _ _ _ _ (eq_false hp)

private lemma rat_lt_sqrt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 < x) : q < Real.sqrt x := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt (sq_nonneg q) h

private lemma sqrt_lt_rat {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x < q ^ 2) :
    Real.sqrt x < q := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt hx h

private lemma inv_sqrt_lt_of_gt {x q : ℝ} (hq : 0 < q) (h : q < Real.sqrt x) :
    (Real.sqrt x)⁻¹ < q⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt hq h

private lemma inv_sqrt_gt_of_lt {x q : ℝ} (hx : 0 < x) (h : Real.sqrt x < q) :
    q⁻¹ < (Real.sqrt x)⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) h

private lemma natCeil_two_mul_div_three_eq_intCeil (n : ℕ) :
    ((Nat.ceil ((2 * (n : ℚ)) / 3) : ℕ) : ℝ) = (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) := by
  suffices h : ((Nat.ceil ((2 * (n : ℚ)) / 3) : ℕ) : ℤ) = ⌈(2 * (n : ℝ)) / 3⌉ by exact_mod_cast h
  rw [eq_comm, Int.ceil_eq_iff]
  refine ⟨?_, by simpa using (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((2 * (n : ℚ)) / 3))⟩
  by_cases hc0 : Nat.ceil ((2 * (n : ℚ)) / 3) = 0
  · have hq0 : (2 * (n : ℚ)) / 3 ≤ 0 := Nat.ceil_eq_zero.mp hc0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith : (n : ℚ) ≤ 0))
    subst hn0; simp
  · have hlt : (((Nat.ceil ((2 * (n : ℚ)) / 3) - 1 : ℕ) : ℚ)) < (2 * (n : ℚ)) / 3 := by
      by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
    have h1 : (((Nat.ceil ((2 * (n : ℚ)) / 3) - 1 : ℕ) : ℝ)) < (2 * (n : ℝ)) / 3 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hlt
    rwa [Nat.cast_sub (by omega : 1 ≤ Nat.ceil ((2 * (n : ℚ)) / 3)), Nat.cast_one] at h1

private lemma intCeil_two_mul_sub_three {n : ℕ} (hn : 3 ≤ n) :
    (⌈(2 * ((n - 3 : ℕ) : ℝ)) / 3⌉ : ℝ) = (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) - 2 := by
  suffices h : ⌈(2 * ((n - 3 : ℕ) : ℝ)) / 3⌉ = ⌈(2 * (n : ℝ)) / 3⌉ - 2 by exact_mod_cast h
  rw [Int.ceil_eq_iff, Nat.cast_sub hn]; push_cast
  have h1 := Int.ceil_lt_add_one ((2 * (n : ℝ)) / 3); have h2 := Int.le_ceil ((2 * (n : ℝ)) / 3)
  constructor <;> linarith

private lemma intCeil_two_mul_sub_four_ge {n : ℕ} (hn : 4 ≤ n) :
    (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) - 3 ≤ (⌈(2 * ((n - 4 : ℕ) : ℝ)) / 3⌉ : ℝ) := by
  suffices h : ⌈(2 * (n : ℝ)) / 3⌉ - 3 ≤ ⌈(2 * ((n - 4 : ℕ) : ℝ)) / 3⌉ by exact_mod_cast h
  rw [sub_le_iff_le_add, Int.ceil_le, Nat.cast_sub hn]; push_cast
  have h1 := Int.le_ceil ((2 * ((n : ℝ) - 4)) / 3); linarith

private lemma intCeil_two_mul_sub_five_ge {n : ℕ} (hn : 5 ≤ n) :
    (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) - 4 ≤ (⌈(2 * ((n - 5 : ℕ) : ℝ)) / 3⌉ : ℝ) := by
  suffices h : ⌈(2 * (n : ℝ)) / 3⌉ - 4 ≤ ⌈(2 * ((n - 5 : ℕ) : ℝ)) / 3⌉ by exact_mod_cast h
  rw [sub_le_iff_le_add, Int.ceil_le, Nat.cast_sub hn]; push_cast
  have h1 := Int.le_ceil ((2 * ((n : ℝ) - 5)) / 3); linarith

private lemma nat_cast_eq_sub_one {a b : ℕ} (h : a + 1 = b) : ((a : ℕ) : ℝ) = (b : ℝ) - 1 := by
  have : (a : ℝ) + 1 = (b : ℝ) := by exact_mod_cast h
  linarith

private lemma nat_cast_eq_sub_two {a b : ℕ} (h : a + 2 = b) : ((a : ℕ) : ℝ) = (b : ℝ) - 2 := by
  have : (a : ℝ) + 2 = (b : ℝ) := by exact_mod_cast h
  linarith

private lemma nat_cast_eq_sub_three {a b : ℕ} (h : a + 3 = b) : ((a : ℕ) : ℝ) = (b : ℝ) - 3 := by
  have : (a : ℝ) + 3 = (b : ℝ) := by exact_mod_cast h
  linarith

private lemma fMin_sub_shift_le {n k : ℕ} (hk : k ≤ n) (c d γ : ℝ)
    (hceil : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) - c ≤ (⌈(2 * ((n - k : ℕ) : ℝ)) / 3⌉ : ℝ)) :
    (1 / Real.sqrt 2) * (-(k : ℝ)) + (-c) * (3 / 4 - 1 / Real.sqrt 2) -
        d * (1 / Real.sqrt 2 - 3 / 4) ≤
      fMin (n - k) (γ - d) - fMin n γ := by
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk]
  rw [fMin_def, fMin_def]
  have hinv2 := inv_sqrt_lt_of_gt (by norm_num)
    (rat_lt_sqrt (by norm_num) (by norm_num) : (1414 / 1000 : ℝ) < Real.sqrt 2)
  norm_num at hinv2
  have hcoeff : 0 < 3 / 4 - 1 / Real.sqrt 2 := by simp only [one_div]; linarith
  have hmul : (-c) * (3 / 4 - 1 / Real.sqrt 2) ≤
      ((⌈(2 * ((n - k : ℕ) : ℝ)) / 3⌉ : ℝ) - (⌈(2 * (n : ℝ)) / 3⌉ : ℝ)) *
        (3 / 4 - 1 / Real.sqrt 2) := by nlinarith only [hceil, hcoeff]
  have hid :
      (1 / Real.sqrt 2) * (((n - k : ℕ) : ℝ) - 1) + (-c) * (3 / 4 - 1 / Real.sqrt 2) +
        (γ - d) * (1 / Real.sqrt 2 - 3 / 4) -
        ((1 / Real.sqrt 2) * ((n : ℝ) - 1) + γ * (1 / Real.sqrt 2 - 3 / 4)) =
      (1 / Real.sqrt 2) * (-(k : ℝ)) + (-c) * (3 / 4 - 1 / Real.sqrt 2) -
        d * (1 / Real.sqrt 2 - 3 / 4) := by rw [hsub]; ring
  linarith

private lemma romanDominationNumber_induce_compl_singleton_eq_of_four_le_degree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w v z : V} {m j : ℕ} (hw : G.IsLeaf w) (hwv : G.Adj w v) (hvdeg : G.degree v = m)
    (hm : 4 ≤ m) (hvz : G.Adj v z) (hzdeg : G.degree z = j) (hj : 2 ≤ j)
    (hleaf : ∀ y : V, G.Adj v y → y ≠ z → G.IsLeaf y) :
    (G.induce ({w}ᶜ : Set V)).romanDominationNumber = G.romanDominationNumber := by
  have hwz : w ≠ z := fun h ↦ by
    have h1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp hw; rw [h, hzdeg] at h1; omega
  have hsub : ({w, z} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl <;> [exact hwv.symm; exact hvz]
  have hcard_rem : 2 ≤ (G.neighborFinset v \ {w, z}).card := by
    rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree,
      Finset.card_pair hwz, hvdeg]; omega
  obtain ⟨w₂, hw₂_mem, w₃, hw₃_mem, hw₂₃⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v \ {w, z}).card)
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hw₂_mem hw₃_mem
  exact romanDominationNumber_induce_compl_singleton_eq hw hwv hw₂_mem.2.1 hw₂_mem.1
    (hleaf w₂ hw₂_mem.1 hw₂_mem.2.2) hw₃_mem.2.1 hw₂₃.symm hw₃_mem.1
    (hleaf w₃ hw₃_mem.1 hw₃_mem.2.2)

private lemma eq_starGraph_of_card_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : Fintype.card V = 2) (r : V) :
    G = SimpleGraph.starGraph r := by
  classical
  obtain ⟨u, hur⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) r
  have hadj : G.Adj r u := by
    obtain ⟨p⟩ := hG.preconnected r u
    cases p with
    | nil => exact absurd rfl hur.symm
    | @cons _ w _ hrw _ =>
      have hw : w = u := by
        by_contra hwu
        have h3 : ({r, u, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hwu)]
          simp [hur.symm, G.ne_of_adj hrw]
        have := Finset.card_le_univ ({r, u, w} : Finset V); omega
      exact hw ▸ hrw
  have hall : ∀ x : V, x = r ∨ x = u := by
    intro x; by_contra hxr; push Not at hxr
    have h3 : ({r, u, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxr.2.symm]; simp [hur.symm, hxr.1.symm]
    have := Finset.card_le_univ ({r, u, x} : Finset V); omega
  ext x y; rw [SimpleGraph.starGraph_adj]
  rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
    simp [hadj, hadj.symm, hur, hur.symm]

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card ({w}ᶜ : Set V) = Fintype.card V - 1 := by
  classical rw [Fintype.card_compl_set]; simp

private lemma card_compl_pair {V : Type*} [Fintype V] [DecidableEq V] {w v : V} (hwv : w ≠ v) :
    Fintype.card ({w, v}ᶜ : Set V) = Fintype.card V - 2 := by
  classical
  have heq : Fintype.card ({w, v}ᶜ : Set V) = Fintype.card (({w, v} : Finset V)ᶜ : Finset V) :=
    Fintype.card_congr
      ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr (by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or]; have hx := x.2
          rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
          exact hx)⟩,
       fun x ↦ ⟨x.1, by
          rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have hx := Finset.mem_compl.mp x.2
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Fintype.card_coe, Finset.card_compl, Finset.card_pair hwv]

private lemma abcIndex_starGraph_eq {V : Type*} [Fintype V]
    (r : V) [DecidableRel (SimpleGraph.starGraph r).Adj] (hcard : 2 ≤ Fintype.card V) :
    (SimpleGraph.starGraph r).abcIndex =
      Real.sqrt ((Fintype.card V : ℝ) - 1) * Real.sqrt ((Fintype.card V : ℝ) - 2) := by
  classical
  convert SimpleGraph.abcIndex_starGraph_of_two_le hcard r

private lemma iso_pathGraph_three_of_starGraph {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) (r : V) :
    Nonempty (SimpleGraph.starGraph r ≃g SimpleGraph.pathGraph 3) := by
  classical
  have hcompl : Fintype.card ({r}ᶜ : Set V) = 2 := by rw [card_compl_singleton, hcard]
  let e₀ : Fin 2 ≃ ({r}ᶜ : Set V) := (Fintype.equivFinOfCardEq hcompl).symm
  have h0r : (e₀ 0).1 ≠ r := Set.mem_compl_singleton_iff.mp (e₀ 0).2
  have h1r : (e₀ 1).1 ≠ r := Set.mem_compl_singleton_iff.mp (e₀ 1).2
  let f : Fin 3 ≃ V :=
    { toFun := fun i ↦ (match i.1 with | 0 => (e₀ 0).1 | 1 => r | _ => (e₀ 1).1)
      invFun := fun x ↦
        if h : x = r then 1
        else if e₀.symm ⟨x, Set.mem_compl_singleton_iff.mpr h⟩ = 0 then 0 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [h0r, h1r]
      right_inv := fun x ↦ by
        by_cases hxr : x = r
        · simp [hxr]
        · have hxmem : x ∈ ({r}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hxr
          generalize hy_eq : e₀.symm ⟨x, hxmem⟩ = y
          have hy : e₀ y = ⟨x, hxmem⟩ := by rw [← hy_eq, Equiv.apply_symm_apply]
          fin_cases y
          · have hinv : (if h : x = r then (1 : Fin 3)
                else if e₀.symm ⟨x, Set.mem_compl_singleton_iff.mpr h⟩ = 0 then 0 else 2) = 0 := by
              simp only [dite_val_of_neg hxr, hy_eq]; rfl
            dsimp only; rw [hinv]; exact congrArg Subtype.val hy
          · have hinv : (if h : x = r then (1 : Fin 3)
                else if e₀.symm ⟨x, Set.mem_compl_singleton_iff.mpr h⟩ = 0 then 0 else 2) = 2 := by
              simp only [dite_val_of_neg hxr, hy_eq]; rfl
            dsimp only; rw [hinv]; exact congrArg Subtype.val hy }
  have h01 : (e₀ 0).1 ≠ (e₀ 1).1 := fun h ↦ by
    have : (0 : Fin 2) = 1 := e₀.injective (Subtype.ext h); omega
  refine ⟨RelIso.symm { toEquiv := f, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  fin_cases a <;> fin_cases b <;>
    simp [f, SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj, h0r, h1r,
      h0r.symm, h1r.symm, h01, h01.symm]

private lemma three_div_sqrt5_gt : (300 / 224 : ℝ) < 3 / Real.sqrt 5 := by
  have hs5 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (5 : ℝ) < (224 / 100) ^ 2)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ h5pos]; nlinarith only [hs5, h5pos]

private lemma case222_margin_strict {k u : ℝ} (hk : 5 ≤ k) (hu : 2 ≤ u) :
    4 / Real.sqrt 2 + 3 / 4 <
      (k - 2) * Real.sqrt ((k + 3) / (5 * k)) -
        (k - 3) * Real.sqrt ((k + 2) / (5 * (k - 1))) +
        Real.sqrt ((k - 1) / k) + Real.sqrt ((k + 1) / (3 * k)) +
        edgeShift u k + 2 / Real.sqrt 2 + Real.sqrt (2 / 3) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h15 : 1 / Real.sqrt 5 = Real.sqrt (1 / 5) := by
    rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  set sA := Real.sqrt ((k + 2) / (5 * (k - 1)))
  set sB := Real.sqrt ((k + 3) / (5 * k))
  have hs1 : 1 / Real.sqrt 5 < sB := by
    rw [h15]; exact Real.sqrt_lt_sqrt (by positivity)
      (by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
  have hs2 : 1 / Real.sqrt 5 < sA := by
    rw [h15]; exact Real.sqrt_lt_sqrt (by positivity)
      (by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
  have hdiff_sq : (sA - sB) * (sA + sB) = 3 / (5 * k * (k - 1)) := by
    have hsq : (sA - sB) * (sA + sB) = sA ^ 2 - sB ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hk0.ne', hk1.ne']; ring
  have hterm1 : 7 / (10 * Real.sqrt 5) < (k - 2) * sB - (k - 3) * sA := by
    have hsum_gt : 2 / Real.sqrt 5 < sA + sB := by
      have : 2 / Real.sqrt 5 = 1 / Real.sqrt 5 + 1 / Real.sqrt 5 := by ring
      linarith
    have hdiff_nn : 0 ≤ sA - sB := sub_nonneg.mpr <| Real.sqrt_le_sqrt <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hk]
    have hmul1 : (sA - sB) * (2 / Real.sqrt 5) ≤ 3 / (5 * k * (k - 1)) := by
      have := mul_le_mul_of_nonneg_left hsum_gt.le hdiff_nn; linarith
    have hdiff_le : sA - sB ≤ 3 * Real.sqrt 5 / (10 * k * (k - 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have h25 : (2 / Real.sqrt 5) * Real.sqrt 5 = 2 := div_mul_cancel₀ 2 h5pos.ne'
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 h5pos.le
      rw [mul_assoc, h25, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hmul2
      nlinarith only [hmul2]
    have hkm2_bound : (k - 2) * (sA - sB) < 3 / (10 * Real.sqrt 5) := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_le (by linarith : 0 ≤ k - 2)
      have h2 : (k - 2) * (3 * Real.sqrt 5 / (10 * k * (k - 1))) < 3 / (10 * Real.sqrt 5) := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        have hs5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
        nlinarith only [hk, h5pos, hs5sq]
      linarith
    have hdecomp : (k - 2) * sB - (k - 3) * sA = sA - (k - 2) * (sA - sB) := by ring
    have h710 : 7 / (10 * Real.sqrt 5) = 1 / Real.sqrt 5 - 3 / (10 * Real.sqrt 5) := by ring
    linarith
  have hterm2 : 2 / Real.sqrt 5 ≤ Real.sqrt ((k - 1) / k) := by
    rw [show 2 / Real.sqrt 5 = Real.sqrt (4 / 5) by
      rw [Real.sqrt_div' 4 (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt <| by rw [div_le_div_iff₀ (by norm_num) hk0]; linarith
  have hterm3 : 1 / Real.sqrt 3 < Real.sqrt ((k + 1) / (3 * k)) := by
    rw [show 1 / Real.sqrt 3 = Real.sqrt (1 / 3) by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
  have hterm4 := edgeShift_gt_limit (by linarith : 3 ≤ k) hu
  have hinv2 := inv_sqrt_lt_of_gt (by norm_num)
    (rat_lt_sqrt (by norm_num) (by norm_num : (1414 / 1000 : ℝ) ^ 2 < 2))
  have hinv3 := inv_sqrt_gt_of_lt (by norm_num)
    (sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) < (174 / 100) ^ 2))
  have hinv5 := inv_sqrt_gt_of_lt (by norm_num)
    (sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (5 : ℝ) < (224 / 100) ^ 2))
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have ht1_id : 7 / (10 * Real.sqrt 5) = (7 / 10) * (Real.sqrt 5)⁻¹ := by ring
  norm_num at hinv2 hinv3 hinv5; rw [ht1_id] at hterm1
  have hterm1' : (7 / 10 : ℝ) * (25 / 56) < (7 / 10) * (Real.sqrt 5)⁻¹ := by linarith
  simp only [div_eq_mul_inv] at hs23 hterm1 hterm2 hterm3 hterm4 ⊢; linarith

/-! ### 2. Section 2 Theorem 1 and Section 3 Lemma 3.1 -/

/-- Section 2 Theorem 1 (`\label{th1}`, Cockayne et al. 2004): the Roman domination number of
the path graph $P_n$ is $\lceil 2n / 3 \rceil$. -/
theorem th1 (n : ℕ) :
    (SimpleGraph.pathGraph n).romanDominationNumber = Nat.ceil ((2 * (n : ℚ)) / 3) :=
  SimpleGraph.romanDominationNumber_pathGraph_ceil n

/-- Section 3 Lemma 3.1 (`\label{lem4}`, exact recursion): deleting a leaf `w` adjacent to an
end-stem vertex `v` of degree `m ≥ 4` whose unique non-leaf neighbor `z` has degree `j ≥ 2`
increments the $ABC$ index by $\Xi(m, j)$ while preserving the Roman domination number. -/
theorem lem4_recursion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v z : V} {m j : ℕ}
    (hw : G.IsLeaf w) (hwv : G.Adj w v) (hvdeg : G.degree v = m) (hm : 4 ≤ m)
    (hvz : G.Adj v z) (hzdeg : G.degree z = j) (hj : 2 ≤ j)
    (hleaf : ∀ y : V, G.Adj v y → y ≠ z → G.IsLeaf y) :
    G.abcIndex = (G.induce ({w}ᶜ : Set V)).abcIndex + xiFunc m j ∧
      (G.induce ({w}ᶜ : Set V)).romanDominationNumber = G.romanDominationNumber := by
  refine ⟨?_, romanDominationNumber_induce_compl_singleton_eq_of_four_le_degree
    hw hwv hvdeg hm hvz hzdeg hj hleaf⟩
  rw [abcIndex_eq_add_xiFunc_of_isLeaf hw hwv hvdeg (by omega) hvz hzdeg hj hleaf,
    xiFunc_def, leafDelta_def, edgeShift_def]; ring

/-- Section 3 Lemma 3.1 (`\label{lem4}`, inductive step): if `3 ≤ m`, `2 ≤ j`, the inductive
lower bound holds on `G - w`, and `ABC(G) = ABC(G - w) + \Xi(m, j)`, then
$f_{\min}(|V|, \Gamma_R(G)) < ABC(G)$. -/
theorem lem4_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v : V} {m j : ℕ}
    (hw : G.IsLeaf w) (hwv : G.Adj w v) (hm : 3 ≤ m) (hj : 2 ≤ j)
    (hIH : fMin (Fintype.card V - 1) (G.induce ({w}ᶜ : Set V)).romanDominationNumber ≤
      (G.induce ({w}ᶜ : Set V)).abcIndex)
    (habc : G.abcIndex = (G.induce ({w}ᶜ : Set V)).abcIndex + xiFunc m j) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hxi := xi_sub_three_quarters_pos (by exact_mod_cast hm : (3 : ℝ) ≤ m)
    (by exact_mod_cast hj : (2 : ℝ) ≤ j)
  obtain ⟨hlo, hhi⟩ := romanDominationNumber_induce_compl_singleton_bounds hw hwv
  rcases (by omega : (G.induce ({w}ᶜ : Set V)).romanDominationNumber = G.romanDominationNumber ∨
      (G.induce ({w}ᶜ : Set V)).romanDominationNumber + 1 = G.romanDominationNumber) with
    heq | hshift
  · have hstep := (fMin_sub_step hn (G.romanDominationNumber : ℝ)).1
    rw [heq] at hIH; linarith
  · have hcast := nat_cast_eq_sub_one hshift
    have hstep := (fMin_sub_step_shift hn (G.romanDominationNumber : ℝ)).1
    have hs2 : (4 / 3 : ℝ) < Real.sqrt 2 := rat_lt_sqrt (by norm_num) (by norm_num)
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hq : -3 / 4 ≤ -1 / Real.sqrt 2 := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ h2pos (by norm_num)]; linarith
    rw [hcast] at hIH; linarith

/-! ### 3. Section 3 Theorems 3.3 and 3.5 (Upper Bound & Star Characterization) -/

private lemma sum_edgeShift_le_mul_edgeShift_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set V} [Fintype s]
    [DecidableRel (G.induce s).Adj] (z : s) {j : ℕ} (hj3 : 3 ≤ j)
    (hnb_card : ((G.induce s).neighborFinset z).card = j - 1) :
    (∑ x ∈ (G.induce s).neighborFinset z, edgeShift (G.degree x.1) j) ≤
      ((j - 1 : ℕ) : ℝ) * edgeShift 1 j := by
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
  have hterm : ∀ x ∈ (G.induce s).neighborFinset z, edgeShift (G.degree x.1) j ≤ edgeShift 1 j := by
    intro x hx
    have hxz : G.Adj z.1 x.1 := ((G.induce s).mem_neighborFinset _ _).mp hx
    have hdx : 1 ≤ G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨z.1, (G.mem_neighborFinset x.1 z.1).mpr hxz.symm⟩
    rcases eq_or_lt_of_le hdx with hd1 | hd2
    · rw [← hd1]; norm_num
    · have hnp := edgeShift_nonpos hj_real (by exact_mod_cast hd2 : (2 : ℝ) ≤ G.degree x.1)
      have h1nn : 0 ≤ edgeShift 1 j := by
        rw [edgeShift_def, sub_nonneg]; apply Real.sqrt_le_sqrt
        rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) zero_lt_one)]
        nlinarith only [hj_real]
      linarith
  calc
    (∑ x ∈ (G.induce s).neighborFinset z, edgeShift (G.degree x.1) j) ≤
        ∑ _ ∈ (G.induce s).neighborFinset z, edgeShift 1 j := Finset.sum_le_sum hterm
    _ = ((j - 1 : ℕ) : ℝ) * edgeShift 1 j := by rw [Finset.sum_const, hnb_card, nsmul_eq_mul]

private lemma them3_deg3_two_leaf_step {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 4 ≤ Fintype.card V)
    {v z : V} {j : ℕ} (hvdeg : G.degree v = 3) (hvz : G.Adj v z) (hzdeg : G.degree z = j)
    (hj : 2 ≤ j) (hleaf : ∀ y : V, G.Adj v y → y ≠ z → G.IsLeaf y)
    (hIH : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.IsTree → 2 ≤ Fintype.card W →
      H.abcIndex ≤ fMax (Fintype.card W) H.romanDominationNumber) :
    G.abcIndex < fMax (Fintype.card V) G.romanDominationNumber := by
  classical
  have hz_mem_v : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hvz
  have herase_card : ((G.neighborFinset v).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hz_mem_v, G.card_neighborFinset_eq_degree, hvdeg]
  obtain ⟨w, hw_mem, w₂, hw₂_mem, hw_ne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset v).erase z).card)
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem hw₂_mem
  have hw := hleaf w hw_mem.2 hw_mem.1
  have hw₂ := hleaf w₂ hw₂_mem.2 hw₂_mem.1
  have hvw : v ≠ w := G.ne_of_adj hw_mem.2
  have hvw₂ : v ≠ w₂ := G.ne_of_adj hw₂_mem.2
  have hzw : z ≠ w := hw_mem.1.symm
  have hzw₂ : z ≠ w₂ := hw₂_mem.1.symm
  let G' := G.induce ({w}ᶜ : Set V)
  obtain ⟨hγ_lo, hγ_hi⟩ := romanDominationNumber_induce_compl_singleton_bounds hw hw_mem.2.symm
  have hγ_cases : G'.romanDominationNumber = G.romanDominationNumber ∨
      G'.romanDominationNumber + 1 = G.romanDominationNumber := by dsimp [G']; omega
  rcases hγ_cases with hγ_eq | hγ_shift
  · have hIH' := hIH ({w}ᶜ : Set V) G' (by rw [card_compl_singleton]; omega)
      (isTree_induce_compl_singleton hG (by omega) hw) (by rw [card_compl_singleton]; omega)
    rw [card_compl_singleton, hγ_eq] at hIH'
    have habc := abcIndex_eq_add_xiFunc_of_isLeaf hw hw_mem.2.symm hvdeg (by omega)
      hvz hzdeg hj hleaf
    have hp3 := romanDominationNumber_le_card_sub_one_of_path3 hw_mem.2.symm hvz hw_mem.1
    have hng : 1 ≤ (Fintype.card V : ℝ) - (G.romanDominationNumber : ℝ) := by
      have h1 : (G.romanDominationNumber : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast hp3
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1; linarith
    have hstep := fMax_sub_step_one (by omega : 1 ≤ Fintype.card V) (G.romanDominationNumber : ℝ)
    have hlem5 := (lem5_bounds hng).2
    have hlem3 := lem3_lt_one (by norm_num : (3 : ℝ) ≤ (3 : ℕ)) (by exact_mod_cast hj : (2 : ℝ) ≤ j)
    rw [xiFunc_def, leafDelta_def, edgeShift_def] at hlem3
    norm_num at hlem3 habc; linarith
  · let G'' := G.induce ({w, w₂}ᶜ : Set V)
    have hv_mem'' : v ∈ ({w, w₂}ᶜ : Set V) := by simp [hvw, hvw₂]
    have hz_mem'' : z ∈ ({w, w₂}ᶜ : Set V) := by simp [hzw, hzw₂]
    have hw₂_leaf' : G'.IsLeaf ⟨w₂, hw_ne.symm⟩ :=
      ⟨⟨v, hvw⟩, hw₂_mem.2.symm, fun u hu ↦ Subtype.ext (hw₂.eq_of_adj hu hw₂_mem.2.symm)⟩
    have hG'_tree := isTree_induce_compl_singleton hG (by omega) hw
    have hG'_card : Fintype.card ({w}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton w
    have : Nonempty ({w}ᶜ : Set V) := ⟨⟨v, hvw⟩⟩
    have : Nonempty ({w, w₂}ᶜ : Set V) := ⟨⟨v, hv_mem''⟩⟩
    have : Nonempty ({(⟨w₂, hw_ne.symm⟩ : ({w}ᶜ : Set V))}ᶜ : Set ({w}ᶜ : Set V)) :=
      ⟨⟨⟨v, hvw⟩, fun h ↦ hvw₂ (congrArg Subtype.val h)⟩⟩
    let H'' := G'.induce ({(⟨w₂, hw_ne.symm⟩ : ({w}ᶜ : Set V))}ᶜ : Set ({w}ᶜ : Set V))
    let eIso : G'' ≃g H'' :=
      { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (Or.inl h)⟩,
          fun h ↦ x.2 (Or.inr (congrArg Subtype.val h))⟩
        invFun := fun y ↦ ⟨y.1.1, fun h ↦ h.elim y.1.2 fun h2 ↦ y.2 (Subtype.ext h2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    have hH''_tree := isTree_induce_compl_singleton hG'_tree (by omega) hw₂_leaf'
    have hG''_tree : G''.IsTree :=
      ⟨⟨fun a b ↦ (hH''_tree.connected.preconnected (eIso a) (eIso b)).elim fun p ↦
          ⟨(p.map eIso.symm.toHom).copy (eIso.symm_apply_apply a) (eIso.symm_apply_apply b)⟩⟩,
        hH''_tree.isAcyclic.comap eIso.toHom eIso.injective⟩
    have hG''_card : Fintype.card ({w, w₂}ᶜ : Set V) = Fintype.card V - 2 :=
      card_compl_pair hw_ne
    have hadj_w₂v' : G'.Adj ⟨w₂, hw_ne.symm⟩ ⟨v, hvw⟩ := hw₂_mem.2.symm
    obtain ⟨hγ''_lo, _⟩ := romanDominationNumber_induce_compl_singleton_bounds hw₂_leaf' hadj_w₂v'
    rw [← eIso.romanDominationNumber_eq] at hγ''_lo
    have hγ''_le : G''.romanDominationNumber + 1 ≤ G'.romanDominationNumber := by
      classical
      obtain ⟨f', hf', hwt'⟩ := G'.exists_isRomanDomination_sum_eq_romanDominationNumber
      rw [← hwt']
      have hfv_ne2 : f' ⟨v, hvw⟩ ≠ 2 := by
        intro h2
        let f : V → ℕ := fun x ↦ if h : x ∈ ({w}ᶜ : Set V) then f' ⟨x, h⟩ else 0
        have hf : G.IsRomanDomination f := by
          refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
          · dsimp only [f]; split_ifs with hxw'
            · exact hf'.le_two _
            · exact Nat.zero_le _
          · by_cases hxw : x = w
            · exact ⟨v, by simp [f, hvw, h2], hxw ▸ hw_mem.2.symm⟩
            · obtain ⟨u', hfu', hxu'⟩ := hf'.exists_adj_eq_two (by simpa [f, hxw] using hx)
              refine ⟨u'.1, ?_, hxu'⟩; dsimp only [f]; rw [dite_val_of_pos u'.2, hfu']
        have hle := G.romanDominationNumber_le_of_isRomanDomination hf
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun x : V ↦ x ∈ ({w}ᶜ : Set V)) f] at hle
        have hs0 : ∑ x : {x : V // x ∉ ({w}ᶜ : Set V)}, f x.1 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by dsimp only [f]; rw [dite_val_of_neg x.2]
        have hs1 : ∑ x : {x : V // x ∈ ({w}ᶜ : Set V)}, f x.1 =
            ∑ x : {x : V // x ∈ ({w}ᶜ : Set V)}, f' ⟨x.1, x.2⟩ :=
          Finset.sum_congr rfl fun x _ ↦ by dsimp only [f]; rw [dite_val_of_pos x.2]
        have hv_le : f' ⟨v, hvw⟩ ≤ ∑ x : {x : V // x ∈ ({w}ᶜ : Set V)}, f' ⟨x.1, x.2⟩ :=
          Finset.single_le_sum (f := fun x : {x : V // x ∈ ({w}ᶜ : Set V)} ↦ f' ⟨x.1, x.2⟩)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨v, hvw⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}))
        have hwt'_eq : ∑ x : {x : V // x ∈ ({w}ᶜ : Set V)}, f' ⟨x.1, x.2⟩ =
            G'.romanDominationNumber := by convert hwt' using 1
        omega
      have hfw₂_ne0 : f' ⟨w₂, hw_ne.symm⟩ ≠ 0 := fun h0 ↦ by
        obtain ⟨u', hfu', hu'⟩ := hf'.exists_adj_eq_two (u := ⟨w₂, hw_ne.symm⟩) h0
        exact hfv_ne2 ((Subtype.ext (hw₂.eq_of_adj hu' hw₂_mem.2.symm) : u' = ⟨v, hvw⟩) ▸ hfu')
      have hfw₂_ne2 : f' ⟨w₂, hw_ne.symm⟩ ≠ 2 := by
        intro h2
        let f : V → ℕ := fun x ↦
          if x = w ∨ x = w₂ then 0 else if x = v then 2
          else if h : x ∈ ({w}ᶜ : Set V) then f' ⟨x, h⟩ else 0
        have hf : G.IsRomanDomination f := by
          refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
          · dsimp only [f]; split_ifs with h1 h2v h3
            · exact Nat.zero_le _
            · exact le_rfl
            · exact hf'.le_two _
            · exact Nat.zero_le _
          · by_cases hsp : x = w ∨ x = w₂
            · exact ⟨v, by simp [f, hvw, hvw₂],
                hsp.elim (fun h ↦ h ▸ hw_mem.2.symm) (fun h ↦ h ▸ hw₂_mem.2.symm)⟩
            · push Not at hsp
              have hxv : x ≠ v := fun h ↦ by simp [f, h, hvw, hvw₂] at hx
              obtain ⟨u', hfu', hxu'⟩ :=
                hf'.exists_adj_eq_two (by simpa [f, hsp.1, hsp.2, hxv] using hx)
              have huw₂ : u'.1 ≠ w₂ := fun h ↦
                hxv (hw₂.eq_of_adj (h ▸ (hxu' : G.Adj x u'.1).symm) hw₂_mem.2.symm)
              have huw : u'.1 ≠ w := u'.2
              refine ⟨u'.1, ?_, hxu'⟩
              by_cases huv : u'.1 = v <;> simp [f, huw, huw₂, huv, hvw, hvw₂, hfu']
        have hle := G.romanDominationNumber_le_of_isRomanDomination hf
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun x : V ↦ x ∈ ({w}ᶜ : Set V)) f] at hle
        have hs0 : ∑ x : {x : V // x ∉ ({w}ᶜ : Set V)}, f x.1 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            have hxw : x.1 = w := by simpa using x.2
            simp [f, hxw]
        let v' : {x : V // x ∈ ({w}ᶜ : Set V)} := ⟨v, hvw⟩
        let w₂' : {x : V // x ∈ ({w}ᶜ : Set V)} := ⟨w₂, hw_ne.symm⟩
        have hpt : ∀ x : {x : V // x ∈ ({w}ᶜ : Set V)},
            f x.1 + (if x = v' then f' ⟨v, hvw⟩ else 0) + (if x = w₂' then 2 else 0) =
              f' ⟨x.1, x.2⟩ + (if x = v' then 2 else 0) := by
          intro x; dsimp only [f]
          have hxw : ¬(x.1 = w ∨ x.1 = w₂) ↔ x.1 ≠ w₂ :=
            ⟨fun h h2 ↦ h (Or.inr h2), fun h ho ↦ ho.elim x.2 h⟩
          rcases x with ⟨xv, hxp⟩
          by_cases hxv : xv = v
          · have hxv' : (⟨xv, hxp⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}) = v' := Subtype.ext hxv
            have hxw₂ : xv ≠ w₂ := hxv ▸ hvw₂
            have hxw₂' : (⟨xv, hxp⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}) ≠ w₂' :=
              fun h ↦ hxw₂ (congrArg Subtype.val h)
            have hfv_eq : f' ⟨xv, hxp⟩ = f' ⟨v, hvw⟩ :=
              congrArg (fun z : {x : V // x ∈ ({w}ᶜ : Set V)} ↦ f' z) hxv'
            simp only [ite_val_of_neg (hxw.mpr hxw₂), ite_val_of_pos hxv,
              ite_val_of_pos hxv', ite_val_of_neg hxw₂', hfv_eq]
            omega
          · have hxv' : (⟨xv, hxp⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}) ≠ v' :=
              fun h ↦ hxv (congrArg Subtype.val h)
            by_cases hxw₂ : xv = w₂
            · have hxw₂' : (⟨xv, hxp⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}) = w₂' := Subtype.ext hxw₂
              have hfw₂_eq : f' ⟨xv, hxp⟩ = 2 :=
                (congrArg (fun z : {x : V // x ∈ ({w}ᶜ : Set V)} ↦ f' z) hxw₂').trans h2
              simp only [ite_val_of_pos (Or.inr hxw₂), ite_val_of_neg hxv',
                ite_val_of_pos hxw₂', hfw₂_eq]
            · have hxw₂' : (⟨xv, hxp⟩ : {x : V // x ∈ ({w}ᶜ : Set V)}) ≠ w₂' :=
                fun h ↦ hxw₂ (congrArg Subtype.val h)
              simp only [ite_val_of_neg (hxw.mpr hxw₂), ite_val_of_neg hxv,
                dite_val_of_pos hxp, ite_val_of_neg hxv', ite_val_of_neg hxw₂']
        have hsum_eq :=
          Finset.sum_congr rfl fun (x : {x : V // x ∈ ({w}ᶜ : Set V)}) (_ : x ∈ Finset.univ) ↦ hpt x
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ v', Finset.sum_ite_eq' Finset.univ w₂',
          Finset.sum_ite_eq' Finset.univ v'] at hsum_eq
        simp only [Finset.mem_univ, ↓reduceIte] at hsum_eq
        have hwt'_eq : ∑ x : {x : V // x ∈ ({w}ᶜ : Set V)}, f' ⟨x.1, x.2⟩ =
            G'.romanDominationNumber := by convert hwt' using 1
        omega
      let f'' : ({w, w₂}ᶜ : Set V) → ℕ := fun x ↦ f' ⟨x.1, fun h ↦ x.2 (Or.inl h)⟩
      have hf'' : G''.IsRomanDomination f'' := by
        refine ⟨fun x ↦ hf'.le_two _, fun x hx ↦ ?_⟩
        obtain ⟨u', hfu', hxu'⟩ := hf'.exists_adj_eq_two (u := ⟨x.1, fun h ↦ x.2 (Or.inl h)⟩) hx
        have huw₂ : u'.1 ≠ w₂ := fun h ↦ hfw₂_ne2 ((Subtype.ext h : u' = ⟨w₂, hw_ne.symm⟩) ▸ hfu')
        exact ⟨⟨u'.1, fun h ↦ h.elim u'.2 huw₂⟩, hfu', hxu'⟩
      have hle'' := G''.romanDominationNumber_le_of_isRomanDomination hf''
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun x : ({w}ᶜ : Set V) ↦ x.1 ≠ w₂) f']
      have h1_w₂ : f' ⟨w₂, hw_ne.symm⟩ = 1 := by
        have := hf'.le_two ⟨w₂, hw_ne.symm⟩; omega
      have hsing : ∑ x : {x : ({w}ᶜ : Set V) // ¬ (x.1 ≠ w₂)}, f' x.1 = 1 := by
        rw [Fintype.sum_eq_single ⟨⟨w₂, hw_ne.symm⟩, by simp⟩]
        · exact h1_w₂
        · intro y hy; exfalso; apply hy; ext; simpa using y.2
      have hrest : (∑ x : {x : ({w}ᶜ : Set V) // x.1 ≠ w₂}, f' x.1) =
          ∑ x : ({w, w₂}ᶜ : Set V), f'' x :=
        Finset.sum_bij (fun x _ ↦ ⟨x.1.1, fun h ↦ h.elim x.1.2 x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          (fun y _ ↦ ⟨⟨⟨y.1, fun h ↦ y.2 (Or.inl h)⟩, fun h ↦ y.2 (Or.inr h)⟩,
            Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      omega
    have hγ''_ge : G'.romanDominationNumber ≤ G''.romanDominationNumber + 1 := by
      classical
      obtain ⟨f'', hf'', hwt''⟩ := G''.exists_isRomanDomination_sum_eq_romanDominationNumber
      rw [← hwt'']
      let f' : ({w}ᶜ : Set V) → ℕ :=
        fun x ↦ if h : x.1 ∈ ({w, w₂}ᶜ : Set V) then f'' ⟨x.1, h⟩ else 1
      have hf' : G'.IsRomanDomination f' := by
        refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
        · dsimp only [f']; split_ifs
          · exact hf''.le_two _
          · exact Nat.le_succ 1
        · by_cases hx'' : x.1 ∈ ({w, w₂}ᶜ : Set V)
          · obtain ⟨u'', hfu'', hxu''⟩ := hf''.exists_adj_eq_two (u := ⟨x.1, hx''⟩)
              (by dsimp only [f'] at hx; rwa [dite_val_of_pos hx''] at hx)
            exact ⟨⟨u''.1, fun h ↦ u''.2 (Or.inl h)⟩,
              by dsimp only [f']; rw [dite_val_of_pos u''.2, hfu''], hxu''⟩
          · dsimp only [f'] at hx; rw [dite_val_of_neg hx''] at hx; omega
      have hle' := G'.romanDominationNumber_le_of_isRomanDomination hf'
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun x : ({w}ᶜ : Set V) ↦ x.1 ∈ ({w, w₂}ᶜ : Set V)) f'] at hle'
      have hsing' : ∑ x : {x : ({w}ᶜ : Set V) // x.1 ∉ ({w, w₂}ᶜ : Set V)}, f' x.1 = 1 := by
        rw [Fintype.sum_eq_single ⟨⟨w₂, hw_ne.symm⟩, by simp⟩]
        · dsimp only [f']; rw [dite_val_of_neg (by simp)]
        · intro y hy; exfalso; apply hy; ext
          have hy2 : y.1.1 = w ∨ y.1.1 = w₂ := by
            by_contra hnot
            apply y.2
            intro hmem
            rcases hmem with h1 | h2 <;> exact hnot (by tauto)
          exact hy2.elim (fun h ↦ absurd h y.1.2) id
      have hrest' : (∑ x : {x : ({w}ᶜ : Set V) // x.1 ∈ ({w, w₂}ᶜ : Set V)}, f' x.1) =
          ∑ x : ({w, w₂}ᶜ : Set V), f'' x :=
        Finset.sum_bij (fun x _ ↦ ⟨x.1.1, x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          (fun y _ ↦ ⟨⟨⟨y.1, fun h ↦ y.2 (Or.inl h)⟩, y.2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ ↦ by dsimp only [f']; rw [dite_val_of_pos x.2])
      omega
    have hγ''_eq : G''.romanDominationNumber + 2 = G.romanDominationNumber := by
      dsimp [G'] at hγ_shift hγ''_ge hγ''_le; omega
    have hIH'' := hIH ({w, w₂}ᶜ : Set V) G'' (by omega) hG''_tree (by omega)
    rw [hG''_card, nat_cast_eq_sub_two hγ''_eq] at hIH''
    have habc_diff : G.abcIndex - G''.abcIndex =
        2 * Real.sqrt (2 / 3) + Real.sqrt ((j + 1 : ℝ) / (3 * j)) -
          Real.sqrt ((j - 1 : ℝ) / j) := by
      have hnb_v_eq : G.neighborFinset v = {w, w₂, z} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl <;> [exact hw_mem.2; exact hw₂_mem.2; exact hvz]
        · rw [G.card_neighborFinset_eq_degree, hvdeg,
            Finset.card_insert_of_notMem (by simp [hw_ne, hzw.symm]),
            Finset.card_insert_of_notMem (by simp [hzw₂.symm]), Finset.card_singleton]
      have hnb_v'' : G''.neighborFinset ⟨v, hv_mem''⟩ = {⟨z, hz_mem''⟩} := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
        refine ⟨fun hvx ↦ ?_, fun hxz ↦ (Subtype.ext hxz : x = ⟨z, hz_mem''⟩) ▸
          (hvz : G''.Adj ⟨v, hv_mem''⟩ ⟨z, hz_mem''⟩)⟩
        have hx_in : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hvx
        rw [hnb_v_eq] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with hxw | hxw₂ | hxz
        · exact absurd hxw (fun h ↦ x.2 (Or.inl h))
        · exact absurd hxw₂ (fun h ↦ x.2 (Or.inr h))
        · exact hxz
      have hdeg_v'' : G''.degree ⟨v, hv_mem''⟩ = 1 := by
        rw [← G''.card_neighborFinset_eq_degree, hnb_v'', Finset.card_singleton]
      have hdeg_eq'' :
          ∀ x : ({w, w₂}ᶜ : Set V), x ≠ ⟨v, hv_mem''⟩ → G''.degree x = G.degree x.1 := by
        intro x hxv; rw [← G''.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ?_)
        · exact (G.mem_neighborFinset x.1 y.1).mpr ((G''.mem_neighborFinset x y).mp hy)
        · have hxu : G.Adj x.1 u := (G.mem_neighborFinset x.1 u).mp hu
          have huw : u ≠ w := fun h ↦ hxv (Subtype.ext (hw.eq_of_adj (h ▸ hxu.symm) hw_mem.2.symm))
          have huw₂ : u ≠ w₂ :=
            fun h ↦ hxv (Subtype.ext (hw₂.eq_of_adj (h ▸ hxu.symm) hw₂_mem.2.symm))
          exact ⟨⟨u, fun h ↦ h.elim huw huw₂⟩, (G''.mem_neighborFinset x _).mpr hxu, rfl⟩
      let emb : Sym2 ({w, w₂}ᶜ : Set V) ↪ Sym2 V :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have hnot : ∀ e' ∈ G''.edgeFinset, emb e' ≠ s(w, v) ∧ emb e' ≠ s(w₂, v) := fun e' _ ↦ by
        induction e' using Sym2.ind with
        | _ a' b' =>
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · change s(a'.1, b'.1) = s(w, v) at h
            rcases Sym2.eq_iff.mp h with ⟨haw, _⟩ | ⟨_, hbw⟩ <;>
              [exact a'.2 (Or.inl haw); exact b'.2 (Or.inl hbw)]
          · change s(a'.1, b'.1) = s(w₂, v) at h
            rcases Sym2.eq_iff.mp h with ⟨haw, _⟩ | ⟨_, hbw⟩ <;>
              [exact a'.2 (Or.inr haw); exact b'.2 (Or.inr hbw)]
      have hedges : G.edgeFinset = insert s(w, v) (insert s(w₂, v) (G''.edgeFinset.map emb)) := by
        ext e; induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_map,
            emb, Function.Embedding.coeFn_mk, Sym2.eq_iff]
          refine ⟨fun hab ↦ ?_, ?_⟩
          · by_cases haw : a = w
            · subst haw; exact Or.inl (Or.inl ⟨rfl, hw.eq_of_adj hab hw_mem.2.symm⟩)
            · by_cases hbw : b = w
              · subst hbw; exact Or.inl (Or.inr ⟨hw.eq_of_adj hab.symm hw_mem.2.symm, rfl⟩)
              · by_cases haw₂ : a = w₂
                · subst haw₂; exact Or.inr (Or.inl (Or.inl ⟨rfl, hw₂.eq_of_adj hab hw₂_mem.2.symm⟩))
                · by_cases hbw₂ : b = w₂
                  · subst hbw₂
                    exact Or.inr (Or.inl (Or.inr ⟨hw₂.eq_of_adj hab.symm hw₂_mem.2.symm, rfl⟩))
                  · exact Or.inr (Or.inr ⟨s(⟨a, fun h ↦ h.elim haw haw₂⟩,
                      ⟨b, fun h ↦ h.elim hbw hbw₂⟩), hab, rfl⟩)
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨e', he', heq⟩)
            · exact hw_mem.2.symm
            · exact hw_mem.2
            · exact hw₂_mem.2.symm
            · exact hw₂_mem.2
            · induction e' using Sym2.ind with
              | _ a' b' =>
                change s(a'.1, b'.1) = s(a, b) at heq
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact (he' : G.Adj a'.1 b'.1).symm
      have hni1 : s(w, v) ∉ insert s(w₂, v) (G''.edgeFinset.map emb) := by
        rw [Finset.mem_insert, not_or, Sym2.eq_iff, not_or, Finset.mem_map]
        exact ⟨⟨fun h ↦ hw_ne h.1, fun h ↦ hvw h.1.symm⟩, fun ⟨e', he', heq⟩ ↦ (hnot e' he').1 heq⟩
      have hni2 : s(w₂, v) ∉ G''.edgeFinset.map emb := by
        rw [Finset.mem_map]; rintro ⟨e', he', heq⟩; exact (hnot e' he').2 heq
      let evz : Sym2 ({w, w₂}ᶜ : Set V) := s(⟨v, hv_mem''⟩, ⟨z, hz_mem''⟩)
      have hevz_mem : evz ∈ G''.edgeFinset := (G''.mem_edgeFinset).mpr hvz
      have hrest_eq :
          (∑ e' ∈ G''.edgeFinset.erase evz, Sym2.lift ⟨fun x y ↦
            SimpleGraph.abcWeight (G.degree x) (G.degree y),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ (emb e')) =
          ∑ e' ∈ G''.edgeFinset.erase evz, Sym2.lift ⟨fun x y ↦
            SimpleGraph.abcWeight (G''.degree x) (G''.degree y),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ e' := by
        refine Finset.sum_congr rfl fun e' he' ↦ ?_
        have hne_evz : e' ≠ evz := (Finset.mem_erase.mp he').1
        induction e' using Sym2.ind with
        | _ a' b' =>
          have hadj_ab : G''.Adj a' b' := by
            have hm := (Finset.mem_erase.mp he').2; rw [SimpleGraph.mem_edgeFinset] at hm; exact hm
          have ha_ne : a' ≠ ⟨v, hv_mem''⟩ := fun h ↦ by
            have hb : b' ∈ G''.neighborFinset ⟨v, hv_mem''⟩ :=
              (G''.mem_neighborFinset _ _).mpr (h ▸ hadj_ab)
            rw [hnb_v'', Finset.mem_singleton] at hb; exact hne_evz (by rw [h, hb])
          have hb_ne : b' ≠ ⟨v, hv_mem''⟩ := fun h ↦ by
            have ha : a' ∈ G''.neighborFinset ⟨v, hv_mem''⟩ :=
              (G''.mem_neighborFinset _ _).mpr (h ▸ hadj_ab.symm)
            rw [hnb_v'', Finset.mem_singleton] at ha; exact hne_evz (by rw [ha, h, Sym2.eq_swap])
          simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.lift_mk,
            hdeg_eq'' _ ha_ne, hdeg_eq'' _ hb_ne]
      rw [SimpleGraph.abcIndex_eq_sum_edgeFinset, SimpleGraph.abcIndex_eq_sum_edgeFinset,
        hedges, Finset.sum_insert hni1, Finset.sum_insert hni2, Finset.sum_map,
        ← Finset.add_sum_erase _ _ hevz_mem, ← Finset.add_sum_erase _ _ hevz_mem, hrest_eq]
      have hw1 : SimpleGraph.abcWeight (G.degree w) (G.degree v) = Real.sqrt (2 / 3) := by
        rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp hw, hvdeg, SimpleGraph.abcWeight_def]; norm_num
      have hw2 : SimpleGraph.abcWeight (G.degree w₂) (G.degree v) = Real.sqrt (2 / 3) := by
        rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp hw₂, hvdeg, SimpleGraph.abcWeight_def]; norm_num
      have hw3j : SimpleGraph.abcWeight 3 j = Real.sqrt ((j + 1 : ℝ) / (3 * j)) := by
        rw [SimpleGraph.abcWeight_def]; congr 1; ring
      have hw1j : SimpleGraph.abcWeight 1 j = Real.sqrt ((j - 1 : ℝ) / j) := by
        rw [SimpleGraph.abcWeight_def]; congr 1; ring
      have hzv_sub : (⟨z, hz_mem''⟩ : ({w, w₂}ᶜ : Set V)) ≠ ⟨v, hv_mem''⟩ :=
        fun h ↦ G.ne_of_adj hvz (congrArg Subtype.val h).symm
      simp only [evz, emb, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.lift_mk]
      rw [hw1, hw2, hvdeg, hzdeg, hdeg_v'', hdeg_eq'' ⟨z, hz_mem''⟩ hzv_sub, hzdeg]
      norm_num [hw3j, hw1j]; ring
    have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hsqrt_le : Real.sqrt ((j + 1 : ℝ) / (3 * j)) ≤ Real.sqrt ((j - 1 : ℝ) / j) :=
      Real.sqrt_le_sqrt <| by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith only [hj_real]
    have hs23 :=
      sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (2 / 3 : ℝ) < (82 / 100) ^ 2)
    have h5gt := three_div_sqrt5_gt
    have hstep2 :=
      fMax_sub_step_two_shift (by omega : 2 ≤ Fintype.card V) (G.romanDominationNumber : ℝ)
    linarith

private lemma them3_deg2_step {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 4 ≤ Fintype.card V)
    {v z : V} {j : ℕ} (hvdeg : G.degree v = 2) (hvz : G.Adj v z) (hzdeg : G.degree z = j)
    (hj : 2 ≤ j) (hleaf : ∀ y : V, G.Adj v y → y ≠ z → G.IsLeaf y)
    (hIH : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.IsTree → 2 ≤ Fintype.card W →
      H.abcIndex ≤ fMax (Fintype.card W) H.romanDominationNumber) :
    G.abcIndex < fMax (Fintype.card V) G.romanDominationNumber := by
  classical
  have hz_mem_v : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hvz
  obtain ⟨w, hw_mem⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hz_mem_v, G.card_neighborFinset_eq_degree, hvdeg])
  have hw_in : w ∈ (G.neighborFinset v).erase z := by rw [hw_mem]; exact Finset.mem_singleton_self w
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_in
  have hw := hleaf w hw_in.2 hw_in.1
  have huw : z ≠ w := hw_in.1.symm
  let G'' := G.induce ({w, v}ᶜ : Set V)
  have hG''_tree := isTree_induce_compl_pair hG (by omega) hw hw_in.2.symm hvdeg hvz huw
  have hG''_card : Fintype.card ({w, v}ᶜ : Set V) = Fintype.card V - 2 :=
    card_compl_pair (G.ne_of_adj hw_in.2.symm)
  have hIH'' := hIH ({w, v}ᶜ : Set V) G'' (by omega) hG''_tree (by omega)
  rw [hG''_card] at hIH''
  have hz_mem'' : z ∈ ({w, v}ᶜ : Set V) := mem_compl_pair_of_adj hw_in.2.symm hvz huw
  have habc := abcIndex_eq_add_sqrt_two_add_sum_edgeShift hw hw_in.2.symm hvdeg hvz huw
  let s : ℝ := ∑ x ∈ G''.neighborFinset ⟨z, hz_mem''⟩, edgeShift (G.degree x.1) j
  have hs_eq :
      (∑ x ∈ G''.neighborFinset ⟨z, hz_mem''⟩,
        (SimpleGraph.abcWeight (G.degree z) (G.degree x.1) -
          SimpleGraph.abcWeight (G.degree z - 1) (G.degree x.1))) = s :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hzdeg, edgeShift_eq_abcWeight]
  have hnb_card : (G''.neighborFinset ⟨z, hz_mem''⟩).card = j - 1 := by
    rw [G''.card_neighborFinset_eq_degree,
      degree_induce_compl_pair hw hw_in.2.symm hvdeg hvz huw,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hzdeg]
  have hs_lt_one : s < 1 := by
    rcases eq_or_lt_of_le hj with rfl | hj3
    · obtain ⟨x, hx_eq⟩ :=
        Finset.card_eq_one.mp (by omega : (G''.neighborFinset ⟨z, hz_mem''⟩).card = 1)
      have hx : x ∈ G''.neighborFinset ⟨z, hz_mem''⟩ := hx_eq ▸ Finset.mem_singleton_self x
      have hxz : G.Adj z x.1 := (G''.mem_neighborFinset _ _).mp hx
      have hdx : (1 : ℝ) ≤ G.degree x.1 := by
        have : 1 ≤ G.degree x.1 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨z, (G.mem_neighborFinset x.1 z).mpr hxz.symm⟩
        exact_mod_cast this
      have hs1 :
          Real.sqrt (((2 : ℝ) + (G.degree x.1 : ℝ) - 2) / ((2 : ℝ) * (G.degree x.1 : ℝ))) < 1 :=
        sqrt_lt_rat (div_nonneg (by linarith) (by linarith)) zero_le_one
          (by rw [div_lt_iff₀ (by linarith)]; linarith)
      have hs2 : 0 ≤ Real.sqrt (((2 : ℝ) + (G.degree x.1 : ℝ) - 3) /
          (((2 : ℝ) - 1) * (G.degree x.1 : ℝ))) := Real.sqrt_nonneg _
      have hs_single : s = edgeShift (G.degree x.1) 2 := by
        dsimp [s]; rw [hx_eq, Finset.sum_singleton]
      rw [hs_single, edgeShift_def]; linarith
    · have hsum_le := sum_edgeShift_le_mul_edgeShift_one (⟨z, hz_mem''⟩ : ({w, v}ᶜ : Set V))
        hj3 hnb_card
      have hid : ((j - 1 : ℕ) : ℝ) * edgeShift 1 j ≤ leafDelta j := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, edgeShift_def, leafDelta_def]
        have h1 : ((j : ℝ) + 1 - 2) / ((j : ℝ) * 1) = ((j : ℝ) - 1) / j := by ring
        have h2 : ((j : ℝ) + 1 - 3) / (((j : ℝ) - 1) * 1) = ((j : ℝ) - 2) / ((j : ℝ) - 1) := by ring
        rw [h1, h2]
        have hnn : 0 ≤ Real.sqrt (((j : ℝ) - 2) / ((j : ℝ) - 1)) := Real.sqrt_nonneg _
        nlinarith only [hnn]
      have hleaf_lt := leafDelta_lt_one (by exact_mod_cast hj3 : (3 : ℝ) ≤ (j : ℝ))
      linarith
  obtain ⟨hγ_lo, hγ_hi⟩ :=
    romanDominationNumber_induce_compl_pair_bounds hw hw_in.2.symm hvdeg hvz huw
  change G''.romanDominationNumber + 1 ≤ G.romanDominationNumber at hγ_lo
  change G.romanDominationNumber ≤ G''.romanDominationNumber + 2 at hγ_hi
  rw [hs_eq] at habc
  change G.abcIndex - G''.abcIndex = Real.sqrt 2 + s at habc
  have hγ_cases : G''.romanDominationNumber + 1 = G.romanDominationNumber ∨
      G''.romanDominationNumber + 2 = G.romanDominationNumber := by omega
  rcases hγ_cases with hγ1 | hγ2
  · rw [nat_cast_eq_sub_one hγ1] at hIH''
    have hγ_le_sub : G.romanDominationNumber + j ≤ Fintype.card V + 1 := by
      let f : V → ℕ := fun u ↦ if u = z then 2 else if u ∈ G.neighborFinset z then 0 else 1
      have hf : G.IsRomanDomination f := by
        refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
        · dsimp only [f]; split_ifs <;> omega
        · by_cases huz : u = z; · simp only [f, huz, ↓reduceIte] at hu; omega
          by_cases hun : u ∈ G.neighborFinset z
          · exact ⟨z, by simp only [f, ↓reduceIte], ((G.mem_neighborFinset z u).mp hun).symm⟩
          · simp only [f, huz, hun, ↓reduceIte] at hu; omega
      have hle := G.romanDominationNumber_le_of_isRomanDomination hf
      rw [← Finset.sum_add_sum_compl (insert z (G.neighborFinset z)) f] at hle
      have hz_not_nb : z ∉ G.neighborFinset z := by simp
      have h1 : (∑ u ∈ insert z (G.neighborFinset z), f u) = 2 := by
        rw [Finset.sum_insert hz_not_nb, Finset.sum_eq_zero (fun u hu ↦ by
          have huz : u ≠ z := fun h ↦ hz_not_nb (h ▸ hu)
          simp only [f, huz, hu, ↓reduceIte]), add_zero]
        simp only [f, ↓reduceIte]
      have h2 : (∑ u ∈ (insert z (G.neighborFinset z))ᶜ, f u) = Fintype.card V - (j + 1) := by
        rw [Finset.sum_congr (g := fun _ ↦ 1) rfl (fun u hu ↦ by
          simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hu
          simp only [f, hu.1, hu.2, ↓reduceIte]), Finset.sum_const,
          Finset.card_compl, Finset.card_insert_of_notMem hz_not_nb,
          G.card_neighborFinset_eq_degree, hzdeg, smul_eq_mul, mul_one]
      have hle_card : j + 1 ≤ Fintype.card V := by
        have := Finset.card_le_univ (insert z (G.neighborFinset z))
        rw [Finset.card_insert_of_notMem hz_not_nb, G.card_neighborFinset_eq_degree, hzdeg] at this
        omega
      omega
    have hstep1 : fMax (Fintype.card V - 2) ((G.romanDominationNumber : ℝ) - 1) -
        fMax (Fintype.card V) (G.romanDominationNumber : ℝ) =
        maxStepOne (Fintype.card V) (G.romanDominationNumber : ℝ) + (1 / 2 - 3 / Real.sqrt 5) := by
      rw [fMax_def, fMax_def, maxStepOne_def,
        Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_two]
      rw [show (Fintype.card V : ℝ) - 2 - ((G.romanDominationNumber : ℝ) - 1) + 1 =
            (Fintype.card V : ℝ) - (G.romanDominationNumber : ℝ) by ring,
          show (Fintype.card V : ℝ) - 2 - ((G.romanDominationNumber : ℝ) - 1) =
            (Fintype.card V : ℝ) - (G.romanDominationNumber : ℝ) - 1 by ring]; ring
    have h5gt := three_div_sqrt5_gt
    have hng1 : 1 ≤ (Fintype.card V : ℝ) - (G.romanDominationNumber : ℝ) := by
      have : (G.romanDominationNumber : ℝ) + (j : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
        exact_mod_cast hγ_le_sub
      have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hlem5 := (lem5_bounds hng1).2
    rcases eq_or_lt_of_le hj with rfl | hj3
    · obtain ⟨y, hy_mem⟩ :=
        Finset.card_pos.mp (by omega : 0 < (G''.neighborFinset ⟨z, hz_mem''⟩).card)
      have hy_sing : G''.neighborFinset ⟨z, hz_mem''⟩ = {y} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hy_mem, fun x hx ↦ by
          have hle1 : (G''.neighborFinset ⟨z, hz_mem''⟩).card ≤ 1 := by omega
          exact (Finset.card_le_one.mp hle1) x hx y hy_mem⟩
      have hs_val : s = edgeShift (G.degree y.1) 2 := by
        dsimp [s]; rw [hy_sing, Finset.sum_singleton]
      have hy_deg1 : 1 ≤ G.degree y.1 := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr
          ⟨z, (G.mem_neighborFinset y.1 z).mpr ((G''.mem_neighborFinset _ _).mp hy_mem).symm⟩
      rcases eq_or_lt_of_le hy_deg1 with hdy1 | hdy2
      · have hs_eq_inv2 : s = 1 / Real.sqrt 2 := by
          rw [hs_val, ← hdy1, Nat.cast_one, edgeShift_def]; norm_num
        have hall_mem : ∀ u : V, u ∈ ({w, v, z, y.1} : Finset V) := by
          intro u
          obtain ⟨p, hp⟩ := hG.connected.exists_isPath z u
          have hnd := hp.support_nodup; clear hp
          cases p with
          | nil => simp
          | @cons _ a _ hza q =>
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            have ha_cases : a = v ∨ a = y.1 := by
              by_cases hav : a = v; · exact Or.inl hav
              by_cases haw : a = w
              · exfalso; obtain ⟨_, _, huniq⟩ := SimpleGraph.isLeaf_iff.mp hw
                exact G.ne_of_adj hvz
                  ((huniq v hw_in.2.symm).trans (huniq z (haw ▸ hza.symm)).symm)
              have ha_mem'' : a ∈ ({w, v}ᶜ : Set V) := fun h ↦ h.elim haw hav
              have ha_nb : (⟨a, ha_mem''⟩ : ({w, v}ᶜ : Set V)) ∈ G''.neighborFinset ⟨z, hz_mem''⟩ :=
                (G''.mem_neighborFinset _ _).mpr hza
              rw [hy_sing, Finset.mem_singleton] at ha_nb
              exact Or.inr (congrArg Subtype.val ha_nb)
            rcases ha_cases with hav | hay
            · cases q with
              | nil => simp [hav]
              | @cons _ b _ hvb q' =>
                rw [hav] at hvb
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                have hb_cases : b = z ∨ b = w := by
                  have hb_mem : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hvb
                  by_cases hbz : b = z; · exact Or.inl hbz
                  have hbw : b ∈ ({w} : Finset V) := hw_mem ▸ Finset.mem_erase.mpr ⟨hbz, hb_mem⟩
                  exact Or.inr (Finset.mem_singleton.mp hbw)
                rcases hb_cases with hbz | hbw
                · exact absurd (List.mem_cons.mpr (Or.inr (hbz ▸ q'.start_mem_support))) hnd.1
                · cases q' with
                  | nil => simp [hbw]
                  | @cons _ c _ hwc q'' =>
                    rw [hbw] at hwc
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                    exfalso; obtain ⟨_, _, huniq⟩ := SimpleGraph.isLeaf_iff.mp hw
                    have hne_vc : v ≠ c := fun h ↦
                      hnd.2.1 (List.mem_cons.mpr (Or.inr ((hav.trans h) ▸ q''.start_mem_support)))
                    exact hne_vc ((huniq v hw_in.2.symm).trans (huniq c hwc).symm)
            · cases q with
              | nil => simp [hay]
              | @cons _ b _ hyb q' =>
                rw [hay] at hyb
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exfalso; have hdeg1 : G.degree y.1 = 1 := hdy1.symm
                rw [← G.card_neighborFinset_eq_degree] at hdeg1
                have hsub : ({z, b} : Finset V) ⊆ G.neighborFinset y.1 := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases ht with rfl | rfl <;>
                    [exact ((G''.mem_neighborFinset _ _).mp hy_mem).symm; exact hyb]
                have hne_zb : z ≠ b := fun h ↦
                  hnd.1 (List.mem_cons.mpr (Or.inr (h ▸ q'.start_mem_support)))
                have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne_zb] at h2; omega
        have hcard4 : Fintype.card V = 4 := by
          have huniv : (Finset.univ : Finset V) ⊆ {w, v, z, y.1} := fun u _ ↦ hall_mem u
          have hle4 : Fintype.card V ≤ 4 :=
            (Finset.card_le_card huniv).trans (Finset.card_insert_le _ _ |>.trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ (Finset.card_le_two)))))
          omega
        have hγ''2 : G''.romanDominationNumber = 2 := by
          obtain ⟨r''⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ({w, v}ᶜ : Set V))
          have hstar'' := eq_starGraph_of_card_eq_two hG''_tree.connected (by omega) r''
          dsimp [G'']; rw [hstar'']
          exact SimpleGraph.romanDominationNumber_starGraph r'' (by omega)
        have hγ3 : G.romanDominationNumber = 3 := by omega
        have hstep_exact :
            maxStepOne (Fintype.card V) (G.romanDominationNumber : ℝ) = -Real.sqrt 2 := by
          rw [maxStepOne_def, hcard4, hγ3]; push_cast; norm_num
        have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hs2_lo := rat_lt_sqrt (by norm_num) (by norm_num : (1414 / 1000 : ℝ) ^ 2 < 2)
        have hinv2 : 1 / Real.sqrt 2 < 1000 / 1414 := by
          rw [div_lt_div_iff₀ h2pos (by norm_num)]; nlinarith only [hs2_lo]
        linarith
      · have h0 : s ≤ 0 := by
          rw [hs_val, edgeShift_def, sub_nonpos]; apply Real.sqrt_le_sqrt
          have hd2 : (2 : ℝ) ≤ G.degree y.1 := by exact_mod_cast hdy2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hd2]
        have hs2 :=
          sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < (142 / 100) ^ 2)
        linarith
    · have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      have hsum_le := sum_edgeShift_le_mul_edgeShift_one (⟨z, hz_mem''⟩ : ({w, v}ᶜ : Set V))
        hj3 hnb_card
      have hleaf_lt_third : ((j - 1 : ℕ) : ℝ) * edgeShift 1 j < 1 / 3 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, edgeShift_def]
        set a : ℝ := ((j : ℝ) + 1 - 2) / ((j : ℝ) * 1)
        set b : ℝ := ((j : ℝ) + 1 - 3) / (((j : ℝ) - 1) * 1)
        have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
        have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
        have ha_gt : 1 / 2 < Real.sqrt a := rat_lt_sqrt (by norm_num) <| by
          rw [show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]; dsimp [a]
          rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hj_real]
        have hb_gt : 1 / 2 < Real.sqrt b := rat_lt_sqrt (by norm_num) <| by
          rw [show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]; dsimp [b]
          rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hj_real]
        have hdiff_sq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
            1 / ((j : ℝ) * ((j : ℝ) - 1)) := by
          have hsq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
              Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
          rw [hsq, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]; dsimp [a, b]
          field_simp [show (j : ℝ) ≠ 0 by linarith, show (j : ℝ) - 1 ≠ 0 by linarith]; ring
        have hprod_pos : 0 < 1 / ((j : ℝ) * ((j : ℝ) - 1)) :=
          div_pos zero_lt_one (mul_pos (by linarith) (by linarith))
        have hsum_gt : 1 < Real.sqrt a + Real.sqrt b := by linarith
        have hdiff_lt : Real.sqrt a - Real.sqrt b < 1 / ((j : ℝ) * ((j : ℝ) - 1)) := by
          nlinarith only [hsum_gt, hdiff_sq, hprod_pos]
        have hmul_id : ((j : ℝ) - 1) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) = 1 / (j : ℝ) := by
          field_simp [show (j : ℝ) ≠ 0 by linarith, show (j : ℝ) - 1 ≠ 0 by linarith]
        have hinv_j : 1 / (j : ℝ) ≤ 1 / 3 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hj_real
        nlinarith only [hj_real, hdiff_lt, hmul_id, hinv_j]
      have hs2 :=
        sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < (142 / 100) ^ 2)
      linarith
  · rw [nat_cast_eq_sub_two hγ2] at hIH''
    have hs_bound : s ≤ 1 - Real.sqrt (2 / 3) := by
      have hex_nonleaf : ∃ x ∈ G''.neighborFinset ⟨z, hz_mem''⟩, 2 ≤ G.degree x.1 := by
        by_contra hall; push Not at hall
        have hall_leaf : ∀ x : ({w, v}ᶜ : Set V), x ≠ ⟨z, hz_mem''⟩ → G''.Adj ⟨z, hz_mem''⟩ x := by
          intro x hxz
          obtain ⟨p, hp⟩ := hG''_tree.connected.exists_isPath ⟨z, hz_mem''⟩ x
          cases p with
          | nil => exact absurd rfl hxz.symm
          | @cons _ y _ hzy q =>
            cases q with
            | nil => exact hzy
            | @cons _ u _ hyu q' =>
              exfalso
              have hy_deg1 := hall y ((G''.mem_neighborFinset _ _).mpr hzy)
              have hne_zu : (⟨z, hz_mem''⟩ : ({w, v}ᶜ : Set V)) ≠ u := by
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact fun h ↦ hnd.1 (List.mem_cons.mpr (Or.inr (h ▸ q'.start_mem_support)))
              have h2 : 2 ≤ G.degree y.1 := by
                rw [← G.card_neighborFinset_eq_degree]
                have hsub : ({z, u.1} : Finset V) ⊆ G.neighborFinset y.1 := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases ht with rfl | rfl <;> [exact hzy.symm; exact hyu]
                calc 2 = ({z, u.1} : Finset V).card :=
                      (Finset.card_pair fun h ↦ hne_zu (Subtype.ext h)).symm
                  _ ≤ (G.neighborFinset y.1).card := Finset.card_le_card hsub
              omega
        let f : V → ℕ := fun u ↦ if u = z then 2 else if u = w then 1 else 0
        have hf : G.IsRomanDomination f := by
          refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
          · dsimp only [f]; split_ifs <;> omega
          · by_cases huz : u = z; · simp [f, huz] at hu
            by_cases huw' : u = w; · subst huw'; simp [f, huz] at hu
            by_cases huv : u = v
            · exact ⟨z, by simp [f], huv ▸ hvz⟩
            · exact ⟨z, by simp [f], (hall_leaf ⟨u, fun h ↦ h.elim huw' huv⟩
                (fun h ↦ huz (congrArg Subtype.val h))).symm⟩
        have hle3 : G.romanDominationNumber ≤ 3 := by
          refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
          have hsum : (∑ u : V, f u) ≤
              (∑ u : V, if u = z then 2 else 0) + (∑ u : V, if u = w then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            by_cases huz : u = z; · simp [f, huz]
            by_cases huw' : u = w <;> simp [f, huz, huw', huw.symm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum; omega
        obtain ⟨y'', hy''⟩ :=
          Finset.card_pos.mp (by omega : 0 < (G''.neighborFinset ⟨z, hz_mem''⟩).card)
        have : Nontrivial ({w, v}ᶜ : Set V) :=
          ⟨⟨⟨z, hz_mem''⟩, y'', G''.ne_of_adj ((G''.mem_neighborFinset _ _).mp hy'')⟩⟩
        have h2_le'' := G''.two_le_romanDominationNumber_of_nontrivial
        omega
      rcases eq_or_lt_of_le hj with rfl | hj3
      · obtain ⟨y, hy_mem, hy_deg⟩ := hex_nonleaf
        have hy_sing : G''.neighborFinset ⟨z, hz_mem''⟩ = {y} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hy_mem, fun x hx ↦ by
            have hle1 : (G''.neighborFinset ⟨z, hz_mem''⟩).card ≤ 1 := by omega
            exact (Finset.card_le_one.mp hle1) x hx y hy_mem⟩
        have hs_val : s = edgeShift (G.degree y.1) 2 := by
          dsimp [s]; rw [hy_sing, Finset.sum_singleton]
        have h0 : edgeShift (G.degree y.1) 2 ≤ 0 := by
          rw [edgeShift_def, sub_nonpos]; apply Real.sqrt_le_sqrt
          have hd2 : (2 : ℝ) ≤ G.degree y.1 := by exact_mod_cast hy_deg
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hd2]
        have hs23 : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
        linarith
      · let degs : List ℕ := (G''.neighborFinset ⟨z, hz_mem''⟩).toList.map fun x ↦ G.degree x.1
        have hs_degs : s = (degs.map fun d : ℝ ↦ edgeShift d (j : ℝ)).sum := by
          dsimp [s, degs]; rw [← Finset.sum_map_toList]; congr 1
          induction (G''.neighborFinset ⟨z, hz_mem''⟩).toList with
          | nil => rfl
          | cons x xs ih => simp [ih]
        have hlen : degs.length = j - 1 := by simp [degs, hnb_card]
        have hpos : ∀ d ∈ degs, 1 ≤ d := by
          simp only [degs, List.mem_map, Finset.mem_toList, SimpleGraph.mem_neighborFinset]
          rintro _ ⟨x, hxz, rfl⟩; rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨z, (G.mem_neighborFinset x.1 z).mpr hxz.symm⟩
        have hnl : ∃ d ∈ degs, 2 ≤ d := by
          obtain ⟨x, hx, hdx⟩ := hex_nonleaf
          exact ⟨G.degree x.1, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, hdx⟩
        rw [hs_degs]; exact (sum_edgeShift_lt_of_leaf_and_nonleaf (by omega) degs hlen hpos hnl).le
    have hstep :=
      fMax_sub_step_two_shift (by omega : 2 ≤ Fintype.card V) (G.romanDominationNumber : ℝ)
    have hneg := them3_case2_double_general_neg s hs_bound
    linarith

/-- Section 3 Theorem 3.3 (`\label{them3}`, strict non-star inequality): every finite tree of
order $n \ge 2$ that is not a star graph satisfies $ABC(T) < f_{\max}(n, \Gamma_R(T))$. -/
theorem them3_strict_of_ne_starGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V)
    (hnotstar : ∀ r : V, G ≠ SimpleGraph.starGraph r) :
    G.abcIndex < fMax (Fintype.card V) G.romanDominationNumber := by
  classical
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsTree → 2 ≤ n →
      (∀ r : W, H ≠ SimpleGraph.starGraph r) →
      H.abcIndex < fMax n H.romanDominationNumber from
    h (Fintype.card V) V G rfl hG hcard hnotstar
  intro n
  refine Nat.strong_induction_on n fun n ih W _ _ H _ hWn hH hn2 hHnotstar ↦ ?_
  have hIH : ∀ (U : Type _) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U < n → K.IsTree → 2 ≤ Fintype.card U →
      K.abcIndex ≤ fMax (Fintype.card U) K.romanDominationNumber := by
    intro U _ _ K _ hUn hK hU2
    by_cases hKstar : ∃ r : U, K = SimpleGraph.starGraph r
    · obtain ⟨r, rfl⟩ := hKstar
      rw [abcIndex_starGraph_eq r hU2, SimpleGraph.romanDominationNumber_starGraph r hU2, fMax_def]
      norm_num; rw [show (Fintype.card U : ℝ) - 2 + 1 = (Fintype.card U : ℝ) - 1 by ring]
    · push Not at hKstar
      exact (ih (Fintype.card U) hUn U K rfl hK hU2 hKstar).le
  have hn3 : 3 ≤ n := by
    by_contra hlt; obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    exact hHnotstar r (eq_starGraph_of_card_eq_two hH.connected (by omega) r)
  have hnl_pos : 1 ≤ {u : W | H.IsNonLeaf u}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (hH.connected.exists_isNonLeaf (by simpa [hWn] using hn3))
  have hnl_two : 2 ≤ {u : W | H.IsNonLeaf u}.ncard := by
    by_contra hlt
    obtain ⟨c, _, heq, _, _⟩ := hH.eq_starGraph_of_ncard_isNonLeaf_eq_one (by omega)
    exact hHnotstar c heq
  obtain ⟨v, z, hpair⟩ := hH.exists_isEndStemPair hnl_two
  have hv_deg2 : 2 ≤ H.degree v := SimpleGraph.isNonLeaf_iff_two_le_degree.mp hpair.2.1
  have hz_deg2 : 2 ≤ H.degree z := SimpleGraph.isNonLeaf_iff_two_le_degree.mp hpair.2.2.1
  have hleaf_v : ∀ y : W, H.Adj v y → y ≠ z → H.IsLeaf y :=
    fun y hvy hyz ↦ isLeaf_of_isEndStemPair hpair hvy hyz
  have hn4 : 4 ≤ Fintype.card W := by
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v z).mpr hpair.1),
        H.card_neighborFinset_eq_degree]; omega)
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset z v).mpr hpair.1.symm),
        H.card_neighborFinset_eq_degree]; omega)
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu_mem
    have hwu : w ≠ u := fun h ↦ H.ne_of_adj hpair.1
      ((hleaf_v w hw_mem.2 hw_mem.1).eq_of_adj hw_mem.2.symm (h ▸ hu_mem.2.symm))
    have h4 : ({w, v, z, u} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [H.ne_of_adj hw_mem.2.symm, hw_mem.1, hwu]),
        Finset.card_insert_of_notMem (by simp [H.ne_of_adj hpair.1, hu_mem.1.symm]),
        Finset.card_insert_of_notMem (by simp [H.ne_of_adj hu_mem.2]), Finset.card_singleton]
    exact h4 ▸ Finset.card_le_univ ({w, v, z, u} : Finset W)
  subst hWn
  by_cases hm4 : 4 ≤ H.degree v
  · obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v z).mpr hpair.1),
        H.card_neighborFinset_eq_degree]; omega)
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem
    have hw := hleaf_v w hw_mem.2 hw_mem.1
    have hrec := lem4_recursion hw hw_mem.2.symm rfl hm4 hpair.1 rfl hz_deg2 hleaf_v
    have hIH' := hIH ({w}ᶜ : Set W) (H.induce ({w}ᶜ : Set W)) (by rw [card_compl_singleton]; omega)
      (isTree_induce_compl_singleton hH (by omega) hw) (by rw [card_compl_singleton]; omega)
    rw [card_compl_singleton, hrec.2] at hIH'
    have hp3 := romanDominationNumber_le_card_sub_one_of_path3 hw_mem.2.symm hpair.1 hw_mem.1
    have hng : 1 ≤ (Fintype.card W : ℝ) - (H.romanDominationNumber : ℝ) := by
      have h1 : (H.romanDominationNumber : ℝ) ≤ ((Fintype.card W - 1 : ℕ) : ℝ) := by
        exact_mod_cast hp3
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card W), Nat.cast_one] at h1; linarith
    have hstep := fMax_sub_step_one (by omega : 1 ≤ Fintype.card W) (H.romanDominationNumber : ℝ)
    have hlem5 := (lem5_bounds hng).2
    have hlem3 := lem3_lt_one (by exact_mod_cast (by omega : 3 ≤ H.degree v) : (3 : ℝ) ≤ H.degree v)
      (by exact_mod_cast hz_deg2 : (2 : ℝ) ≤ H.degree z)
    linarith [hrec.1]
  · rcases eq_or_lt_of_le hv_deg2 with hm2 | hm3
    · exact them3_deg2_step hH hn4 hm2.symm hpair.1 rfl hz_deg2 hleaf_v hIH
    · exact them3_deg3_two_leaf_step hH hn4 (by omega) hpair.1 rfl hz_deg2 hleaf_v hIH

/-- Section 3 Theorem 3.3 (`\label{them3}`): for every finite tree $T$ of order $n \ge 2$,
$ABC(T) \le f_{\max}(n, \Gamma_R(T))$. -/
theorem them3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    G.abcIndex ≤ fMax (Fintype.card V) G.romanDominationNumber := by
  classical
  by_cases hstar : ∃ r : V, G = SimpleGraph.starGraph r
  · obtain ⟨r, rfl⟩ := hstar
    rw [abcIndex_starGraph_eq r hcard,
      SimpleGraph.romanDominationNumber_starGraph r hcard, fMax_def]
    norm_num; rw [show (Fintype.card V : ℝ) - 2 + 1 = (Fintype.card V : ℝ) - 1 by ring]
  · push Not at hstar; exact (them3_strict_of_ne_starGraph hG hcard hstar).le

/-- Section 3 Theorem 3.5 (`\label{them5}`): for a finite tree $T$ of order $n \ge 2$, equality
$ABC(T) = f_{\max}(n, \Gamma_R(T))$ holds if and only if $T$ is a star graph $S_n$. -/
theorem them5 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    G.abcIndex = fMax (Fintype.card V) G.romanDominationNumber ↔
      ∃ r : V, G = SimpleGraph.starGraph r := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · by_contra hstar; push Not at hstar
    exact (them3_strict_of_ne_starGraph hG hcard hstar).ne heq
  · subst hr
    rw [abcIndex_starGraph_eq r hcard,
      SimpleGraph.romanDominationNumber_starGraph r hcard, fMax_def]
    norm_num; left; rw [show (Fintype.card V : ℝ) - 2 + 1 = (Fintype.card V : ℝ) - 1 by ring]


end Papers.arxiv_2411_11850
