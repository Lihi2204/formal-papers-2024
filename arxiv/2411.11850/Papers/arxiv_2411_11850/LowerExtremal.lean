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

public import Papers.arxiv_2411_11850.UpperExtremal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Extremal ABC Bounds and Path Characterization (`arXiv:2411.11850v1`)

This module formalizes Section 3 Theorems 3.2 and 3.4 of Ali, Husin, and Nadeem
(`arXiv:2411.11850v1`): all five inductive lower-bound cases (`them2_case1`, `them2_case21`,
`them2_case221`, `them2_case222`, `them2_case23`), unconditional path and star evaluations
(`them2_pathGraph`, `them2_starGraph`), the inductive tree class `IsPaperReducibleTree`,
the lower bound `them2_of_reducible`, the path characterization `them4_of_reducible`, and
concrete non-vacuity witnesses on $P_3, P_4, P_5, S_4$.
-/

public section

open scoped Finset

universe u

namespace Papers.arxiv_2411_11850

/-! ### Private Algebraic and Ceiling Helpers -/

private lemma dite_val_of_neg {α : Sort*} {p : Prop} [Decidable p]
    {a : p → α} {b : α} (hp : ¬p) : (if h : p then a h else b) = b :=
  @dite_eq_right_of_eq_false _ _ _ _ _ (eq_false hp)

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


private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card ({w}ᶜ : Set V) = Fintype.card V - 1 := by
  classical rw [Fintype.card_compl_set]; simp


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


/-! ### 4. Section 3 Theorems 3.2 and 3.4 (Lower Bound & Path Characterization) -/

/-- Section 3 Theorem 3.2, Case 1 inductive step (leaf deletion at an end-stem vertex of degree
$m \ge 3$ adjacent to a vertex of degree $j \ge 2$). -/
theorem them2_case1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v : V} {m j : ℕ}
    (hw : G.IsLeaf w) (hwv : G.Adj w v) (hm : 3 ≤ m) (hj : 2 ≤ j)
    (hIH : fMin (Fintype.card V - 1) (G.induce ({w}ᶜ : Set V)).romanDominationNumber ≤
      (G.induce ({w}ᶜ : Set V)).abcIndex)
    (habc : G.abcIndex = (G.induce ({w}ᶜ : Set V)).abcIndex + xiFunc m j) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex :=
  lem4_step hw hwv hm hj hIH habc

/-- Section 3 Theorem 3.2, Case 2.1 inductive step (corrected $b_\alpha \le 2$ bound, valid for
all $m \ge 4$ and $3 \le k \le m$). -/
theorem them2_case21 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set V} [Fintype s]
    [DecidableRel (G.induce s).Adj] {m k : ℕ}
    (hcard : 4 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 3)
    (hγ : (G.induce s).romanDominationNumber + 1 = G.romanDominationNumber)
    (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m)
    (hIH : fMin (Fintype.card s) (G.induce s).romanDominationNumber ≤ (G.induce s).abcIndex)
    (habc : (G.induce s).abcIndex +
      (1 / Real.sqrt k) *
        (Real.sqrt ((m + k - 2 : ℝ) / m) - Real.sqrt ((m + k - 4 : ℝ) / (m - 2))) +
      Real.sqrt ((m - 1 : ℝ) / m) + Real.sqrt 2 ≤ G.abcIndex) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  rw [hs, nat_cast_eq_sub_one hγ] at hIH
  have hsub3 : ((Fintype.card V - 3 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ Fintype.card V), Nat.cast_ofNat]
  have hstep : fMin (Fintype.card V - 3) ((G.romanDominationNumber : ℝ) - 1) -
      fMin (Fintype.card V) (G.romanDominationNumber : ℝ) = -Real.sqrt 2 - 3 / 4 := by
    rw [fMin_def, fMin_def, intCeil_two_mul_sub_three (by omega : 3 ≤ Fintype.card V), hsub3]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith only [h2]
  have hpos := case21_true_margin_pos (by exact_mod_cast hm : (4 : ℝ) ≤ m)
    (by exact_mod_cast hk : (3 : ℝ) ≤ k) (by exact_mod_cast hkm : (k : ℝ) ≤ m)
  linarith

/-- Section 3 Theorem 3.2, Case 2.2.1 inductive step ($1 \le k \le 4$). -/
theorem them2_case221 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set V} [Fintype s]
    [DecidableRel (G.induce s).Adj] {k : ℕ}
    (hcard : 3 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 2)
    (hγ : (G.induce s).romanDominationNumber + 1 = G.romanDominationNumber)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hIH : fMin (Fintype.card s) (G.induce s).romanDominationNumber ≤ (G.induce s).abcIndex)
    (habc : G.abcIndex =
      (G.induce s).abcIndex + Real.sqrt ((k + 1 : ℝ) / (3 * k)) + Real.sqrt (2 / 3)) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  rw [hs, nat_cast_eq_sub_one hγ, show Fintype.card V - 2 = Fintype.card V - 1 - 1 by omega]
    at hIH
  have hs1 := (fMin_sub_step (by omega : 1 ≤ Fintype.card V) (G.romanDominationNumber : ℝ)).1
  have hs2 :=
    (fMin_sub_step_shift (by omega : 1 ≤ Fintype.card V - 1) (G.romanDominationNumber : ℝ)).1
  rw [neg_div] at hs2
  have hpos :=
    case221_margin_pos (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) (by exact_mod_cast hk4 : (k : ℝ) ≤ 4)
  have h2id : Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith only [h2]
  linarith

/-- Section 3 Theorem 3.2, Case 2.2.2 inductive step ($k \ge 5$ and $u \ge 2$). -/
theorem them2_case222 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set V} [Fintype s]
    [DecidableRel (G.induce s).Adj] {k u : ℕ}
    (hcard : 6 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 5)
    (hγ : (G.induce s).romanDominationNumber + 3 = G.romanDominationNumber)
    (hk : 5 ≤ k) (hu : 2 ≤ u)
    (hIH : fMin (Fintype.card s) (G.induce s).romanDominationNumber ≤ (G.induce s).abcIndex)
    (habc : (G.induce s).abcIndex +
      ((k - 2 : ℝ) * Real.sqrt ((k + 3 : ℝ) / (5 * k)) -
        (k - 3 : ℝ) * Real.sqrt ((k + 2 : ℝ) / (5 * (k - 1))) +
        Real.sqrt ((k - 1 : ℝ) / k) + Real.sqrt ((k + 1 : ℝ) / (3 * k)) +
        edgeShift u k + 2 / Real.sqrt 2 + Real.sqrt (2 / 3)) ≤ G.abcIndex) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  rw [hs, nat_cast_eq_sub_three hγ] at hIH
  have hstep0 := fMin_sub_shift_le (by omega : 5 ≤ Fintype.card V) 4 3
    (G.romanDominationNumber : ℝ) (intCeil_two_mul_sub_five_ge (by omega : 5 ≤ Fintype.card V))
  push_cast at hstep0
  have hid : (1 / Real.sqrt 2) * (-(5 : ℝ)) + (-4) * (3 / 4 - 1 / Real.sqrt 2) -
      3 * (1 / Real.sqrt 2 - 3 / 4) = -(4 / Real.sqrt 2 + 3 / 4) := by ring
  have hpos :=
    case222_margin_strict (by exact_mod_cast hk : (5 : ℝ) ≤ k) (by exact_mod_cast hu : (2 : ℝ) ≤ u)
  linarith

/-- Section 3 Theorem 3.2, Case 2.3 inductive step ($l \ge 3$ and $2 \le k \le l$). -/
theorem them2_case23 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set V} [Fintype s]
    [DecidableRel (G.induce s).Adj] {l k : ℕ}
    (hcard : 5 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 4)
    (hγ : (G.induce s).romanDominationNumber + 2 = G.romanDominationNumber)
    (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k ≤ l)
    (hIH : fMin (Fintype.card s) (G.induce s).romanDominationNumber ≤ (G.induce s).abcIndex)
    (habc : (G.induce s).abcIndex +
      (((l - 3 : ℝ) / Real.sqrt 5) *
        (Real.sqrt ((l + 3 : ℝ) / l) - Real.sqrt ((l + 2 : ℝ) / (l - 1))) +
        Real.sqrt (1 - 1 / (l : ℝ)) +
        (1 / Real.sqrt k) *
          (Real.sqrt ((l + k - 2 : ℝ) / l) - Real.sqrt ((l + k - 3 : ℝ) / (l - 1))) +
        3 / Real.sqrt 2) ≤ G.abcIndex) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  rw [hs, nat_cast_eq_sub_two hγ] at hIH
  have hstep0 := fMin_sub_shift_le (by omega : 4 ≤ Fintype.card V) 3 2
    (G.romanDominationNumber : ℝ) (intCeil_two_mul_sub_four_ge (by omega : 4 ≤ Fintype.card V))
  push_cast at hstep0
  have hid : (1 / Real.sqrt 2) * (-(4 : ℝ)) + (-3) * (3 / 4 - 1 / Real.sqrt 2) -
      2 * (1 / Real.sqrt 2 - 3 / 4) = -(3 / Real.sqrt 2) - 3 / 4 := by ring
  have hpos := case23_margin_pos (by exact_mod_cast hl : (3 : ℝ) ≤ l)
    (by exact_mod_cast hk : (2 : ℝ) ≤ k) (by exact_mod_cast hkl : (k : ℝ) ≤ l)
  linarith

/-- Unconditional lower-bound equality on path graphs $P_n$ for all $n \ge 3$:
$f_{\min}(n, \Gamma_R(P_n)) = ABC(P_n)$. -/
theorem them2_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).abcIndex =
      fMin n (SimpleGraph.pathGraph n).romanDominationNumber := by
  rw [SimpleGraph.abcIndex_pathGraph hn, SimpleGraph.romanDominationNumber_pathGraph_ceil n,
    fMin_def, natCeil_two_mul_div_three_eq_intCeil n, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- Strict lower bound on star graphs $S_n$ of order $n \ge 4$:
$f_{\min}(n, \Gamma_R(S_n)) < ABC(S_n)$. -/
theorem them2_starGraph_strict {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hn : 4 ≤ Fintype.card V) :
    fMin (Fintype.card V) (SimpleGraph.starGraph r).romanDominationNumber <
      (SimpleGraph.starGraph r).abcIndex := by
  rw [SimpleGraph.romanDominationNumber_starGraph r (by omega),
    SimpleGraph.abcIndex_starGraph_of_two_le (by omega) r]
  rcases eq_or_lt_of_le hn with h4 | h5
  · rw [← h4, fMin_def, show (⌈(2 * ((4 : ℕ) : ℝ)) / 3⌉ : ℤ) = 3 by rw [Int.ceil_eq_iff]; norm_num]
    norm_num
    have hs3 := rat_lt_sqrt (by norm_num) (by norm_num : (173 / 100 : ℝ) ^ 2 < 3)
    have hs2_lo := rat_lt_sqrt (by norm_num) (by norm_num : (141 / 100 : ℝ) ^ 2 < 2)
    have hinv2 : (Real.sqrt 2)⁻¹ < 71 / 100 := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; norm_num; linarith
    nlinarith only [hs3, hs2_lo, hinv2]
  · exact star_abc_gt_fMin h5

/-- Unconditional lower bound on star graphs $S_n$ of order $n \ge 3$:
$f_{\min}(n, \Gamma_R(S_n)) \le ABC(S_n)$ (with equality at $n = 3$ where $S_3 \cong P_3$). -/
theorem them2_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) (hn : 3 ≤ Fintype.card V) :
    fMin (Fintype.card V) (SimpleGraph.starGraph r).romanDominationNumber ≤
      (SimpleGraph.starGraph r).abcIndex := by
  rcases eq_or_lt_of_le hn with h3 | h4
  · rw [SimpleGraph.romanDominationNumber_starGraph r (by omega),
      SimpleGraph.abcIndex_starGraph_of_two_le (by omega) r, ← h3, fMin_def,
      show (⌈(2 * ((3 : ℕ) : ℝ)) / 3⌉ : ℤ) = 2 by rw [Int.ceil_eq_iff]; norm_num]
    norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith only [h2]
  · exact (them2_starGraph_strict r h4).le

/-- Inductive tree class capturing finite graphs of order $\ge 3$ reducible to a path graph or
star graph via the five inductive steps of Theorem 3.2 in `arXiv:2411.11850v1`. -/
inductive IsPaperReducibleTree :
    ∀ {V : Type u} [Fintype V] [DecidableEq V], SimpleGraph V → Prop
  | of_iso_pathGraph {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (hcard : 3 ≤ Fintype.card V) (e : G ≃g SimpleGraph.pathGraph (Fintype.card V)) :
      IsPaperReducibleTree G
  | of_iso_starGraph {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (hcard : 3 ≤ Fintype.card V) (r : V) (hstar : G = SimpleGraph.starGraph r) :
      IsPaperReducibleTree G
  | case1_step {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {w v : V} {m j : ℕ} (hw : G.IsLeaf w) (hwv : G.Adj w v) (hm : 3 ≤ m) (hj : 2 ≤ j)
      (habc : ∀ [DecidableRel G.Adj] [DecidableRel (G.induce ({w}ᶜ : Set V)).Adj],
        G.abcIndex = (G.induce ({w}ᶜ : Set V)).abcIndex + xiFunc m j)
      (hred : IsPaperReducibleTree (G.induce ({w}ᶜ : Set V))) : IsPaperReducibleTree G
  | case21_step {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {s : Set V} [Fintype s] {m k : ℕ}
      (hcard : 4 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 3)
      (hγ : (G.induce s).romanDominationNumber + 1 = G.romanDominationNumber)
      (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m)
      (habc : ∀ [DecidableRel G.Adj] [DecidableRel (G.induce s).Adj],
        (G.induce s).abcIndex +
          (1 / Real.sqrt k) *
            (Real.sqrt ((m + k - 2 : ℝ) / m) - Real.sqrt ((m + k - 4 : ℝ) / (m - 2))) +
          Real.sqrt ((m - 1 : ℝ) / m) + Real.sqrt 2 ≤ G.abcIndex)
      (hred : IsPaperReducibleTree (G.induce s)) : IsPaperReducibleTree G
  | case221_step {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {s : Set V} [Fintype s] {k : ℕ}
      (hcard : 3 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 2)
      (hγ : (G.induce s).romanDominationNumber + 1 = G.romanDominationNumber)
      (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
      (habc : ∀ [DecidableRel G.Adj] [DecidableRel (G.induce s).Adj],
        G.abcIndex =
          (G.induce s).abcIndex + Real.sqrt ((k + 1 : ℝ) / (3 * k)) + Real.sqrt (2 / 3))
      (hred : IsPaperReducibleTree (G.induce s)) : IsPaperReducibleTree G
  | case222_step {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {s : Set V} [Fintype s] {k u : ℕ}
      (hcard : 6 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 5)
      (hγ : (G.induce s).romanDominationNumber + 3 = G.romanDominationNumber)
      (hk : 5 ≤ k) (hu : 2 ≤ u)
      (habc : ∀ [DecidableRel G.Adj] [DecidableRel (G.induce s).Adj],
        (G.induce s).abcIndex +
          ((k - 2 : ℝ) * Real.sqrt ((k + 3 : ℝ) / (5 * k)) -
            (k - 3 : ℝ) * Real.sqrt ((k + 2 : ℝ) / (5 * (k - 1))) +
            Real.sqrt ((k - 1 : ℝ) / k) + Real.sqrt ((k + 1 : ℝ) / (3 * k)) +
            edgeShift u k + 2 / Real.sqrt 2 + Real.sqrt (2 / 3)) ≤ G.abcIndex)
      (hred : IsPaperReducibleTree (G.induce s)) : IsPaperReducibleTree G
  | case23_step {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {s : Set V} [Fintype s] {l k : ℕ}
      (hcard : 5 ≤ Fintype.card V) (hs : Fintype.card s = Fintype.card V - 4)
      (hγ : (G.induce s).romanDominationNumber + 2 = G.romanDominationNumber)
      (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k ≤ l)
      (habc : ∀ [DecidableRel G.Adj] [DecidableRel (G.induce s).Adj],
        (G.induce s).abcIndex +
          (((l - 3 : ℝ) / Real.sqrt 5) *
            (Real.sqrt ((l + 3 : ℝ) / l) - Real.sqrt ((l + 2 : ℝ) / (l - 1))) +
            Real.sqrt (1 - 1 / (l : ℝ)) +
            (1 / Real.sqrt k) *
              (Real.sqrt ((l + k - 2 : ℝ) / l) - Real.sqrt ((l + k - 3 : ℝ) / (l - 1))) +
            3 / Real.sqrt 2) ≤ G.abcIndex)
      (hred : IsPaperReducibleTree (G.induce s)) : IsPaperReducibleTree G

/-- Every `IsPaperReducibleTree` has order at least `3`. -/
theorem IsPaperReducibleTree.three_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hred : IsPaperReducibleTree G) : 3 ≤ Fintype.card V := by
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → IsPaperReducibleTree H → 3 ≤ n from h (Fintype.card V) V G rfl hred
  intro n; refine Nat.strong_induction_on n fun n ih W _ _ H hWn hred' ↦ ?_; subst hWn
  cases hred' with
  | of_iso_pathGraph hcard _ | of_iso_starGraph hcard _ _ | case221_step hcard _ _ _ _ _ _ =>
    exact hcard
  | @case1_step _ _ _ _ w _ _ _ _ _ _ _ _ hsub =>
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
    have h2 := card_compl_singleton w
    have h3 := ih _ (by omega) _ (H.induce ({w}ᶜ : Set W)) rfl hsub; omega
  | case21_step hcard _ _ _ _ _ _ _ | case222_step hcard _ _ _ _ _ _
  | case23_step hcard _ _ _ _ _ _ _ => omega

/-- Section 3 Theorem 3.2 (`\label{them2}`, reducible class): for every `IsPaperReducibleTree`,
$f_{\min}(|V|, \Gamma_R(G)) \le ABC(G)$. -/
theorem them2_of_reducible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hred : IsPaperReducibleTree G) :
    fMin (Fintype.card V) G.romanDominationNumber ≤ G.abcIndex := by
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → IsPaperReducibleTree H →
      fMin n H.romanDominationNumber ≤ H.abcIndex from h (Fintype.card V) V G rfl hred
  intro n; refine Nat.strong_induction_on n fun n ih W _ _ H _ hWn hred' ↦ ?_; subst hWn
  cases hred' with
  | of_iso_pathGraph hcard e =>
    rw [e.abcIndex_eq, e.romanDominationNumber_eq]; exact (them2_pathGraph hcard).ge
  | of_iso_starGraph hcard r hstar => subst hstar; convert them2_starGraph r hcard
  | @case1_step _ _ _ _ w _ _ _ hw hwv hm hj habc hsub =>
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
    have h2 := card_compl_singleton w
    have hsub_ih := ih _ (by omega) _ (H.induce ({w}ᶜ : Set W)) rfl hsub
    rw [h2] at hsub_ih; exact (them2_case1 hw hwv hm hj hsub_ih habc).le
  | @case21_step _ _ _ _ s _ _ _ hcard hs hγ hm hk hkm habc hsub =>
    exact (them2_case21 hcard hs hγ hm hk hkm (ih _ (by omega) _ _ rfl hsub) habc).le
  | @case221_step _ _ _ _ s _ _ hcard hs hγ hk1 hk4 habc hsub =>
    exact (them2_case221 hcard hs hγ hk1 hk4 (ih _ (by omega) _ _ rfl hsub) habc).le
  | @case222_step _ _ _ _ s _ _ _ hcard hs hγ hk hu habc hsub =>
    exact (them2_case222 hcard hs hγ hk hu (ih _ (by omega) _ _ rfl hsub) habc).le
  | @case23_step _ _ _ _ s _ _ _ hcard hs hγ hl hk hkl habc hsub =>
    exact (them2_case23 hcard hs hγ hl hk hkl (ih _ (by omega) _ _ rfl hsub) habc).le

/-- Strict lower bound on every `IsPaperReducibleTree` not isomorphic to $P_n$. -/
theorem them2_strict_of_reducible_of_not_iso_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hred : IsPaperReducibleTree G)
    (hnotpath : IsEmpty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    fMin (Fintype.card V) G.romanDominationNumber < G.abcIndex := by
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → IsPaperReducibleTree H → IsEmpty (H ≃g SimpleGraph.pathGraph n) →
      fMin n H.romanDominationNumber < H.abcIndex from h (Fintype.card V) V G rfl hred hnotpath
  intro n W _ _ H _ hWn hred'; subst hWn
  cases hred' with
  | of_iso_pathGraph _ e => intro hnp; exact False.elim (hnp.false e)
  | of_iso_starGraph hcard r hstar =>
    intro hnp; rcases eq_or_lt_of_le hcard with h3 | h4
    · obtain ⟨e⟩ := iso_pathGraph_three_of_starGraph h3.symm r
      exact False.elim (hnp.false (by rw [hstar, ← h3]; exact e))
    · subst hstar; convert them2_starGraph_strict r h4
  | @case1_step _ _ _ _ w _ _ _ hw hwv hm hj habc hsub =>
    intro _; have hsub_ih := them2_of_reducible hsub
    rw [card_compl_singleton w] at hsub_ih; exact them2_case1 hw hwv hm hj hsub_ih habc
  | case21_step hcard hs hγ hm hk hkm habc hsub =>
    intro _; exact them2_case21 hcard hs hγ hm hk hkm (them2_of_reducible hsub) habc
  | case221_step hcard hs hγ hk1 hk4 habc hsub =>
    intro _; exact them2_case221 hcard hs hγ hk1 hk4 (them2_of_reducible hsub) habc
  | case222_step hcard hs hγ hk hu habc hsub =>
    intro _; exact them2_case222 hcard hs hγ hk hu (them2_of_reducible hsub) habc
  | case23_step hcard hs hγ hl hk hkl habc hsub =>
    intro _; exact them2_case23 hcard hs hγ hl hk hkl (them2_of_reducible hsub) habc

/-- Section 3 Theorem 3.4 (`\label{them4}`, reducible class): for an `IsPaperReducibleTree` $G$,
$ABC(G) = f_{\min}(|V|, \Gamma_R(G))$ if and only if $G \cong P_{|V|}$. -/
theorem them4_of_reducible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hred : IsPaperReducibleTree G) :
    G.abcIndex = fMin (Fintype.card V) G.romanDominationNumber ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · by_contra hemp; rw [not_nonempty_iff] at hemp
    exact (them2_strict_of_reducible_of_not_iso_pathGraph hred hemp).ne heq.symm
  · rw [e.abcIndex_eq, e.romanDominationNumber_eq]; exact them2_pathGraph hred.three_le_card

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Witness on $P_3$: `IsPaperReducibleTree (pathGraph 3)` and
$ABC(P_3) = f_{\min}(3, \Gamma_R(P_3))$. -/
theorem witness_pathGraph_three : IsPaperReducibleTree (SimpleGraph.pathGraph 3) ∧
    (SimpleGraph.pathGraph 3).abcIndex = fMin 3 (SimpleGraph.pathGraph 3).romanDominationNumber :=
  ⟨.of_iso_pathGraph (by norm_num) .refl, them2_pathGraph (by norm_num)⟩

/-- Witness on $P_4$: `IsPaperReducibleTree (pathGraph 4)` and
$ABC(P_4) = f_{\min}(4, \Gamma_R(P_4))$. -/
theorem witness_pathGraph_four : IsPaperReducibleTree (SimpleGraph.pathGraph 4) ∧
    (SimpleGraph.pathGraph 4).abcIndex = fMin 4 (SimpleGraph.pathGraph 4).romanDominationNumber :=
  ⟨.of_iso_pathGraph (by norm_num) .refl, them2_pathGraph (by norm_num)⟩

/-- Witness on $P_5$: `IsPaperReducibleTree (pathGraph 5)` and
$ABC(P_5) = f_{\min}(5, \Gamma_R(P_5))$. -/
theorem witness_pathGraph_five : IsPaperReducibleTree (SimpleGraph.pathGraph 5) ∧
    (SimpleGraph.pathGraph 5).abcIndex = fMin 5 (SimpleGraph.pathGraph 5).romanDominationNumber :=
  ⟨.of_iso_pathGraph (by norm_num) .refl, them2_pathGraph (by norm_num)⟩

/-- Witness on $S_4$: `IsPaperReducibleTree (starGraph (0 : Fin 4))`,
$f_{\min}(4, \Gamma_R(S_4)) < ABC(S_4)$, and $ABC(S_4) = f_{\max}(4, \Gamma_R(S_4))$. -/
theorem witness_starGraph_fin_four : IsPaperReducibleTree (SimpleGraph.starGraph (0 : Fin 4)) ∧
    fMin 4 (SimpleGraph.starGraph (0 : Fin 4)).romanDominationNumber <
      (SimpleGraph.starGraph (0 : Fin 4)).abcIndex ∧
    (SimpleGraph.starGraph (0 : Fin 4)).abcIndex =
      fMax 4 (SimpleGraph.starGraph (0 : Fin 4)).romanDominationNumber :=
  ⟨IsPaperReducibleTree.of_iso_starGraph (by norm_num) (0 : Fin 4) rfl,
    them2_starGraph_strict (0 : Fin 4) (by norm_num),
    (them5 (SimpleGraph.isTree_starGraph (0 : Fin 4)) (by norm_num)).mpr ⟨0, rfl⟩⟩

end Papers.arxiv_2411_11850
