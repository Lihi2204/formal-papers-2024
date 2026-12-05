module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import Papers.arxiv_2404_09720.Defs
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SetFamily.SunflowerShift
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifting Properties, Stopping Criteria, and Clique Bounds (*arXiv:2404.09720*, Section 2)

This module formalizes Lemma 2.1, Proposition 2.2, and Lemma 2.3 of Mingyang Guo and
Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`,
*J. Graph Theory* 2026): elementary shift monotonicity (`shift_prop`), stopping criteria
(`shift_stop_one`, `shift_stop_two`), and large cliques in left-compressed families
(`large_clique_of_isLeftCompressed`).
-/

public section

open Finset

namespace Papers.arxiv_2404_09720


section ShiftStopping

/-- **Lemma 2.1 (`shift-prop`)**: elementary `(x, y)`-coordinate shifting preserves cardinality
and `k`-uniformity and never increases the matching number `setMatchingNum`. -/
theorem shift_prop {α : Type*} [DecidableEq α] (x y : α) (ℱ : Finset (Finset α)) :
    #(coordShift x y ℱ) = #ℱ ∧
      (∀ {k : ℕ}, (ℱ : Set (Finset α)).Sized k →
        (coordShift x y ℱ : Set (Finset α)).Sized k) ∧
      setMatchingNum (coordShift x y ℱ) ≤ setMatchingNum ℱ :=
  ⟨card_coordShift x y ℱ, fun hsz ↦ hsz.coordShift, setMatchingNum_coordShift_le x y ℱ⟩

private lemma exists_mem_movable_of_coordShift_ne {α : Type*} [DecidableEq α] {x y : α}
    {ℱ : Finset (Finset α)} (hne : coordShift x y ℱ ≠ ℱ) :
    ∃ A ∈ ℱ, x ∉ A ∧ y ∈ A ∧ insert x (A.erase y) ∉ ℱ := by
  by_contra hall
  push Not at hall
  apply hne
  ext B
  rw [mem_coordShift]
  refine ⟨?_, fun hB ↦ Or.inl ⟨hB, hall B hB⟩⟩
  rintro (⟨hB, _⟩ | ⟨hBnot, hxB, hyB, hins⟩)
  · exact hB
  · have hxy : x ≠ y := fun h ↦ hyB (h ▸ hxB)
    have hxA : x ∉ insert y (B.erase x) := fun hm ↦
      (mem_insert.mp hm).elim hxy (notMem_erase x B)
    have hback := hall (insert y (B.erase x)) hins hxA (mem_insert_self y (B.erase x))
    rw [erase_insert (mt mem_of_mem_erase hyB), insert_erase hxB] at hback
    exact (hBnot hback).elim

/-- **Proposition 2.2(i) (`shift-stop`)**: for `x ≠ y`, if `#(linkOne ℱ y) ≤ #(linkOne ℱ x)` and
`coordShift x y ℱ ≠ ℱ`, then `degreeSqSum` strictly increases (`IsMeaningfulShift x y ℱ`). -/
theorem shift_stop_one {n : ℕ} {x y : Fin n} {ℱ : Finset (Finset (Fin n))} (hxy : x ≠ y)
    (hdeg : #(linkOne ℱ y) ≤ #(linkOne ℱ x)) (hne : coordShift x y ℱ ≠ ℱ) :
    IsMeaningfulShift x y ℱ := by
  obtain ⟨A, hAℱ, hxA, hyA, hnot⟩ := exists_mem_movable_of_coordShift_ne hne
  let ℱ' := coordShift x y ℱ
  have hBmem : A.erase y ∈ linkOne ℱ' x := by
    rw [linkOne_coordShift_left hxy, mem_union]
    exact Or.inr (mem_linkOneAvoid.mpr ⟨notMem_erase y A,
      fun h ↦ hxA (mem_of_mem_erase h), hxy.symm, (insert_erase hyA).symm ▸ hAℱ⟩)
  have hBnot : A.erase y ∉ linkOne ℱ x := by
    rw [mem_linkOne]; exact fun ⟨_, h⟩ ↦ hnot h
  have hsub : linkOne ℱ x ⊂ linkOne ℱ' x := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun B hB ↦ (linkOne_coordShift_left hxy ℱ).symm ▸ mem_union_left _ hB,
      fun heq ↦ hBnot (heq ▸ hBmem)⟩
  have ha_lt : #(linkOne ℱ x) < #(linkOne ℱ' x) := card_lt_card hsub
  have hsum_deg : #(linkOne ℱ' x) + #(linkOne ℱ' y) = #(linkOne ℱ x) + #(linkOne ℱ y) :=
    card_linkOne_coordShift_add hxy ℱ
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt ha_lt
  have hb_eq : #(linkOne ℱ y) = #(linkOne ℱ' y) + (d + 1) := by omega
  have hpair_lt : #(linkOne ℱ x) ^ 2 + #(linkOne ℱ y) ^ 2 <
      #(linkOne ℱ' x) ^ 2 + #(linkOne ℱ' y) ^ 2 := by
    rw [hd, hb_eq]
    nlinarith only [hdeg, hd, hb_eq]
  let R : Finset (Fin n) := (univ.erase x).erase y
  have hy_mem : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
  have hsum_f : ∑ i : Fin n, #(linkOne ℱ i) ^ 2 =
      #(linkOne ℱ x) ^ 2 + (#(linkOne ℱ y) ^ 2 + ∑ i ∈ R, #(linkOne ℱ i) ^ 2) := by
    rw [← add_sum_erase (univ : Finset (Fin n)) (fun i ↦ #(linkOne ℱ i) ^ 2) (mem_univ x),
      ← add_sum_erase (univ.erase x) (fun i ↦ #(linkOne ℱ i) ^ 2) hy_mem]
  have hsum_f' : ∑ i : Fin n, #(linkOne ℱ' i) ^ 2 =
      #(linkOne ℱ' x) ^ 2 + (#(linkOne ℱ' y) ^ 2 + ∑ i ∈ R, #(linkOne ℱ' i) ^ 2) := by
    rw [← add_sum_erase (univ : Finset (Fin n)) (fun i ↦ #(linkOne ℱ' i) ^ 2) (mem_univ x),
      ← add_sum_erase (univ.erase x) (fun i ↦ #(linkOne ℱ' i) ^ 2) hy_mem]
  have hrest : ∑ i ∈ R, #(linkOne ℱ' i) ^ 2 = ∑ i ∈ R, #(linkOne ℱ i) ^ 2 := by
    refine sum_congr rfl fun i hi ↦ ?_
    have ⟨hiy, hix_mem⟩ := mem_erase.mp hi
    have hix := (mem_erase.mp hix_mem).1
    rw [show ℱ' = coordShift x y ℱ from rfl, linkOne_coordShift_of_ne hix hiy ℱ, card_coordShift]
  rw [isMeaningfulShift_iff, degreeSqSum_def, degreeSqSum_def, hsum_f, hsum_f', hrest]
  omega

/-- **Proposition 2.2(ii) (`shift-stop`)**: if `ℱ` is `k`-uniform with no isolated vertex and
`coordShift x y ℱ` has an isolated vertex, then `x ≠ y`, `linkOne (coordShift x y ℱ) y = ∅`,
`linkTwo ℱ x y = ∅`, and
`#(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x) ≤ (n - 2).choose (k - 1)`. -/
theorem shift_stop_two {n k : ℕ} {x y : Fin n} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hnon : HasNoIsolatedVertex ℱ)
    (hiso : ¬ HasNoIsolatedVertex (coordShift x y ℱ)) :
    x ≠ y ∧ linkOne (coordShift x y ℱ) y = ∅ ∧ linkTwo ℱ x y = ∅ ∧
      #(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x) ≤ (n - 2).choose (k - 1) := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [coordShift_self] at hiso
    exact hiso hnon
  rw [hasNoIsolatedVertex_iff_forall_linkOne_nonempty] at hnon hiso
  push Not at hiso
  obtain ⟨z, hz⟩ := hiso
  have hzy : z = y := by
    by_contra hzne_y
    by_cases hzx : z = x
    · rw [hzx] at hz
      have hne : (linkOne (coordShift x y ℱ) x).Nonempty :=
        (hnon x).mono ((linkOne_coordShift_left hxy ℱ).symm ▸ subset_union_left)
      exact hne.ne_empty hz
    · have hcard : #(linkOne (coordShift x y ℱ) z) = #(linkOne ℱ z) := by
        rw [linkOne_coordShift_of_ne hzx hzne_y, card_coordShift]
      have hpos : 0 < #(linkOne ℱ z) := card_pos.mpr (hnon z)
      rw [hz, card_empty] at hcard
      omega
  rw [hzy] at hz
  have hright := (linkOne_coordShift_right hxy ℱ).symm.trans hz
  obtain ⟨hleft_emp, hinter_emp⟩ := union_eq_empty.mp hright
  have hlink2 : linkTwo ℱ x y = ∅ := by
    by_contra hne
    obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.mpr hne
    have hm : insert x A ∈ (linkTwo ℱ x y).image (insert x) := mem_image_of_mem _ hA
    rw [hleft_emp] at hm
    exact notMem_empty _ hm
  have hdisj : Disjoint (linkOneAvoid ℱ x y) (linkOneAvoid ℱ y x) :=
    disjoint_iff_inter_eq_empty.mpr hinter_emp
  let R : Finset (Fin n) := (univ.erase x).erase y
  have hR_card : #R = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩),
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    omega
  have hsub_xy : linkOneAvoid ℱ x y ⊆ R.powersetCard (k - 1) := fun A hA ↦ by
    obtain ⟨hxA, hyA, _, hins⟩ := mem_linkOneAvoid.mp hA
    have hk_eq : #(insert x A) = k := hsz hins
    rw [card_insert_of_notMem hxA] at hk_eq
    refine mem_powersetCard.mpr ⟨fun w hw ↦ ?_, by omega⟩
    exact mem_erase.mpr ⟨fun h ↦ hyA (h ▸ hw), mem_erase.mpr ⟨fun h ↦ hxA (h ▸ hw), mem_univ w⟩⟩
  have hsub_yx : linkOneAvoid ℱ y x ⊆ R.powersetCard (k - 1) := fun A hA ↦ by
    obtain ⟨hyA, hxA, _, hins⟩ := mem_linkOneAvoid.mp hA
    have hk_eq : #(insert y A) = k := hsz hins
    rw [card_insert_of_notMem hyA] at hk_eq
    refine mem_powersetCard.mpr ⟨fun w hw ↦ ?_, by omega⟩
    exact mem_erase.mpr ⟨fun h ↦ hyA (h ▸ hw), mem_erase.mpr ⟨fun h ↦ hxA (h ▸ hw), mem_univ w⟩⟩
  have hbound : #(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x) ≤ (n - 2).choose (k - 1) := by
    calc #(linkOneAvoid ℱ x y) + #(linkOneAvoid ℱ y x)
        = #(linkOneAvoid ℱ x y ∪ linkOneAvoid ℱ y x) := (card_union_of_disjoint hdisj).symm
      _ ≤ #(R.powersetCard (k - 1)) := card_le_card (union_subset hsub_xy hsub_yx)
      _ = (n - 2).choose (k - 1) := by rw [card_powersetCard, hR_card]
  exact ⟨hxy, hz, hlink2, hbound⟩

end ShiftStopping

/-! ### 2. Large clique in left-compressed families (Lemma 2.3) -/

section LargeClique

private lemma choose_add_sum_Ico_eq {k a b : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) :
    a.choose k + ∑ j ∈ Finset.Ico a b, j.choose (k - 1) = b.choose k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hch : (m + 1).choose k = m.choose k + m.choose (k - 1) := by
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      calc (m + 1).choose k = (m + 1).choose ((k - 1) + 1) := by rw [hk_eq]
        _ = m.choose (k - 1) + m.choose ((k - 1) + 1) := Nat.choose_succ_succ m (k - 1)
        _ = m.choose k + m.choose (k - 1) := by rw [hk_eq, add_comm]
    rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ih, hch]

private lemma choose_sub_choose_le_mul_choose {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    b.choose k - a.choose k ≤ (b - a) * (b - 1).choose (k - 1) := by
  by_cases hab : a ≤ b
  · have hsum := choose_add_sum_Ico_eq hk hab
    have hle : ∑ j ∈ Finset.Ico a b, j.choose (k - 1) ≤ (b - a) * (b - 1).choose (k - 1) := by
      calc ∑ j ∈ Finset.Ico a b, j.choose (k - 1)
          ≤ ∑ _j ∈ Finset.Ico a b, (b - 1).choose (k - 1) := by
            refine sum_le_sum fun j hj ↦ Nat.choose_le_choose (k - 1) ?_
            have := (Finset.mem_Ico.mp hj).2; omega
        _ = (b - a) * (b - 1).choose (k - 1) := by simp [Nat.card_Ico]
    omega
  · have hle : b.choose k ≤ a.choose k := Nat.choose_le_choose k (by omega)
    omega

private lemma choose_real_le_pow_div_factorial (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := by
  have hnat : r.factorial * m.choose r ≤ m ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have hreal : (r.factorial : ℝ) * (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hnat
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  exact (le_div_iff₀ hfac).mpr (by linarith only [hreal])

private lemma pow_div_factorial_le_choose_real {m r : ℕ} (hm : r ≤ m) :
    ((m : ℝ) - r) ^ r / (r.factorial : ℝ) ≤ (m.choose r : ℝ) := by
  have hnat : (m - r) ^ r ≤ r.factorial * m.choose r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hle : ∀ i ∈ Finset.range r, m - r ≤ m - i := fun i hi ↦ by
      have := Finset.mem_range.mp hi; omega
    calc (m - r) ^ r = ∏ _i ∈ Finset.range r, (m - r) := by simp
      _ ≤ ∏ i ∈ Finset.range r, (m - i) := Finset.prod_le_prod (f := fun _ ↦ m - r) hle
  have hreal : ((m - r : ℕ) : ℝ) ^ r ≤ (r.factorial : ℝ) * (m.choose r : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hm] at hreal
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  exact (div_le_iff₀ hfac).mpr (by linarith only [hreal])

private lemma two_pow_pred_le_two_mul_factorial_pred {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) ≤ 2 * (k - 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : m - 1 + 1 = m := by omega
    rw [Nat.add_sub_cancel]
    calc 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [← hm1, pow_succ']
      _ ≤ 2 * (2 * (m - 1).factorial) := Nat.mul_le_mul_left 2 ih
      _ ≤ m * (2 * (m - 1).factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * m.factorial := by
          conv_rhs => rw [← hm1, Nat.factorial_succ, hm1]
          ring

/-- **Lemma 2.3 (`large-clique`)**: a sufficiently large left-compressed `k`-uniform family on `n`
vertices (`n ≈ ks`) with at least `(ks + k - 2).choose k - 3η(ks)^k` edges contains a `k`-clique
of order at least `(1 - ε)ks`. -/
theorem large_clique_of_isLeftCompressed {k : ℕ} {ε : ℝ} (hk : 3 ≤ k) (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (k : ℝ)) :
    ∃ s₀ : ℕ, ∀ (η : ℝ), 0 < η → η < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) →
      ∀ (n s : ℕ), s₀ < s → (1 - η) * (k * s : ℝ) ≤ n →
        (n : ℝ) ≤ (1 + η) * (k * s : ℝ) + k - 2 →
        ∀ (ℱ : Finset (Finset (Fin n))), (ℱ : Set (Finset (Fin n))).Sized k →
          ((k * s + k - 2).choose k : ℝ) - 3 * η * ((k * s : ℝ) ^ k) < #ℱ →
          IsShiftedOn (univ : Finset (Fin n)) ℱ →
          (1 - ε) * (k * s : ℝ) ≤ setCliqueNum k ℱ := by
  refine ⟨max 2 (Nat.ceil (2 * ((k : ℝ) + 1) / (ε * (k : ℝ)))),
    fun η hη_pos hη_lt n s hs hlow hup ℱ hsz hcard hsh ↦ ?_⟩
  by_contra hlt_cl
  push Not at hlt_cl
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs2 : 2 ≤ s := (le_max_left 2 _).trans hs.le
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hks_pos : (0 : ℝ) < (k : ℝ) * (s : ℝ) := by positivity
  have hε_lt_third : ε < 1 / 3 := hε_lt.trans_le (one_div_le_one_div_of_le (by norm_num) hk_real)
  have hfac_ge : (6 : ℝ) ≤ (k.factorial : ℝ) := by
    have : 6 ≤ k.factorial := by
      calc 6 = Nat.factorial 3 := by decide
        _ ≤ k.factorial := Nat.factorial_le hk
    exact_mod_cast this
  have hpow3_ge : (243 : ℝ) ≤ (3 : ℝ) ^ (k + 2) := by
    have : (243 : ℕ) ≤ 3 ^ (k + 2) := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hεk_lt : ε ^ k < ε := by
    calc ε ^ k = ε ^ 1 * ε ^ (k - 1) := by
          have hk1 : k = 1 + (k - 1) := by omega
          conv_lhs => rw [hk1, pow_add]
      _ < ε ^ 1 * 1 := by
          gcongr
          exact pow_lt_one₀ hε_pos.le (by linarith only [hε_lt_third]) (by omega)
      _ = ε := by ring
  have hη_lt_ε : η < ε / 6 := by
    have hden : (1458 : ℝ) ≤ (3 : ℝ) ^ (k + 2) * (k.factorial : ℝ) := by
      nlinarith only [hpow3_ge, hfac_ge]
    calc η < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) := hη_lt
      _ ≤ ε ^ k / 1458 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ < ε / 1458 := by gcongr
      _ < ε / 6 := by linarith only [hε_pos]
  have hη_lt_half : η < 1 / 2 := by linarith only [hη_lt_ε, hε_lt_third]
  have hs_ceil : 2 * ((k : ℝ) + 1) / (ε * (k : ℝ)) < (s : ℝ) := by
    have h1 : Nat.ceil (2 * ((k : ℝ) + 1) / (ε * (k : ℝ))) < s :=
      lt_of_le_of_lt (le_max_right _ _) hs
    have h2 : (Nat.ceil (2 * ((k : ℝ) + 1) / (ε * (k : ℝ))) : ℝ) < (s : ℝ) := by exact_mod_cast h1
    exact lt_of_le_of_lt (Nat.le_ceil _) h2
  have hεks_large : (k : ℝ) + 1 < (ε / 2) * ((k : ℝ) * (s : ℝ)) := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < ε * (k : ℝ))).mp hs_ceil
    nlinarith only [hmul]
  let m : ℕ := Nat.ceil ((1 - ε) * ((k : ℝ) * (s : ℝ)))
  have hm_lt_add : (m : ℝ) < (1 - ε) * ((k : ℝ) * (s : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by nlinarith only [hε_lt_third, hks_pos])
  have hm_lt_n : (m : ℝ) + (k : ℝ) < (n : ℝ) - (1 / 3) * ε * ((k : ℝ) * (s : ℝ)) := by
    have h2 : η * ((k : ℝ) * (s : ℝ)) ≤ (ε / 6) * ((k : ℝ) * (s : ℝ)) := by gcongr
    nlinarith only [hlow, hm_lt_add, hεks_large, h2]
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hm_lt_n, hk_real, hε_pos, hks_pos]
    exact_mod_cast this
  have hcl_lt_m : setCliqueNum k ℱ < m := Nat.lt_ceil.mpr hlt_cl
  let S : Finset (Fin n) := univ \ finInitialSegment n m
  have hS_card : #S = n - m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le hm_le_n]
  have hS_empty : induceSubfamily ℱ S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro F hF
    obtain ⟨hFℱ, hFS⟩ := mem_induceSubfamily.mp hF
    have hcl_U : IsSetClique k ℱ (finInitialSegment n m) := by
      rw [isSetClique_iff]
      intro A hAU hAk
      have hcoord : IsCoordLe A F := by
        rw [isCoordLe_iff_orderEmbOfFin hAk (hsz hFℱ)]
        intro r
        have hAr := mem_finInitialSegment.mp (hAU (orderEmbOfFin_mem A hAk r))
        have hFr_not : orderEmbOfFin F (hsz hFℱ) r ∉ finInitialSegment n m :=
          (mem_sdiff.mp (hFS (orderEmbOfFin_mem F (hsz hFℱ) r))).2
        rw [mem_finInitialSegment, not_lt] at hFr_not
        exact Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le hAr hFr_not))
      exact (isCoordShifted_iff_isLeftCompressed.mpr (isShiftedOn_univ_iff.mp hsh)) hFℱ hcoord
    have hle_cl := card_le_setCliqueNum_of_isSetClique hcl_U
    rw [card_finInitialSegment_of_le hm_le_n] at hle_cl
    omega
  have hℱ_le : #ℱ ≤ n.choose k - (#S).choose k := by
    have hsub : ℱ ⊆ (univ : Finset (Fin n)).powersetCard k \ S.powersetCard k := fun F hF ↦ by
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ F, hsz hF⟩, fun hFS ↦ ?_⟩
      have hmem : F ∈ induceSubfamily ℱ S :=
        mem_induceSubfamily.mpr ⟨hF, (mem_powersetCard.mp hFS).1⟩
      rw [hS_empty] at hmem
      exact notMem_empty _ hmem
    calc #ℱ ≤ #((univ : Finset (Fin n)).powersetCard k \ S.powersetCard k) := card_le_card hsub
      _ = #((univ : Finset (Fin n)).powersetCard k) - #(S.powersetCard k) :=
          card_sdiff_of_subset (powersetCard_mono (subset_univ S))
      _ = n.choose k - (#S).choose k := by
          rw [card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  have hS_ge_k : k ≤ #S := by
    have : (k : ℝ) ≤ (#S : ℝ) := by
      rw [hS_card, Nat.cast_sub hm_le_n]
      nlinarith only [hm_lt_n, hε_pos, hks_pos]
    exact_mod_cast this
  have hS_sub_k_ge : (1 / 3 : ℝ) * ε * ((k : ℝ) * (s : ℝ)) ≤ (#S : ℝ) - (k : ℝ) := by
    rw [hS_card, Nat.cast_sub hm_le_n]
    linarith only [hm_lt_n]
  have hS_choose_lb : ε ^ k * ((k : ℝ) * (s : ℝ)) ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) ≤
      ((#S).choose k : ℝ) := by
    have hpow_le : (ε * ((k : ℝ) * (s : ℝ)) / 3) ^ k ≤ ((#S : ℝ) - (k : ℝ)) ^ k := by
      gcongr; linarith only [hS_sub_k_ge]
    calc ε ^ k * ((k : ℝ) * (s : ℝ)) ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ))
        = (ε * ((k : ℝ) * (s : ℝ)) / 3) ^ k / (k.factorial : ℝ) := by
            rw [div_pow, mul_pow, div_div, mul_comm (3 ^ k : ℝ)]
            ring
      _ ≤ ((#S : ℝ) - (k : ℝ)) ^ k / (k.factorial : ℝ) := by gcongr
      _ ≤ ((#S).choose k : ℝ) := pow_div_factorial_le_choose_real hS_ge_k
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 / 2 : ℝ) * ((k : ℝ) * (s : ℝ)) ≤ (1 - η) * ((k : ℝ) * (s : ℝ)) := by
        nlinarith only [hη_lt_half, hks_pos]
      nlinarith only [hlow, h1, hk_real, hs_real]
    exact_mod_cast this
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * (s : ℝ)) := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    have hk_le_ks : (k : ℝ) - 3 ≤ (1 / 2 : ℝ) * ((k : ℝ) * (s : ℝ)) := by
      nlinarith only [hk_real, hs_real]
    have hηks : η * ((k : ℝ) * (s : ℝ)) ≤ (1 / 2 : ℝ) * ((k : ℝ) * (s : ℝ)) := by gcongr
    linarith only [hup, hk_le_ks, hηks]
  have hdiff_choose : (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ) ≤
      (2 ^ (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * η * ((k : ℝ) * (s : ℝ)) ^ k := by
    by_cases hle : n ≤ k * s + k - 2
    · have hc : n.choose k ≤ (k * s + k - 2).choose k := Nat.choose_le_choose k hle
      have h0 : (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ) ≤ 0 := by
        have : (n.choose k : ℝ) ≤ ((k * s + k - 2).choose k : ℝ) := by exact_mod_cast hc
        linarith only [this]
      exact h0.trans (by positivity)
    · have hlt : k * s + k - 2 ≤ n := by omega
      have hnat := choose_sub_choose_le_mul_choose (by omega : 1 ≤ k) (k * s + k - 2) n
      have hreal : (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ) ≤
          ((n - (k * s + k - 2) : ℕ) : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
        have hsub : (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ) =
            ((n.choose k - (k * s + k - 2).choose k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.choose_le_choose k hlt)]
        rw [hsub]
        exact_mod_cast hnat
      have hks2 : 2 ≤ k * s + k := by nlinarith only [hk, hs2]
      have hdiff_n : ((n - (k * s + k - 2) : ℕ) : ℝ) ≤ η * ((k : ℝ) * (s : ℝ)) := by
        rw [Nat.cast_sub hlt, Nat.cast_sub hks2]
        push_cast
        linarith only [hup]
      have hchoose_ub : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k - 1) * ((k : ℝ) * (s : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
        calc (((n - 1).choose (k - 1) : ℕ) : ℝ)
            ≤ ((n - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
              choose_real_le_pow_div_factorial (n - 1) (k - 1)
          _ ≤ (2 * ((k : ℝ) * (s : ℝ))) ^ (k - 1) / ((k - 1).factorial : ℝ) := by gcongr
          _ = (2 : ℝ) ^ (k - 1) * ((k : ℝ) * (s : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
              rw [mul_pow]
      calc (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ)
          ≤ ((n - (k * s + k - 2) : ℕ) : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := hreal
        _ ≤ (η * ((k : ℝ) * (s : ℝ))) *
            ((2 : ℝ) ^ (k - 1) * ((k : ℝ) * (s : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
            gcongr
        _ = (2 ^ (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * η *
            (((k : ℝ) * (s : ℝ)) * ((k : ℝ) * (s : ℝ)) ^ (k - 1)) := by ring
        _ = (2 ^ (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * η * ((k : ℝ) * (s : ℝ)) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have htwo_le : (2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ 2 := by
    have hnat : (2 : ℝ) ^ (k - 1) ≤ 2 * ((k - 1).factorial : ℝ) := by
      exact_mod_cast two_pow_pred_le_two_mul_factorial_pred hk
    have hfac : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_le_iff₀ hfac).mpr (by linarith only [hnat])
  have hℱ_real : (#ℱ : ℝ) ≤ (n.choose k : ℝ) - ((#S).choose k : ℝ) := by
    have hle_c : (#S).choose k ≤ n.choose k := by
      refine Nat.choose_le_choose k ?_
      rw [hS_card]
      exact Nat.sub_le n m
    have := (Nat.cast_le (α := ℝ)).mpr hℱ_le
    rwa [Nat.cast_sub hle_c] at this
  have hks_pow_pos : (0 : ℝ) < ((k : ℝ) * (s : ℝ)) ^ k := pow_pos hks_pos k
  have hcomb : ε ^ k * ((k : ℝ) * (s : ℝ)) ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) <
      (9 * η) * ((k : ℝ) * (s : ℝ)) ^ k := by
    have hterm_le : (2 ^ (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * (η * ((k : ℝ) * (s : ℝ)) ^ k) ≤
        2 * (η * ((k : ℝ) * (s : ℝ)) ^ k) :=
      mul_le_mul_of_nonneg_right htwo_le (by positivity)
    calc ε ^ k * ((k : ℝ) * (s : ℝ)) ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ))
        ≤ ((#S).choose k : ℝ) := hS_choose_lb
      _ < (n.choose k : ℝ) - ((k * s + k - 2).choose k : ℝ) +
          3 * η * ((k : ℝ) * (s : ℝ)) ^ k := by linarith only [hcard, hℱ_real]
      _ ≤ (2 ^ (k - 1) : ℝ) / ((k - 1).factorial : ℝ) * η * ((k : ℝ) * (s : ℝ)) ^ k +
          3 * η * ((k : ℝ) * (s : ℝ)) ^ k := by linarith only [hdiff_choose]
      _ ≤ 2 * η * ((k : ℝ) * (s : ℝ)) ^ k + 3 * η * ((k : ℝ) * (s : ℝ)) ^ k := by
          linarith only [hterm_le]
      _ ≤ (9 * η) * ((k : ℝ) * (s : ℝ)) ^ k := by
          have : 0 ≤ η * ((k : ℝ) * (s : ℝ)) ^ k := by positivity
          linarith only [this]
  have hcontr : ε ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) < 9 * η := by
    have h1 : ε ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) * ((k : ℝ) * (s : ℝ)) ^ k <
        (9 * η) * ((k : ℝ) * (s : ℝ)) ^ k := by
      calc ε ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) * ((k : ℝ) * (s : ℝ)) ^ k
          = ε ^ k * ((k : ℝ) * (s : ℝ)) ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ)) := by ring
        _ < (9 * η) * ((k : ℝ) * (s : ℝ)) ^ k := hcomb
    exact lt_of_mul_lt_mul_right h1 hks_pow_pos.le
  have hη_ge : ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) < η := by
    have : ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) =
        (ε ^ k / ((3 : ℝ) ^ k * (k.factorial : ℝ))) / 9 := by
      rw [pow_add]; norm_num; ring
    linarith only [hcontr, this]
  linarith only [hη_lt, hη_ge]

end LargeClique

end Papers.arxiv_2404_09720
