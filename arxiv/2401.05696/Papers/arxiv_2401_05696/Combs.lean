module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Papers.arxiv_2401_05696.Examples
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Position Polynomials and Unimodality of Comb Graphs

Formalization of Section 4 (`main.tex` lines 424–450, Theorem 4.1 `thm:combs`) of
`arXiv:2401.05696` (*General Position Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus,
and James Tuite) under standard Lean axioms, using `(pathGraph n).coronaK1` on `Fin n ⊕ Fin n`.

## Main declarations

- `Papers.arxiv_2401_05696.isGeneralPositionSet_comb_iff_of_three_le`
- `Papers.arxiv_2401_05696.generalPositionPoly_comb_coeff_decomp`,
  `generalPositionPoly_comb_coeff_of_three_le`, `generalPositionPoly_comb_coeff`,
  `comb_coeff_four_mul_choose_eq`, `generalPositionPoly_comb`
- `Papers.arxiv_2401_05696.combOneIsoTop`, `combTwoIsoPathFour`,
  `generalPositionPoly_comb_one`..`generalPositionPoly_comb_five`
- `Papers.arxiv_2401_05696.comb_coeff_two_le_three_iff`,
  `comb_coeff_diff_identity`, `isUnimodal_comb`

## Source correspondence

- `main.tex` (Section 4, lines 424–450, Theorem 4.1 `thm:combs`):
  `isGeneralPositionSet_comb_iff_of_three_le` (lines 432–434),
  `generalPositionPoly_comb_coeff_decomp` (line 434), `comb_coeff_four_mul_choose_eq` (line 435),
  `comb_coeff_two_le_three_iff` (line 437), `combOneIsoTop` and `combTwoIsoPathFour` (line 439),
  `generalPositionPoly_comb_{three,four,five}` (lines 441–443), `comb_coeff_diff_identity`
  (line 448), `isUnimodal_comb` (lines 426–450).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

/-! ### Metric Helpers and General Position Set Classification on Combs -/

section CombClassification

private lemma comb_path_reachable {n : ℕ} (a b : Fin n) : (pathGraph n).Reachable a b :=
  (isTree_pathGraph.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) a.isLt))).connected a b

private lemma comb_reachable {n : ℕ} (x y : Fin n ⊕ Fin n) :
    ((pathGraph n).coronaK1).Reachable x y := by
  have h0 : 0 < n := by rcases x with a | a <;> exact lt_of_le_of_lt (Nat.zero_le _) a.isLt
  exact (isTree_pathGraph.mpr (Nat.ne_of_gt h0)).connected.coronaK1 x y

private lemma dist_comb_inl_inl {n : ℕ} (a b : Fin n) :
    ((pathGraph n).coronaK1).dist (.inl a) (.inl b) = Nat.dist a.val b.val := by
  rw [dist_coronaK1_inl_inl, dist_pathGraph_eq_natDist]

private lemma dist_comb_inl_inr {n : ℕ} (a b : Fin n) :
    ((pathGraph n).coronaK1).dist (.inl a) (.inr b) = Nat.dist a.val b.val + 1 := by
  rw [dist_coronaK1_inl_inr (comb_path_reachable a b), dist_pathGraph_eq_natDist]

private lemma dist_comb_inr_inl {n : ℕ} (a b : Fin n) :
    ((pathGraph n).coronaK1).dist (.inr a) (.inl b) = Nat.dist a.val b.val + 1 := by
  rw [dist_coronaK1_inr_inl (comb_path_reachable a b), dist_pathGraph_eq_natDist]

private lemma dist_comb_inr_inr_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((pathGraph n).coronaK1).dist (.inr a) (.inr b) = Nat.dist a.val b.val + 2 := by
  rw [dist_coronaK1_inr_inr_of_ne (comb_path_reachable a b) hab, dist_pathGraph_eq_natDist]

private lemma exists_lt_lt_of_three_le_fin {n : ℕ} {L : Finset (Fin n)} (hL : 3 ≤ L.card) :
    ∃ a b c : Fin n, a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a < b ∧ b < c := by
  have h1 : L.Nonempty := Finset.card_pos.mp (by omega)
  let a := L.min' h1; have ha := Finset.min'_mem L h1; let L₁ := L.erase a
  have h2 : L₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  let b := L₁.min' h2; have hb₁ := Finset.min'_mem L₁ h2; have hb := Finset.mem_of_mem_erase hb₁
  obtain ⟨c, hc₂⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem ha]
    omega : 0 < (L₁.erase b).card)
  have hc₁ := Finset.mem_of_mem_erase hc₂
  exact ⟨a, b, c, ha, hb, Finset.mem_of_mem_erase hc₁,
    lt_of_le_of_ne (Finset.min'_le L b hb) (Finset.ne_of_mem_erase hb₁).symm,
    lt_of_le_of_ne (Finset.min'_le L₁ c hc₁) (Finset.ne_of_mem_erase hc₂).symm⟩

private lemma comb_not_gp_of_straddle {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    {i a b : Fin n} (hi : Sum.inl i ∈ S) (ha : Sum.inr a ∈ S) (hb : Sum.inr b ∈ S)
    (h1 : a ≤ i) (h2 : i ≤ b) (hab : a ≠ b) :
    ¬ IsGeneralPositionSet ((pathGraph n).coronaK1) (S : Set (Fin n ⊕ Fin n)) := by
  rw [isGeneralPositionSet_iff_dist]; intro hgp
  refine hgp ha hb hi (by simp [hab]) (by simp) (by simp) ⟨comb_reachable _ _, ?_⟩
  rw [dist_comb_inr_inl, dist_comb_inl_inr, dist_comb_inr_inr_of_ne hab]
  have h1' : a.val ≤ i.val := h1; have h2' : i.val ≤ b.val := h2; simp only [Nat.dist]; omega

private lemma comb_not_collinear_all_inr {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((pathGraph n).coronaK1).dist (.inr a) (.inr c) +
      ((pathGraph n).coronaK1).dist (.inr c) (.inr b) ≠
      ((pathGraph n).coronaK1).dist (.inr a) (.inr b) := by
  rw [dist_comb_inr_inr_of_ne hac, dist_comb_inr_inr_of_ne hbc.symm, dist_comb_inr_inr_of_ne hab]
  simp only [Nat.dist]; omega

private lemma comb_not_collinear_one_inl {n : ℕ} {i a b : Fin n} (hab : a ≠ b)
    (hside : (a < i ∧ b < i) ∨ (i < a ∧ i < b)) {x y z : Fin n ⊕ Fin n}
    (hx : x ∈ ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset _))
    (hy : y ∈ ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset _))
    (hz : z ∈ ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset _))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((pathGraph n).coronaK1).dist x z + ((pathGraph n).coronaK1).dist z y ≠
      ((pathGraph n).coronaK1).dist x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    (have ha' := Fin.lt_def.mp ha; have hb' := Fin.lt_def.mp hb
     rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> (try exact absurd rfl hxy) <;>
      (try exact absurd rfl hxz) <;> (try exact absurd rfl hyz) <;>
      · simp [dist_comb_inl_inr, dist_comb_inr_inl, dist_comb_inr_inr_of_ne, hab, hab.symm,
          Nat.dist]; omega)

private lemma comb_not_collinear_two_inl {n : ℕ} {i j c : Fin n} (hij : i < j)
    (hic : i < c) (hcj : c < j) {x y z : Fin n ⊕ Fin n}
    (hx : x ∈ ({Sum.inl i, Sum.inl j, Sum.inr c} : Finset _))
    (hy : y ∈ ({Sum.inl i, Sum.inl j, Sum.inr c} : Finset _))
    (hz : z ∈ ({Sum.inl i, Sum.inl j, Sum.inr c} : Finset _))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((pathGraph n).coronaK1).dist x z + ((pathGraph n).coronaK1).dist z y ≠
      ((pathGraph n).coronaK1).dist x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  have hic' : i.val < c.val := hic; have hcj' : c.val < j.val := hcj
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> (try exact absurd rfl hxy) <;>
    (try exact absurd rfl hxz) <;> (try exact absurd rfl hyz) <;>
    · simp only [dist_comb_inl_inl, dist_comb_inl_inr, dist_comb_inr_inl, Nat.dist]; omega

/-- Classification of general position sets of cardinality at least `3` in the comb graph
`(pathGraph n).coronaK1`. -/
theorem isGeneralPositionSet_comb_iff_of_three_le {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (hcard : 3 ≤ S.card) :
    IsGeneralPositionSet ((pathGraph n).coronaK1) (S : Set (Fin n ⊕ Fin n)) ↔
      (∀ i : Fin n, Sum.inl i ∉ S) ∨
      (∃ i : Fin n, Sum.inl i ∈ S ∧ (∀ i' : Fin n, Sum.inl i' ∈ S → i' = i) ∧
        ((∀ l : Fin n, Sum.inr l ∈ S → l < i) ∨
          (∀ l : Fin n, Sum.inr l ∈ S → i < l))) ∨
      (∃ i j : Fin n, i < j ∧ Sum.inl i ∈ S ∧ Sum.inl j ∈ S ∧
        (∀ i' : Fin n, Sum.inl i' ∈ S → i' = i ∨ i' = j) ∧
        (∀ l : Fin n, Sum.inr l ∈ S → i < l ∧ l < j)) := by
  constructor
  · intro hgp
    let L : Finset (Fin n) := Finset.univ.filter (fun i ↦ Sum.inl i ∈ S)
    have hL_le : L.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_lt_lt_of_three_le_fin hgt
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      refine (isGeneralPositionSet_iff_dist).mp hgp ha hc hb
        (Sum.inl_injective.ne (ne_of_lt (hab.trans hbc)))
        (Sum.inl_injective.ne (ne_of_lt hab)) (Sum.inl_injective.ne (ne_of_gt hbc))
        ⟨comb_reachable _ _, ?_⟩
      rw [dist_comb_inl_inl, dist_comb_inl_inl, dist_comb_inl_inl]
      have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc
      simp only [Nat.dist]; omega
    rcases (by omega : L.card = 0 ∨ L.card = 1 ∨ L.card = 2) with h0 | h1 | h2
    · left; intro i hi; have hmem : i ∈ L := by simp [L, hi]
      rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
    · right; left; obtain ⟨i, hiL⟩ := Finset.card_eq_one.mp h1
      have hiS : Sum.inl i ∈ S := by
        have hm : i ∈ L := hiL ▸ Finset.mem_singleton_self i; simpa [L] using hm
      have huniq : ∀ i' : Fin n, Sum.inl i' ∈ S → i' = i := fun i' hi' ↦
        Finset.mem_singleton.mp (hiL ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
      have hi_not_inr : Sum.inr i ∉ S := fun hir ↦ by
        obtain ⟨z, hzS, hz_not⟩ := Finset.not_subset.mp (fun h ↦ by
          have := (Finset.card_le_card h).trans (Finset.card_pair (by simp)).le; omega :
            ¬ S ⊆ ({Sum.inl i, Sum.inr i} : Finset _))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
        rcases z with k | l
        · exact hz_not.1 (by simp [huniq k hzS])
        · have hli : l ≠ i := fun h ↦ hz_not.2 (by simp [h])
          rcases lt_or_gt_of_ne hli with hlt | hlt
          · exact comb_not_gp_of_straddle hiS hzS hir (le_of_lt hlt) le_rfl hli hgp
          · exact comb_not_gp_of_straddle hiS hir hzS le_rfl (le_of_lt hlt) hli.symm hgp
      refine ⟨i, hiS, huniq, ?_⟩
      by_contra hneither; push Not at hneither
      obtain ⟨⟨l₁, hl₁S, hl₁ge⟩, ⟨l₂, hl₂S, hl₂le⟩⟩ := hneither
      have hl₁gt : i < l₁ := lt_of_le_of_ne hl₁ge (fun h ↦ hi_not_inr (h ▸ hl₁S))
      have hl₂lt : l₂ < i := lt_of_le_of_ne hl₂le (fun h ↦ hi_not_inr (h.symm ▸ hl₂S))
      exact comb_not_gp_of_straddle hiS hl₂S hl₁S (le_of_lt hl₂lt)
        (le_of_lt hl₁gt) (ne_of_lt (hl₂lt.trans hl₁gt)) hgp
    · right; right; obtain ⟨a, b, hab, hLab⟩ := Finset.card_eq_two.mp h2
      have haS : Sum.inl a ∈ S := by
        simpa [L] using (hLab ▸ Finset.mem_insert_self a {b} : a ∈ L)
      have hbS : Sum.inl b ∈ S := by
        simpa [L] using (hLab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b) : b ∈ L)
      have huniq : ∀ i' : Fin n, Sum.inl i' ∈ S → i' = a ∨ i' = b := fun i' hi' ↦ by
        have hm : i' ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
        rw [hLab] at hm; simpa using hm
      have hbetween : ∀ x y : Fin n, x < y → Sum.inl x ∈ S → Sum.inl y ∈ S →
          ∀ l : Fin n, Sum.inr l ∈ S → x < l ∧ l < y := fun x y hxy hxS hyS l hlS ↦ by
        have hgp' := (isGeneralPositionSet_iff_dist).mp hgp
        refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
        · push Not at hle; refine hgp' hlS hyS hxS (by simp) (by simp)
            (Sum.inl_injective.ne (ne_of_gt hxy)) ⟨comb_reachable _ _, ?_⟩
          rw [dist_comb_inr_inl, dist_comb_inl_inl, dist_comb_inr_inl]
          have h1' : l.val ≤ x.val := hle; have h2' : x.val < y.val := hxy
          simp only [Nat.dist]; omega
        · push Not at hle; refine hgp' hxS hlS hyS (by simp)
            (Sum.inl_injective.ne (ne_of_lt hxy)) (by simp) ⟨comb_reachable _ _, ?_⟩
          rw [dist_comb_inl_inl, dist_comb_inl_inr, dist_comb_inl_inr]
          have h1' : x.val < y.val := hxy; have h2' : y.val ≤ l.val := hle
          simp only [Nat.dist]; omega
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, haS, hbS, huniq, hbetween a b hlt haS hbS⟩
      · exact ⟨b, a, hlt, hbS, haS, fun i' hi' ↦ (huniq i' hi').symm, hbetween b a hlt hbS haS⟩
  · intro hcond; rw [isGeneralPositionSet_iff_dist]
    rcases hcond with h0 | ⟨i, _, huniq, hside⟩ | ⟨i, j, hij, _, _, huniq, hbtw⟩
    · rintro (a | a) (b | b) (c | c) hu hv hw huv huw hvw ⟨_, hd⟩
      all_goals try exact absurd hu (h0 _)
      all_goals try exact absurd hv (h0 _)
      all_goals try exact absurd hw (h0 _)
      exact comb_not_collinear_all_inr (fun h ↦ huv (congrArg Sum.inr h))
        (fun h ↦ huw (congrArg Sum.inr h)) (fun h ↦ hvw (congrArg Sum.inr h)) hd
    · rintro (a | a) (b | b) (c | c) hu hv hw huv huw hvw ⟨_, hd⟩ <;>
        first
        | exact huv (congrArg Sum.inl ((huniq _ hu).trans (huniq _ hv).symm))
        | exact huw (congrArg Sum.inl ((huniq _ hu).trans (huniq _ hw).symm))
        | exact hvw (congrArg Sum.inl ((huniq _ hv).trans (huniq _ hw).symm))
        | (obtain rfl := huniq _ hu; exact comb_not_collinear_one_inl
             (fun h ↦ hvw (congrArg Sum.inr h))
             (hside.imp (fun hl ↦ ⟨hl b hv, hl c hw⟩) (fun hr ↦ ⟨hr b hv, hr c hw⟩))
             (by simp) (by simp) (by simp) huv huw hvw hd)
        | (obtain rfl := huniq _ hv; exact comb_not_collinear_one_inl
             (fun h ↦ huw (congrArg Sum.inr h))
             (hside.imp (fun hl ↦ ⟨hl a hu, hl c hw⟩) (fun hr ↦ ⟨hr a hu, hr c hw⟩))
             (by simp) (by simp) (by simp) huv huw hvw hd)
        | (obtain rfl := huniq _ hw; exact comb_not_collinear_one_inl
             (fun h ↦ huv (congrArg Sum.inr h))
             (hside.imp (fun hl ↦ ⟨hl a hu, hl b hv⟩) (fun hr ↦ ⟨hr a hu, hr b hv⟩))
             (by simp) (by simp) (by simp) huv huw hvw hd)
        | exact comb_not_collinear_all_inr (fun h ↦ huv (congrArg Sum.inr h))
            (fun h ↦ huw (congrArg Sum.inr h)) (fun h ↦ hvw (congrArg Sum.inr h)) hd
    · rintro (a | a) (b | b) (c | c) hu hv hw huv huw hvw ⟨_, hd⟩
      · rcases huniq a hu with rfl | rfl <;> rcases huniq b hv with rfl | rfl <;>
          rcases huniq c hw with rfl | rfl <;> simp at huv huw hvw
      · exact comb_not_collinear_two_inl hij (hbtw c hw).1 (hbtw c hw).2
          (by rcases huniq a hu with rfl | rfl <;> simp)
          (by rcases huniq b hv with rfl | rfl <;> simp) (by simp) huv huw hvw hd
      · exact comb_not_collinear_two_inl hij (hbtw b hv).1 (hbtw b hv).2
          (by rcases huniq a hu with rfl | rfl <;> simp)
          (by simp) (by rcases huniq c hw with rfl | rfl <;> simp) huv huw hvw hd
      · exact comb_not_collinear_one_inl (fun h ↦ hvw (congrArg Sum.inr h))
          ((huniq a hu).elim (fun h ↦ Or.inr ⟨h ▸ (hbtw b hv).1, h ▸ (hbtw c hw).1⟩)
            (fun h ↦ Or.inl ⟨h ▸ (hbtw b hv).2, h ▸ (hbtw c hw).2⟩))
          (by simp) (by simp) (by simp) huv huw hvw hd
      · exact comb_not_collinear_two_inl hij (hbtw a hu).1 (hbtw a hu).2 (by simp)
          (by rcases huniq b hv with rfl | rfl <;> simp)
          (by rcases huniq c hw with rfl | rfl <;> simp) huv huw hvw hd
      · exact comb_not_collinear_one_inl (fun h ↦ huw (congrArg Sum.inr h))
          ((huniq b hv).elim (fun h ↦ Or.inr ⟨h ▸ (hbtw a hu).1, h ▸ (hbtw c hw).1⟩)
            (fun h ↦ Or.inl ⟨h ▸ (hbtw a hu).2, h ▸ (hbtw c hw).2⟩))
          (by simp) (by simp) (by simp) huv huw hvw hd
      · exact comb_not_collinear_one_inl (fun h ↦ huv (congrArg Sum.inr h))
          ((huniq c hw).elim (fun h ↦ Or.inr ⟨h ▸ (hbtw a hu).1, h ▸ (hbtw b hv).1⟩)
            (fun h ↦ Or.inl ⟨h ▸ (hbtw a hu).2, h ▸ (hbtw b hv).2⟩))
          (by simp) (by simp) (by simp) huv huw hvw hd
      · exact comb_not_collinear_all_inr (fun h ↦ huv (congrArg Sum.inr h))
          (fun h ↦ huw (congrArg Sum.inr h)) (fun h ↦ hvw (congrArg Sum.inr h)) hd

end CombClassification

/-! ### Exact Coefficients and Polynomial of Comb Graphs -/

section CombPolynomial

private lemma sum_range_choose_eq (n r : ℕ) :
    ∑ m ∈ Finset.range n, m.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm (n.choose (r + 1)) (n.choose r)]
    exact (Nat.choose_succ_succ n r).symm

private def combInl {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ Sum.inl i ∈ S)

private def combInr {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ Sum.inr l ∈ S)

private def combEmbR (n : ℕ) : Fin n ↪ Fin n ⊕ Fin n := ⟨Sum.inr, Sum.inr_injective⟩

private def combMk1 {n : ℕ} (p : Σ _ : Fin n, Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  insert (Sum.inl p.1) (p.2.map (combEmbR n))

private def combMk2 {n : ℕ} (p : Σ _ : Σ _ : Fin n, Fin n, Finset (Fin n)) :
    Finset (Fin n ⊕ Fin n) :=
  insert (Sum.inl p.1.1) (insert (Sum.inl p.1.2) (p.2.map (combEmbR n)))

private lemma combInl_mk1 {n : ℕ} (i : Fin n) (T : Finset (Fin n)) :
    combInl (combMk1 ⟨i, T⟩) = {i} := by ext a; simp [combInl, combMk1, combEmbR]

private lemma combInr_mk1 {n : ℕ} (i : Fin n) (T : Finset (Fin n)) :
    combInr (combMk1 ⟨i, T⟩) = T := by ext l; simp [combInr, combMk1, combEmbR]

private lemma combInl_mk2 {n : ℕ} (i j : Fin n) (T : Finset (Fin n)) :
    combInl (combMk2 ⟨⟨i, j⟩, T⟩) = {i, j} := by ext a; simp [combInl, combMk2, combEmbR]

private lemma combInr_mk2 {n : ℕ} (i j : Fin n) (T : Finset (Fin n)) :
    combInr (combMk2 ⟨⟨i, j⟩, T⟩) = T := by ext l; simp [combInr, combMk2, combEmbR]

private lemma combMk1_card {n : ℕ} (i : Fin n) (T : Finset (Fin n)) :
    (combMk1 ⟨i, T⟩).card = T.card + 1 := by
  simp only [combMk1]
  rw [Finset.card_insert_of_notMem (by simp [combEmbR]), Finset.card_map]

private lemma combMk2_card {n : ℕ} {i j : Fin n} (hij : i ≠ j) (T : Finset (Fin n)) :
    (combMk2 ⟨⟨i, j⟩, T⟩).card = T.card + 2 := by
  simp only [combMk2]
  rw [Finset.card_insert_of_notMem (by simp [combEmbR, Sum.inl_injective.ne hij]),
    Finset.card_insert_of_notMem (by simp [combEmbR]), Finset.card_map]

private lemma combMk1_inj {n : ℕ} : Function.Injective (combMk1 (n := n)) := by
  rintro ⟨i₁, T₁⟩ ⟨i₂, T₂⟩ heq
  have hi : ({i₁} : Finset (Fin n)) = {i₂} := by simpa [combInl_mk1] using congrArg combInl heq
  have hT : T₁ = T₂ := by simpa [combInr_mk1] using congrArg combInr heq
  obtain rfl : i₁ = i₂ := Finset.singleton_injective hi; subst hT; rfl

/-- Decomposition formula for the `x^k` (`3 ≤ k`) coefficient of `ψ((pathGraph n).coronaK1)`. -/
theorem generalPositionPoly_comb_coeff_decomp {n k : ℕ} (hk : 3 ≤ k) :
    (generalPositionPoly ((pathGraph n).coronaK1)).coeff k =
      ((n.choose k +
        ∑ i : Fin n, (i.val.choose (k - 1) + (n - 1 - i.val).choose (k - 1)) +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (j.val - i.val - 1).choose (k - 2) : ℕ) : ℤ) := by
  classical
  rw [generalPositionPoly_coeff_eq_card_filter]
  let C₀ := ((Finset.univ : Finset (Fin n)).powersetCard k).map
    (Finset.mapEmbedding (combEmbR n)).toEmbedding
  let dom1Lo := (Finset.univ : Finset (Fin n)).sigma fun i ↦ (Finset.Iio i).powersetCard (k - 1)
  let dom1Hi := (Finset.univ : Finset (Fin n)).sigma fun i ↦ (Finset.Ioi i).powersetCard (k - 1)
  let C₁Lo := dom1Lo.image combMk1; let C₁Hi := dom1Hi.image combMk1
  let pairs := (Finset.univ : Finset (Fin n)).sigma fun i ↦ Finset.Ioi i
  let dom2 := pairs.sigma fun p ↦ (Finset.Ioo p.1 p.2).powersetCard (k - 2)
  let C₂ := dom2.image combMk2
  have hC₀_card : C₀.card = n.choose k := by simp [C₀]
  have hC₁Lo_card : C₁Lo.card = ∑ i : Fin n, i.val.choose (k - 1) := by
    rw [Finset.card_image_of_injective _ combMk1_inj]
    simp [dom1Lo, Finset.card_sigma, Fin.card_Iio]
  have hC₁Hi_card : C₁Hi.card = ∑ i : Fin n, (n - 1 - i.val).choose (k - 1) := by
    rw [Finset.card_image_of_injective _ combMk1_inj]
    simp [dom1Hi, Finset.card_sigma, Fin.card_Ioi]
  have hC₁_disj : Disjoint C₁Lo C₁Hi := Finset.disjoint_left.mpr fun S hLo hHi ↦ by
    obtain ⟨⟨i₁, T₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hLo
    obtain ⟨⟨i₂, T₂⟩, h₂, heq⟩ := Finset.mem_image.mp hHi
    simp only [dom1Lo, dom1Hi, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_Iio, Finset.mem_Ioi, true_and] at h₁ h₂
    obtain rfl : i₁ = i₂ := (Sigma.ext_iff.mp (combMk1_inj heq.symm)).1
    obtain rfl : T₁ = T₂ := by simpa [combInr_mk1] using congrArg combInr heq.symm
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
    exact absurd (h₁.1 hl) (lt_asymm (h₂.1 hl))
  have hC₂_card : C₂.card =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (j.val - i.val - 1).choose (k - 2) := by
    rw [Finset.card_image_of_injOn]
    · simp only [dom2, pairs, Finset.card_sigma, Finset.card_powersetCard, Fin.card_Ioo]
      rw [Finset.sum_sigma']
    · rintro ⟨⟨i₁, j₁⟩, T₁⟩ hp₁ ⟨⟨i₂, j₂⟩, T₂⟩ hp₂ heq
      simp only [Finset.mem_coe, dom2, pairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
        Finset.mem_powersetCard, true_and] at hp₁ hp₂
      have h1 : i₁.val < j₁.val := hp₁.1; have h2 : i₂.val < j₂.val := hp₂.1
      have hpair : ({i₁, j₁} : Finset (Fin n)) = {i₂, j₂} := by
        simpa [combInl_mk2] using congrArg combInl heq
      have hm1 : i₁ ∈ ({i₂, j₂} : Finset _) := hpair ▸ Finset.mem_insert_self _ _
      have hm2 : j₁ ∈ ({i₂, j₂} : Finset _) := hpair ▸ by simp
      have hm3 : i₂ ∈ ({i₁, j₁} : Finset _) := hpair.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      obtain rfl : i₁ = i₂ := Fin.ext (by omega)
      obtain rfl : j₁ = j₂ := Fin.ext (by omega)
      obtain rfl : T₁ = T₂ := by simpa [combInr_mk2] using congrArg combInr heq
      rfl
  have hL0 : ∀ S ∈ C₀, (combInl S).card = 0 := fun S hS ↦ by
    simp only [C₀, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hS
    obtain ⟨T, _, rfl⟩ := hS
    rw [show combInl (T.map (combEmbR n)) = ∅ from by ext _; simp [combInl, combEmbR],
      Finset.card_empty]
  have hL1 : ∀ S ∈ C₁Lo ∪ C₁Hi, (combInl S).card = 1 := fun S hS ↦ by
    rcases Finset.mem_union.mp hS with h | h <;>
      · obtain ⟨⟨i, T⟩, _, rfl⟩ := Finset.mem_image.mp h; simp [combInl_mk1]
  have hL2 : ∀ S ∈ C₂, (combInl S).card = 2 := fun S hS ↦ by
    obtain ⟨⟨⟨i, j⟩, T⟩, hp, rfl⟩ := Finset.mem_image.mp hS
    simp only [dom2, pairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    rw [combInl_mk2, Finset.card_pair (ne_of_lt hp.1)]
  have hdisj01 : Disjoint C₀ (C₁Lo ∪ C₁Hi) := Finset.disjoint_left.mpr fun S h0 h1 ↦ by
    have := hL0 S h0; have := hL1 S h1; omega
  have hdisj012 : Disjoint (C₀ ∪ (C₁Lo ∪ C₁Hi)) C₂ := Finset.disjoint_left.mpr fun S h01 h2 ↦ by
    have := hL2 S h2
    rcases Finset.mem_union.mp h01 with h0 | h1 <;> [have := hL0 S h0; have := hL1 S h1] <;> omega
  have hEq : Finset.univ.filter (fun S : Finset (Fin n ⊕ Fin n) ↦
        IsGeneralPositionSet ((pathGraph n).coronaK1) (S : Set _) ∧ S.card = k) =
      C₀ ∪ (C₁Lo ∪ C₁Hi) ∪ C₂ := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hgp, hcard⟩
      rcases (isGeneralPositionSet_comb_iff_of_three_le (by omega : 3 ≤ S.card)).mp hgp with
        h0 | ⟨i, hiS, huniq, hside⟩ | ⟨i, j, hij, hiS, hjS, huniq, hbtw⟩
      · left; left
        have hST : (combInr S).map (combEmbR n) = S := by
          ext x; rcases x with a | b <;> simp [combInr, combEmbR, h0]
        simp only [C₀, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
        exact ⟨combInr S, by rw [← Finset.card_map (combEmbR n), hST, hcard], hST⟩
      · left; right
        have hmk : combMk1 ⟨i, combInr S⟩ = S := by
          ext x; rcases x with a | b
          · simpa [combMk1, combEmbR] using ⟨fun h ↦ h ▸ hiS, huniq a⟩
          · simp [combMk1, combEmbR, combInr]
        have hT : (combInr S).card = k - 1 := by
          have := congrArg Finset.card hmk; rw [combMk1_card] at this; omega
        rcases hside with hl | hr
        · exact Or.inl <| Finset.mem_image.mpr ⟨⟨i, combInr S⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨fun l hlT ↦
              Finset.mem_Iio.mpr (hl l (by simpa [combInr] using hlT)), hT⟩⟩, hmk⟩
        · exact Or.inr <| Finset.mem_image.mpr ⟨⟨i, combInr S⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨fun l hlT ↦
              Finset.mem_Ioi.mpr (hr l (by simpa [combInr] using hlT)), hT⟩⟩, hmk⟩
      · right
        have hmk : combMk2 ⟨⟨i, j⟩, combInr S⟩ = S := by
          ext x; rcases x with a | b
          · simpa [combMk2, combEmbR] using
              ⟨fun h ↦ h.elim (fun h ↦ h ▸ hiS) (fun h ↦ h ▸ hjS), huniq a⟩
          · simp [combMk2, combEmbR, combInr]
        have hT : (combInr S).card = k - 2 := by
          have := congrArg Finset.card hmk; rw [combMk2_card (ne_of_lt hij)] at this; omega
        exact Finset.mem_image.mpr ⟨⟨⟨i, j⟩, combInr S⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hij⟩,
            Finset.mem_powersetCard.mpr ⟨fun l hlT ↦
              Finset.mem_Ioo.mpr (hbtw l (by simpa [combInr] using hlT)), hT⟩⟩, hmk⟩
    · rintro ((h0 | h1) | h2)
      · simp only [C₀, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at h0
        obtain ⟨T, hT, rfl⟩ := h0
        refine ⟨(isGeneralPositionSet_comb_iff_of_three_le (by simp [hT]; omega)).mpr (Or.inl ?_),
          by simp [hT]⟩
        intro i hi; rcases Finset.mem_map.mp hi with ⟨_, _, hc⟩; simp [combEmbR] at hc
      · rcases h1 with hLo | hHi
        · obtain ⟨⟨i, T⟩, hmem, rfl⟩ := Finset.mem_image.mp hLo
          simp only [dom1Lo, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
            Finset.subset_iff, Finset.mem_Iio, true_and] at hmem
          have hc : (combMk1 ⟨i, T⟩).card = k := by rw [combMk1_card, hmem.2]; omega
          exact ⟨(isGeneralPositionSet_comb_iff_of_three_le (by omega)).mpr (Or.inr (Or.inl
            ⟨i, by simp [combMk1], fun _ h ↦ by simpa [combMk1, combEmbR] using h,
              Or.inl fun _ h ↦ hmem.1 (by simpa [combMk1, combEmbR] using h)⟩)), hc⟩
        · obtain ⟨⟨i, T⟩, hmem, rfl⟩ := Finset.mem_image.mp hHi
          simp only [dom1Hi, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
            Finset.subset_iff, Finset.mem_Ioi, true_and] at hmem
          have hc : (combMk1 ⟨i, T⟩).card = k := by rw [combMk1_card, hmem.2]; omega
          exact ⟨(isGeneralPositionSet_comb_iff_of_three_le (by omega)).mpr (Or.inr (Or.inl
            ⟨i, by simp [combMk1], fun _ h ↦ by simpa [combMk1, combEmbR] using h,
              Or.inr fun _ h ↦ hmem.1 (by simpa [combMk1, combEmbR] using h)⟩)), hc⟩
      · obtain ⟨⟨⟨i, j⟩, T⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
        simp only [dom2, pairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
          Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_Ioo, true_and] at hmem
        have hc : (combMk2 ⟨⟨i, j⟩, T⟩).card = k := by
          rw [combMk2_card (ne_of_lt hmem.1), hmem.2.2]; omega
        exact ⟨(isGeneralPositionSet_comb_iff_of_three_le (by omega)).mpr (Or.inr (Or.inr
          ⟨i, j, hmem.1, by simp [combMk2], by simp [combMk2],
            fun _ h ↦ by simpa [combMk2, combEmbR] using h,
            fun _ h ↦ hmem.2.1 (by simpa [combMk2, combEmbR] using h)⟩)), hc⟩
  rw [hEq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
    Finset.card_union_of_disjoint hC₁_disj, hC₀_card, hC₁Lo_card, hC₁Hi_card, hC₂_card]
  simp only [Finset.sum_add_distrib]

/-- Closed-form `x^k` (`3 ≤ k`) coefficient of `ψ((pathGraph n).coronaK1)`:
`a_k = 4 * n.choose k`. -/
theorem generalPositionPoly_comb_coeff_of_three_le {n k : ℕ} (hk : 3 ≤ k) :
    (generalPositionPoly ((pathGraph n).coronaK1)).coeff k = ((4 * n.choose k : ℕ) : ℤ) := by
  rw [generalPositionPoly_comb_coeff_decomp hk]
  have h1 : ∑ i : Fin n, i.val.choose (k - 1) = n.choose k := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i.choose (k - 1)), sum_range_choose_eq,
      show k - 1 + 1 = k by omega]
  have h2 : ∑ i : Fin n, (n - 1 - i.val).choose (k - 1) = n.choose k := by
    rw [show (∑ i : Fin n, (n - 1 - i.val).choose (k - 1)) =
        ∑ i : Fin n, (Fin.revPerm i).val.choose (k - 1) from Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.revPerm_apply, Fin.val_rev, show n - 1 - i.val = n - (i.val + 1) by omega],
      Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ i.val.choose (k - 1)), h1]
  have h3 : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (j.val - i.val - 1).choose (k - 2) = n.choose k := by
    have hinner : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, (j.val - i.val - 1).choose (k - 2) =
        (n - 1 - i.val).choose (k - 1) := fun i ↦ by
      rw [← show ∑ d ∈ Finset.range (n - 1 - i.val), d.choose (k - 2) = _ from
        (Finset.sum_bij (fun j _ ↦ j.val - i.val - 1)
          (fun j hj ↦ by simp only [Finset.mem_Ioi, Finset.mem_range, Fin.lt_def] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            simp only [Finset.mem_Ioi, Fin.lt_def] at hj₁ hj₂; exact Fin.ext (by omega))
          (fun d hd ↦ by
            simp only [Finset.mem_range] at hd
            exact ⟨⟨i.val + 1 + d, by omega⟩, by simp [Finset.mem_Ioi, Fin.lt_def]; omega,
              by dsimp; omega⟩)
          (fun _ _ ↦ rfl)).symm, sum_range_choose_eq, show k - 2 + 1 = k - 1 by omega]
    simp_rw [hinner]; exact h2
  simp only [Finset.sum_add_distrib]; rw [h1, h2, h3]; push_cast; ring

private lemma card_comb (n : ℕ) : Nat.card (Fin n ⊕ Fin n) = 2 * n := by
  simp [Nat.card_eq_fintype_card]; omega

/-- General coefficient formula for `ψ((pathGraph n).coronaK1)`. -/
theorem generalPositionPoly_comb_coeff (n k : ℕ) :
    (generalPositionPoly ((pathGraph n).coronaK1)).coeff k =
      if k = 0 then 1 else if k = 1 then ((2 * n : ℕ) : ℤ)
      else if k = 2 then (((2 * n).choose 2 : ℕ) : ℤ)
      else ((4 * n.choose k : ℕ) : ℤ) := by
  rcases k with _ | _ | _ | k
  · simp
  · rw [show (0 + 1 : ℕ) = 1 by rfl, generalPositionPoly_coeff_one, card_comb]; simp
  · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, generalPositionPoly_coeff_two, card_comb]; simp
  · simp [generalPositionPoly_comb_coeff_of_three_le (by omega : 3 ≤ k + 3)]

/-- Rational binomial identity for `3 ≤ k`:
`k * (4 * n.choose k) = ((n - 1) * n / (k - 1)) * (n - 2).choose (k - 2)`
`+ n * (n - 1).choose (k - 1) + (n - k + 1) * n.choose (k - 1) + k * n.choose k`. -/
theorem comb_coeff_four_mul_choose_eq {n k : ℕ} (hk : 3 ≤ k) :
    (k : ℚ) * (4 * (n.choose k : ℚ)) =
      ((n - 1 : ℚ) * (n : ℚ) / ((k : ℚ) - 1)) * ((n - 2).choose (k - 2) : ℚ) +
        (n : ℚ) * ((n - 1).choose (k - 1) : ℚ) +
        ((n : ℚ) - (k : ℚ) + 1) * (n.choose (k - 1) : ℚ) + (k : ℚ) * (n.choose k : ℚ) := by
  have hk1 : (k : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
  have ht2 : (n : ℚ) * ((n - 1).choose (k - 1) : ℚ) = (k : ℚ) * (n.choose k : ℚ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; ring
    · have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega, mul_comm _ k] at h
      exact_mod_cast h
  have ht1 : ((n - 1 : ℚ) * (n : ℚ) / ((k : ℚ) - 1)) * ((n - 2).choose (k - 2) : ℚ) =
      (k : ℚ) * (n.choose k : ℚ) := by
    rcases le_or_gt n 1 with hn1 | hn2
    · interval_cases n <;>
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)] <;> ring
    · have h := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
      rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega,
        mul_comm ((n - 1).choose _)] at h
      have hq : ((n : ℚ) - 1) * ((n - 2).choose (k - 2) : ℚ) =
          ((k : ℚ) - 1) * ((n - 1).choose (k - 1) : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) h
        push_cast [show 1 ≤ n by omega, show 1 ≤ k by omega] at this; exact this
      calc ((n - 1 : ℚ) * n / (k - 1)) * ((n - 2).choose (k - 2) : ℚ)
          = n * (((n - 1 : ℚ) * ((n - 2).choose (k - 2) : ℚ)) / (k - 1)) := by ring
        _ = (n : ℚ) * ((n - 1).choose (k - 1) : ℚ) := by rw [hq]; field_simp [hk1]
        _ = (k : ℚ) * (n.choose k : ℚ) := ht2
  have ht3 : ((n : ℚ) - (k : ℚ) + 1) * (n.choose (k - 1) : ℚ) = (k : ℚ) * (n.choose k : ℚ) := by
    rcases lt_or_ge n (k - 1) with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]; ring
    · have h := Nat.choose_succ_right_eq n (k - 1); rw [show k - 1 + 1 = k by omega] at h
      have hcast := congrArg (Nat.cast (R := ℚ))
        (by linarith : (n - (k - 1)) * n.choose (k - 1) = k * n.choose k)
      push_cast [hle] at hcast
      rw [show ((n : ℚ) - (k : ℚ) + 1) * (n.choose (k - 1) : ℚ) =
        ((n : ℚ) - ((k : ℕ) - 1 : ℕ)) * (n.choose (k - 1) : ℚ) by
          push_cast [show 1 ≤ k by omega]; ring, hcast]
  rw [ht1, ht2, ht3]; ring

/-- Exact general position polynomial of the comb graph `(pathGraph n).coronaK1`. -/
theorem generalPositionPoly_comb (n : ℕ) :
    generalPositionPoly ((pathGraph n).coronaK1) =
      1 + ((2 * n : ℕ) : ℤ) • Polynomial.X + (((2 * n).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ∑ k ∈ Finset.Icc 3 n, ((4 * n.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by
  ext k; simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Polynomial.finsetSum_coeff]
  rcases k with _ | _ | _ | k
  · simp
  · rw [show (0 + 1 : ℕ) = 1 by rfl, generalPositionPoly_coeff_one, card_comb]; simp
  · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, generalPositionPoly_coeff_two, card_comb]; simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, eq_comm (a := k + 3),
      Finset.sum_ite_eq', Finset.mem_Icc, Nat.le_add_left, true_and]
    rw [generalPositionPoly_comb_coeff_of_three_le (by omega)]
    split_ifs with hle; · rfl
    · push Not at hle; rw [Nat.choose_eq_zero_of_lt hle]; simp

end CombPolynomial

/-! ### Small Cases, Difference Identity, and Theorem 4.1 -/

section CombUnimodality

/-- Isomorphism between the `1`-comb `(pathGraph 1).coronaK1` and `⊤ : SimpleGraph (Fin 2)`. -/
def combOneIsoTop : (pathGraph 1).coronaK1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun | .inl _ => 0 | .inr _ => 1
  invFun x := if x = 0 then .inl 0 else .inr 0
  left_inv u := by rcases u with a | a <;> fin_cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by
    rcases u with a | a <;> rcases v with b | b <;> fin_cases a <;> fin_cases b <;> decide

/-- Isomorphism between the `2`-comb `(pathGraph 2).coronaK1` and `pathGraph 4`. -/
def combTwoIsoPathFour : (pathGraph 2).coronaK1 ≃g pathGraph 4 where
  toFun | .inr ⟨0, _⟩ => 0 | .inl ⟨0, _⟩ => 1 | .inl ⟨1, _⟩ => 2 | .inr ⟨1, _⟩ => 3
  invFun | ⟨0, _⟩ => .inr 0 | ⟨1, _⟩ => .inl 0 | ⟨2, _⟩ => .inl 1 | ⟨3, _⟩ => .inr 1
  left_inv u := by rcases u with a | a <;> fin_cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by
    rcases u with a | a <;> rcases v with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [pathGraph_adj]

/-- `ψ(G_1) = 1 + 2x + x^2 = (1 + x)^2`. -/
theorem generalPositionPoly_comb_one :
    generalPositionPoly ((pathGraph 1).coronaK1) = 1 + 2 • Polynomial.X + Polynomial.X ^ 2 := by
  rw [Iso.generalPositionPoly_eq combOneIsoTop, generalPositionPoly_top_eq]; simp; ring

/-- `ψ(G_2) = 1 + 4x + 6x^2`. -/
theorem generalPositionPoly_comb_two :
    generalPositionPoly ((pathGraph 2).coronaK1) =
      1 + 4 • Polynomial.X + 6 • Polynomial.X ^ 2 := by
  rw [Iso.generalPositionPoly_eq combTwoIsoPathFour, generalPositionPoly_pathGraph]
  norm_num [Nat.choose]

/-- General position polynomial of `(pathGraph 3).coronaK1`: `1 + 6x + 15x^2 + 4x^3`. -/
theorem generalPositionPoly_comb_three :
    generalPositionPoly ((pathGraph 3).coronaK1) =
      1 + 6 • Polynomial.X + 15 • Polynomial.X ^ 2 + 4 • Polynomial.X ^ 3 := by
  rw [generalPositionPoly_comb, show (Finset.Icc 3 3 : Finset ℕ) = {3} by decide]
  norm_num [Nat.choose]

/-- General position polynomial of `(pathGraph 4).coronaK1`:
`1 + 8x + 28x^2 + 16x^3 + 4x^4`. -/
theorem generalPositionPoly_comb_four :
    generalPositionPoly ((pathGraph 4).coronaK1) =
      1 + 8 • Polynomial.X + 28 • Polynomial.X ^ 2 + 16 • Polynomial.X ^ 3 +
        4 • Polynomial.X ^ 4 := by
  rw [generalPositionPoly_comb, show (Finset.Icc 3 4 : Finset ℕ) = {3, 4} by decide,
    Finset.sum_pair (by decide)]; norm_num [Nat.choose]; ring

/-- General position polynomial of `(pathGraph 5).coronaK1`:
`1 + 10x + 45x^2 + 40x^3 + 20x^4 + 4x^5`. -/
theorem generalPositionPoly_comb_five :
    generalPositionPoly ((pathGraph 5).coronaK1) =
      1 + 10 • Polynomial.X + 45 • Polynomial.X ^ 2 + 40 • Polynomial.X ^ 3 +
        20 • Polynomial.X ^ 4 + 4 • Polynomial.X ^ 5 := by
  rw [generalPositionPoly_comb, show (Finset.Icc 3 5 : Finset ℕ) = {3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [Nat.choose]; ring

private lemma two_mul_choose_two_comb (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma six_mul_choose_three_comb (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  calc 6 * n.choose 3 = 2 * (n.choose (2 + 1) * (2 + 1)) := by ring
    _ = 2 * (n.choose 2 * (n - 2)) := by rw [Nat.choose_succ_right_eq]
    _ = n * (n - 1) * (n - 2) := by rw [← mul_assoc, two_mul_choose_two_comb]

/-- For `1 ≤ n`, the quadratic coefficient of `ψ((pathGraph n).coronaK1)` is at most the cubic
coefficient if and only if `6 ≤ n`. -/
theorem comb_coeff_two_le_three_iff {n : ℕ} (hn : 1 ≤ n) :
    (generalPositionPoly ((pathGraph n).coronaK1)).coeff 2 ≤
      (generalPositionPoly ((pathGraph n).coronaK1)).coeff 3 ↔ 6 ≤ n := by
  rw [generalPositionPoly_comb_coeff n 2, generalPositionPoly_comb_coeff n 3]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  have h2 := two_mul_choose_two_comb (2 * n); have hc3 := six_mul_choose_three_comb n
  constructor
  · intro hle; by_contra hlt; push Not at hlt
    have hnat : (2 * n).choose 2 ≤ 4 * n.choose 3 := by exact_mod_cast hle
    interval_cases n <;> simp_all [Nat.choose]
  · intro hn6
    have : 4 ≤ n - 2 ∧ n - 1 = n - 2 + 1 ∧ 2 * n - 1 = 2 * (n - 2) + 3 := by omega
    have : 3 * (2 * n - 1) ≤ 2 * (n - 1) * (n - 2) := by nlinarith
    have : 3 * (2 * n).choose 2 ≤ 3 * (4 * n.choose 3) := by nlinarith
    exact_mod_cast (show (2 * n).choose 2 ≤ 4 * n.choose 3 by omega)

/-- Factorial difference identity for `3 ≤ k ≤ n - 1` in `ψ((pathGraph n).coronaK1)`:
`((k + 1)! * (n - k)!) * (a_k - a_{k+1}) = 4 * n! * (2k - n + 1)`. -/
theorem comb_coeff_diff_identity {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 1) :
    (((k + 1).factorial * (n - k).factorial : ℕ) : ℤ) *
        ((generalPositionPoly ((pathGraph n).coronaK1)).coeff k -
          (generalPositionPoly ((pathGraph n).coronaK1)).coeff (k + 1)) =
      4 * (n.factorial : ℤ) * (2 * (k : ℤ) - (n : ℤ) + 1) := by
  rw [generalPositionPoly_comb_coeff_of_three_le hk3,
    generalPositionPoly_comb_coeff_of_three_le (by omega)]
  have h1 := congrArg (Nat.cast (R := ℤ)) (by
    rw [show (k + 1).factorial * (n - k).factorial * n.choose k =
        (k + 1) * (n.choose k * k.factorial * (n - k).factorial) by rw [Nat.factorial_succ]; ring,
      Nat.choose_mul_factorial_mul_factorial (by omega)] :
    (k + 1).factorial * (n - k).factorial * n.choose k = (k + 1) * n.factorial)
  have hnk : n - k = n - (k + 1) + 1 := by omega
  have h2 := congrArg (Nat.cast (R := ℤ)) (by
    rw [show (k + 1).factorial * (n - k).factorial * n.choose (k + 1) =
        (n - k) * (n.choose (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial) by
      nth_rw 1 [hnk]; rw [Nat.factorial_succ (n - (k + 1)), ← hnk]; ring,
      Nat.choose_mul_factorial_mul_factorial (by omega)] :
    (k + 1).factorial * (n - k).factorial * n.choose (k + 1) = (n - k) * n.factorial)
  push_cast [show k ≤ n by omega] at h1 h2
  rw [show (((k + 1).factorial * (n - k).factorial : ℕ) : ℤ) *
      ((4 * n.choose k : ℕ) - (4 * n.choose (k + 1) : ℕ)) =
      4 * ((↑(k + 1).factorial * ↑(n - k).factorial * ↑(n.choose k) : ℤ) -
        (↑(k + 1).factorial * ↑(n - k).factorial * ↑(n.choose (k + 1)) : ℤ)) by
    push_cast; ring, h1, h2]; ring

private lemma isUnimodal_comb_small {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    IsUnimodal (generalPositionPoly ((pathGraph n).coronaK1)) := by
  interval_cases n
  · rw [generalPositionPoly_comb_one]; convert isUnimodal_one_add_X_pow 2 using 1; ring
  all_goals
    rw [isUnimodal_iff]; refine ⟨2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · interval_cases i <;> simp only [generalPositionPoly_comb_coeff] <;> norm_num [Nat.choose]
    · by_cases hi5 : i ≤ 5
      · interval_cases i <;> simp only [generalPositionPoly_comb_coeff] <;> norm_num [Nat.choose]
      · rw [generalPositionPoly_comb_coeff_of_three_le (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]; simp [generalPositionPoly_coeff_nonneg]

/-- For every `n ≥ 1`, the general position polynomial of the comb graph `(pathGraph n).coronaK1`
is unimodal. -/
theorem isUnimodal_comb {n : ℕ} (hn : 1 ≤ n) :
    IsUnimodal (generalPositionPoly ((pathGraph n).coronaK1)) := by
  rcases le_or_gt n 5 with hn5 | hn6
  · exact isUnimodal_comb_small hn hn5
  · have hpos : ∀ i, (0 : ℤ) < ((i + 1).factorial * (n - i).factorial : ℕ) :=
      fun i ↦ by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    rw [isUnimodal_iff]; refine ⟨n / 2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases lt_or_ge i 3 with hi3 | hi3
      · rcases i with _ | _ | _ | i
        · rw [show (0 + 1 : ℕ) = 1 by rfl, generalPositionPoly_coeff_zero,
            generalPositionPoly_coeff_one, card_comb]; omega
        · rw [show (0 + 1 : ℕ) = 1 by rfl, show (0 + 1 + 1 : ℕ) = 2 by rfl,
            generalPositionPoly_coeff_one, generalPositionPoly_coeff_two, card_comb]
          have h2 := two_mul_choose_two_comb (2 * n); have hs : 2 * n - 1 + 1 = 2 * n := by omega
          exact_mod_cast (show 2 * n ≤ (2 * n).choose 2 by nlinarith)
        · exact (comb_coeff_two_le_three_iff hn).mpr hn6
        · omega
      · have hdiff := comb_coeff_diff_identity hi3 (by omega : i ≤ n - 1)
        linarith [nonpos_of_mul_nonpos_right
          (hdiff.symm ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)) (hpos i)]
    · rcases lt_or_ge i n with hin | hin
      · have hdiff := comb_coeff_diff_identity (by omega) (by omega : i ≤ n - 1)
        linarith [nonneg_of_mul_nonneg_right
          (hdiff.symm ▸ mul_nonneg (by positivity) (by omega)) (hpos i)]
      · rw [generalPositionPoly_comb_coeff_of_three_le (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]; simp [generalPositionPoly_coeff_nonneg]

end CombUnimodality

end Papers.arxiv_2401_05696
