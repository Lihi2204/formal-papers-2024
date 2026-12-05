module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_14576.Decompositions
public import Papers.arxiv_2410_14576.ExactDivisorEquiv
public import Papers.arxiv_2410_14576.PrimeSplits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2410_14576.MainMethod

/-!
# Worked Tables for $\mathbb{Z}_{13860}$ and $\mathbb{Z}_{420}$

This module formalizes the worked computations and tables from Section 5 (Final Results) of Suman
Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576`
(lines 399–513).

## Main declarations

- `Papers.arxiv_2410_14576.idempotents_13860`: all `32` idempotent elements of `ZMod 13860`
  from the `15` splits in `1_+` and `2_+`, agreeing with `{0, 1} ∪ 1_+ ∪ 2_+`.
- `Papers.arxiv_2410_14576.idempotents_420`,
  `Papers.arxiv_2410_14576.idempotents_420_table_5_2_witness`,
  `Papers.arxiv_2410_14576.table_5_2_row1_remainder_note`: all `16` idempotent elements of
  `ZMod 420` agreeing with `{0, 1} ∪ 1_+ ∪ 2_+`, together with the `t = 1` remainder note for
  Row 1.
- `Papers.arxiv_2410_14576.idempotents_420_table_5_3_witness`,
  `Papers.arxiv_2410_14576.idempotents_420_method_3_witness`: explicit witnesses for the
  one-sided working methods on `ZMod 420`.

## Source correspondence

- Section 5, working method (1)(a) and Table 5.1 (`n = 13860`, lines 399–430): `idempotents_13860`.
- Section 5, working method (1)(b) and Table 5.2 (`n = 420`, lines 431–454): `idempotents_420`,
  `idempotents_420_table_5_2_witness`, `table_5_2_row1_remainder_note`.
- Section 5, working methods (2) and (3) and Table 5.3 (`n = 420`, lines 480–513):
  `idempotents_420_table_5_3_witness`, `idempotents_420_method_3_witness`.

## Formalization Notes

- **Arithmetic remainder entry `t = 5` in Row 1 of Tables 5.2 and 5.3** (`arXiv:2410.14576`, lines
  440 and 489): for `p = 2^2 = 4` and `m = 3 * 5 * 7 = 105`, Euclidean division `105 = 4 * 26 + 1`
  gives remainder `t = 1` (`1 ≤ t ≤ 3`), whereas the tables print `t = 5`. Since `5 ≡ 1 [MOD 4]`,
  `r = 3` still satisfies `4 ∣ 3 * 1 + 1` and produces the valid idempotent pair `316` and `105`
  in `ZMod 420` (`table_5_2_row1_remainder_note`).
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576

private lemma zmod_pair_witness (n p m s t r e₁ e₂ : ℕ) (hcop : p.Coprime m)
    (hcond : p * m = n ∧ 2 ≤ m ∧ m = p * s + t ∧ 1 ≤ r ∧ r ≤ p - 1 ∧
      p ∣ r * t + 1 ∧ r * m + 1 = e₁ ∧ (p - r) * m = e₂) :
    IsNontrivialIdempotent ((e₁ : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent ((e₂ : ℕ) : ZMod n) := by
  rcases hcond with ⟨hp_eq, hm2, hm_eq, hr1, hrp, hdvd, rfl, rfl⟩
  exact isNontrivialIdempotent_pair_of_dvd (k := 1) (p := p) (n := n) (m := m)
    (s := s) (t := t) (r := r) (p_ := ![p]) (α := ![1])
    (by rw [Fin.prod_univ_one]; simp) hp_eq.symm hm2
    (fun i ↦ by fin_cases i; exact hcop) hm_eq hr1 hrp hdvd

private lemma filter_univ_idempotent_eq_list {n : ℕ} [NeZero n]
    (L : List ℕ) (hnodup : L.Nodup) (hlt : ∀ x ∈ L, x < n)
    (hidem : ∀ x ∈ L, IsIdempotentElem ((x : ℕ) : ZMod n))
    (hcard : (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = L.length) :
    Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e) =
      (L.map (Nat.cast : ℕ → ZMod n)).toFinset ∧
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = L.length := by
  have hmap_nodup : (L.map (Nat.cast : ℕ → ZMod n)).Nodup := by
    refine hnodup.map_on fun a ha b hb hab ↦ ?_
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at hv
  have hb_card : (L.map (Nat.cast : ℕ → ZMod n)).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have hsub : (L.map (Nat.cast : ℕ → ZMod n)).toFinset ⊆
      Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e) := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidem x hx⟩
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [hb_card, hcard])).symm, hcard⟩

private def table51List : List ℕ :=
  [0, 1, 10396, 3465, 12321, 1540, 5545, 8316, 1981, 11880, 11341, 2520,
   8856, 5005, 2080, 11781, 12376, 1485, 7876, 5985, 4005, 9856, 441, 13420,
   9801, 4060, 7525, 6336, 3025, 10836, 13321, 540]

private def table51Set : Finset (ZMod 13860) :=
  {0, 1, 10396, 3465, 12321, 1540, 5545, 8316, 1981, 11880, 11341, 2520,
   8856, 5005, 2080, 11781, 12376, 1485, 7876, 5985, 4005, 9856, 441, 13420,
   9801, 4060, 7525, 6336, 3025, 10836, 13321, 540}

private lemma table51_toFinset_eq :
    (table51List.map (Nat.cast : ℕ → ZMod 13860)).toFinset = table51Set := by
  rfl

private def table420List : List ℕ :=
  [0, 1, 316, 105, 141, 280, 85, 336, 301, 120, 36, 385, 400, 21, 196, 225]

private def table420Set : Finset (ZMod 420) :=
  {0, 1, 316, 105, 141, 280, 85, 336, 301, 120, 36, 385, 400, 21, 196, 225}

private lemma table420_toFinset_eq :
    (table420List.map (Nat.cast : ℕ → ZMod 420)).toFinset = table420Set := by
  rfl

/-- Complete list of the `32` idempotent elements of `ZMod 13860` (`13860 = 2^2 * 3^2 * 5 * 7 * 11`)
from the `15` splits in `1_+` and `2_+`, agreeing with `{0, 1} ∪ 1_+ ∪ 2_+`. -/
theorem idempotents_13860 :
    Finset.univ.filter (fun e : ZMod 13860 ↦ IsIdempotentElem e) =
      ({0, 1, 10396, 3465, 12321, 1540, 5545, 8316, 1981, 11880, 11341, 2520,
        8856, 5005, 2080, 11781, 12376, 1485, 7876, 5985, 4005, 9856, 441, 13420,
        9801, 4060, 7525, 6336, 3025, 10836, 13321, 540} : Finset (ZMod 13860)) ∧
    (Finset.univ.filter (fun e : ZMod 13860 ↦ IsIdempotentElem e)).card = 32 ∧
    (∏ i : Fin 5, ![2, 3, 5, 7, 11] i ^ ![2, 2, 1, 1, 1] i) = 13860 ∧
    (∀ e : ZMod (∏ i : Fin 5, ![2, 3, 5, 7, 11] i ^ ![2, 2, 1, 1, 1] i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪
          (Finset.Icc 1 2).biUnion
            (idempotentFamily (![2, 3, 5, 7, 11] : Fin 5 → ℕ)
              (![2, 2, 1, 1, 1] : Fin 5 → ℕ)))) := by
  have h1 := zmod_pair_witness 13860 4 3465 866 1 3 10396 3465 (by decide) (by norm_num)
  have h2 := zmod_pair_witness 13860 9 1540 171 1 8 12321 1540 (by decide) (by norm_num)
  have h3 := zmod_pair_witness 13860 5 2772 554 2 2 5545 8316 (by decide) (by norm_num)
  have h4 := zmod_pair_witness 13860 7 1980 282 6 1 1981 11880 (by decide) (by norm_num)
  have h5 := zmod_pair_witness 13860 11 1260 114 6 9 11341 2520 (by decide) (by norm_num)
  have h6 := zmod_pair_witness 13860 36 385 10 25 23 8856 5005 (by decide) (by norm_num)
  have h7 := zmod_pair_witness 13860 20 693 34 13 3 2080 11781 (by decide) (by norm_num)
  have h8 := zmod_pair_witness 13860 28 495 17 19 25 12376 1485 (by decide) (by norm_num)
  have h9 := zmod_pair_witness 13860 44 315 7 7 25 7876 5985 (by decide) (by norm_num)
  have h10 := zmod_pair_witness 13860 45 308 6 38 13 4005 9856 (by decide) (by norm_num)
  have h11 := zmod_pair_witness 13860 63 220 3 31 2 441 13420 (by decide) (by norm_num)
  have h12 := zmod_pair_witness 13860 99 140 1 41 70 9801 4060 (by decide) (by norm_num)
  have h13 := zmod_pair_witness 13860 35 396 11 11 19 7525 6336 (by decide) (by norm_num)
  have h14 := zmod_pair_witness 13860 55 252 4 32 12 3025 10836 (by decide) (by norm_num)
  have h15 := zmod_pair_witness 13860 77 180 2 26 74 13321 540 (by decide) (by norm_num)
  have hnodup : table51List.Nodup := by decide
  have hlt : ∀ x ∈ table51List, x < 13860 := by decide
  have hidem : ∀ x ∈ table51List, IsIdempotentElem ((x : ℕ) : ZMod 13860) := by
    intro x hx
    simp only [table51List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [IsIdempotentElem.zero, IsIdempotentElem.one,
      h1.1.1, h1.2.1, h2.1.1, h2.2.1, h3.1.1, h3.2.1, h4.1.1, h4.2.1, h5.1.1, h5.2.1,
      h6.1.1, h6.2.1, h7.1.1, h7.2.1, h8.1.1, h8.2.1, h9.1.1, h9.2.1, h10.1.1, h10.2.1,
      h11.1.1, h11.2.1, h12.1.1, h12.2.1, h13.1.1, h13.2.1, h14.1.1, h14.2.1, h15.1.1, h15.2.1]
  have hprod : (∏ i : Fin 5, ![2, 3, 5, 7, 11] i ^ ![2, 2, 1, 1, 1] i) = 13860 := by
    rw [Fin.prod_univ_five]; norm_num
  have hcard32 : (Finset.univ.filter (fun e : ZMod 13860 ↦ IsIdempotentElem e)).card = 32 := by
    have hc := card_idempotent_zmod_of_factorization (n := 13860) (k := 5)
      (p_ := ![2, 3, 5, 7, 11]) (α := ![2, 2, 1, 1, 1])
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num) hprod.symm
    norm_num at hc
    exact hc
  obtain ⟨hfilt_eq, _⟩ :=
    filter_univ_idempotent_eq_list table51List hnodup hlt hidem
      (by simpa [table51List] using hcard32)
  rw [table51_toFinset_eq] at hfilt_eq
  have hdec := idempotent_decomp_odd (k := 5) (p_ := ![2, 3, 5, 7, 11]) (α := ![2, 2, 1, 1, 1])
    (by norm_num) (by decide) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> norm_num)
  rw [show (5 - 1) / 2 = 2 from rfl] at hdec
  exact ⟨hfilt_eq, hcard32, hprod, hdec.1⟩

private lemma idempotent_420_pair_table_5_2 :
    (IsNontrivialIdempotent ((316 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((105 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((141 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((280 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((85 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((336 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((301 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((120 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((36 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((385 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((400 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((21 : ℕ) : ZMod 420)) ∧
    (IsNontrivialIdempotent ((196 : ℕ) : ZMod 420) ∧
      IsNontrivialIdempotent ((225 : ℕ) : ZMod 420)) := by
  exact ⟨zmod_pair_witness 420 4 105 26 1 3 316 105 (by decide) (by norm_num),
    zmod_pair_witness 420 3 140 46 2 1 141 280 (by decide) (by norm_num),
    zmod_pair_witness 420 5 84 16 4 1 85 336 (by decide) (by norm_num),
    zmod_pair_witness 420 7 60 8 4 5 301 120 (by decide) (by norm_num),
    zmod_pair_witness 420 12 35 2 11 1 36 385 (by decide) (by norm_num),
    zmod_pair_witness 420 20 21 1 1 19 400 21 (by decide) (by norm_num),
    zmod_pair_witness 420 28 15 0 15 13 196 225 (by decide) (by norm_num)⟩

/-- Complete set of the `16` idempotent elements of `ZMod 420` (`420 = 2^2 * 3 * 5 * 7`),
agreeing with the canonical even-`k` family decomposition `{0, 1} ∪ 1_+ ∪ 2_+`. -/
theorem idempotents_420 :
    Finset.univ.filter (fun e : ZMod 420 ↦ IsIdempotentElem e) =
      ({0, 1, 316, 105, 141, 280, 85, 336, 301, 120, 36, 385, 400, 21, 196, 225} :
        Finset (ZMod 420)) ∧
    (Finset.univ.filter (fun e : ZMod 420 ↦ IsIdempotentElem e)).card = 16 ∧
    (∏ i : Fin 4, ![2, 3, 5, 7] i ^ ![2, 1, 1, 1] i) = 420 ∧
    (∀ e : ZMod (∏ i : Fin 4, ![2, 3, 5, 7] i ^ ![2, 1, 1, 1] i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪
          ((Finset.Icc 1 1).biUnion
              (idempotentFamily (![2, 3, 5, 7] : Fin 4 → ℕ) (![2, 1, 1, 1] : Fin 4 → ℕ)) ∪
            idempotentFamily (![2, 3, 5, 7] : Fin 4 → ℕ) (![2, 1, 1, 1] : Fin 4 → ℕ) 2))) := by
  have hp := idempotent_420_pair_table_5_2
  have hnodup : table420List.Nodup := by decide
  have hlt : ∀ x ∈ table420List, x < 420 := by decide
  have hidem : ∀ x ∈ table420List, IsIdempotentElem ((x : ℕ) : ZMod 420) := by
    intro x hx
    simp only [table420List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    exacts [IsIdempotentElem.zero, IsIdempotentElem.one,
      hp.1.1.1, hp.1.2.1, hp.2.1.1.1, hp.2.1.2.1, hp.2.2.1.1.1, hp.2.2.1.2.1,
      hp.2.2.2.1.1.1, hp.2.2.2.1.2.1, hp.2.2.2.2.1.1.1, hp.2.2.2.2.1.2.1,
      hp.2.2.2.2.2.1.1.1, hp.2.2.2.2.2.1.2.1, hp.2.2.2.2.2.2.1.1, hp.2.2.2.2.2.2.2.1]
  have hprod : (∏ i : Fin 4, ![2, 3, 5, 7] i ^ ![2, 1, 1, 1] i) = 420 := by
    rw [Fin.prod_univ_four]; norm_num
  have hcard16 : (Finset.univ.filter (fun e : ZMod 420 ↦ IsIdempotentElem e)).card = 16 := by
    have hc := card_idempotent_zmod_of_factorization (n := 420) (k := 4)
      (p_ := ![2, 3, 5, 7]) (α := ![2, 1, 1, 1])
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num) hprod.symm
    norm_num at hc
    exact hc
  obtain ⟨hfilt_eq, _⟩ :=
    filter_univ_idempotent_eq_list table420List hnodup hlt hidem
      (by simpa [table420List] using hcard16)
  rw [table420_toFinset_eq] at hfilt_eq
  have hdec := idempotent_decomp_even_canonical (k := 4) (p_ := ![2, 3, 5, 7])
    (α := ![2, 1, 1, 1]) (by norm_num) (by decide)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> norm_num)
  rw [show (4 : ℕ) / 2 - 1 = 1 from rfl, show (4 : ℕ) / 2 = 2 from rfl] at hdec
  exact ⟨hfilt_eq, hcard16, hprod, hdec.1⟩

/-- Witness verifying all `7` complementary nontrivial idempotent pairs (`14` elements) in
`ZMod 420` across the half-split decomposition `1_+ ∪ 2_+`. -/
theorem idempotents_420_table_5_2_witness :
    IsNontrivialIdempotent (316 : ZMod 420) ∧ IsNontrivialIdempotent (105 : ZMod 420) ∧
    IsNontrivialIdempotent (141 : ZMod 420) ∧ IsNontrivialIdempotent (280 : ZMod 420) ∧
    IsNontrivialIdempotent (85 : ZMod 420) ∧ IsNontrivialIdempotent (336 : ZMod 420) ∧
    IsNontrivialIdempotent (301 : ZMod 420) ∧ IsNontrivialIdempotent (120 : ZMod 420) ∧
    IsNontrivialIdempotent (36 : ZMod 420) ∧ IsNontrivialIdempotent (385 : ZMod 420) ∧
    IsNontrivialIdempotent (400 : ZMod 420) ∧ IsNontrivialIdempotent (21 : ZMod 420) ∧
    IsNontrivialIdempotent (196 : ZMod 420) ∧
    IsNontrivialIdempotent (225 : ZMod 420) := by
  have hp := idempotent_420_pair_table_5_2
  exact ⟨hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2.1.1, hp.2.2.1.2, hp.2.2.2.1.1, hp.2.2.2.1.2,
    hp.2.2.2.2.1.1, hp.2.2.2.2.1.2, hp.2.2.2.2.2.1.1, hp.2.2.2.2.2.1.2,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-- Verification of the Euclidean remainder for the split `(p, m) = (4, 105)` of `420`:
`105 = 4 * 26 + 1` gives remainder `1 ≤ 4 - 1` rather than `5`, `5 ≡ 1 [MOD 4]`, `4 ∣ 3 * 1 + 1`,
and `(3 * 105 + 1 : ZMod 420)`, `((4 - 3) * 105 : ZMod 420)` are nontrivial idempotents. -/
theorem table_5_2_row1_remainder_note :
    105 = 4 * 26 + 1 ∧ 105 % 4 = 1 ∧ ¬ (5 ≤ 4 - 1) ∧
    5 ≡ 1 [MOD 4] ∧ 4 ∣ 3 * 1 + 1 ∧
    IsNontrivialIdempotent ((3 * 105 + 1 : ℕ) : ZMod 420) ∧
    IsNontrivialIdempotent (((4 - 3) * 105 : ℕ) : ZMod 420) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, ?_⟩
  norm_num
  exact idempotent_420_pair_table_5_2.1

/-- Witness verifying all `14` nontrivial idempotents of the form `((r * m + 1 : ℕ) : ZMod 420)`
across `1_+`, `2_+`, and `3_+`, matching `idempotents_420`. -/
theorem idempotents_420_table_5_3_witness :
    IsNontrivialIdempotent (316 : ZMod 420) ∧
    IsNontrivialIdempotent (141 : ZMod 420) ∧
    IsNontrivialIdempotent (85 : ZMod 420) ∧
    IsNontrivialIdempotent (301 : ZMod 420) ∧
    IsNontrivialIdempotent (36 : ZMod 420) ∧
    IsNontrivialIdempotent (400 : ZMod 420) ∧
    IsNontrivialIdempotent (196 : ZMod 420) ∧
    IsNontrivialIdempotent (225 : ZMod 420) ∧
    IsNontrivialIdempotent (21 : ZMod 420) ∧
    IsNontrivialIdempotent (385 : ZMod 420) ∧
    IsNontrivialIdempotent (120 : ZMod 420) ∧
    IsNontrivialIdempotent (336 : ZMod 420) ∧
    IsNontrivialIdempotent (105 : ZMod 420) ∧
    IsNontrivialIdempotent (280 : ZMod 420) := by
  have hp := idempotent_420_pair_table_5_2
  have h8 := zmod_pair_witness 420 15 28 1 13 8 225 196 (by decide) (by norm_num)
  have h9 := zmod_pair_witness 420 21 20 0 20 1 21 400 (by decide) (by norm_num)
  have h10 := zmod_pair_witness 420 35 12 0 12 32 385 36 (by decide) (by norm_num)
  have h11 := zmod_pair_witness 420 60 7 0 7 17 120 301 (by decide) (by norm_num)
  have h12 := zmod_pair_witness 420 84 5 0 5 67 336 85 (by decide) (by norm_num)
  have h13 := zmod_pair_witness 420 105 4 0 4 26 105 316 (by decide) (by norm_num)
  have h14 := zmod_pair_witness 420 140 3 0 3 93 280 141 (by decide) (by norm_num)
  exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1.1, hp.2.2.2.1.1, hp.2.2.2.2.1.1, hp.2.2.2.2.2.1.1,
    hp.2.2.2.2.2.2.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1⟩

/-- Witness verifying all `14` complementary nontrivial idempotents of the form
`(((p - r) * m : ℕ) : ZMod 420)`, recovering all `16` idempotents when combined with `{0, 1}`. -/
theorem idempotents_420_method_3_witness :
    ({0, 1,
      (((4 - 3) * 105 : ℕ) : ZMod 420), (((3 - 1) * 140 : ℕ) : ZMod 420),
      (((5 - 1) * 84 : ℕ) : ZMod 420), (((7 - 5) * 60 : ℕ) : ZMod 420),
      (((12 - 1) * 35 : ℕ) : ZMod 420), (((20 - 19) * 21 : ℕ) : ZMod 420),
      (((28 - 13) * 15 : ℕ) : ZMod 420), (((15 - 8) * 28 : ℕ) : ZMod 420),
      (((21 - 1) * 20 : ℕ) : ZMod 420), (((35 - 32) * 12 : ℕ) : ZMod 420),
      (((60 - 17) * 7 : ℕ) : ZMod 420), (((84 - 67) * 5 : ℕ) : ZMod 420),
      (((105 - 26) * 4 : ℕ) : ZMod 420), (((140 - 93) * 3 : ℕ) : ZMod 420)} : Finset (ZMod 420)) =
      Finset.univ.filter (fun e : ZMod 420 ↦ IsIdempotentElem e) := by
  have h1 := idempotents_420.1
  rw [h1]
  norm_num
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Papers.arxiv_2410_14576
