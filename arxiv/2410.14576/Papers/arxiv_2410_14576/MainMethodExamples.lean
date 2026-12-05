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
public import Papers.arxiv_2410_14576.MainMethod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Examples and Counterexamples for the Main Method

This module formalizes the worked examples (`n = 2025`, `n = 680` / `765`, `n = 1020`) and
compiling counterexamples from Section 3 (The Main Result) of Suman Mondal and Dhiren Kumar
Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576` (lines 178–247).

## Main declarations

- `Papers.arxiv_2410_14576.idempotents_2025`,
  `Papers.arxiv_2410_14576.idempotents_680_765_witness`,
  `Papers.arxiv_2410_14576.idempotents_1020_witness`: worked numerical examples (`n = 2025`,
  `n = 680` / `765`, `n = 1020`).
- `Papers.arxiv_2410_14576.counterexample_theorem_3_1_converse`,
  `Papers.arxiv_2410_14576.counterexample_theorem_3_1_further`,
  `Papers.arxiv_2410_14576.counterexample_theorem_3_2_forward`,
  `Papers.arxiv_2410_14576.counterexample_theorem_3_2_backward`,
  `Papers.arxiv_2410_14576.counterexample_theorem_3_3`: compiling counterexamples on genuine
  factorizations.

## Source correspondence

- Section 3, `2025` example (line 214): `idempotents_2025`.
- Section 3, `680`/`765` example (lines 227–230): `idempotents_680_765_witness`.
- Section 3, `1020` example (line 245): `idempotents_1020_witness`.

## Formalization Notes

- **Converse and uniqueness of the divisibility criterion for `k ≥ 2`** (`arXiv:2410.14576`,
  line 179): for `k = 2`, `p = 2 * 3 = 6`, `m = 5`, `s = 0`, `t = 5`, `n = 30 ≥ 6`, both `r = 1`
  and `r = 3` produce distinct nontrivial idempotent pairs in `ZMod 30`, and `r = 3` satisfies
  `¬ (6 ∣ 3 * 5 + 1)` (`counterexample_theorem_3_1_converse`).
- **Nontriviality in the reflection clause when `m₁ = 1`** (`arXiv:2410.14576`, lines 179–180):
  when `p = 7`, `m = 6`, `s = 0`, `t = 6`, `r = 1`, `n = 42 ≥ 6`, `m₁ = 1` (`7 * m₁ = 7 ≥ 6`),
  the reflected elements reduce to `0` and `1` in `ZMod 7` (`counterexample_theorem_3_1_further`).
- **Boundary cases `m = 1` and `m₁ = 1` in the reflection equivalence** (`arXiv:2410.14576`,
  lines 216–218): `p = 7`, `s = 0`, `t = 6`, `r = 1` (`counterexample_theorem_3_2_forward`) and
  `p = 7`, `s = 0`, `t = 1`, `r = 6` (`counterexample_theorem_3_2_backward`).
- **Quotient bounds and coprimality for `k ≥ 2`** (`arXiv:2410.14576`, lines 233–235):
  `p = 6 = 2 * 3`, `m = 5`, `t = 5`, `r = 3`, `n = 30` (`counterexample_theorem_3_3`).
- **Arithmetic slip in the `2025` example** (`arXiv:2410.14576`, line 214): `9^2 = 5^2 · 2 + 31`
  has `t = 31 > 24`; Euclidean division gives `81 = 25 * 3 + 6`, matching `r = 4` and the true
  idempotent set `{0, 1, 325, 1701}` (`idempotents_2025`).
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576

private lemma natCast_ne_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hne hv

private lemma filter_univ_eq_of_subset_of_card_eq {α : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] {b : Finset α} {k : ℕ}
    (hsub : ∀ x ∈ b, P x) (hb_card : b.card = k)
    (hf_card : (Finset.univ.filter P).card = k) :
    Finset.univ.filter P = b := by
  classical
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by omega)).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub x hx⟩

private lemma card_four_idempotents_of_nontrivial {n : ℕ} [Fact (1 < n)] {e f : ZMod n}
    (he : IsNontrivialIdempotent e) (hf : IsNontrivialIdempotent f) (hef : e ≠ f) :
    ({0, 1, e, f} : Finset (ZMod n)).card = 4 ∧
      ∀ x ∈ ({0, 1, e, f} : Finset (ZMod n)), IsIdempotentElem x := by
  have he' := isNontrivialIdempotent_iff.mp he
  have hf' := isNontrivialIdempotent_iff.mp hf
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, he'.2.1.symm, hf'.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [he'.2.2.symm, hf'.2.2.symm]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact IsIdempotentElem.zero
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact IsIdempotentElem.one
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he'.1
    · exact (Finset.mem_singleton.mp hx) ▸ hf'.1

/-! ### Worked examples (`n = 2025`, `n = 680` / `765`, `n = 1020`) -/

/-- The complete set of idempotent elements of `ZMod 2025` (`2025 = 5^2 * 9^2`) is
`{0, 1, 325, 1701}` and has cardinality `4`. -/
theorem idempotents_2025 :
    Finset.univ.filter (fun e : ZMod 2025 ↦ IsIdempotentElem e) = {0, 1, 325, 1701} ∧
    (Finset.univ.filter (fun e : ZMod 2025 ↦ IsIdempotentElem e)).card = 4 := by
  obtain ⟨h325, h1701⟩ := isNontrivialIdempotent_pair_of_dvd
    (k := 1) (p := 25) (n := 2025) (m := 81) (s := 3) (t := 6) (r := 4)
    (p_ := ![5]) (α := ![2])
    (by rw [Fin.prod_univ_one]; norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i; exact Nat.prime_five.coprime_iff_not_dvd.mpr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h325 h1701
  have hne : (325 : ZMod 2025) ≠ 1701 :=
    natCast_ne_of_lt (a := 325) (b := 1701) (by norm_num) (by norm_num) (by norm_num)
  have hlt2025 : Fact (1 < 2025) := ⟨by norm_num⟩
  obtain ⟨hcard4, hsub⟩ := card_four_idempotents_of_nontrivial h325 h1701 hne
  have htot : (Finset.univ.filter (fun e : ZMod 2025 ↦ IsIdempotentElem e)).card = 4 := by
    have hc := card_idempotent_zmod_of_factorization (n := 2025) (k := 2)
      (p_ := ![5, 3]) (α := ![2, 4])
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num)
      (by rw [Fin.prod_univ_two]; norm_num)
    norm_num at hc
    exact hc
  exact ⟨filter_univ_eq_of_subset_of_card_eq hsub hcard4 htot, htot⟩

/-- Nontrivial idempotent pairs `561, 120` in `ZMod 680` (`680 = 17 * 40`, `40 = 17 * 2 + 6`) and
`136, 630` in `ZMod 765` (`765 = 17 * 45`, `45 = 17 * 2 + (17 - 6)`), linked via reflection. -/
theorem idempotents_680_765_witness :
    IsNontrivialIdempotent ((561 : ℕ) : ZMod 680) ∧
    IsNontrivialIdempotent ((120 : ℕ) : ZMod 680) ∧
    IsNontrivialIdempotent ((136 : ℕ) : ZMod 765) ∧
    IsNontrivialIdempotent ((630 : ℕ) : ZMod 765) := by
  have h680 : IsNontrivialIdempotent ((14 * (17 * 2 + 6) + 1 : ℕ) : ZMod (17 * (17 * 2 + 6))) ∧
      IsNontrivialIdempotent (((17 - 14) * (17 * 2 + 6) : ℕ) : ZMod (17 * (17 * 2 + 6))) :=
    isNontrivialIdempotent_pair_of_dvd
      (k := 1) (p := 17) (n := 17 * (17 * 2 + 6)) (m := 17 * 2 + 6) (s := 2) (t := 6) (r := 14)
      (p_ := ![17]) (α := ![1])
      (by rw [Fin.prod_univ_one]; norm_num) rfl (by norm_num)
      (fun i ↦ by
        fin_cases i
        have hp17 : Nat.Prime 17 := by norm_num
        exact hp17.coprime_iff_not_dvd.mpr (by norm_num))
      rfl (by norm_num) (by norm_num) (by norm_num)
  have h765 := (isNontrivialIdempotent_reflect_iff (p := 17) (s := 2) (t := 6) (r := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have hp17 : Nat.Prime 17 := by norm_num
      exact hp17.coprime_iff_not_dvd.mpr (by norm_num))).mp h680
  norm_num at h680 h765
  exact ⟨h680.1, h680.2, h765.1, h765.2⟩

/-- Worked witness for `n = 1020 = 17 * 60` (`60 = 17 * 3 + 9`, `t = 9`, `r = 15`, `u = 8`):
`(901 : ZMod 1020)` and `(120 : ZMod 1020)` are nontrivial idempotents,
`1 ≤ (15 * 9 + 1) / 17 = 8 ≤ 9`, `Nat.Coprime 17 15`, and `Nat.Coprime 17 (15 * 60)`. -/
theorem idempotents_1020_witness :
    17 * 60 = 1020 ∧ 60 = 17 * 3 + 9 ∧
    15 * 60 + 1 = 901 ∧ (17 - 15) * 60 = 120 ∧
    (15 * 9 + 1) / 17 = 8 ∧
    1 ≤ (15 * 9 + 1) / 17 ∧ (15 * 9 + 1) / 17 ≤ 9 ∧
    Nat.Coprime 17 15 ∧ Nat.Coprime 17 (15 * 60) ∧
    IsNontrivialIdempotent ((901 : ℕ) : ZMod 1020) ∧
    IsNontrivialIdempotent ((120 : ℕ) : ZMod 1020) := by
  have hp17 : Nat.Prime 17 := by norm_num
  have hcop_60 : ∀ i : Fin 1, Nat.Coprime (![17] i) 60 := fun i ↦ by
    fin_cases i
    exact hp17.coprime_iff_not_dvd.mpr (by norm_num)
  obtain ⟨h901, h120⟩ := isNontrivialIdempotent_pair_of_dvd
    (k := 1) (p := 17) (n := 1020) (m := 60) (s := 3) (t := 9) (r := 15)
    (p_ := ![17]) (α := ![1])
    (by rw [Fin.prod_univ_one]; norm_num) (by norm_num) (by norm_num)
    hcop_60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hb1, hb2, _, _, hcr, hcrm⟩ := idempotentCoeff_quot_bounds_of_k_eq_one
    (k := 1) (p := 17) (n := 1020) (m := 60) (s := 3) (t := 9) (r := 15)
    (p_ := ![17]) (α := ![1])
    rfl (by rw [Fin.prod_univ_one]; norm_num)
    (fun i ↦ by fin_cases i; exact hp17) (fun i ↦ by fin_cases i; norm_num)
    (by norm_num) (by norm_num) hcop_60 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨h901, h120⟩
  norm_num at h901 h120 hcr hcrm
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hb1, hb2, hcr, hcrm, h901, h120⟩

/-! ### Compiling counterexamples for Section 3 discrepancies -/

/-- Counterexample in `ZMod 30` (`k = 2`, `p = 2 * 3 = 6`, `m = 5`, `s = 0`, `t = 5`, `n = 30 ≥ 6`):
all hypotheses hold, both `r = 1` and `r = 3` give distinct nontrivial idempotents in `ZMod 30`, yet
`¬ (6 ∣ 3 * 5 + 1)` and `1 ≠ 3`. -/
theorem counterexample_theorem_3_1_converse :
    1 ≤ (2 : ℕ) ∧ (∀ i : Fin 2, (![2, 3] i).Prime) ∧
    Function.Injective (![2, 3] : Fin 2 → ℕ) ∧ (∀ i : Fin 2, 1 ≤ ![1, 1] i) ∧
    (∏ i : Fin 2, ![2, 3] i ^ ![1, 1] i) = 6 ∧ 6 * 5 = 30 ∧ 6 ≤ 30 ∧ 2 ≤ 5 ∧
    (∀ i : Fin 2, Nat.Coprime (![2, 3] i) 5) ∧
    5 = 6 * 0 + 5 ∧ 1 ≤ 5 ∧ 5 ≤ 6 - 1 ∧
    1 ≤ 1 ∧ 1 ≤ 6 - 1 ∧
    IsNontrivialIdempotent ((1 * 5 + 1 : ℕ) : ZMod 30) ∧
    IsNontrivialIdempotent (((6 - 1) * 5 : ℕ) : ZMod 30) ∧
    1 ≤ 3 ∧ 3 ≤ 6 - 1 ∧
    IsNontrivialIdempotent ((3 * 5 + 1 : ℕ) : ZMod 30) ∧
    IsNontrivialIdempotent (((6 - 3) * 5 : ℕ) : ZMod 30) ∧
    ((1 * 5 + 1 : ℕ) : ZMod 30) ≠ ((3 * 5 + 1 : ℕ) : ZMod 30) ∧
    (1 : ℕ) ≠ 3 ∧ ¬ (6 ∣ 3 * 5 + 1) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.prod_univ_two]; norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> decide,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by norm_num, by norm_num, by decide, by decide, by decide,
    by norm_num, by norm_num⟩

/-- Counterexample in `ZMod 42` / `ZMod 7` (`k = 1`, `p = 7`, `m = 6`, `s = 0`, `t = 6`, `r = 1`,
`n = 42 ≥ 6`, `m₁ = 7 * 0 + (7 - 6) = 1`, `7 * m₁ = 7 ≥ 6`): `(1 * 6 + 1 : ZMod 42)` is a
nontrivial idempotent, whereas `((7 - 1) * 1 + 1 : ZMod 7) = 0` and `(1 * 1 : ZMod 7) = 1` are
trivial idempotents. -/
theorem counterexample_theorem_3_1_further :
    1 ≤ (1 : ℕ) ∧ (∀ i : Fin 1, (![7] i).Prime) ∧
    Function.Injective (![7] : Fin 1 → ℕ) ∧ (∀ i : Fin 1, 1 ≤ ![1] i) ∧
    (∏ i : Fin 1, ![7] i ^ ![1] i) = 7 ∧ 7 * 6 = 42 ∧ 6 ≤ 42 ∧ 2 ≤ 6 ∧
    (∀ i : Fin 1, Nat.Coprime (![7] i) 6) ∧
    6 = 7 * 0 + 6 ∧ 1 ≤ 6 ∧ 6 ≤ 7 - 1 ∧ 1 ≤ 1 ∧ 1 ≤ 7 - 1 ∧
    7 * (7 * 0 + (7 - 6)) = 7 ∧ 6 ≤ 7 * (7 * 0 + (7 - 6)) ∧
    IsNontrivialIdempotent ((1 * 6 + 1 : ℕ) : ZMod 42) ∧
    ¬ IsNontrivialIdempotent (((7 - 1) * (7 * 0 + (7 - 6)) + 1 : ℕ) : ZMod 7) ∧
    ¬ IsNontrivialIdempotent ((1 * (7 * 0 + (7 - 6)) : ℕ) : ZMod 7) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i; norm_num,
    fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; norm_num,
    by rw [Fin.prod_univ_one]; norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i; decide,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, by decide, by decide⟩

/-- Forward counterexample (`p = 7`, `s = 0`, `t = 6`, `r = 1`): both moduli `42` and `7` are
`≥ 6`, `r = 1` is unique with `1 ≤ r ≤ 6` and `7 ∣ r * 6 + 1`, the `ZMod 42` pair consists of
nontrivial idempotents, and the reflected `ZMod 7` pair fails nontriviality. -/
theorem counterexample_theorem_3_2_forward :
    1 ≤ (1 : ℕ) ∧ (∀ i : Fin 1, (![7] i).Prime) ∧
    Function.Injective (![7] : Fin 1 → ℕ) ∧ (∀ i : Fin 1, 1 ≤ ![1] i) ∧
    (∏ i : Fin 1, ![7] i ^ ![1] i) = 7 ∧
    1 ≤ 6 ∧ 6 ≤ 7 - 1 ∧ Nat.Coprime 7 (7 * 0 + 6) ∧
    6 ≤ 7 * (7 * 0 + 6) ∧ 6 ≤ 7 * (7 * 0 + (7 - 6)) ∧
    (1 ≤ 1 ∧ 1 ≤ 7 - 1 ∧ 7 ∣ 1 * 6 + 1 ∧
      ∀ r' : ℕ, 1 ≤ r' ∧ r' ≤ 7 - 1 ∧ 7 ∣ r' * 6 + 1 → r' = 1) ∧
    (IsNontrivialIdempotent ((1 * (7 * 0 + 6) + 1 : ℕ) : ZMod (7 * (7 * 0 + 6))) ∧
      IsNontrivialIdempotent (((7 - 1) * (7 * 0 + 6) : ℕ) : ZMod (7 * (7 * 0 + 6)))) ∧
    ¬ (IsNontrivialIdempotent
        (((7 - 1) * (7 * 0 + (7 - 6)) + 1 : ℕ) : ZMod (7 * (7 * 0 + (7 - 6)))) ∧
      IsNontrivialIdempotent
        ((1 * (7 * 0 + (7 - 6)) : ℕ) : ZMod (7 * (7 * 0 + (7 - 6))))) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i; norm_num,
    fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; norm_num,
    by rw [Fin.prod_univ_one]; norm_num,
    by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, fun r' hr' ↦ by omega⟩,
    ⟨by decide, by decide⟩, by decide⟩

/-- Backward counterexample (`p = 7`, `s = 0`, `t = 1`, `r = 6`): both moduli `7` and `42` are
`≥ 6`, `r = 6` is unique with `1 ≤ r ≤ 6` and `7 ∣ r * 1 + 1`, the `ZMod 7` pair fails
nontriviality, and the reflected `ZMod 42` pair consists of nontrivial idempotents. -/
theorem counterexample_theorem_3_2_backward :
    1 ≤ (1 : ℕ) ∧ (∀ i : Fin 1, (![7] i).Prime) ∧
    Function.Injective (![7] : Fin 1 → ℕ) ∧ (∀ i : Fin 1, 1 ≤ ![1] i) ∧
    (∏ i : Fin 1, ![7] i ^ ![1] i) = 7 ∧
    1 ≤ 1 ∧ 1 ≤ 7 - 1 ∧ Nat.Coprime 7 (7 * 0 + 1) ∧
    6 ≤ 7 * (7 * 0 + 1) ∧ 6 ≤ 7 * (7 * 0 + (7 - 1)) ∧
    (1 ≤ 6 ∧ 6 ≤ 7 - 1 ∧ 7 ∣ 6 * 1 + 1 ∧
      ∀ r' : ℕ, 1 ≤ r' ∧ r' ≤ 7 - 1 ∧ 7 ∣ r' * 1 + 1 → r' = 6) ∧
    ¬ (IsNontrivialIdempotent ((6 * (7 * 0 + 1) + 1 : ℕ) : ZMod (7 * (7 * 0 + 1))) ∧
      IsNontrivialIdempotent (((7 - 6) * (7 * 0 + 1) : ℕ) : ZMod (7 * (7 * 0 + 1)))) ∧
    (IsNontrivialIdempotent
        (((7 - 6) * (7 * 0 + (7 - 1)) + 1 : ℕ) : ZMod (7 * (7 * 0 + (7 - 1)))) ∧
      IsNontrivialIdempotent
        ((6 * (7 * 0 + (7 - 1)) : ℕ) : ZMod (7 * (7 * 0 + (7 - 1))))) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i; norm_num,
    fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; norm_num,
    by rw [Fin.prod_univ_one]; norm_num,
    by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, fun r' hr' ↦ by omega⟩,
    by decide, ⟨by decide, by decide⟩⟩

/-- Counterexample in `ZMod 30` (`k = 2`, `p = 2 * 3 = 6`, `m = 5`, `s = 0`, `t = 5`, `r = 3`,
`n = 30 ≥ 6`): `(3 * 5 + 1 : ZMod 30)` and `((6 - 3) * 5 : ZMod 30)` are nontrivial idempotents,
yet `¬ Nat.Coprime 6 3`, `¬ Nat.Coprime 6 (3 * 5)`, and `¬ (6 ∣ 3 * 5 + 1)`. -/
theorem counterexample_theorem_3_3 :
    1 ≤ (2 : ℕ) ∧ (∀ i : Fin 2, (![2, 3] i).Prime) ∧
    Function.Injective (![2, 3] : Fin 2 → ℕ) ∧ (∀ i : Fin 2, 1 ≤ ![1, 1] i) ∧
    (∏ i : Fin 2, ![2, 3] i ^ ![1, 1] i) = 6 ∧ 6 * 5 = 30 ∧ 6 ≤ 30 ∧ 2 ≤ 5 ∧
    (∀ i : Fin 2, Nat.Coprime (![2, 3] i) 5) ∧
    5 = 6 * 0 + 5 ∧ 1 ≤ 5 ∧ 5 ≤ 6 - 1 ∧ 1 ≤ 3 ∧ 3 ≤ 6 - 1 ∧
    IsNontrivialIdempotent ((3 * 5 + 1 : ℕ) : ZMod 30) ∧
    IsNontrivialIdempotent (((6 - 3) * 5 : ℕ) : ZMod 30) ∧
    ¬ Nat.Coprime 6 3 ∧ ¬ Nat.Coprime 6 (3 * 5) ∧ ¬ (6 ∣ 3 * 5 + 1) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.prod_univ_two]; norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> decide,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by norm_num⟩

end Papers.arxiv_2410_14576
