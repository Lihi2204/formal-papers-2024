module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuqiang Liu, Guihai Yu, Lihua Feng,
   Yongjiang Wu, "Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
   and its Analogue on Vector Spaces", arXiv:2403.04139 (v1), https://arxiv.org/abs/2403.04139.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.Hsieh
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_04139.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Vector-Space Intersection Theorems, Gaussian Binomial Bounds, and `q`-LYM (`arXiv:2403.04139v1`)

This module formalizes the classical vector-space intersection theorems from Section 1 (Theorems
1.11--1.14), the Gaussian binomial monotonicity and tail lemmas (Lemmas 3.1 and 3.2), Bey's
`q`-LYM inequality and bounded-dimension Sperner corollary (Theorems 3.3 and 3.4), and the
`q`-analogue Sperner theorem (Theorem 4.1) of `arXiv:2403.04139v1`.

## Main declarations

- `Papers.arxiv_2403_04139.lem3_1`, `Papers.arxiv_2403_04139.lem3_2`: symmetry, strict
  unimodality up to `n / 2`, and strict tail sum bound for Gaussian binomial coefficients
  (`\label{lem3.1}`, `main.tex:700-734`).
- `Papers.arxiv_2403_04139.thm1_11`: Deza--Frankl / Greene--Kleitman / Hsieh `q`-Erdős--Ko--Rado
  upper bound (`\label{thm1.11}`, `main.tex:254-259`).
- `Papers.arxiv_2403_04139.thm1_12_counterexample`, `Papers.arxiv_2403_04139.thm1_12`:
  counterexample when `k < #L` over `𝔽₂⁵` and sharp Frankl--Graham theorem under `#L ≤ k`
  (`\label{thm1.12}`, `main.tex:267-272`).
- `Papers.arxiv_2403_04139.thm1_13`: Lefmann / Qian--Ray-Chaudhuri nonuniform subspace
  `L`-intersecting theorem (`\label{thm1.13}`, `main.tex:279-285`).
- `Papers.arxiv_2403_04139.thm1_14`: Alon--Babai--Suzuki `K`-dimension subspace `L`-intersecting
  theorem (`\label{thm1.14}`, `main.tex:291-296`).
- `Papers.arxiv_2403_04139.thm3_3`, `Papers.arxiv_2403_04139.thm3_4`,
  `Papers.arxiv_2403_04139.thm4_1`: Bey's `q`-LYM inequality, bounded-dimension Sperner theorem
  with equality rigidity, and the `q`-analogue Sperner theorem (`\label{thm3.3}`,
  `main.tex:751-769,840-843`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 254--296, 700--769, and
  840--843: `\label{thm1.11}`--`\label{thm1.14}`, and `\label{thm4.1}`.

## Formalization Notes

- `\label{thm1.12}` (`main.tex:267-272`) omits `s ≤ k` (`#L ≤ k`); for `q = 2, n = 5, k = 2` and
  `L = {0, 1, 2, 3}` (`s = 4`), all `2`-dimensional subspaces of `𝔽₂⁵` form an `L`-intersecting
  family of size `qBinom 2 5 2 = 155 > 31 = qBinom 2 5 4` (`thm1_12_counterexample`). Repaired with
  the sharp hypothesis `#L ≤ k` in `thm1_12`.
-/

public section

namespace Papers.arxiv_2403_04139

open Finset

section GaussianBinomialLemmas

/-- Strict monotonicity step `qBinom q n k < qBinom q n (k + 1)` for `2 ≤ q` and
`k + 1 ≤ n / 2` (`main.tex:714-719`). -/
theorem qBinom_lt_succ_of_le_half {q n k : ℕ} (hq : 2 ≤ q) (hk : k + 1 ≤ n / 2) :
    qBinom q n k < qBinom q n (k + 1) := by
  have hmul := qBinom_mul_pow_sub_one q n k
  have hk_lt : k + 1 < n - k := by omega
  have hpow_lt : q ^ (k + 1) < q ^ (n - k) :=
    Nat.pow_lt_pow_right (by omega : 1 < q) hk_lt
  have hq1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub_lt : q ^ (k + 1) - 1 < q ^ (n - k) - 1 := by omega
  have hpos : 0 < qBinom q n k := Nat.qBinom_pos q (by omega : k ≤ n)
  have hprod_lt : qBinom q n k * (q ^ (k + 1) - 1) < qBinom q n (k + 1) * (q ^ (k + 1) - 1) := by
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_left hsub_lt hpos
  by_contra hnot
  have hle : qBinom q n (k + 1) ≤ qBinom q n k := Nat.le_of_not_lt hnot
  have := Nat.mul_le_mul_right (q ^ (k + 1) - 1) hle
  omega

/-- Strict monotonicity `qBinom q n k < qBinom q n l` for `2 ≤ q` and `k < l ≤ n / 2`. -/
theorem qBinom_lt_qBinom_of_lt_of_le_half {q n k l : ℕ} (hq : 2 ≤ q) (hkl : k < l)
    (hl : l ≤ n / 2) :
    qBinom q n k < qBinom q n l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = k + (d + 1) := ⟨l - k - 1, by omega⟩
  clear hkl
  induction d with
  | zero => exact qBinom_lt_succ_of_le_half hq hl
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := qBinom_lt_succ_of_le_half (k := k + (d + 1)) hq (by omega)
    exact h1.trans h2

/-- Weak monotonicity `qBinom q n k ≤ qBinom q n l` for `2 ≤ q` and `k ≤ l ≤ n / 2`. -/
theorem qBinom_le_qBinom_of_le_of_le_half {q n k l : ℕ} (hq : 2 ≤ q) (hkl : k ≤ l)
    (hl : l ≤ n / 2) :
    qBinom q n k ≤ qBinom q n l := by
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · exact le_rfl
  · exact (qBinom_lt_qBinom_of_lt_of_le_half hq hlt hl).le

/-- Every Gaussian binomial coefficient `qBinom q n k` (`2 ≤ q`) is bounded above by the middle
Gaussian binomial coefficient `qBinom q n (n / 2)`. -/
theorem qBinom_le_middle {q n k : ℕ} (hq : 2 ≤ q) :
    qBinom q n k ≤ qBinom q n (n / 2) := by
  by_cases hkn : k ≤ n
  · by_cases hk : k ≤ n / 2
    · exact qBinom_le_qBinom_of_le_of_le_half hq hk le_rfl
    · rw [← qBinom_symm q hkn]
      exact qBinom_le_qBinom_of_le_of_le_half hq (by omega : n - k ≤ n / 2) le_rfl
  · rw [qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hkn)]
    exact Nat.zero_le _

/-- **Lemma 3.1** (`\label{lem3.1}`, `main.tex:700-704`): for `2 ≤ q` and `k < l ≤ n / 2`,
(i) `qBinom q n k = qBinom q n (n - k)` and (ii) `qBinom q n k < qBinom q n l`. -/
theorem lem3_1 {q n k l : ℕ} (hq : 2 ≤ q) (hkl : k < l) (hl : l ≤ n / 2) :
    qBinom q n k = qBinom q n (n - k) ∧ qBinom q n k < qBinom q n l :=
  ⟨(qBinom_symm q (by omega : k ≤ n)).symm, qBinom_lt_qBinom_of_lt_of_le_half hq hkl hl⟩

/-- **Lemma 3.2** (`\label{lem3.2}`, `main.tex:729-734`): for `1 ≤ s`, `2 ≤ q`, and
`2 * s + 1 ≤ n`, `∑ j ∈ range (s + 1), qBinom q (n - 1) j < qBinom q n s`. -/
theorem lem3_2 {q s n : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hn : 2 * s + 1 ≤ n) :
    ∑ j ∈ range (s + 1), qBinom q (n - 1) j < qBinom q n s := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hn' : 2 * (m + 1) ≤ n' := by omega
  have hhalf : m + 1 ≤ n' / 2 := by omega
  have hsum_low : ∑ j ∈ range m, qBinom q n' j ≤ m * qBinom q n' (m + 1) := by
    calc ∑ j ∈ range m, qBinom q n' j
      _ ≤ ∑ _ ∈ range m, qBinom q n' (m + 1) :=
        sum_le_sum fun j hj ↦
          qBinom_le_qBinom_of_le_of_le_half hq (by have := mem_range.mp hj; omega) hhalf
      _ = m * qBinom q n' (m + 1) := by simp
  have hpow : m + 1 < q ^ (m + 1) :=
    (Nat.lt_two_pow_self (n := m + 1)).trans_le (Nat.pow_le_pow_left hq (m + 1))
  have hqb_pos : 0 < qBinom q n' (m + 1) := Nat.qBinom_pos q (by omega : m + 1 ≤ n')
  rw [sum_range_succ, sum_range_succ, qBinom_succ_succ]
  calc (∑ x ∈ range m, qBinom q n' x) + qBinom q n' m + qBinom q n' (m + 1)
    _ ≤ m * qBinom q n' (m + 1) + qBinom q n' m + qBinom q n' (m + 1) := by omega
    _ = (m + 1) * qBinom q n' (m + 1) + qBinom q n' m := by ring
    _ < q ^ (m + 1) * qBinom q n' (m + 1) + qBinom q n' m :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hpow hqb_pos) _

end GaussianBinomialLemmas

section SubspaceErdosKoRadoAndPolynomial

/-- **Theorem 1.11** (`\label{thm1.11}`, `main.tex:254-259`, Deza--Frankl / Greene--Kleitman /
Hsieh): over a finite field `F` of order `q = Fintype.card F` with `2 * k ≤ Module.finrank F W`, if
`𝒱` is a family of `k`-dimensional subspaces of `W` such that `0 < Module.finrank F (U ⊓ V)` for
all distinct `U, V ∈ 𝒱`, then `#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W - 1) (k - 1)`. -/
theorem thm1_11 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {k : ℕ} (h2k : 2 * k ≤ Module.finrank F W)
    {𝒱 : Finset (Submodule F W)} (hdim : ∀ V ∈ 𝒱, Module.finrank F V = k)
    (hpos : ∀ ⦃U⦄, U ∈ 𝒱 → ∀ ⦃V⦄, V ∈ 𝒱 → U ≠ V →
      0 < Module.finrank F (U ⊓ V : Submodule F W)) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W - 1) (k - 1) := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : 𝒱 ⊆ {⊥} := by
      intro V hV
      exact mem_singleton.mpr (Submodule.finrank_eq_zero.mp (hdim V hV))
    calc #𝒱 ≤ #{(⊥ : Submodule F W)} := card_le_card hsub
      _ = 1 := card_singleton _
      _ = qBinom (Fintype.card F) (Module.finrank F W - 1) 0 := (qBinom_zero_right _ _).symm
  · have hint : Submodule.IsIntersectingFamily (𝒱 : Set (Submodule F W)) := by
      intro U hU V hV hbot
      have h0 : Module.finrank F (U ⊓ V : Submodule F W) = 0 := by
        rw [hbot, finrank_bot]
      by_cases hUV : U = V
      · subst hUV
        rw [inf_idem, hdim U hU] at h0
        omega
      · have := hpos hU hV hUV
        omega
    exact GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily hk h2k
      (fun U hU ↦ hdim U hU) hint

/-- Boundary counterexample to `\label{thm1.12}` (`main.tex:267-272`) when `#L ≤ k` is omitted:
over `F = ZMod 2` and `W = Fin 5 → ZMod 2` (`q = 2, n = 5`), for `k = 2` and `L = {0, 1, 2, 3}`
(`#L = 4 > k`), the family `𝒱` of all `2`-dimensional subspaces of `W` is `L`-intersecting, yet
`#𝒱 = qBinom 2 5 2 = 155 > 31 = qBinom 2 5 4`. -/
theorem thm1_12_counterexample :
    ∃ (L : Finset ℕ) (𝒱 : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      #L = 4 ∧
      (∀ V ∈ 𝒱, Module.finrank (ZMod 2) V = 2) ∧
      IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) ∧
      ¬ (#𝒱 ≤ qBinom (Fintype.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 5 → ZMod 2)) #L) := by
  classical
  let L : Finset ℕ := {0, 1, 2, 3}
  let 𝒱 : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    univ.filter fun V : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦ Module.finrank (ZMod 2) V = 2
  refine ⟨L, 𝒱, by decide, ?_, ?_, ?_⟩
  · intro V hV
    exact (mem_filter.mp hV).2
  · rw [isSubspaceIntersectingOf_iff]
    intro U hU V _ _
    have hU2 : Module.finrank (ZMod 2) U = 2 := (mem_filter.mp (mem_coe.mp hU)).2
    have hle : Module.finrank (ZMod 2) (U ⊓ V : Submodule (ZMod 2) (Fin 5 → ZMod 2)) ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans_eq hU2
    change Module.finrank (ZMod 2) (U ⊓ V : Submodule (ZMod 2) (Fin 5 → ZMod 2)) ∈
      ({0, 1, 2, 3} : Finset ℕ)
    simp only [mem_insert, mem_singleton]
    omega
  · have hcard : #𝒱 = qBinom 2 5 2 := by
      have hc := Submodule.card_finrank_eq (F := ZMod 2) (V := Fin 5 → ZMod 2) 2
      rw [ZMod.card, Module.finrank_fin_fun] at hc
      exact hc
    rw [hcard, ZMod.card, Module.finrank_fin_fun, show #L = 4 by decide]
    decide

/-- Monic `q`-falling polynomial `∏ i ∈ range j, (X - C (q^i))` in `Polynomial ℚ`. -/
private noncomputable def qFallPoly (q j : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range j, (Polynomial.X - Polynomial.C ((q : ℚ) ^ i))

private lemma qFallPoly_monic_and_natDegree (q j : ℕ) :
    (qFallPoly q j).Monic ∧ (qFallPoly q j).natDegree = j := by
  induction j with
  | zero =>
    simp [qFallPoly, Polynomial.monic_one]
  | succ j ih =>
    have hlin_monic : (Polynomial.X - Polynomial.C ((q : ℚ) ^ j)).Monic :=
      Polynomial.monic_X_sub_C _
    have hlin_deg : (Polynomial.X - Polynomial.C ((q : ℚ) ^ j)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hmul : qFallPoly q (j + 1) =
        qFallPoly q j * (Polynomial.X - Polynomial.C ((q : ℚ) ^ j)) := by
      rw [qFallPoly, prod_range_succ, ← qFallPoly]
    rw [hmul]
    exact ⟨ih.1.mul hlin_monic, by rw [ih.1.natDegree_mul hlin_monic, ih.2, hlin_deg]⟩

/-- Every polynomial `P : Polynomial ℚ` with `P.natDegree ≤ m` expands as a `ℚ`-linear combination
of `{qFallPoly q j}_{j ≤ m}`. -/
private lemma exists_eq_sum_qFallPoly (q : ℕ) {m : ℕ} {P : Polynomial ℚ}
    (hdeg : P.natDegree ≤ m) :
    ∃ a : ℕ → ℚ, P = ∑ j ∈ range (m + 1), Polynomial.C (a j) * qFallPoly q j := by
  induction m generalizing P with
  | zero =>
    refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    rw [range_one, sum_singleton, qFallPoly, prod_range_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
  | succ m ih =>
    let c : ℚ := P.coeff (m + 1)
    let P' : Polynomial ℚ := P - Polynomial.C c * qFallPoly q (m + 1)
    obtain ⟨hmon, hnat⟩ := qFallPoly_monic_and_natDegree q (m + 1)
    have hdeg' : P'.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp only [P', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
      · have hlead : (qFallPoly q (m + 1)).coeff (m + 1) = 1 := by
          have hl : (qFallPoly q (m + 1)).leadingCoeff = 1 := hmon
          rw [Polynomial.leadingCoeff, hnat] at hl
          exact hl
        rw [hlead, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hnat.trans_lt hgt), mul_zero, sub_zero]
    obtain ⟨a', ha'⟩ := ih hdeg'
    refine ⟨fun j ↦ if j = m + 1 then c else a' j, ?_⟩
    rw [sum_range_succ]
    simp only [↓reduceIte]
    have hsum_congr :
        ∑ x ∈ range (m + 1), Polynomial.C (if x = m + 1 then c else a' x) * qFallPoly q x =
          ∑ x ∈ range (m + 1), Polynomial.C (a' x) * qFallPoly q x := by
      refine sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ m + 1 := (mem_range.mp hx).ne
      simp [hne]
    rw [hsum_congr, ← ha']
    simp [P']

/-- Evaluation of `qFallPoly q j` at `q^d` equals `qBinom q d j` up to a nonzero `d`-independent
scalar (`2 ≤ q`). -/
private lemma qBinom_mul_prod_eq_eval_qFallPoly {q : ℕ} (hq : 2 ≤ q) (d j : ℕ) :
    ((qBinom q d j : ℕ) : ℚ) * (∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1)) =
      Polynomial.eval ((q : ℚ) ^ d) (qFallPoly q j) := by
  rw [qFallPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hdj : d < j + 1
    · rw [qBinom_eq_zero_of_lt q hdj, Nat.cast_zero, zero_mul]
      symm
      exact Finset.prod_eq_zero (mem_range.mpr hdj) (sub_self _)
    · have hjd : j + 1 ≤ d := Nat.not_lt.mp hdj
      have hmul_nat := qBinom_mul_pow_sub_one q d j
      have hq1 : 1 ≤ q ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      have hq2 : 1 ≤ q ^ (d - j) := Nat.one_le_pow _ _ (by omega)
      have hmul_rat : ((qBinom q d (j + 1) : ℕ) : ℚ) * ((q : ℚ) ^ (j + 1) - 1) =
          ((qBinom q d j : ℕ) : ℚ) * ((q : ℚ) ^ (d - j) - 1) := by
        have hcast : ((qBinom q d (j + 1) * (q ^ (j + 1) - 1) : ℕ) : ℚ) =
            ((qBinom q d j * (q ^ (d - j) - 1) : ℕ) : ℚ) := congrArg Nat.cast hmul_nat
        push_cast [hq1, hq2] at hcast
        exact hcast
      have hpow_split : (q : ℚ) ^ j * ((q : ℚ) ^ (d - j) - 1) =
          (q : ℚ) ^ d - (q : ℚ) ^ j := by
        have hadd : j + (d - j) = d := by omega
        calc (q : ℚ) ^ j * ((q : ℚ) ^ (d - j) - 1)
          _ = (q : ℚ) ^ j * (q : ℚ) ^ (d - j) - (q : ℚ) ^ j := by ring
          _ = (q : ℚ) ^ (j + (d - j)) - (q : ℚ) ^ j := by rw [← pow_add]
          _ = (q : ℚ) ^ d - (q : ℚ) ^ j := by rw [hadd]
      rw [prod_range_succ, prod_range_succ]
      calc ((qBinom q d (j + 1) : ℕ) : ℚ) *
            ((∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1)) *
              ((q : ℚ) ^ j * ((q : ℚ) ^ (j + 1) - 1)))
        _ = (((qBinom q d (j + 1) : ℕ) : ℚ) * ((q : ℚ) ^ (j + 1) - 1)) *
              (q : ℚ) ^ j * (∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1)) := by ring
        _ = (((qBinom q d j : ℕ) : ℚ) * (∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1))) *
              ((q : ℚ) ^ j * ((q : ℚ) ^ (d - j) - 1)) := by
            rw [hmul_rat]; ring
        _ = (∏ i ∈ range j, ((q : ℚ) ^ d - (q : ℚ) ^ i)) *
              ((q : ℚ) ^ d - (q : ℚ) ^ j) := by rw [ih, hpow_split]

/-- Indicator function `X ↦ if U ≤ X then 1 else 0` in `Submodule F W → ℚ`. -/
private noncomputable def subspaceInd {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    (U : Submodule F W) : Submodule F W → ℚ := by
  classical
  exact fun X ↦ if U ≤ X then 1 else 0

/-- Subspace of `Submodule F W → ℚ` spanned by `subspaceInd U` over all `U` of dimension `≤ s`. -/
private noncomputable def lowDimSubspaceSpan (F W : Type*) [Field F]
    [AddCommGroup W] [Module F W] [Fintype W] (s : ℕ) :
    Submodule ℚ (Submodule F W → ℚ) := by
  classical
  exact Submodule.span ℚ
    ((univ.filter fun U : Submodule F W ↦ Module.finrank F U ≤ s).image subspaceInd :
      Set (Submodule F W → ℚ))

private lemma card_filter_finrank_le_eq_sum_qBinom (F W : Type*) [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] (s : ℕ)
    [DecidablePred fun U : Submodule F W ↦ Module.finrank F U ≤ s] :
    #(univ.filter fun U : Submodule F W ↦ Module.finrank F U ≤ s) =
      ∑ j ∈ range (s + 1), qBinom (Fintype.card F) (Module.finrank F W) j := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpart :
      (univ.filter fun U : Submodule F W ↦ Module.finrank F U ≤ s) =
        (range (s + 1)).biUnion
          (fun j ↦ univ.filter fun U : Submodule F W ↦ Module.finrank F U = j) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨Module.finrank F U, h, rfl⟩, fun ⟨_, hj, hU⟩ ↦ hU ▸ hj⟩
  have hdisj :
      (↑(range (s + 1)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ univ.filter fun U : Submodule F W ↦ Module.finrank F U = j) := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.mpr fun U h₁ h₂ ↦ ?_
    exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [hpart, card_biUnion hdisj]
  exact sum_congr rfl fun j _ ↦ Submodule.card_finrank_eq j

private lemma finrank_lowDimSubspaceSpan_le (F W : Type*) [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] (s : ℕ) :
    Module.finrank ℚ (lowDimSubspaceSpan F W s) ≤
      ∑ j ∈ range (s + 1), qBinom (Fintype.card F) (Module.finrank F W) j := by
  classical
  let B : Finset (Submodule F W → ℚ) :=
    (univ.filter fun U : Submodule F W ↦ Module.finrank F U ≤ s).image subspaceInd
  have hspan : lowDimSubspaceSpan F W s = Submodule.span ℚ (B : Set (Submodule F W → ℚ)) := by
    simp [lowDimSubspaceSpan, B]
  rw [hspan]
  exact (finrank_span_finset_le_card B).trans
    (card_image_le.trans_eq (card_filter_finrank_le_eq_sum_qBinom F W s))

private lemma eval_inf_mem_lowDimSubspaceSpan {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {s : ℕ} (V : Submodule F W)
    {P : Polynomial ℚ} (hdeg : P.natDegree ≤ s) :
    (fun X : Submodule F W ↦
      Polynomial.eval ((Fintype.card F : ℚ) ^ Module.finrank F ↥(V ⊓ X)) P) ∈
      lowDimSubspaceSpan F W s := by
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨a, rfl⟩ := exists_eq_sum_qFallPoly q hdeg
  have hqb_mem : ∀ j ∈ range (s + 1),
      (fun X : Submodule F W ↦ ((qBinom q (Module.finrank F ↥(V ⊓ X)) j : ℕ) : ℚ)) ∈
        lowDimSubspaceSpan F W s := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    let S : Finset (Submodule F W) :=
      univ.filter fun U : Submodule F W ↦ U ≤ V ∧ Module.finrank F U = j
    have hfun_eq :
        (fun X : Submodule F W ↦ ((qBinom q (Module.finrank F ↥(V ⊓ X)) j : ℕ) : ℚ)) =
          ∑ U ∈ S, subspaceInd U := by
      ext X
      simp only [Finset.sum_apply, subspaceInd]
      have hcard := Submodule.card_le_and_finrank_eq (V ⊓ X) j
      change _ = qBinom q (Module.finrank F ↥(V ⊓ X)) j at hcard
      have hfilt : (univ.filter fun U : Submodule F W ↦ U ≤ V ⊓ X ∧ Module.finrank F U = j) =
          S.filter (fun U ↦ U ≤ X) := by
        ext U
        simp only [S, mem_filter, mem_univ, true_and, le_inf_iff]
        tauto
      rw [← hcard, hfilt, Finset.sum_boole]
    rw [hfun_eq]
    refine Submodule.sum_mem _ fun U hU ↦ Submodule.subset_span ?_
    refine mem_coe.mpr (mem_image_of_mem subspaceInd (mem_filter.mpr ⟨mem_univ U, ?_⟩))
    rw [(mem_filter.mp hU).2.2]
    exact hjs
  have hfn_eq :
      (fun X : Submodule F W ↦
        Polynomial.eval ((q : ℚ) ^ Module.finrank F ↥(V ⊓ X))
          (∑ j ∈ range (s + 1), Polynomial.C (a j) * qFallPoly q j)) =
        ∑ j ∈ range (s + 1),
          (a j * ∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1)) •
            (fun X : Submodule F W ↦ ((qBinom q (Module.finrank F ↥(V ⊓ X)) j : ℕ) : ℚ)) := by
    ext X
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← qBinom_mul_prod_eq_eval_qFallPoly hq (Module.finrank F ↥(V ⊓ X)) j]
    ring
  rw [hfn_eq]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hqb_mem j hj)

private lemma subspaceInd_mul_eval_mem_lowDimSubspaceSpan {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {s m : ℕ} {I : Submodule F W}
    (hI : Module.finrank F I + m ≤ s) {Q : Polynomial ℚ} (hdeg : Q.natDegree ≤ m) :
    (fun X : Submodule F W ↦
      subspaceInd I X *
        Polynomial.eval ((Fintype.card F : ℚ) ^ (Module.finrank F X - Module.finrank F I)) Q) ∈
      lowDimSubspaceSpan F W s := by
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set dI : ℕ := Module.finrank F I
  obtain ⟨a, rfl⟩ := exists_eq_sum_qFallPoly q hdeg
  have hqb_mem : ∀ j ∈ range (m + 1),
      (fun X : Submodule F W ↦
        subspaceInd I X * ((qBinom q (Module.finrank F X - dI) j : ℕ) : ℚ)) ∈
        lowDimSubspaceSpan F W s := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    let S : Finset (Submodule F W) :=
      univ.filter fun U : Submodule F W ↦ I ≤ U ∧ Module.finrank F U = dI + j
    have hfun_eq :
        (fun X : Submodule F W ↦
          subspaceInd I X * ((qBinom q (Module.finrank F X - dI) j : ℕ) : ℚ)) =
          ∑ U ∈ S, subspaceInd U := by
      ext X
      simp only [Finset.sum_apply, subspaceInd]
      split_ifs with hIX
      · rw [one_mul]
        have hcard := Submodule.card_le_and_le_and_finrank_eq hIX j
        change _ = qBinom q (Module.finrank F X - dI) j at hcard
        have hfilt :
            (univ.filter fun U : Submodule F W ↦
              I ≤ U ∧ U ≤ X ∧ Module.finrank F U = dI + j) = S.filter (fun U ↦ U ≤ X) := by
          ext U
          simp only [S, dI, mem_filter, mem_univ, true_and]
          tauto
        rw [← hcard, hfilt, Finset.sum_boole]
      · rw [zero_mul]
        symm
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        have hIU : I ≤ U := (mem_filter.mp hU).2.1
        have hUX : ¬ U ≤ X := fun h ↦ hIX (hIU.trans h)
        simp [hUX]
    rw [hfun_eq]
    refine Submodule.sum_mem _ fun U hU ↦ Submodule.subset_span ?_
    refine mem_coe.mpr (mem_image_of_mem subspaceInd (mem_filter.mpr ⟨mem_univ U, ?_⟩))
    rw [(mem_filter.mp hU).2.2]
    omega
  have hfn_eq :
      (fun X : Submodule F W ↦
        subspaceInd I X *
          Polynomial.eval ((q : ℚ) ^ (Module.finrank F X - dI))
            (∑ j ∈ range (m + 1), Polynomial.C (a j) * qFallPoly q j)) =
        ∑ j ∈ range (m + 1),
          (a j * ∏ i ∈ range j, (q : ℚ) ^ i * ((q : ℚ) ^ (i + 1) - 1)) •
            (fun X : Submodule F W ↦
              subspaceInd I X * ((qBinom q (Module.finrank F X - dI) j : ℕ) : ℚ)) := by
    ext X
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← qBinom_mul_prod_eq_eval_qFallPoly hq (Module.finrank F X - dI) j]
    ring
  rw [hfn_eq]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hqb_mem j hj)

private lemma natDegree_prod_linear_le {ι : Type*} (S : Finset ι) (a b : ι → ℚ) :
    (∏ i ∈ S, (Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i))).natDegree ≤ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [prod_insert hx, card_insert_of_notMem hx]
    have h1 : (Polynomial.C (a x) * Polynomial.X - Polynomial.C (b x)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      refine max_le ?_ (by simp)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- **Theorem 1.13** (`\label{thm1.13}`, `main.tex:279-285`, Lefmann / Qian--Ray-Chaudhuri): over
a finite field `F` of order `q = Fintype.card F`, if `L : Finset ℕ` has size `s = #L` and `𝒱` is
an `L`-intersecting family of subspaces of `W`, then
`#𝒱 ≤ ∑ j ∈ range (#L + 1), qBinom (Fintype.card F) (Module.finrank F W) j`. -/
theorem thm1_13 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {L : Finset ℕ} {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W))) :
    #𝒱 ≤ ∑ j ∈ range (#L + 1), qBinom (Fintype.card F) (Module.finrank F W) j := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set s : ℕ := #L
  let f : ↥𝒱 → Submodule F W → ℚ := fun V X ↦
    ∏ l ∈ L.filter (· < Module.finrank F V.1),
      ((q : ℚ) ^ Module.finrank F ↥(V.1 ⊓ X) - (q : ℚ) ^ l)
  have hf_mem : ∀ V : ↥𝒱, f V ∈ lowDimSubspaceSpan F W s := by
    intro V
    let P : Polynomial ℚ :=
      ∏ l ∈ L.filter (· < Module.finrank F V.1),
        (Polynomial.C 1 * Polynomial.X - Polynomial.C ((q : ℚ) ^ l))
    have hP_deg : P.natDegree ≤ s :=
      (natDegree_prod_linear_le _ _ _).trans (card_filter_le L _)
    have hf_eq : f V = fun X ↦ Polynomial.eval ((q : ℚ) ^ Module.finrank F ↥(V.1 ⊓ X)) P := by
      ext X
      simp [f, P, Polynomial.eval_prod]
    rw [hf_eq]
    exact eval_inf_mem_lowDimSubspaceSpan V.1 hP_deg
  have hf_li : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hnot
    let supp : Finset ↥𝒱 := univ.filter fun V ↦ c V ≠ 0
    obtain ⟨B, hB_mem, hB_min⟩ := supp.exists_min_image (fun V : ↥𝒱 ↦ Module.finrank F V.1)
      (let ⟨V, hV⟩ := hnot; ⟨V, mem_filter.mpr ⟨mem_univ V, hV⟩⟩)
    have heval : ∑ V : ↥𝒱, c V * f V B.1 = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc B.1
    rw [Finset.sum_eq_single B] at heval
    · have hfBB : f B B.1 ≠ 0 := by
        dsimp only [f]
        rw [inf_idem]
        refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
        have hlt : l < Module.finrank F B.1 := (mem_filter.mp hl).2
        have hpow : (q : ℚ) ^ l < (q : ℚ) ^ Module.finrank F B.1 :=
          pow_lt_pow_right₀ (by exact_mod_cast (show 1 < q by omega)) hlt
        exact hpow.ne'
      exact (mem_filter.mp hB_mem).2 ((mul_eq_zero.mp heval).resolve_right hfBB)
    · intro V _ hVB
      by_cases hcV : c V = 0
      · simp [hcV]
      · have hle : Module.finrank F B.1 ≤ Module.finrank F V.1 :=
          hB_min V (mem_filter.mpr ⟨mem_univ V, hcV⟩)
        have hnle : ¬ V.1 ≤ B.1 := fun hsub ↦
          hVB (Subtype.ext (Submodule.eq_of_le_of_finrank_le hsub hle))
        have hinf_lt : Module.finrank F ↥(V.1 ⊓ B.1) < Module.finrank F V.1 := by
          refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq ↦ ?_
          have hinf_eq : V.1 ⊓ B.1 = V.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left heq
          exact hnle (inf_eq_left.mp hinf_eq)
        have hmemL : Module.finrank F ↥(V.1 ⊓ B.1) ∈ L :=
          mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱 V.2 B.2 fun h ↦ hVB (Subtype.ext h))
        have hfilt : Module.finrank F ↥(V.1 ⊓ B.1) ∈ L.filter (· < Module.finrank F V.1) :=
          mem_filter.mpr ⟨hmemL, hinf_lt⟩
        have hfVB : f V B.1 = 0 := Finset.prod_eq_zero hfilt (by simp)
        rw [hfVB, mul_zero]
    · exact fun h ↦ absurd (mem_univ B) h
  let fSub : ↥𝒱 → lowDimSubspaceSpan F W s := fun V ↦ ⟨f V, hf_mem V⟩
  have hfSub_li : LinearIndependent ℚ fSub := by
    rw [Fintype.linearIndependent_iff] at hf_li ⊢
    exact fun c hc V ↦ hf_li c (by simpa [fSub] using congrArg Subtype.val hc) V
  have hdim := hfSub_li.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  exact hdim.trans (finrank_lowDimSubspaceSpan_le F W s)

/-- **Theorem 1.14** (`\label{thm1.14}`, `main.tex:291-296`, Alon--Babai--Suzuki): let `L : Finset
ℕ` have size `s = #L` and `K : Finset ℕ` have size `r = #K` satisfying
`(#L : ℤ) - (#K : ℤ) < (k : ℤ)` for every `k ∈ K`. If `𝒱` is an `L`-intersecting family of
subspaces of `W` over `F` with `Module.finrank F V ∈ K` for every `V ∈ 𝒱`, then
`#𝒱 ≤ ∑ j ∈ Ico (#L + 1 - #K) (#L + 1), qBinom (Fintype.card F) (Module.finrank F W) j`. -/
theorem thm1_14 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {L K : Finset ℕ} (hK : ∀ k ∈ K, (#L : ℤ) - (#K : ℤ) < (k : ℤ))
    {𝒱 : Finset (Submodule F W)} (hVK : ∀ V ∈ 𝒱, Module.finrank F V ∈ K)
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W))) :
    #𝒱 ≤ ∑ j ∈ Ico (#L + 1 - #K) (#L + 1),
      qBinom (Fintype.card F) (Module.finrank F W) j := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set s : ℕ := #L
  set r : ℕ := #K
  by_cases hsr : s < r
  · rw [show s + 1 - r = 0 by omega, Nat.Ico_zero_eq_range]
    exact thm1_13 h𝒱
  push Not at hsr
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hK0 : K = ∅ := card_eq_zero.mp hr0
    have h𝒱0 : 𝒱 = ∅ := eq_empty_iff_forall_notMem.mpr fun V hV ↦ by
      have := hVK V hV; simp [hK0] at this
    simp [h𝒱0]
  let ℐ : Finset (Submodule F W) :=
    univ.filter fun I : Submodule F W ↦ Module.finrank F I ≤ s - r
  let f : ↥𝒱 → Submodule F W → ℚ := fun V X ↦
    ∏ l ∈ L.filter (· < Module.finrank F V.1),
      ((q : ℚ) ^ Module.finrank F ↥(V.1 ⊓ X) - (q : ℚ) ^ l)
  let g : ↥ℐ → Submodule F W → ℚ := fun I X ↦
    subspaceInd I.1 X * ∏ k ∈ K, ((q : ℚ) ^ Module.finrank F X - (q : ℚ) ^ k)
  let fg : ↥𝒱 ⊕ ↥ℐ → Submodule F W → ℚ := Sum.elim f g
  have hfg_mem : ∀ u : ↥𝒱 ⊕ ↥ℐ, fg u ∈ lowDimSubspaceSpan F W s := by
    rintro (V | I)
    · let P : Polynomial ℚ :=
        ∏ l ∈ L.filter (· < Module.finrank F V.1),
          (Polynomial.C 1 * Polynomial.X - Polynomial.C ((q : ℚ) ^ l))
      have hP_deg : P.natDegree ≤ s :=
        (natDegree_prod_linear_le _ _ _).trans (card_filter_le L _)
      have hf_eq : f V = fun X ↦ Polynomial.eval ((q : ℚ) ^ Module.finrank F ↥(V.1 ⊓ X)) P := by
        ext X; simp [f, P, Polynomial.eval_prod]
      change f V ∈ lowDimSubspaceSpan F W s
      rw [hf_eq]
      exact eval_inf_mem_lowDimSubspaceSpan V.1 hP_deg
    · set dI : ℕ := Module.finrank F I.1
      have hdI : dI + r ≤ s := by
        have := (mem_filter.mp I.2).2
        omega
      let Q : Polynomial ℚ :=
        ∏ k ∈ K, (Polynomial.C ((q : ℚ) ^ dI) * Polynomial.X - Polynomial.C ((q : ℚ) ^ k))
      have hQ_deg : Q.natDegree ≤ r := natDegree_prod_linear_le K _ _
      have hg_eq : g I = fun X ↦
          subspaceInd I.1 X * Polynomial.eval ((q : ℚ) ^ (Module.finrank F X - dI)) Q := by
        ext X
        simp only [g, Q, subspaceInd, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        split_ifs with hIX
        · rw [one_mul, one_mul]
          have hle : dI ≤ Module.finrank F X := Submodule.finrank_mono hIX
          refine prod_congr rfl fun k _ ↦ ?_
          rw [← pow_add, show dI + (Module.finrank F X - dI) = Module.finrank F X by omega]
        · rw [zero_mul, zero_mul]
      change g I ∈ lowDimSubspaceSpan F W s
      rw [hg_eq]
      exact subspaceInd_mul_eval_mem_lowDimSubspaceSpan hdI hQ_deg
  have hfg_li : LinearIndependent ℚ fg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_left : ∀ V : ↥𝒱, c (Sum.inl V) = 0 := by
      by_contra! hnot
      let supp : Finset ↥𝒱 := univ.filter fun V ↦ c (Sum.inl V) ≠ 0
      obtain ⟨B, hB_mem, hB_min⟩ := supp.exists_min_image (fun V : ↥𝒱 ↦ Module.finrank F V.1)
        (let ⟨V, hV⟩ := hnot; ⟨V, mem_filter.mpr ⟨mem_univ V, hV⟩⟩)
      have heval : ∑ V : ↥𝒱, c (Sum.inl V) * f V B.1 +
          ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 := by
        simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc B.1
      have hg0 : ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 := by
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        have hprod0 : (∏ k ∈ K, ((q : ℚ) ^ Module.finrank F B.1 - (q : ℚ) ^ k)) = 0 :=
          Finset.prod_eq_zero (hVK B.1 B.2) (by simp)
        simp [g, hprod0]
      rw [hg0, add_zero, Finset.sum_eq_single B] at heval
      · have hfBB : f B B.1 ≠ 0 := by
          dsimp only [f]
          rw [inf_idem]
          refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
          have hlt : l < Module.finrank F B.1 := (mem_filter.mp hl).2
          have hpow : (q : ℚ) ^ l < (q : ℚ) ^ Module.finrank F B.1 :=
            pow_lt_pow_right₀ (by exact_mod_cast (show 1 < q by omega)) hlt
          exact hpow.ne'
        exact (mem_filter.mp hB_mem).2 ((mul_eq_zero.mp heval).resolve_right hfBB)
      · intro V _ hVB
        by_cases hcV : c (Sum.inl V) = 0
        · simp [hcV]
        · have hle : Module.finrank F B.1 ≤ Module.finrank F V.1 :=
            hB_min V (mem_filter.mpr ⟨mem_univ V, hcV⟩)
          have hnle : ¬ V.1 ≤ B.1 := fun hsub ↦
            hVB (Subtype.ext (Submodule.eq_of_le_of_finrank_le hsub hle))
          have hinf_lt : Module.finrank F ↥(V.1 ⊓ B.1) < Module.finrank F V.1 := by
            refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq ↦ ?_
            exact hnle (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left heq))
          have hmemL : Module.finrank F ↥(V.1 ⊓ B.1) ∈ L :=
            mem_coe.mp (isSubspaceIntersectingOf_iff.mp h𝒱 V.2 B.2 fun h ↦ hVB (Subtype.ext h))
          have hfVB : f V B.1 = 0 :=
            Finset.prod_eq_zero (mem_filter.mpr ⟨hmemL, hinf_lt⟩) (by simp)
          rw [hfVB, mul_zero]
      · exact fun h ↦ absurd (mem_univ B) h
    have hc_right : ∀ d : ℕ, ∀ I : ↥ℐ, Module.finrank F I.1 = d → c (Sum.inr I) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro J hJ
        have heval : ∑ V : ↥𝒱, c (Sum.inl V) * f V J.1 +
            ∑ I : ↥ℐ, c (Sum.inr I) * g I J.1 = 0 := by
          simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc J.1
        have hf0 : ∑ V : ↥𝒱, c (Sum.inl V) * f V J.1 = 0 :=
          Finset.sum_eq_zero fun V _ ↦ by simp [hc_left V]
        rw [hf0, zero_add, Finset.sum_eq_single J] at heval
        · have hJ_le : Module.finrank F J.1 ≤ s - r := (mem_filter.mp J.2).2
          have hgJJ : g J J.1 ≠ 0 := by
            simp only [g, subspaceInd, le_rfl, ↓reduceIte, one_mul]
            refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
            have hlt_k : Module.finrank F J.1 < k := by
              have hk_gt := hK k hk
              omega
            have hpow : (q : ℚ) ^ Module.finrank F J.1 < (q : ℚ) ^ k :=
              pow_lt_pow_right₀ (by exact_mod_cast (show 1 < q by omega)) hlt_k
            exact hpow.ne
          exact (mul_eq_zero.mp heval).resolve_right hgJJ
        · intro I _ hIJ
          by_cases hsub : I.1 ≤ J.1
          · have hlt_dim : Module.finrank F I.1 < Module.finrank F J.1 := by
              refine lt_of_le_of_ne (Submodule.finrank_mono hsub) fun heq ↦ ?_
              exact hIJ (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hsub heq))
            rw [ih (Module.finrank F I.1) (hJ ▸ hlt_dim) I rfl, zero_mul]
          · simp [g, subspaceInd, hsub]
        · exact fun h ↦ absurd (mem_univ J) h
    exact Sum.rec hc_left fun I ↦ hc_right (Module.finrank F I.1) I rfl
  let gSub : ↥𝒱 ⊕ ↥ℐ → lowDimSubspaceSpan F W s := fun u ↦ ⟨fg u, hfg_mem u⟩
  have hgSub_li : LinearIndependent ℚ gSub := by
    rw [Fintype.linearIndependent_iff] at hfg_li ⊢
    exact fun c hc u ↦ hfg_li c (by simpa [gSub] using congrArg Subtype.val hc) u
  have hdim := hgSub_li.fintype_card_le_finrank.trans (finrank_lowDimSubspaceSpan_le F W s)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    card_filter_finrank_le_eq_sum_qBinom F W (s - r)] at hdim
  change #𝒱 + ∑ j ∈ range (s - r + 1), qBinom q (Module.finrank F W) j ≤
    ∑ j ∈ range (s + 1), qBinom q (Module.finrank F W) j at hdim
  have hsplit : ∑ j ∈ range (s + 1), qBinom q (Module.finrank F W) j =
      (∑ j ∈ range (s - r + 1), qBinom q (Module.finrank F W) j) +
        ∑ j ∈ Ico (s - r + 1) (s + 1), qBinom q (Module.finrank F W) j := by
    rw [← sum_range_add_sum_Ico _ (by omega : s - r + 1 ≤ s + 1)]
  have hidx : s + 1 - r = s - r + 1 := by omega
  rw [hsplit] at hdim
  rw [hidx]
  change #𝒱 ≤ ∑ j ∈ Ico (s - r + 1) (s + 1), qBinom q (Module.finrank F W) j
  omega

/-- **Theorem 1.12 (Repaired with Sharp `#L ≤ k` Hypothesis)** (`\label{thm1.12}`,
`main.tex:267-272`, Frankl--Graham): over a finite field `F` of order `q = Fintype.card F`, if
`L : Finset ℕ` satisfies `#L ≤ k` and `𝒱` is a `k`-uniform `L`-intersecting family of subspaces of
`W`, then `#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L`. -/
theorem thm1_12 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {k : ℕ} {L : Finset ℕ} (hLk : #L ≤ k)
    {𝒱 : Finset (Submodule F W)} (hdim : ∀ V ∈ 𝒱, Module.finrank F V = k)
    (h𝒱 : IsSubspaceIntersectingOf (L : Set ℕ) (𝒱 : Set (Submodule F W))) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) #L := by
  have h14 := thm1_14 (L := L) (K := {k})
    (fun x hx ↦ by rw [mem_singleton.mp hx, card_singleton]; omega)
    (fun V hV ↦ by rw [mem_singleton, hdim V hV]) h𝒱
  rw [card_singleton, Nat.add_sub_cancel, Nat.Ico_succ_singleton, sum_singleton] at h14
  exact h14

end SubspaceErdosKoRadoAndPolynomial

section SubspaceLYMAndSperner

private lemma qBinom_mul_subdiag_eq {q n k : ℕ} (hq : 2 ≤ q) :
    qBinom q n (k + 1) * qBinom q (k + 1) k = qBinom q n k * qBinom q (n - k) 1 := by
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) ?_
  calc qBinom q n (k + 1) * qBinom q (k + 1) k * (q - 1)
    _ = qBinom q n (k + 1) * (qBinom q (k + 1) k * (q - 1)) := by ring
    _ = qBinom q n (k + 1) * (q ^ (k + 1) - 1) := by rw [qBinom_succ_self_mul_sub_one]
    _ = qBinom q n k * (q ^ (n - k) - 1) := qBinom_mul_pow_sub_one q n k
    _ = qBinom q n k * (qBinom q (n - k) 1 * (q - 1)) := by rw [qBinom_one_right_mul_sub_one]
    _ = qBinom q n k * qBinom q (n - k) 1 * (q - 1) := by ring

/-- **Theorem 3.3** (`\label{thm3.3}`, `main.tex:751-757`, Bey): if `𝒱` is a Sperner family of
subspaces of `W` over a finite field `F` of order `q = Fintype.card F`, then
`∑ k ∈ range (Module.finrank F W + 1), (#(𝒱.filter (dim · = k)) : ℝ) / qBinom q n k ≤ 1`. -/
theorem thm3_3 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSpernerSubspaceFamily (𝒱 : Set (Submodule F W))) :
    (∑ k ∈ range (Module.finrank F W + 1),
      (#(𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k) : ℝ) /
        ((qBinom (Fintype.card F) (Module.finrank F W) k : ℕ) : ℝ)) ≤ 1 := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set n : ℕ := Module.finrank F W
  let layer : ℕ → Finset (Submodule F W) := fun k ↦
    𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k
  let ideal : ℕ → Finset (Submodule F W) := fun k ↦
    univ.filter fun U : Submodule F W ↦ Module.finrank F U = k ∧ ∃ V ∈ 𝒱, U ≤ V
  let shadow : ℕ → Finset (Submodule F W) := fun k ↦
    univ.filter fun U : Submodule F W ↦ Module.finrank F U = k ∧ ∃ V ∈ 𝒱, U < V
  have hdisj_ls : ∀ k, #(layer k) + #(shadow k) ≤ #(ideal k) := by
    intro k
    have hdisj : Disjoint (layer k) (shadow k) := by
      refine disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
      have hU_mem : U ∈ 𝒱 := (mem_filter.mp hU₁).1
      rcases (mem_filter.mp hU₂).2.2 with ⟨V, hV_mem, hUV_lt⟩
      exact isSpernerSubspaceFamily_iff.mp h𝒱 hU_mem hV_mem hUV_lt.ne hUV_lt.le
    have hsub : layer k ∪ shadow k ⊆ ideal k := by
      intro U hU
      rcases mem_union.mp hU with h₁ | h₂
      · exact mem_filter.mpr ⟨mem_univ U, (mem_filter.mp h₁).2, U, (mem_filter.mp h₁).1, le_rfl⟩
      · rcases (mem_filter.mp h₂).2 with ⟨hk, V, hV, hlt⟩
        exact mem_filter.mpr ⟨mem_univ U, hk, V, hV, hlt.le⟩
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card hsub
  have hstep : ∀ k < n,
      (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) +
        (#(ideal (k + 1)) : ℝ) / ((qBinom q n (k + 1) : ℕ) : ℝ) ≤
        (#(ideal k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) := by
    intro k hkn
    let pairs : Finset (Submodule F W × Submodule F W) :=
      (shadow k ×ˢ ideal (k + 1)).filter fun p ↦ p.1 ≤ p.2
    have hlow : #(ideal (k + 1)) * qBinom q (k + 1) k ≤ #pairs := by
      have hfiber : ∀ A ∈ ideal (k + 1),
          qBinom q (k + 1) k ≤ #((shadow k).filter fun U ↦ U ≤ A) := by
        intro A hA
        rcases (mem_filter.mp hA).2 with ⟨hAdim, V, hV, hAV⟩
        have hcard := Submodule.card_le_and_finrank_eq A k
        rw [hAdim] at hcard
        change _ = qBinom q (k + 1) k at hcard
        rw [← hcard]
        refine card_le_card fun U hU ↦ ?_
        rcases (mem_filter.mp hU).2 with ⟨hUA, hUdim⟩
        have hlt_A : U < A := lt_of_le_of_ne hUA fun heq ↦ by
          rw [heq, hAdim] at hUdim; omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ U, hUdim, V, hV, hlt_A.trans_le hAV⟩, hUA⟩
      have hpairs_eq : #pairs = ∑ A ∈ ideal (k + 1), #((shadow k).filter fun U ↦ U ≤ A) := by
        have hbij : #pairs = #((ideal (k + 1)).biUnion
            (fun A ↦ ((shadow k).filter fun U ↦ U ≤ A).image (fun U ↦ (U, A)))) := by
          congr 1; ext ⟨U, A⟩
          simp only [pairs, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hU, hA⟩, hUA⟩
            exact ⟨A, hA, U, ⟨hU, hUA⟩, rfl, rfl⟩
          · rintro ⟨A', hA', U', ⟨hU', hUA'⟩, rfl, rfl⟩
            exact ⟨⟨hU', hA'⟩, hUA'⟩
        have hdisj_A :
            (↑(ideal (k + 1)) : Set (Submodule F W)).PairwiseDisjoint
              (fun A ↦ ((shadow k).filter fun U ↦ U ≤ A).image (fun U ↦ (U, A))) := by
          intro A₁ _ A₂ _ hne
          refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
          rcases mem_image.mp hp₁ with ⟨U₁, _, rfl⟩
          rcases mem_image.mp hp₂ with ⟨U₂, _, h2⟩
          exact hne (Prod.ext_iff.mp h2).2.symm
        rw [hbij, card_biUnion hdisj_A]
        refine sum_congr rfl fun A _ ↦ card_image_of_injective _ fun U₁ U₂ h ↦ (Prod.ext_iff.mp h).1
      rw [hpairs_eq]
      calc #(ideal (k + 1)) * qBinom q (k + 1) k
        _ = ∑ _ ∈ ideal (k + 1), qBinom q (k + 1) k := by simp
        _ ≤ ∑ A ∈ ideal (k + 1), #((shadow k).filter fun U ↦ U ≤ A) := sum_le_sum hfiber
    have hhigh : #pairs ≤ #(shadow k) * qBinom q (n - k) 1 := by
      have hfiber : ∀ U ∈ shadow k,
          #((ideal (k + 1)).filter fun A ↦ U ≤ A) ≤ qBinom q (n - k) 1 := by
        intro U hU
        have hUdim : Module.finrank F U = k := (mem_filter.mp hU).2.1
        have hcard := Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ (⊤ : Submodule F W)) 1
        rw [finrank_top, hUdim] at hcard
        change _ = qBinom q (n - k) 1 at hcard
        rw [← hcard]
        refine card_le_card fun A hA ↦ ?_
        have hA_id := (mem_filter.mp (mem_filter.mp hA).1).2.1
        have hUA := (mem_filter.mp hA).2
        exact mem_filter.mpr ⟨mem_univ A, hUA, le_top, hA_id⟩
      have hpairs_eq : #pairs = ∑ U ∈ shadow k, #((ideal (k + 1)).filter fun A ↦ U ≤ A) := by
        have hbij : #pairs = #((shadow k).biUnion
            (fun U ↦ ((ideal (k + 1)).filter fun A ↦ U ≤ A).image (fun A ↦ (U, A)))) := by
          congr 1; ext ⟨U, A⟩
          simp only [pairs, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hU, hA⟩, hUA⟩
            exact ⟨U, hU, A, ⟨hA, hUA⟩, rfl, rfl⟩
          · rintro ⟨U', hU', A', ⟨hA', hUA'⟩, rfl, rfl⟩
            exact ⟨⟨hU', hA'⟩, hUA'⟩
        have hdisj_U :
            (↑(shadow k) : Set (Submodule F W)).PairwiseDisjoint
              (fun U ↦ ((ideal (k + 1)).filter fun A ↦ U ≤ A).image (fun A ↦ (U, A))) := by
          intro U₁ _ U₂ _ hne
          refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
          rcases mem_image.mp hp₁ with ⟨A₁, _, rfl⟩
          rcases mem_image.mp hp₂ with ⟨A₂, _, h2⟩
          exact hne (Prod.ext_iff.mp h2).1.symm
        rw [hbij, card_biUnion hdisj_U]
        refine sum_congr rfl fun U _ ↦ card_image_of_injective _ fun A₁ A₂ h ↦ (Prod.ext_iff.mp h).2
      rw [hpairs_eq]
      calc ∑ U ∈ shadow k, #((ideal (k + 1)).filter fun A ↦ U ≤ A)
        _ ≤ ∑ _ ∈ shadow k, qBinom q (n - k) 1 := sum_le_sum hfiber
        _ = #(shadow k) * qBinom q (n - k) 1 := by simp
    have hnat_ineq :
        #(ideal (k + 1)) * qBinom q (k + 1) k * qBinom q n k ≤
          #(shadow k) * (qBinom q n (k + 1) * qBinom q (k + 1) k) := by
      calc #(ideal (k + 1)) * qBinom q (k + 1) k * qBinom q n k
        _ ≤ #(shadow k) * qBinom q (n - k) 1 * qBinom q n k :=
          Nat.mul_le_mul_right _ (hlow.trans hhigh)
        _ = #(shadow k) * (qBinom q n k * qBinom q (n - k) 1) := by ring
        _ = #(shadow k) * (qBinom q n (k + 1) * qBinom q (k + 1) k) := by
          rw [qBinom_mul_subdiag_eq hq]
    have hpos_k : (0 : ℝ) < ((qBinom q n k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : k ≤ n))
    have hpos_k1 : (0 : ℝ) < ((qBinom q n (k + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : k + 1 ≤ n))
    have hpos_sub : (0 : ℝ) < ((qBinom q (k + 1) k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (Nat.le_succ k))
    have hdiv_sh :
        (#(ideal (k + 1)) : ℝ) / ((qBinom q n (k + 1) : ℕ) : ℝ) ≤
          (#(shadow k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hpos_k1 hpos_k]
      have hreal :
          (#(ideal (k + 1)) : ℝ) * ((qBinom q (k + 1) k : ℕ) : ℝ) * ((qBinom q n k : ℕ) : ℝ) ≤
            (#(shadow k) : ℝ) *
              (((qBinom q n (k + 1) : ℕ) : ℝ) * ((qBinom q (k + 1) k : ℕ) : ℝ)) := by
        exact_mod_cast hnat_ineq
      nlinarith
    have hls_real : (#(layer k) : ℝ) + (#(shadow k) : ℝ) ≤ (#(ideal k) : ℝ) := by
      exact_mod_cast hdisj_ls k
    have hadd_div :
        (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) +
          (#(shadow k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) ≤
          (#(ideal k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hls_real hpos_k.le
    linarith
  have htele : ∀ m ≤ n,
      (∑ k ∈ range m, (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ)) +
        (#(ideal m) : ℝ) / ((qBinom q n m : ℕ) : ℝ) ≤
        (#(ideal 0) : ℝ) / ((qBinom q n 0 : ℕ) : ℝ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hs := hstep m (Nat.lt_of_succ_le hm)
      have hi := ih (Nat.le_of_succ_le hm)
      linarith
  have hid0_le : #(ideal 0) ≤ 1 := by
    have hcard0 := Submodule.card_finrank_eq (F := F) (V := W) 0
    rw [qBinom_zero_right] at hcard0
    rw [← hcard0]
    exact card_le_card fun U hU ↦ mem_filter.mpr ⟨mem_univ U, (mem_filter.mp hU).2.1⟩
  have hln_le : (#(layer n) : ℝ) / ((qBinom q n n : ℕ) : ℝ) ≤
      (#(ideal n) : ℝ) / ((qBinom q n n : ℕ) : ℝ) := by
    have hle_n : (#(layer n) : ℝ) ≤ (#(ideal n) : ℝ) := by
      have := hdisj_ls n
      exact_mod_cast (by omega : #(layer n) ≤ #(ideal n))
    exact div_le_div_of_nonneg_right hle_n (Nat.cast_nonneg _)
  have hsum_congr :
      (∑ k ∈ range (n + 1),
        (#(𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k) : ℝ) /
          ((qBinom q n k : ℕ) : ℝ)) =
        ∑ k ∈ range (n + 1), (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) := by
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [layer]
  change (∑ k ∈ range (n + 1),
    (#(𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k) : ℝ) /
      ((qBinom q n k : ℕ) : ℝ)) ≤ 1
  rw [hsum_congr, sum_range_succ]
  have ht_n := htele n le_rfl
  have hid0_div : (#(ideal 0) : ℝ) / ((qBinom q n 0 : ℕ) : ℝ) ≤ 1 := by
    rw [qBinom_zero_right, Nat.cast_one, div_one]
    exact_mod_cast hid0_le
  linarith

/-- **Theorem 3.4** (`\label{thm3.4}`, `main.tex:762-769`): over a finite field `F` of order
`q = Fintype.card F` with `2 * s + 1 ≤ Module.finrank F W`, if `𝒱` is a Sperner family of subspaces
of `W` with `Module.finrank F V ≤ s` for all `V ∈ 𝒱`, then
`#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) s`, with equality only if `𝒱` is the family of
all `s`-dimensional subspaces of `W`. -/
theorem thm3_4 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {s : ℕ} (hn : 2 * s + 1 ≤ Module.finrank F W)
    {𝒱 : Finset (Submodule F W)} (h𝒱 : IsSpernerSubspaceFamily (𝒱 : Set (Submodule F W)))
    (hdim : ∀ V ∈ 𝒱, Module.finrank F V ≤ s) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) s ∧
      (#𝒱 = qBinom (Fintype.card F) (Module.finrank F W) s →
        (𝒱 : Set (Submodule F W)) = {V : Submodule F W | Module.finrank F V = s}) := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set n : ℕ := Module.finrank F W
  have hs_half : s ≤ n / 2 := by omega
  let layer : ℕ → Finset (Submodule F W) := fun k ↦
    𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k
  have hpart_card : #𝒱 = ∑ k ∈ range (s + 1), #(layer k) := by
    have hpart : 𝒱 = (range (s + 1)).biUnion layer := by
      ext V
      simp only [mem_biUnion, mem_range, Nat.lt_succ_iff, layer, mem_filter]
      exact ⟨fun hV ↦ ⟨Module.finrank F V, hdim V hV, hV, rfl⟩, fun ⟨_, _, hV, _⟩ ↦ hV⟩
    have hdisj : (↑(range (s + 1)) : Set ℕ).PairwiseDisjoint layer := by
      intro k₁ _ k₂ _ hne
      refine disjoint_left.mpr fun V h₁ h₂ ↦ ?_
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    conv_lhs => rw [hpart]
    exact card_biUnion hdisj
  have hlym := thm3_3 h𝒱
  change (∑ k ∈ range (n + 1),
    (#(𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k) : ℝ) /
      ((qBinom q n k : ℕ) : ℝ)) ≤ 1 at hlym
  have hsum_sub :
      (∑ k ∈ range (s + 1), (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ)) ≤ 1 := by
    refine le_trans ?_ hlym
    have hsub_range : range (s + 1) ⊆ range (n + 1) := range_mono (by omega)
    have hcongr :
        ∑ k ∈ range (s + 1), (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) =
          ∑ k ∈ range (s + 1),
            (#(𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k) : ℝ) /
              ((qBinom q n k : ℕ) : ℝ) := by
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [layer]
    rw [hcongr]
    exact sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hterm_le : ∀ k ∈ range (s + 1),
      (#(layer k) : ℝ) / ((qBinom q n s : ℕ) : ℝ) ≤
        (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) := by
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpos_k : (0 : ℝ) < ((qBinom q n k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : k ≤ n))
    have hqb_le : ((qBinom q n k : ℕ) : ℝ) ≤ ((qBinom q n s : ℕ) : ℝ) := by
      exact_mod_cast qBinom_le_qBinom_of_le_of_le_half hq hks hs_half
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_k hqb_le
  have hpos_s : (0 : ℝ) < ((qBinom q n s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : s ≤ n))
  have hdiv_le_one : (#𝒱 : ℝ) / ((qBinom q n s : ℕ) : ℝ) ≤ 1 := by
    have hcast_part : (#𝒱 : ℝ) = ∑ k ∈ range (s + 1), (#(layer k) : ℝ) := by
      exact_mod_cast hpart_card
    rw [hcast_part, Finset.sum_div]
    exact (sum_le_sum hterm_le).trans hsum_sub
  have hbound : #𝒱 ≤ qBinom q n s := by
    have hmul : (#𝒱 : ℝ) ≤ ((qBinom q n s : ℕ) : ℝ) := (div_le_one hpos_s).mp hdiv_le_one
    exact_mod_cast hmul
  refine ⟨hbound, fun heq ↦ ?_⟩
  have hlow_zero : ∀ k < s, #(layer k) = 0 := by
    intro k₀ hk₀
    by_contra hne0
    have hpos_l : (0 : ℝ) < (#(layer k₀) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
    have hqb_lt : ((qBinom q n k₀ : ℕ) : ℝ) < ((qBinom q n s : ℕ) : ℝ) := by
      exact_mod_cast qBinom_lt_qBinom_of_lt_of_le_half hq hk₀ hs_half
    have hpos_k0 : (0 : ℝ) < ((qBinom q n k₀ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : k₀ ≤ n))
    have hstrict :
        (#(layer k₀) : ℝ) / ((qBinom q n s : ℕ) : ℝ) <
          (#(layer k₀) : ℝ) / ((qBinom q n k₀ : ℕ) : ℝ) :=
      div_lt_div_of_pos_left hpos_l hpos_k0 hqb_lt
    have hsum_lt :
        (∑ k ∈ range (s + 1), (#(layer k) : ℝ) / ((qBinom q n s : ℕ) : ℝ)) <
          ∑ k ∈ range (s + 1), (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ) :=
      sum_lt_sum hterm_le ⟨k₀, mem_range.mpr (by omega), hstrict⟩
    have hlhs_one : (∑ k ∈ range (s + 1), (#(layer k) : ℝ) / ((qBinom q n s : ℕ) : ℝ)) = 1 := by
      rw [← Finset.sum_div, show (∑ k ∈ range (s + 1), (#(layer k) : ℝ)) = (#𝒱 : ℝ) by
        exact_mod_cast hpart_card.symm, heq, div_self hpos_s.ne']
    linarith
  have hall_s : ∀ V ∈ 𝒱, Module.finrank F V = s := by
    intro V hV
    have hle := hdim V hV
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h
    · have hmem : V ∈ layer (Module.finrank F V) := mem_filter.mpr ⟨hV, rfl⟩
      have hpos_c : 0 < #(layer (Module.finrank F V)) := card_pos.mpr ⟨V, hmem⟩
      have := hlow_zero (Module.finrank F V) hlt
      omega
  let allS : Finset (Submodule F W) :=
    univ.filter fun V : Submodule F W ↦ Module.finrank F V = s
  have hsub_allS : 𝒱 ⊆ allS := fun V hV ↦ mem_filter.mpr ⟨mem_univ V, hall_s V hV⟩
  have hcard_allS : #allS = qBinom q n s := Submodule.card_finrank_eq s
  have heq_finset : 𝒱 = allS := eq_of_subset_of_card_le hsub_allS (by omega)
  ext V
  simp [heq_finset, allS]

/-- **Theorem 4.1** (`\label{thm4.1}`, `main.tex:840-843`, `q`-analogue Sperner Theorem): every
Sperner family `𝒱` of subspaces of `W` over a finite field `F` satisfies
`#𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) (Module.finrank F W / 2)`. -/
theorem thm4_1 {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {𝒱 : Finset (Submodule F W)}
    (h𝒱 : IsSpernerSubspaceFamily (𝒱 : Set (Submodule F W))) :
    #𝒱 ≤ qBinom (Fintype.card F) (Module.finrank F W) (Module.finrank F W / 2) := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set n : ℕ := Module.finrank F W
  let layer : ℕ → Finset (Submodule F W) := fun k ↦
    𝒱.filter fun V : Submodule F W ↦ Module.finrank F V = k
  have hpart_card : #𝒱 = ∑ k ∈ range (n + 1), #(layer k) := by
    have hpart : 𝒱 = (range (n + 1)).biUnion layer := by
      ext V
      simp only [mem_biUnion, mem_range, Nat.lt_succ_iff, layer, mem_filter]
      exact ⟨fun hV ↦ ⟨Module.finrank F V, Submodule.finrank_le V, hV, rfl⟩,
        fun ⟨_, _, hV, _⟩ ↦ hV⟩
    have hdisj : (↑(range (n + 1)) : Set ℕ).PairwiseDisjoint layer := by
      intro k₁ _ k₂ _ hne
      refine disjoint_left.mpr fun V h₁ h₂ ↦ ?_
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    conv_lhs => rw [hpart]
    exact card_biUnion hdisj
  have hpos_mid : (0 : ℝ) < ((qBinom q n (n / 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q (Nat.div_le_self n 2))
  have hlym := thm3_3 h𝒱
  change (∑ k ∈ range (n + 1),
    (#(layer k) : ℝ) / ((qBinom q n k : ℕ) : ℝ)) ≤ 1 at hlym
  have hdiv_le_one : (#𝒱 : ℝ) / ((qBinom q n (n / 2) : ℕ) : ℝ) ≤ 1 := by
    have hcast_part : (#𝒱 : ℝ) = ∑ k ∈ range (n + 1), (#(layer k) : ℝ) := by
      exact_mod_cast hpart_card
    rw [hcast_part, Finset.sum_div]
    refine (sum_le_sum fun k hk ↦ ?_).trans hlym
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpos_k : (0 : ℝ) < ((qBinom q n k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q hkn)
    have hqb_le : ((qBinom q n k : ℕ) : ℝ) ≤ ((qBinom q n (n / 2) : ℕ) : ℝ) := by
      exact_mod_cast qBinom_le_middle (n := n) (k := k) hq
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_k hqb_le
  have hmul : (#𝒱 : ℝ) ≤ ((qBinom q n (n / 2) : ℕ) : ℝ) := (div_le_one hpos_mid).mp hdiv_le_one
  exact_mod_cast hmul

end SubspaceLYMAndSperner

end Papers.arxiv_2403_04139
end
