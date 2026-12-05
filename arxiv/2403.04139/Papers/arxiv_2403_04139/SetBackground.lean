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

public import PaperLib.Combinatorics.SetFamily.SnevilyIntersecting
public import PaperLib.Combinatorics.SetFamily.Wilson
public import Papers.arxiv_2403_04139.Defs
import PaperLib.Combinatorics.SetFamily.LinearAlgebra
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 1 Classical Set-System Intersection Theorems (`arXiv:2403.04139v1`)

This module formalizes Theorems 1.1--1.6, Conjecture 1.7, and Theorem 1.8 from Section 1 of
`arXiv:2403.04139v1`, together with formal boundary counterexamples for the `n = 2k` equality clause
of Theorem 1.1 and the omitted `#L ≤ k` hypothesis in Theorem 1.2.

## Main declarations

- `Papers.arxiv_2403_04139.thm1_1_bound`,
  `Papers.arxiv_2403_04139.thm1_1_eq_counterexample_even`,
  `Papers.arxiv_2403_04139.thm1_1`: Erdős--Ko--Rado upper bound (`2k ≤ n`), `n = 2k` non-star
  counterexample, and sharp `2k < n` star equality characterization (`\label{thm1.1}`,
  `main.tex:113-118`).
- `Papers.arxiv_2403_04139.thm1_2_counterexample`, `Papers.arxiv_2403_04139.thm1_2`:
  counterexample when `k < #L` and sharp Ray-Chaudhuri--Wilson theorem under `#L ≤ k`
  (`\label{thm1.2}`, `main.tex:130-135`).
- `Papers.arxiv_2403_04139.thm1_3`: Frankl--Wilson nonuniform `L`-intersecting theorem
  (`\label{thm1.3}`, `main.tex:143-149`).
- `Papers.arxiv_2403_04139.thm1_4`: Alon--Babai--Suzuki `K`-uniform `L`-intersecting theorem
  (`\label{thm1.4}`, `main.tex:157-165`).
- `Papers.arxiv_2403_04139.thm1_5_unrestricted`, `Papers.arxiv_2403_04139.thm1_5`:
  Grolmusz--Sudakov `t`-wise `L`-intersecting theorems (`\label{thm1.5}`, `main.tex:172-181`).
- `Papers.arxiv_2403_04139.thm1_6`: Snevily's positive-intersection bound
  `#𝒜 ≤ ∑_{j=0}^s (n - 1).choose j` (`\label{thm1.6}`, `main.tex:188-194`).
- `Papers.arxiv_2403_04139.conj1_7_iff`: equivalence linking Conjecture 1.7 to the canonical
  `Finset.SnevilyIntersectingConjecture` (`\label{conj1.7}`, `main.tex:200-204`).
- `Papers.arxiv_2403_04139.thm1_8`: Snevily's theorem for `L = {0, 1, ..., s - 1}`
  (`\label{thm1.8}`, `main.tex:208-212`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 110--213:
  `\label{thm1.1}`--`\label{thm1.6}`, and `\label{thm1.8}`.

## Formalization Notes

- `\label{thm1.1}` (`main.tex:113-118`) states `2k ≤ n` for both the upper bound and star equality
  characterization; at `n = 2k` (`k = 2, n = 4`), `{{0, 1}, {0, 2}, {1, 2}}` attains
  `(4 - 1).choose (2 - 1) = 3` with no common element (`thm1_1_eq_counterexample_even`). The upper
  bound holds for all `2k ≤ n` (`thm1_1_bound`) and star uniqueness holds under the sharp condition
  `2k < n` (`thm1_1`).
- `\label{thm1.2}` (`main.tex:130-135`) omits the condition `#L ≤ k` (or `∀ l ∈ L, l < k`): on
  `Fin 5` with `k = 2` and `L = {0, 1, 2, 3}`, `powersetCard 2 univ` has size `10 > 5 = 5.choose 4`
  (`thm1_2_counterexample`). Repaired with the sharp hypothesis `#L ≤ k` in `thm1_2`.
-/

public section

namespace Papers.arxiv_2403_04139

open Finset

section ErdosKoRadoAndFranklWilson

/-- **Theorem 1.1 (Inequality)** (`\label{thm1.1}`, `main.tex:113-118`, Erdős--Ko--Rado): if
`1 ≤ k`, `2 * k ≤ Fintype.card α`, and `𝒜` is a `k`-uniform intersecting family of subsets of `α`,
then `#𝒜 ≤ (Fintype.card α - 1).choose (k - 1)`. -/
theorem thm1_1_bound {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) {𝒜 : Finset (Finset α)}
    (hsz : (𝒜 : Set (Finset α)).Sized k) (hint : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ (Fintype.card α - 1).choose (k - 1) := by
  have hint1 : (𝒜 : Set (Finset α)).IsTIntersecting 1 := Set.isTIntersecting_one_iff.mpr hint
  exact Finset.card_le_choose_sub_of_sized_isTIntersecting hk (by omega) hsz hint1

/-- Boundary counterexample to the equality clause of `\label{thm1.1}` (`main.tex:113-118`) at
`n = 2k`: for `n = 4, k = 2`, the triangle family `{{0, 1}, {0, 2}, {1, 2}}` on `Fin 4` is
`2`-uniform, intersecting, and has `#𝒜 = 3 = (4 - 1).choose (2 - 1)`, yet contains no common
element (`¬ ∃ x₀ : Fin 4, ∀ A ∈ 𝒜, x₀ ∈ A`). -/
theorem thm1_1_eq_counterexample_even :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
      (𝒜 : Set (Finset (Fin 4))).Intersecting ∧
      #𝒜 = (4 - 1).choose (2 - 1) ∧
      ¬ ∃ x₀ : Fin 4, ∀ A ∈ 𝒜, x₀ ∈ A := by
  refine ⟨{{0, 1}, {0, 2}, {1, 2}}, ?_, ?_, ?_, ?_⟩
  · intro A hA
    revert A
    decide
  · intro A hA B hB hdisj
    revert hdisj B A
    decide
  · decide
  · decide

/-- **Theorem 1.1 (Repaired with Sharp Star Uniqueness)** (`\label{thm1.1}`, `main.tex:113-118`,
Erdős--Ko--Rado): if `1 ≤ k`, `2 * k < Fintype.card α`, and `𝒜` is a `k`-uniform intersecting
family of subsets of `α`, then `#𝒜 ≤ (Fintype.card α - 1).choose (k - 1)`, with equality if and
only if `𝒜 = Finset.starFamily x₀ k` consists of all `k`-subsets containing a common element
`x₀ : α`. -/
theorem thm1_1 {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k < Fintype.card α) {𝒜 : Finset (Finset α)}
    (hsz : (𝒜 : Set (Finset α)).Sized k) (hint : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ (Fintype.card α - 1).choose (k - 1) ∧
      (#𝒜 = (Fintype.card α - 1).choose (k - 1) ↔
        ∃ x₀ : α, 𝒜 = PaperLib.Finset.starFamily x₀ k) :=
  ⟨thm1_1_bound hk h2k.le hsz hint,
    Finset.card_eq_choose_pred_iff_exists_starFamily hk h2k hsz hint⟩

/-- Counterexample to the literal statement of `\label{thm1.2}` (`main.tex:130-135`) when `#L ≤ k`
is omitted: on `Fin 5`, `L = {0, 1, 2, 3}` (`#L = 4`) and `𝒜 = powersetCard 2 univ` (`k = 2`) form
a `2`-uniform `L`-intersecting family with `#𝒜 = 10 > 5 = 5.choose 4`. -/
theorem thm1_2_counterexample :
    ∃ (L : Finset ℕ) (𝒜 : Finset (Finset (Fin 5))),
      (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin 5))) ∧
      (5 : ℕ).choose #L < #𝒜 := by
  refine ⟨{0, 1, 2, 3}, powersetCard 2 univ, Set.sized_powersetCard univ 2, ?_, ?_⟩
  · intro A hA B hB hne
    have hA2 : #A = 2 := (mem_powersetCard.mp (mem_coe.mp hA)).2
    have hle : #(A ∩ B) ≤ 2 := (card_le_card inter_subset_left).trans_eq hA2
    rw [mem_coe]
    have hlt4 : #(A ∩ B) ≤ 3 := by omega
    interval_cases #(A ∩ B) <;> decide
  · decide

/-- **Theorem 1.3** (`\label{thm1.3}`, `main.tex:143-149`, Frankl--Wilson): if `L : Finset ℕ` is a
finite set of nonnegative integers and `𝒜` is an `L`-intersecting family of subsets of a finite
ground type `α`, then `#𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α).choose j`. -/
theorem thm1_3 {α : Type*} [Fintype α] [DecidableEq α] {L : Finset ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α).choose j :=
  Finset.card_le_sum_choose_of_isIntersectingOf h𝒜

end ErdosKoRadoAndFranklWilson

section AlonBabaiSuzukiAndGrolmuszSudakov

private lemma affineCardForm_mem_multilinearSubmodule {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (c : ℚ) :
    (fun S : Finset α ↦ (#(A ∩ S) : ℚ) - c) ∈ Finset.multilinearSubmodule ℚ α 1 := by
  have h1 : (fun S : Finset α ↦ (#(A ∩ S) : ℚ) - c) =
      (∑ a ∈ A, Finset.subsetMonomial ℚ ({a} : Finset α)) -
        c • Finset.subsetMonomial ℚ (∅ : Finset α) := by
    ext S
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_subsetMonomial_singleton, Finset.subsetMonomial_empty, Pi.one_apply, mul_one]
  rw [h1]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun a _ ↦
      Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ c (Finset.subsetMonomial_mem_multilinearSubmodule (by simp)))

/-- **Theorem 1.4** (`\label{thm1.4}`, `main.tex:157-165`, Alon--Babai--Suzuki): let `L : Finset ℕ`
have cardinality `s = #L` and let `K : Finset ℤ` have cardinality `r = #K` with `(s : ℤ) - (r : ℤ)
< k` for every `k ∈ K`. If `𝒜` is an `L`-intersecting family of subsets of `α` such that
`(#A : ℤ) ∈ K` for every `A ∈ 𝒜`, then
`#𝒜 ≤ ∑ j ∈ Ico (s + 1 - r) (s + 1), (Fintype.card α).choose j` (matching
`n.choose s + ... + n.choose (s - r + 1)` under the convention `n.choose b = 0` for `b < 0`,
`main.tex:154`). -/
theorem thm1_4 {α : Type*} [Fintype α] [DecidableEq α] {L : Finset ℕ} {K : Finset ℤ}
    (hK : ∀ k ∈ K, (#L : ℤ) - (#K : ℤ) < k) {𝒜 : Finset (Finset α)}
    (hAK : ∀ A ∈ 𝒜, (#A : ℤ) ∈ K)
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ ∑ j ∈ Ico (#L + 1 - #K) (#L + 1), (Fintype.card α).choose j := by
  set s : ℕ := #L
  set r : ℕ := #K
  by_cases hsr : s < r
  · have hIco : Ico (s + 1 - r) (s + 1) = range (s + 1) := by
      rw [show s + 1 - r = 0 by omega, Nat.Ico_zero_eq_range]
    rw [hIco]
    exact thm1_3 h𝒜
  push Not at hsr
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hK0 : K = ∅ := card_eq_zero.mp hr0
    have h𝒜0 : 𝒜 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have := hAK A hA; simp [hK0] at this
    simp [h𝒜0]
  -- Now `1 ≤ r ≤ s`, so `s + 1 - r = (s - r) + 1`.
  let ℐ : Finset (Finset α) := univ.filter fun I : Finset α ↦ #I ≤ s - r
  let f : ↥𝒜 → Finset α → ℚ := fun A S ↦
    ∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ S) : ℚ) - (l : ℚ))
  let g : ↥ℐ → Finset α → ℚ := fun I S ↦
    Finset.subsetMonomial ℚ I.1 S * ∏ k ∈ K, ((#S : ℚ) - (k : ℚ))
  let fg : ↥𝒜 ⊕ ↥ℐ → Finset α → ℚ := Sum.elim f g
  have hfg_mem : ∀ u : ↥𝒜 ⊕ ↥ℐ, fg u ∈ Finset.multilinearSubmodule ℚ α s := by
    rintro (A | I)
    · have hf_eq : f A = ∏ l ∈ L.filter (· < #A.1),
          (fun S : Finset α ↦ (#(A.1 ∩ S) : ℚ) - (l : ℚ)) := by
        ext S; simp [f, Finset.prod_apply]
      change f A ∈ Finset.multilinearSubmodule ℚ α s
      rw [hf_eq]
      exact Finset.prod_mem_multilinearSubmodule (card_filter_le L _)
        fun l _ ↦ affineCardForm_mem_multilinearSubmodule A.1 (l : ℚ)
    · have hg_eq : g I = Finset.subsetMonomial ℚ I.1 *
          ∏ k ∈ K, (fun S : Finset α ↦ (#(univ ∩ S) : ℚ) - (k : ℚ)) := by
        ext S; simp [g, Finset.prod_apply]
      change g I ∈ Finset.multilinearSubmodule ℚ α s
      rw [hg_eq, show s = (s - r) + r by omega]
      exact Finset.mul_mem_multilinearSubmodule
        (Finset.subsetMonomial_mem_multilinearSubmodule (mem_filter.mp I.2).2)
        (Finset.prod_mem_multilinearSubmodule le_rfl
          fun k _ ↦ affineCardForm_mem_multilinearSubmodule univ (k : ℚ))
  have hfg_li : LinearIndependent ℚ fg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_left : ∀ A : ↥𝒜, c (Sum.inl A) = 0 := by
      by_contra! hnot
      let supp : Finset ↥𝒜 := univ.filter fun A ↦ c (Sum.inl A) ≠ 0
      obtain ⟨B, hB_mem, hB_min⟩ := supp.exists_min_image (fun A : ↥𝒜 ↦ #A.1)
        (let ⟨A, hA⟩ := hnot; ⟨A, mem_filter.mpr ⟨mem_univ A, hA⟩⟩)
      have heval : ∑ A : ↥𝒜, c (Sum.inl A) * f A B.1 +
          ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 := by
        simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc B.1
      have hg0 : ∑ I : ↥ℐ, c (Sum.inr I) * g I B.1 = 0 := by
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        have hmemK : (#B.1 : ℤ) ∈ K := hAK B.1 B.2
        have hprod0 : (∏ k ∈ K, ((#B.1 : ℚ) - (k : ℚ))) = 0 :=
          Finset.prod_eq_zero hmemK (by simp)
        simp [g, hprod0]
      rw [hg0, add_zero, Finset.sum_eq_single B] at heval
      · have hfBB : f B B.1 ≠ 0 := by
          simp only [f, inter_self]
          exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'
        exact (mem_filter.mp hB_mem).2 ((mul_eq_zero.mp heval).resolve_right hfBB)
      · intro A _ hAB
        by_cases hcA : c (Sum.inl A) = 0
        · simp [hcA]
        · have hle : #B.1 ≤ #A.1 := hB_min A (mem_filter.mpr ⟨mem_univ A, hcA⟩)
          have hnsub : ¬ A.1 ⊆ B.1 := fun hsub ↦
            hAB (Subtype.ext (eq_of_subset_of_card_le hsub hle))
          have hssub : A.1 ∩ B.1 ⊂ A.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
          have hl_filt : #(A.1 ∩ B.1) ∈ L.filter (· < #A.1) :=
            mem_filter.mpr ⟨mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h)), card_lt_card hssub⟩
          have hfAB : f A B.1 = 0 := Finset.prod_eq_zero hl_filt (by simp)
          rw [hfAB, mul_zero]
      · exact fun h ↦ absurd (mem_univ B) h
    have hc_right : ∀ d : ℕ, ∀ I : ↥ℐ, #I.1 = d → c (Sum.inr I) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro J hJ
        have heval : ∑ A : ↥𝒜, c (Sum.inl A) * f A J.1 +
            ∑ I : ↥ℐ, c (Sum.inr I) * g I J.1 = 0 := by
          simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc J.1
        have hf0 : ∑ A : ↥𝒜, c (Sum.inl A) * f A J.1 = 0 :=
          Finset.sum_eq_zero fun A _ ↦ by simp [hc_left A]
        rw [hf0, zero_add, Finset.sum_eq_single J] at heval
        · have hJ_le : #J.1 ≤ s - r := (mem_filter.mp J.2).2
          have hgJJ : g J J.1 ≠ 0 := by
            simp only [g, Finset.subsetMonomial_apply, Subset.rfl, ↓reduceIte, one_mul]
            refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
            have hlt_int : (#J.1 : ℤ) < k := by
              have hk_gt := hK k hk
              omega
            exact_mod_cast hlt_int.ne
          exact (mul_eq_zero.mp heval).resolve_right hgJJ
        · intro I _ hIJ
          by_cases hsub : I.1 ⊆ J.1
          · have hssub : I.1 ⊂ J.1 :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hIJ (Subtype.ext h)⟩
            rw [ih #I.1 (hJ ▸ card_lt_card hssub) I rfl, zero_mul]
          · simp [g, Finset.subsetMonomial_apply, hsub]
        · exact fun h ↦ absurd (mem_univ J) h
    exact Sum.rec hc_left fun I ↦ hc_right #I.1 I rfl
  let gSub : ↥𝒜 ⊕ ↥ℐ → Finset.multilinearSubmodule ℚ α s := fun u ↦ ⟨fg u, hfg_mem u⟩
  have hgSub_li : LinearIndependent ℚ gSub := by
    rw [Fintype.linearIndependent_iff] at hfg_li ⊢
    exact fun c hc u ↦ hfg_li c (by simpa [gSub] using congrArg Subtype.val hc) u
  have hdim := hgSub_li.fintype_card_le_finrank
  rw [Finset.finrank_multilinearSubmodule, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Finset.card_filter_card_le_eq_sum_choose] at hdim
  have hsplit : ∑ i ∈ range (s + 1), (Fintype.card α).choose i =
      (∑ i ∈ range (s - r + 1), (Fintype.card α).choose i) +
        ∑ i ∈ Ico (s - r + 1) (s + 1), (Fintype.card α).choose i := by
    rw [← sum_range_add_sum_Ico _ (by omega : s - r + 1 ≤ s + 1)]
  have hidx : s + 1 - r = s - r + 1 := by omega
  rw [hsplit] at hdim
  rw [hidx]
  omega

/-- **Theorem 1.2 (Repaired with Sharp `#L ≤ k` Hypothesis)** (`\label{thm1.2}`, `main.tex:130-135`,
Ray-Chaudhuri--Wilson): if `L : Finset ℕ` has cardinality `#L ≤ k` and `𝒜` is a `k`-uniform
`L`-intersecting family of subsets of `α`, then `#𝒜 ≤ (Fintype.card α).choose #L`. -/
theorem thm1_2 {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {L : Finset ℕ} (hLk : #L ≤ k)
    {𝒜 : Finset (Finset α)} (hsz : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  have h14 := thm1_4 (L := L) (K := {(k : ℤ)})
    (fun x hx ↦ by rw [mem_singleton.mp hx, card_singleton]; omega)
    (fun A hA ↦ by rw [mem_singleton, hsz hA]) h𝒜
  rw [card_singleton, Nat.add_sub_cancel, Nat.Ico_succ_singleton, sum_singleton] at h14
  exact h14

/-- Upper-triangular polynomial bound for Grolmusz--Sudakov sequences `((B_i, C_i))_{i < d}` with
`C_i ⊆ B_i`, `#(C_i) ∉ L`, and `#(B_i ∩ C_j) ∈ L` for `i < j`. -/
private lemma card_grolmusz_seq_le_with_sizes {α : Type*} [Fintype α] [DecidableEq α]
    {L : Finset ℕ} {K : Finset ℤ} (hK : ∀ k ∈ K, (#L : ℤ) - (#K : ℤ) < k)
    {d : ℕ} {B C : Fin d → Finset α}
    (hBC : ∀ i : Fin d, C i ⊆ B i)
    (hC_not : ∀ i : Fin d, #(C i) ∉ L)
    (hBK : ∀ i : Fin d, (#(B i) : ℤ) ∈ K)
    (htri : ∀ i j : Fin d, i < j → #(B i ∩ C j) ∈ L) :
    d ≤ ∑ j ∈ Ico (#L + 1 - #K) (#L + 1), (Fintype.card α).choose j := by
  set s : ℕ := #L
  set r : ℕ := #K
  -- First prove the unrestricted bound `d ≤ ∑ j ∈ range (s + 1), (Fintype.card α).choose j`.
  have hunrest : d ≤ ∑ j ∈ range (s + 1), (Fintype.card α).choose j := by
    let f : Fin d → Finset α → ℚ := fun j S ↦
      ∏ l ∈ L, ((#(C j ∩ S) : ℚ) - (l : ℚ))
    have hf_mem : ∀ j : Fin d, f j ∈ Finset.multilinearSubmodule ℚ α s := fun j ↦ by
      have hf_eq : f j = ∏ l ∈ L, (fun S : Finset α ↦ (#(C j ∩ S) : ℚ) - (l : ℚ)) := by
        ext S; simp [f, Finset.prod_apply]
      rw [hf_eq]
      exact Finset.prod_mem_multilinearSubmodule le_rfl
        fun l _ ↦ affineCardForm_mem_multilinearSubmodule (C j) (l : ℚ)
    have hf_li : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra! hnot
      let supp : Finset (Fin d) := univ.filter fun j ↦ c j ≠ 0
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := supp.exists_min_image id
        (let ⟨j, hj⟩ := hnot; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      have heval : ∑ j : Fin d, c j * f j (B i₀) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc (B i₀)
      rw [Finset.sum_eq_single i₀] at heval
      · have hCiBi : C i₀ ∩ B i₀ = C i₀ := inter_eq_left.mpr (hBC i₀)
        have hfii : f i₀ (B i₀) ≠ 0 := by
          simp only [f, hCiBi]
          refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
          intro hcast
          exact hC_not i₀ ((Nat.cast_injective hcast) ▸ hl)
        exact (mem_filter.mp hi₀_mem).2 ((mul_eq_zero.mp heval).resolve_right hfii)
      · intro j _ hji₀
        by_cases hcj : c j = 0
        · simp [hcj]
        · have hij : i₀ < j := lt_of_le_of_ne (hi₀_min j (mem_filter.mpr ⟨mem_univ j, hcj⟩))
            hji₀.symm
          have hmem : #(C j ∩ B i₀) ∈ L := by
            rw [inter_comm]; exact htri i₀ j hij
          have hfji : f j (B i₀) = 0 := Finset.prod_eq_zero hmem (by simp)
          rw [hfji, mul_zero]
      · exact fun h ↦ absurd (mem_univ i₀) h
    let gSub : Fin d → Finset.multilinearSubmodule ℚ α s := fun j ↦ ⟨f j, hf_mem j⟩
    have hgSub_li : LinearIndependent ℚ gSub := by
      rw [Fintype.linearIndependent_iff] at hf_li ⊢
      exact fun c hc j ↦ hf_li c (by simpa [gSub] using congrArg Subtype.val hc) j
    simpa [Finset.finrank_multilinearSubmodule] using hgSub_li.fintype_card_le_finrank
  by_cases hsr : s < r
  · rw [show s + 1 - r = 0 by omega, Nat.Ico_zero_eq_range]
    exact hunrest
  push Not at hsr
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · have hK0 : K = ∅ := card_eq_zero.mp hr0
      have := hBK ⟨0, hd_pos⟩
      simp [hK0] at this
  let ℐ : Finset (Finset α) := univ.filter fun I : Finset α ↦ #I ≤ s - r
  let f : Fin d → Finset α → ℚ := fun j S ↦ ∏ l ∈ L, ((#(C j ∩ S) : ℚ) - (l : ℚ))
  let g : ↥ℐ → Finset α → ℚ := fun I S ↦
    Finset.subsetMonomial ℚ I.1 S * ∏ k ∈ K, ((#S : ℚ) - (k : ℚ))
  let fg : Fin d ⊕ ↥ℐ → Finset α → ℚ := Sum.elim f g
  have hfg_mem : ∀ u : Fin d ⊕ ↥ℐ, fg u ∈ Finset.multilinearSubmodule ℚ α s := by
    rintro (j | I)
    · have hf_eq : f j = ∏ l ∈ L, (fun S : Finset α ↦ (#(C j ∩ S) : ℚ) - (l : ℚ)) := by
        ext S; simp [f, Finset.prod_apply]
      change f j ∈ Finset.multilinearSubmodule ℚ α s
      rw [hf_eq]
      exact Finset.prod_mem_multilinearSubmodule le_rfl
        fun l _ ↦ affineCardForm_mem_multilinearSubmodule (C j) (l : ℚ)
    · have hg_eq : g I = Finset.subsetMonomial ℚ I.1 *
          ∏ k ∈ K, (fun S : Finset α ↦ (#(univ ∩ S) : ℚ) - (k : ℚ)) := by
        ext S; simp [g, Finset.prod_apply]
      change g I ∈ Finset.multilinearSubmodule ℚ α s
      rw [hg_eq, show s = (s - r) + r by omega]
      exact Finset.mul_mem_multilinearSubmodule
        (Finset.subsetMonomial_mem_multilinearSubmodule (mem_filter.mp I.2).2)
        (Finset.prod_mem_multilinearSubmodule le_rfl
          fun k _ ↦ affineCardForm_mem_multilinearSubmodule univ (k : ℚ))
  have hfg_li : LinearIndependent ℚ fg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_left : ∀ j : Fin d, c (Sum.inl j) = 0 := by
      by_contra! hnot
      let supp : Finset (Fin d) := univ.filter fun j ↦ c (Sum.inl j) ≠ 0
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := supp.exists_min_image id
        (let ⟨j, hj⟩ := hnot; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      have heval : ∑ j : Fin d, c (Sum.inl j) * f j (B i₀) +
          ∑ I : ↥ℐ, c (Sum.inr I) * g I (B i₀) = 0 := by
        simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using
          congr_fun hc (B i₀)
      have hg0 : ∑ I : ↥ℐ, c (Sum.inr I) * g I (B i₀) = 0 := by
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        have hprod0 : (∏ k ∈ K, ((#(B i₀) : ℚ) - (k : ℚ))) = 0 :=
          Finset.prod_eq_zero (hBK i₀) (by simp)
        simp [g, hprod0]
      rw [hg0, add_zero, Finset.sum_eq_single i₀] at heval
      · have hCiBi : C i₀ ∩ B i₀ = C i₀ := inter_eq_left.mpr (hBC i₀)
        have hfii : f i₀ (B i₀) ≠ 0 := by
          simp only [f, hCiBi]
          refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
          intro hcast
          exact hC_not i₀ ((Nat.cast_injective hcast) ▸ hl)
        exact (mem_filter.mp hi₀_mem).2 ((mul_eq_zero.mp heval).resolve_right hfii)
      · intro j _ hji₀
        by_cases hcj : c (Sum.inl j) = 0
        · simp [hcj]
        · have hij : i₀ < j := lt_of_le_of_ne (hi₀_min j (mem_filter.mpr ⟨mem_univ j, hcj⟩))
            hji₀.symm
          have hmem : #(C j ∩ B i₀) ∈ L := by rw [inter_comm]; exact htri i₀ j hij
          have hfji : f j (B i₀) = 0 := Finset.prod_eq_zero hmem (by simp)
          rw [hfji, mul_zero]
      · exact fun h ↦ absurd (mem_univ i₀) h
    have hc_right : ∀ m : ℕ, ∀ I : ↥ℐ, #I.1 = m → c (Sum.inr I) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro J hJ
        have heval : ∑ j : Fin d, c (Sum.inl j) * f j J.1 +
            ∑ I : ↥ℐ, c (Sum.inr I) * g I J.1 = 0 := by
          simpa [fg, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc J.1
        have hf0 : ∑ j : Fin d, c (Sum.inl j) * f j J.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hc_left j]
        rw [hf0, zero_add, Finset.sum_eq_single J] at heval
        · have hJ_le : #J.1 ≤ s - r := (mem_filter.mp J.2).2
          have hgJJ : g J J.1 ≠ 0 := by
            simp only [g, Finset.subsetMonomial_apply, Subset.rfl, ↓reduceIte, one_mul]
            refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
            have hlt_int : (#J.1 : ℤ) < k := by
              have hk_gt := hK k hk
              omega
            exact_mod_cast hlt_int.ne
          exact (mul_eq_zero.mp heval).resolve_right hgJJ
        · intro I _ hIJ
          by_cases hsub : I.1 ⊆ J.1
          · have hssub : I.1 ⊂ J.1 :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hIJ (Subtype.ext h)⟩
            rw [ih #I.1 (hJ ▸ card_lt_card hssub) I rfl, zero_mul]
          · simp [g, Finset.subsetMonomial_apply, hsub]
        · exact fun h ↦ absurd (mem_univ J) h
    exact Sum.rec hc_left fun I ↦ hc_right #I.1 I rfl
  let gSub : Fin d ⊕ ↥ℐ → Finset.multilinearSubmodule ℚ α s := fun u ↦ ⟨fg u, hfg_mem u⟩
  have hgSub_li : LinearIndependent ℚ gSub := by
    rw [Fintype.linearIndependent_iff] at hfg_li ⊢
    exact fun c hc u ↦ hfg_li c (by simpa [gSub] using congrArg Subtype.val hc) u
  have hdim := hgSub_li.fintype_card_le_finrank
  rw [Finset.finrank_multilinearSubmodule, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe, Finset.card_filter_card_le_eq_sum_choose] at hdim
  have hsplit : ∑ i ∈ range (s + 1), (Fintype.card α).choose i =
      (∑ i ∈ range (s - r + 1), (Fintype.card α).choose i) +
        ∑ i ∈ Ico (s - r + 1) (s + 1), (Fintype.card α).choose i := by
    rw [← sum_range_add_sum_Ico _ (by omega : s - r + 1 ≤ s + 1)]
  have hidx : s + 1 - r = s - r + 1 := by omega
  rw [hsplit] at hdim
  rw [hidx]
  omega

/-- Greedy partition lemma for `t`-wise `L`-intersecting families (`t ≥ 3`): `𝒜` splits into an
extracted sequence of pairs `(B_i, C_i)` satisfying the Grolmusz--Sudakov upper-triangular condition
and a residual `(t - 1)`-wise `L`-intersecting subfamily `ℱ`. -/
private lemma exists_grolmusz_partition {α : Type*} [DecidableEq α] {t : ℕ} (ht : 3 ≤ t)
    {L : Finset ℕ} (𝒜 : Finset (Finset α)) (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜) :
    ∃ (d : ℕ) (B C : Fin d → Finset α) (ℱ : Finset (Finset α)),
      ℱ ⊆ 𝒜 ∧ #𝒜 = d + #ℱ ∧
      (∀ i : Fin d, B i ∈ 𝒜 ∧ C i ⊆ B i ∧ #(C i) ∉ L) ∧
      (∀ i j : Fin d, i < j → #(B i ∩ C j) ∈ L) ∧
      IsTWiseIntersectingOf (t - 1) (L : Set ℕ) ℱ := by
  let Valid : List (Finset α × Finset α) → Prop := fun seq ↦
    (seq.map Prod.fst).Nodup ∧
    (∀ p ∈ seq, p.1 ∈ 𝒜 ∧ p.2 ⊆ p.1 ∧ #(p.2) ∉ L) ∧
    List.Pairwise (fun p q ↦ #(p.1 ∩ q.2) ∈ L) seq
  have hlen_le : ∀ seq, Valid seq → seq.length ≤ #𝒜 := by
    intro seq ⟨hnodup, hmem, _⟩
    have hsub : (seq.map Prod.fst).toFinset ⊆ 𝒜 := by
      intro A hA
      rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨p, hp, rfl⟩
      exact (hmem p hp).1
    have hcard_eq : #(seq.map Prod.fst).toFinset = (seq.map Prod.fst).length :=
      List.toFinset_card_of_nodup hnodup
    simpa [hcard_eq] using card_le_card hsub
  classical
  let lengths : Finset ℕ := (range (#𝒜 + 1)).filter fun len ↦ ∃ seq, Valid seq ∧ seq.length = len
  have h0_mem : 0 ∈ lengths := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ⟨[], ?_, rfl⟩⟩
    exact ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  obtain ⟨d, hd_mem, hd_max⟩ := lengths.exists_max_image id ⟨0, h0_mem⟩
  obtain ⟨seq, hValid, hd_eq⟩ := (mem_filter.mp hd_mem).2
  let used : Finset (Finset α) := (seq.map Prod.fst).toFinset
  have hused_sub : used ⊆ 𝒜 := by
    intro A hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨p, hp, rfl⟩
    exact (hValid.2.1 p hp).1
  have hused_card : #used = d := by
    rw [List.toFinset_card_of_nodup hValid.1, List.length_map, hd_eq]
  set ℱ : Finset (Finset α) := 𝒜 \ used
  have hcard_split : #𝒜 = d + #ℱ := by
    have hsd := card_sdiff_add_card_eq_card hused_sub
    rw [hused_card] at hsd
    exact hsd.symm.trans (add_comm _ _)
  -- Verify `ℱ` is `(t - 1)`-wise `L`-intersecting by maximality of `d`.
  have hℱ_int : IsTWiseIntersectingOf (t - 1) (L : Set ℕ) ℱ := by
    rw [isTWiseIntersectingOf_iff]
    intro 𝒮 h𝒮ℱ h𝒮card h𝒮ne
    by_contra hnotL
    have ⟨E₁, hE₁⟩ := h𝒮ne
    let C_new : Finset α := 𝒮.inf' h𝒮ne id
    have hC_sub : C_new ⊆ E₁ := inf'_le id hE₁
    have hE₁_mem : E₁ ∈ 𝒜 ∧ E₁ ∉ used := mem_sdiff.mp (h𝒮ℱ hE₁)
    let seq' : List (Finset α × Finset α) := seq ++ [(E₁, C_new)]
    have hValid' : Valid seq' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hValid.1, List.nodup_singleton E₁, fun x hx y hy hxy ↦ ?_⟩
        have hyE : y = E₁ := List.mem_singleton.mp hy
        subst hyE
        subst hxy
        exact hE₁_mem.2 (List.mem_toFinset.mpr hx)
      · intro p hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact hValid.2.1 p hp_old
        · rw [List.mem_singleton.mp hp_new]
          exact ⟨hE₁_mem.1, hC_sub, fun h ↦ hnotL h⟩
      · rw [List.pairwise_append]
        refine ⟨hValid.2.2, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
        rw [List.mem_singleton.mp hq]
        have hp_not_𝒮 : p.1 ∉ 𝒮 := by
          intro hp𝒮
          have hp_used : p.1 ∈ used := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
          exact (mem_sdiff.mp (h𝒮ℱ hp𝒮)).2 hp_used
        let 𝒮' : Finset (Finset α) := insert p.1 𝒮
        have h𝒮'sub : 𝒮' ⊆ 𝒜 := insert_subset_iff.mpr
          ⟨(hValid.2.1 p hp).1, h𝒮ℱ.trans sdiff_subset⟩
        have h𝒮'card : #𝒮' = t := by
          rw [card_insert_of_notMem hp_not_𝒮, h𝒮card]
          omega
        have h𝒮'ne : 𝒮'.Nonempty := insert_nonempty p.1 𝒮
        have hinf' : 𝒮'.inf' h𝒮'ne id = p.1 ∩ C_new := by
          ext z
          simp [𝒮', C_new, mem_inf']
        exact mem_coe.mp (hinf' ▸ isTWiseIntersectingOf_iff.mp h𝒜 h𝒮'sub h𝒮'card h𝒮'ne)
    have hlen' : seq'.length = d + 1 := by simp [seq', hd_eq]
    have hle_𝒜 : d + 1 ≤ #𝒜 := hlen' ▸ hlen_le seq' hValid'
    have hmem_len : d + 1 ∈ lengths :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨seq', hValid', hlen'⟩⟩
    have hcontra : d + 1 ≤ d := hd_max (d + 1) hmem_len
    omega
  -- Convert `seq` (`seq.length = d`) into `B, C : Fin d → Finset α`.
  let idxEquiv : Fin d ≃ Fin seq.length := Equiv.cast (congrArg Fin hd_eq.symm)
  let B : Fin d → Finset α := fun i ↦ (seq.get (idxEquiv i)).1
  let C : Fin d → Finset α := fun i ↦ (seq.get (idxEquiv i)).2
  refine ⟨d, B, C, ℱ, sdiff_subset, hcard_split, fun i ↦ ?_, fun i j hij ↦ ?_, hℱ_int⟩
  · exact hValid.2.1 _ (List.get_mem seq (idxEquiv i))
  · have hij' : (idxEquiv i : ℕ) < (idxEquiv j : ℕ) := by
      cases hd_eq
      exact hij
    exact List.pairwise_iff_get.mp hValid.2.2 (idxEquiv i) (idxEquiv j) hij'

/-- **Theorem 1.5 (Part 2: Size-Restricted `t`-Wise Bound)** (`\label{thm1.5}`, `main.tex:178-181`,
Grolmusz--Sudakov): let `2 ≤ t`, `L : Finset ℕ` of size `s = #L`, and `K : Finset ℤ` of size
`r = #K` satisfying `(s : ℤ) - (r : ℤ) < k` for every `k ∈ K`. If `𝒜` is a `t`-wise
`L`-intersecting family of subsets of `α` with `(#A : ℤ) ∈ K` for all `A ∈ 𝒜`, then
`#𝒜 ≤ (t - 1) * ∑ j ∈ Ico (s + 1 - r) (s + 1), (Fintype.card α).choose j`. -/
theorem thm1_5 {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 2 ≤ t)
    {L : Finset ℕ} {K : Finset ℤ} (hK : ∀ k ∈ K, (#L : ℤ) - (#K : ℤ) < k)
    {𝒜 : Finset (Finset α)} (hAK : ∀ A ∈ 𝒜, (#A : ℤ) ∈ K)
    (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜) :
    #𝒜 ≤ (t - 1) * ∑ j ∈ Ico (#L + 1 - #K) (#L + 1), (Fintype.card α).choose j := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  clear ht
  induction m generalizing 𝒜 with
  | zero =>
    simpa using thm1_4 hK hAK (isTWiseIntersectingOf_two_iff.mp h𝒜)
  | succ m ih =>
    obtain ⟨d, B, C, ℱ, hℱsub, hcard, hBC, htri, hℱint⟩ :=
      exists_grolmusz_partition (by omega : 3 ≤ m + 3) 𝒜 h𝒜
    have hd_le : d ≤ ∑ j ∈ Ico (#L + 1 - #K) (#L + 1), (Fintype.card α).choose j :=
      card_grolmusz_seq_le_with_sizes hK (fun i ↦ (hBC i).2.1) (fun i ↦ (hBC i).2.2)
        (fun i ↦ hAK _ (hBC i).1) htri
    have hℱ_le := ih (fun A hA ↦ hAK A (hℱsub hA)) hℱint
    rw [hcard, show m + 3 - 1 = 1 + (m + 2 - 1) by omega, Nat.add_mul, one_mul]
    exact Nat.add_le_add hd_le hℱ_le

/-- **Theorem 1.5 (Part 1: Unrestricted `t`-Wise Bound)** (`\label{thm1.5}`, `main.tex:172-177`,
Grolmusz--Sudakov): if `2 ≤ t`, `L : Finset ℕ` has size `s = #L`, and `𝒜` is a `t`-wise
`L`-intersecting family of subsets of `α`, then
`#𝒜 ≤ (t - 1) * ∑ j ∈ range (#L + 1), (Fintype.card α).choose j`. -/
theorem thm1_5_unrestricted {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 2 ≤ t)
    {L : Finset ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜) :
    #𝒜 ≤ (t - 1) * ∑ j ∈ range (#L + 1), (Fintype.card α).choose j := by
  let K : Finset ℤ := (range (Fintype.card α + #L + 2)).image Nat.cast
  have hKcard : #K = Fintype.card α + #L + 2 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hK_gt : ∀ k ∈ K, (#L : ℤ) - (#K : ℤ) < k := by
    intro k hk
    rcases mem_image.mp hk with ⟨n, _, rfl⟩
    rw [hKcard]
    omega
  have hAK : ∀ A ∈ 𝒜, (#A : ℤ) ∈ K := by
    intro A _
    refine mem_image_of_mem Nat.cast (mem_range.mpr ?_)
    have := card_le_univ A
    omega
  have hres := thm1_5 ht hK_gt hAK h𝒜
  have hIco : Ico (#L + 1 - #K) (#L + 1) = range (#L + 1) := by
    rw [hKcard, show #L + 1 - (Fintype.card α + #L + 2) = 0 by omega, Nat.Ico_zero_eq_range]
  rwa [hIco] at hres

end AlonBabaiSuzukiAndGrolmuszSudakov

section SnevilyPositiveAndConjecture

/-- `r`-th finite difference identity for monic vs sub-degree polynomials: for `P : Polynomial ℚ`,
`∑ t ∈ range (r + 1), (-1)^(r - t) * r.choose t * P.eval t` vanishes when `P.natDegree < r` (or
`P = 0`) and equals `r!` when `P` is monic of degree `r`. -/
private lemma sum_alt_choose_pow_eq {r d : ℕ} (hdr : d ≤ r) :
    (∑ t ∈ range (r + 1),
      (-1 : ℚ) ^ (r - t) * (r.choose t : ℚ) * (t : ℚ) ^ d) =
      if d = r then (Nat.factorial r : ℚ) else 0 := by
  induction d using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    rcases d with _ | d
    · rcases r with _ | r
      · simp
      · have hne : (0 : ℕ) ≠ r + 1 := Nat.zero_ne_add_one r
        simp only [pow_zero, mul_one, hne, ↓reduceIte]
        have h0 := (Commute.all (1 : ℚ) (-1 : ℚ)).add_pow (r + 1)
        rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero r)] at h0
        symm
        exact h0.trans (sum_congr rfl fun t _ ↦ by ring)
    · rcases r with _ | r
      · omega
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, add_zero]
      have hstep : ∀ x ∈ range (r + 1),
          (-1 : ℚ) ^ (r + 1 - (x + 1)) * ((r + 1).choose (x + 1) : ℚ) *
            ((x + 1 : ℕ) : ℚ) ^ (d + 1) =
          ((r + 1 : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (r - x) * (r.choose x : ℚ) * ((x + 1 : ℕ) : ℚ) ^ d) := by
        intro x _
        have hch : (r + 1) * r.choose x = (r + 1).choose (x + 1) * (x + 1) :=
          Nat.add_one_mul_choose_eq r x
        have hch_q : ((r + 1 : ℕ) : ℚ) * (r.choose x : ℚ) =
            ((r + 1).choose (x + 1) : ℚ) * ((x + 1 : ℕ) : ℚ) := by exact_mod_cast hch
        rw [Nat.succ_sub_succ_eq_sub, pow_succ ((x + 1 : ℕ) : ℚ) d]
        calc (-1 : ℚ) ^ (r - x) * ((r + 1).choose (x + 1) : ℚ) *
              (((x + 1 : ℕ) : ℚ) ^ d * ((x + 1 : ℕ) : ℚ))
          _ = (-1 : ℚ) ^ (r - x) * (((r + 1).choose (x + 1) : ℚ) * ((x + 1 : ℕ) : ℚ)) *
              ((x + 1 : ℕ) : ℚ) ^ d := by ring
          _ = (-1 : ℚ) ^ (r - x) * (((r + 1 : ℕ) : ℚ) * (r.choose x : ℚ)) *
              ((x + 1 : ℕ) : ℚ) ^ d := by rw [hch_q]
          _ = ((r + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (r - x) * (r.choose x : ℚ) *
              ((x + 1 : ℕ) : ℚ) ^ d) := by ring
      rw [sum_congr rfl hstep, ← mul_sum]
      suffices hsum_d :
          (∑ x ∈ range (r + 1),
            (-1 : ℚ) ^ (r - x) * (r.choose x : ℚ) * ((x + 1 : ℕ) : ℚ) ^ d) =
          if d = r then (Nat.factorial r : ℚ) else 0 by
        rw [hsum_d]
        by_cases hdr_eq : d = r
        · subst hdr_eq
          simp [Nat.factorial_succ]
        · simp [hdr_eq]
      have hexp : ∀ x : ℕ, ((x + 1 : ℕ) : ℚ) ^ d =
          ∑ j ∈ range (d + 1), (d.choose j : ℚ) * (x : ℚ) ^ j := by
        intro x
        rw [Nat.cast_add, Nat.cast_one, add_pow]
        refine sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp, mul_sum]
      rw [sum_comm]
      have hinner : ∀ j ∈ range (d + 1),
          (∑ x ∈ range (r + 1),
            (-1 : ℚ) ^ (r - x) * (r.choose x : ℚ) * ((d.choose j : ℚ) * (x : ℚ) ^ j)) =
          (d.choose j : ℚ) * if j = r then (Nat.factorial r : ℚ) else 0 := by
        intro j hj
        have hj_lt : j < d + 1 := mem_range.mp hj
        have hjr : j ≤ r := (Nat.lt_succ_iff.mp hj_lt).trans (by omega)
        rw [← ih j hj_lt hjr, mul_sum]
        refine sum_congr rfl fun x _ ↦ by ring
      rw [sum_congr rfl hinner]
      by_cases hdr_eq : d = r
      · subst hdr_eq
        simp only [↓reduceIte]
        rw [sum_eq_single d]
        · simp
        · intro j _ hjd; simp [hjd]
        · exact fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self d)) h
      · simp only [hdr_eq, ↓reduceIte]
        refine sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ r := by
          have := mem_range.mp hj
          omega
        simp [hne]

private lemma natDegree_prod_X_sub_C_nat (S : Finset ℕ) :
    (∏ l ∈ S, (Polynomial.X - Polynomial.C (l : ℚ))).natDegree = #S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hmonic_a : (Polynomial.X - Polynomial.C (a : ℚ)).Monic := Polynomial.monic_X_sub_C _
    have hmonic_S : (∏ l ∈ S, (Polynomial.X - Polynomial.C (l : ℚ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    rw [prod_insert ha, card_insert_of_notMem ha, hmonic_a.natDegree_mul hmonic_S,
      Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma sum_alt_choose_prod_sub {r : ℕ} (S : Finset ℕ) (hSr : #S ≤ r) :
    (∑ t ∈ range (r + 1),
      (-1 : ℚ) ^ (r - t) * (r.choose t : ℚ) * ∏ l ∈ S, ((t : ℚ) - (l : ℚ))) =
      if #S = r then (Nat.factorial r : ℚ) else 0 := by
  classical
  let P : Polynomial ℚ := ∏ l ∈ S, (Polynomial.X - Polynomial.C (l : ℚ))
  have hP_eval : ∀ t : ℕ, P.eval (t : ℚ) = ∏ l ∈ S, ((t : ℚ) - (l : ℚ)) := by
    intro t
    simp [P, Polynomial.eval_prod]
  have hP_deg : P.natDegree = #S := natDegree_prod_X_sub_C_nat S
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
  simp_rw [← hP_eval, Polynomial.eval_eq_sum_range]
  simp_rw [mul_sum]
  rw [sum_comm, hP_deg]
  have hterm : ∀ j ∈ range (#S + 1),
      (∑ t ∈ range (r + 1),
        (-1 : ℚ) ^ (r - t) * (r.choose t : ℚ) * (P.coeff j * (t : ℚ) ^ j)) =
      P.coeff j * if j = r then (Nat.factorial r : ℚ) else 0 := by
    intro j hj
    have hjr : j ≤ r := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hSr
    rw [← sum_alt_choose_pow_eq hjr, mul_sum]
    refine sum_congr rfl fun t _ ↦ by ring
  rw [sum_congr rfl hterm]
  by_cases hSr_eq : #S = r
  · subst hSr_eq
    simp only [↓reduceIte]
    rw [sum_eq_single #S]
    · have hlead : P.coeff #S = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
      rw [hlead]; simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self _)) h
  · simp only [hSr_eq, ↓reduceIte]
    refine sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ r := by
      have := mem_range.mp hj
      omega
    simp [hne]

/-- Möbius sign-alternating sum over `T ∈ J.powerset` of `∏ l ∈ S, (#(A ∩ T) - l)`: vanishes when
`J ⊈ A` or `#S < #J`, and equals `(#J)!` when `J ⊆ A` and `#S = #J`. -/
private lemma sum_powerset_alt_prod_inter {α : Type*} [DecidableEq α] {J A : Finset α}
    {S : Finset ℕ} (hSJ : #S ≤ #J) :
    (∑ T ∈ J.powerset,
      (-1 : ℚ) ^ (#J - #T) * ∏ l ∈ S, ((#(A ∩ T) : ℚ) - (l : ℚ))) =
      if J ⊆ A ∧ #S = #J then (Nat.factorial #J : ℚ) else 0 := by
  by_cases hJA : J ⊆ A
  · have hAT : ∀ T ∈ J.powerset, A ∩ T = T := fun T hT ↦
      inter_eq_right.mpr ((mem_powerset.mp hT).trans hJA)
    have hpart : J.powerset = (range (#J + 1)).biUnion (fun t ↦ powersetCard t J) := by
      ext T
      simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun hTJ ↦ ⟨#T, Nat.lt_succ_of_le (card_le_card hTJ), hTJ, rfl⟩,
        fun ⟨_, _, hTJ, _⟩ ↦ hTJ⟩
    have hrew : (∑ T ∈ J.powerset,
        (-1 : ℚ) ^ (#J - #T) * ∏ l ∈ S, ((#(A ∩ T) : ℚ) - (l : ℚ))) =
        ∑ T ∈ J.powerset,
        (-1 : ℚ) ^ (#J - #T) * ∏ l ∈ S, ((#T : ℚ) - (l : ℚ)) := by
      refine sum_congr rfl fun T hT ↦ by rw [hAT T hT]
    rw [hrew, hpart, sum_biUnion]
    · have hinner : ∀ t ∈ range (#J + 1),
          (∑ T ∈ powersetCard t J, (-1 : ℚ) ^ (#J - #T) * ∏ l ∈ S, ((#T : ℚ) - (l : ℚ))) =
          (-1 : ℚ) ^ (#J - t) * ((#J).choose t : ℚ) * ∏ l ∈ S, ((t : ℚ) - (l : ℚ)) := by
        intro t _
        have hcst : ∀ T ∈ powersetCard t J,
            (-1 : ℚ) ^ (#J - #T) * ∏ l ∈ S, ((#T : ℚ) - (l : ℚ)) =
            (-1 : ℚ) ^ (#J - t) * ∏ l ∈ S, ((t : ℚ) - (l : ℚ)) := fun T hT ↦ by
          rw [(mem_powersetCard.mp hT).2]
        rw [sum_congr rfl hcst, sum_const, card_powersetCard, nsmul_eq_mul]
        ring
      rw [sum_congr rfl hinner, sum_alt_choose_prod_sub S hSJ]
      simp [hJA]
    · intro t₁ _ t₂ _ hne
      exact disjoint_left.mpr fun T h₁ h₂ ↦
        hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
  · simp only [hJA, false_and, ↓reduceIte]
    obtain ⟨y, hyJ, hyA⟩ := not_subset.mp hJA
    let J' : Finset α := J.erase y
    have hJ_card : #J = #J' + 1 := (card_erase_add_one hyJ).symm
    have hsplit : J.powerset = J'.powerset ∪ J'.powerset.image (insert y) := by
      ext T
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hTJ
        by_cases hyT : y ∈ T
        · right
          refine ⟨T.erase y, fun z hz ↦ ?_, insert_erase hyT⟩
          exact mem_erase.mpr ⟨(mem_erase.mp hz).1, hTJ (mem_of_mem_erase hz)⟩
        · left
          exact fun z hz ↦ mem_erase.mpr ⟨fun hzy ↦ hyT (hzy ▸ hz), hTJ hz⟩
      · rintro (hTJ' | ⟨U, hUJ', rfl⟩)
        · exact hTJ'.trans (erase_subset y J)
        · exact insert_subset_iff.mpr ⟨hyJ, hUJ'.trans (erase_subset y J)⟩
    have hdisj : Disjoint J'.powerset (J'.powerset.image (insert y)) := by
      refine disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
      rcases mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact notMem_erase y J (mem_powerset.mp hT₁ (mem_insert_self y U))
    have hinj : Set.InjOn (insert y) (J'.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have hy₁ : y ∉ U₁ := fun h ↦ notMem_erase y J (mem_powerset.mp (mem_coe.mp hU₁) h)
      have hy₂ : y ∉ U₂ := fun h ↦ notMem_erase y J (mem_powerset.mp (mem_coe.mp hU₂) h)
      rw [← erase_insert hy₁, ← erase_insert hy₂, heq]
    rw [hsplit, sum_union hdisj, sum_image hinj, ← sum_add_distrib]
    refine sum_eq_zero fun U hU ↦ ?_
    have hyU : y ∉ U := fun h ↦ notMem_erase y J (mem_powerset.mp hU h)
    have hAU : A ∩ insert y U = A ∩ U := by
      ext z
      simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hzA, hzy⟩ ↦ ⟨hzA, hzy.resolve_left fun h ↦ hyA (h ▸ hzA)⟩,
        fun ⟨hzA, hzU⟩ ↦ ⟨hzA, Or.inr hzU⟩⟩
    have hle_J' : #U ≤ #J' := card_le_card (mem_powerset.mp hU)
    have hexp : #J - #U = (#J - #(insert y U)) + 1 := by
      rw [card_insert_of_notMem hyU, hJ_card]
      omega
    rw [hAU, hexp, pow_succ]
    ring

/-- **Theorem 1.6** (`\label{thm1.6}`, `main.tex:188-194`, Snevily 2003): if `L : Finset ℕ` consists
of positive integers (`∀ l ∈ L, 0 < l`) and `𝒜` is an `L`-intersecting family of subsets of a
nonempty finite ground type `α` (`n = Fintype.card α ≥ 1`), then
`#𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j`. -/
theorem thm1_6 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {L : Finset ℕ}
    (hLpos : ∀ l ∈ L, 0 < l) {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ ∑ j ∈ range (#L + 1), (Fintype.card α - 1).choose j := by
  set s : ℕ := #L
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hL0 : L = ∅ := card_eq_zero.mp hs0
    rw [hs0, range_one, sum_singleton, Nat.choose_zero_right, card_le_one]
    intro A hA B hB
    by_contra hne
    have := mem_coe.mp (h𝒜 hA hB hne)
    simp [hL0] at this
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let M : Finset α := univ.erase x₀
  let ℐ : Finset (Finset α) := M.powerset.filter fun I ↦ #I ≤ s - 1
  let F : ↥𝒜 → Finset α → ℚ := fun A S ↦
    if x₀ ∉ A.1 ∧ #A.1 ∈ L then
      ((#(A.1 ∩ S) : ℚ) - (#A.1 : ℚ) * Finset.subsetMonomial ℚ ({x₀} : Finset α) S) *
        ∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ S) : ℚ) - (l : ℚ))
    else
      ∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ S) : ℚ) - (l : ℚ))
  let G : ↥ℐ → Finset α → ℚ := fun I S ↦
    (1 - Finset.subsetMonomial ℚ ({x₀} : Finset α) S) * Finset.subsetMonomial ℚ I.1 S
  let FG : ↥𝒜 ⊕ ↥ℐ → Finset α → ℚ := Sum.elim F G
  have hFG_mem : ∀ u : ↥𝒜 ⊕ ↥ℐ, FG u ∈ Finset.multilinearSubmodule ℚ α s := by
    rintro (A | I)
    · change F A ∈ Finset.multilinearSubmodule ℚ α s
      by_cases hcond : x₀ ∉ A.1 ∧ #A.1 ∈ L
      · have hfilt_le : #(L.filter (· < #A.1)) ≤ s - 1 := by
          have hsub : L.filter (· < #A.1) ⊆ L.erase #A.1 := fun l hl ↦
            mem_erase.mpr ⟨(mem_filter.mp hl).2.ne, (mem_filter.mp hl).1⟩
          exact (card_le_card hsub).trans_eq (card_erase_of_mem hcond.2)
        have hFA : F A =
            ((∑ a ∈ A.1, Finset.subsetMonomial ℚ ({a} : Finset α)) -
              (#A.1 : ℚ) • Finset.subsetMonomial ℚ ({x₀} : Finset α)) *
            ∏ l ∈ L.filter (· < #A.1),
              (fun S : Finset α ↦ (#(A.1 ∩ S) : ℚ) - (l : ℚ)) := by
          ext S
          simp only [F, hcond.1, not_false_eq_true, hcond.2, and_self, ↓reduceIte, Pi.mul_apply,
            Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply,
            Finset.sum_subsetMonomial_singleton]
        rw [hFA, show s = 1 + (s - 1) by omega]
        refine Finset.mul_mem_multilinearSubmodule ?_ ?_
        · exact Submodule.sub_mem _
            (Submodule.sum_mem _ fun a _ ↦
              Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
            (Submodule.smul_mem _ _ (Finset.subsetMonomial_mem_multilinearSubmodule (by simp)))
        · exact Finset.prod_mem_multilinearSubmodule hfilt_le
            fun l _ ↦ affineCardForm_mem_multilinearSubmodule A.1 (l : ℚ)
      · have hFA : F A = ∏ l ∈ L.filter (· < #A.1),
            (fun S : Finset α ↦ (#(A.1 ∩ S) : ℚ) - (l : ℚ)) := by
          ext S; simp [F, hcond, Finset.prod_apply]
        rw [hFA]
        exact Finset.prod_mem_multilinearSubmodule (card_filter_le L _)
          fun l _ ↦ affineCardForm_mem_multilinearSubmodule A.1 (l : ℚ)
    · change G I ∈ Finset.multilinearSubmodule ℚ α s
      have hG : G I =
          (Finset.subsetMonomial ℚ (∅ : Finset α) - Finset.subsetMonomial ℚ ({x₀} : Finset α)) *
            Finset.subsetMonomial ℚ I.1 := by
        ext S; simp [G]
      rw [hG, show s = 1 + (s - 1) by omega]
      exact Finset.mul_mem_multilinearSubmodule
        (Submodule.sub_mem _
          (Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
          (Finset.subsetMonomial_mem_multilinearSubmodule (by simp)))
        (Finset.subsetMonomial_mem_multilinearSubmodule (mem_filter.mp I.2).2)
  have hFG_li : LinearIndependent ℚ FG := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Stage 1: `c (Sum.inl B) = 0` for all `B` with `x₀ ∈ B.1`.
    have hstage1 : ∀ B : ↥𝒜, x₀ ∈ B.1 → c (Sum.inl B) = 0 := by
      by_contra! hnot
      let supp1 : Finset ↥𝒜 := univ.filter fun A ↦ x₀ ∈ A.1 ∧ c (Sum.inl A) ≠ 0
      obtain ⟨B, hB_mem, hB_min⟩ := supp1.exists_min_image (fun A : ↥𝒜 ↦ #A.1)
        (let ⟨A, hxA, hcA⟩ := hnot; ⟨A, mem_filter.mpr ⟨mem_univ A, hxA, hcA⟩⟩)
      have hxB : x₀ ∈ B.1 := (mem_filter.mp hB_mem).2.1
      have heval : ∑ A : ↥𝒜, c (Sum.inl A) * F A B.1 +
          ∑ I : ↥ℐ, c (Sum.inr I) * G I B.1 = 0 := by
        simpa [FG, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc B.1
      have hG0 : ∑ I : ↥ℐ, c (Sum.inr I) * G I B.1 = 0 :=
        Finset.sum_eq_zero fun I _ ↦ by simp [G, hxB]
      rw [hG0, add_zero, Finset.sum_eq_single B] at heval
      · have hFBB : F B B.1 ≠ 0 := by
          simp only [F, hxB, not_true_eq_false, false_and, ↓reduceIte, inter_self]
          exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'
        exact (mem_filter.mp hB_mem).2.2 ((mul_eq_zero.mp heval).resolve_right hFBB)
      · intro A _ hAB
        by_cases hcA : c (Sum.inl A) = 0
        · simp [hcA]
        have hinter_L : #(A.1 ∩ B.1) ∈ L :=
          mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h))
        by_cases hxA : x₀ ∈ A.1
        · have hle : #B.1 ≤ #A.1 := hB_min A (mem_filter.mpr ⟨mem_univ A, hxA, hcA⟩)
          have hnsub : ¬ A.1 ⊆ B.1 := fun hsub ↦
            hAB (Subtype.ext (eq_of_subset_of_card_le hsub hle))
          have hlt : #(A.1 ∩ B.1) < #A.1 :=
            card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩)
          have hFAB : F A B.1 = 0 := by
            simp only [F, hxA, not_true_eq_false, false_and, ↓reduceIte]
            exact Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
          rw [hFAB, mul_zero]
        · by_cases hAL : #A.1 ∈ L
          · by_cases hsub : A.1 ⊆ B.1
            · have hFAB : F A B.1 = 0 := by
                simp [F, hxA, hAL, hxB, inter_eq_left.mpr hsub]
              rw [hFAB, mul_zero]
            · have hlt : #(A.1 ∩ B.1) < #A.1 :=
                card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨inter_subset_left, fun h ↦ hsub (inter_eq_left.mp h)⟩)
              have hprod0 : (∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ B.1) : ℚ) - (l : ℚ))) = 0 :=
                Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
              simp [F, hxA, hAL, hprod0]
          · have hlt : #(A.1 ∩ B.1) < #A.1 :=
              lt_of_le_of_ne (card_le_card inter_subset_left) fun h ↦ hAL (h ▸ hinter_L)
            have hFAB : F A B.1 = 0 := by
              simp only [F, hAL, and_false, ↓reduceIte]
              exact Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
            rw [hFAB, mul_zero]
      · exact fun h ↦ absurd (mem_univ B) h
    -- Stage 2: `c (Sum.inl B) = 0` for all `B` with `x₀ ∉ B.1` and `#B.1 ∉ L`.
    have hstage2 : ∀ B : ↥𝒜, x₀ ∉ B.1 → #B.1 ∉ L → c (Sum.inl B) = 0 := by
      intro B hxB hBL
      let S₀ : Finset α := insert x₀ B.1
      have hxS₀ : x₀ ∈ S₀ := mem_insert_self x₀ B.1
      have heval : ∑ A : ↥𝒜, c (Sum.inl A) * F A S₀ +
          ∑ I : ↥ℐ, c (Sum.inr I) * G I S₀ = 0 := by
        simpa [FG, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc S₀
      have hG0 : ∑ I : ↥ℐ, c (Sum.inr I) * G I S₀ = 0 :=
        Finset.sum_eq_zero fun I _ ↦ by simp [G, hxS₀]
      rw [hG0, add_zero, Finset.sum_eq_single B] at heval
      · have hBS₀ : B.1 ∩ S₀ = B.1 := by
          ext y; simp only [S₀, mem_inter, mem_insert]
          exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, Or.inr hy⟩⟩
        have hFBB : F B S₀ ≠ 0 := by
          simp only [F, hBL, and_false, ↓reduceIte, hBS₀]
          exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'
        exact (mul_eq_zero.mp heval).resolve_right hFBB
      · intro A _ hAB
        by_cases hxA : x₀ ∈ A.1
        · rw [hstage1 A hxA, zero_mul]
        · have hAS₀ : A.1 ∩ S₀ = A.1 ∩ B.1 := by
            ext y; simp only [S₀, mem_inter, mem_insert]
            exact ⟨fun ⟨hyA, hyB⟩ ↦ ⟨hyA, hyB.resolve_left fun hyx ↦ hxA (hyx ▸ hyA)⟩,
              fun ⟨hyA, hyB⟩ ↦ ⟨hyA, Or.inr hyB⟩⟩
          have hinter_L : #(A.1 ∩ B.1) ∈ L :=
            mem_coe.mp (h𝒜 A.2 B.2 fun h ↦ hAB (Subtype.ext h))
          by_cases hAL : #A.1 ∈ L
          · by_cases hsub : A.1 ⊆ B.1
            · simp [F, hxA, hAL, hxS₀, hAS₀, inter_eq_left.mpr hsub]
            · have hlt : #(A.1 ∩ B.1) < #A.1 :=
                card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨inter_subset_left, fun h ↦ hsub (inter_eq_left.mp h)⟩)
              have hprod0 : (∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ B.1) : ℚ) - (l : ℚ))) = 0 :=
                Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
              simp [F, hxA, hAL, hAS₀, hprod0]
          · have hlt : #(A.1 ∩ B.1) < #A.1 :=
              lt_of_le_of_ne (card_le_card inter_subset_left) fun h ↦ hAL (h ▸ hinter_L)
            have hprod0 : (∏ l ∈ L.filter (· < #A.1), ((#(A.1 ∩ B.1) : ℚ) - (l : ℚ))) = 0 :=
              Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
            simp [F, hAL, hAS₀, hprod0]
      · exact fun h ↦ absurd (mem_univ B) h
    -- Stage 3: `c (Sum.inl B) = 0` for all `B` with `x₀ ∉ B.1` and `#B.1 ∈ L`.
    have hstage3 : ∀ B : ↥𝒜, x₀ ∉ B.1 → #B.1 ∈ L → c (Sum.inl B) = 0 := by
      by_contra! hnot
      let supp3 : Finset ↥𝒜 := univ.filter fun A ↦ x₀ ∉ A.1 ∧ #A.1 ∈ L ∧ c (Sum.inl A) ≠ 0
      obtain ⟨B₀, hB₀_mem, hB₀_max⟩ := supp3.exists_max_image (fun A : ↥𝒜 ↦ #A.1)
        (let ⟨A, hxA, hAL, hcA⟩ := hnot; ⟨A, mem_filter.mpr ⟨mem_univ A, hxA, hAL, hcA⟩⟩)
      have hB₀_props := (mem_filter.mp hB₀_mem).2
      let k₀ : ℕ := #B₀.1
      have hk₀_L : k₀ ∈ L := hB₀_props.2.1
      -- For every `T ⊆ M`, evaluating at `insert x₀ T` yields
      -- `∑_{A ∈ supp3} c(A) * ∏_{l ∈ L, l ≤ #A} (#(A ∩ T) - l) = 0`.
      have heval_T : ∀ T ⊆ M,
          ∑ A ∈ supp3, c (Sum.inl A) *
            (∏ l ∈ L.filter (· ≤ #A.1), ((#(A.1 ∩ T) : ℚ) - (l : ℚ))) = 0 := by
        intro T _
        let S : Finset α := insert x₀ T
        have hxS : x₀ ∈ S := mem_insert_self x₀ T
        have heval : ∑ A : ↥𝒜, c (Sum.inl A) * F A S +
            ∑ I : ↥ℐ, c (Sum.inr I) * G I S = 0 := by
          simpa [FG, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc S
        have hG0 : ∑ I : ↥ℐ, c (Sum.inr I) * G I S = 0 :=
          Finset.sum_eq_zero fun I _ ↦ by simp [G, hxS]
        rw [hG0, add_zero] at heval
        have hfilter_sum : ∑ A : ↥𝒜, c (Sum.inl A) * F A S =
            ∑ A ∈ supp3, c (Sum.inl A) * F A S := by
          refine (sum_subset (subset_univ supp3) fun A _ hnot3 ↦ ?_).symm
          simp only [supp3, mem_filter, mem_univ, true_and] at hnot3
          by_cases hxA : x₀ ∈ A.1
          · simp [hstage1 A hxA]
          · by_cases hAL : #A.1 ∈ L
            · have hc0 : c (Sum.inl A) = 0 := by tauto
              simp [hc0]
            · simp [hstage2 A hxA hAL]
        rw [hfilter_sum] at heval
        rw [← heval]
        refine sum_congr rfl fun A hA ↦ ?_
        have hA_props := (mem_filter.mp hA).2
        have hAS : A.1 ∩ S = A.1 ∩ T := by
          ext y; simp only [S, mem_inter, mem_insert]
          exact ⟨fun ⟨hyA, hyT⟩ ↦ ⟨hyA, hyT.resolve_left fun hyx ↦ hA_props.1 (hyx ▸ hyA)⟩,
            fun ⟨hyA, hyT⟩ ↦ ⟨hyA, Or.inr hyT⟩⟩
        have hfilt_ins : L.filter (· ≤ #A.1) = insert #A.1 (L.filter (· < #A.1)) := by
          ext l
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hlL, hle⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlL, hlt⟩
          · rintro (rfl | ⟨hlL, hlt⟩)
            · exact ⟨hA_props.2.1, le_rfl⟩
            · exact ⟨hlL, hlt.le⟩
        have hnot_lt : #A.1 ∉ L.filter (· < #A.1) := by simp
        simp only [F, hA_props.1, not_false_eq_true, hA_props.2.1, and_self, ↓reduceIte,
          Finset.subsetMonomial_apply, singleton_subset_iff, hxS, mul_one, hAS, hfilt_ins,
          prod_insert hnot_lt]
      -- Extract `r`-subset incidence sums on the top slice `𝒞_top = supp3.filter (#· = k₀)`.
      let L_le : Finset ℕ := L.filter (· ≤ k₀)
      let r : ℕ := #L_le
      have hr_pos : 1 ≤ r := card_pos.mpr ⟨k₀, mem_filter.mpr ⟨hk₀_L, le_rfl⟩⟩
      have hr_le_k₀ : r ≤ k₀ := by
        have hsub : L_le ⊆ Icc 1 k₀ := fun l hl ↦
          mem_Icc.mpr ⟨hLpos l (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
        exact (card_le_card hsub).trans_eq (by simp)
      let 𝒞_top : Finset ↥𝒜 := supp3.filter fun A ↦ #A.1 = k₀
      have hJ_zero : ∀ J ∈ powersetCard r M,
          ∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0) = 0 := by
        intro J hJ
        have hJM : J ⊆ M := (mem_powersetCard.mp hJ).1
        have hJcard : #J = r := (mem_powersetCard.mp hJ).2
        have hmob : ∑ T ∈ J.powerset, (-1 : ℚ) ^ (#J - #T) *
            (∑ A ∈ supp3, c (Sum.inl A) *
              (∏ l ∈ L.filter (· ≤ #A.1), ((#(A.1 ∩ T) : ℚ) - (l : ℚ)))) = 0 := by
          refine sum_eq_zero fun T hT ↦ ?_
          rw [heval_T T ((mem_powerset.mp hT).trans hJM), mul_zero]
        have hswap : (∑ T ∈ J.powerset, (-1 : ℚ) ^ (#J - #T) *
            (∑ A ∈ supp3, c (Sum.inl A) *
              (∏ l ∈ L.filter (· ≤ #A.1), ((#(A.1 ∩ T) : ℚ) - (l : ℚ))))) =
            ∑ A ∈ supp3, c (Sum.inl A) *
              (∑ T ∈ J.powerset, (-1 : ℚ) ^ (#J - #T) *
                ∏ l ∈ L.filter (· ≤ #A.1), ((#(A.1 ∩ T) : ℚ) - (l : ℚ))) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun A _ ↦ sum_congr rfl fun T _ ↦ by ring
        rw [hswap] at hmob
        have htermA : ∀ A ∈ supp3,
            c (Sum.inl A) * (∑ T ∈ J.powerset, (-1 : ℚ) ^ (#J - #T) *
              ∏ l ∈ L.filter (· ≤ #A.1), ((#(A.1 ∩ T) : ℚ) - (l : ℚ))) =
            if #A.1 = k₀ ∧ J ⊆ A.1 then c (Sum.inl A) * (Nat.factorial r : ℚ) else 0 := by
          intro A hA
          have hle_k₀ : #A.1 ≤ k₀ := hB₀_max A hA
          have hsub_L : L.filter (· ≤ #A.1) ⊆ L_le :=
            fun l hl ↦ mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.trans hle_k₀⟩
          have hcard_le : #(L.filter (· ≤ #A.1)) ≤ #J :=
            hJcard ▸ card_le_card hsub_L
          rw [sum_powerset_alt_prod_inter hcard_le]
          by_cases hAk₀ : #A.1 = k₀
          · have hcard_eq : #(L.filter (· ≤ #A.1)) = #J := by
              rw [hAk₀, hJcard]
            rw [hcard_eq]
            simp only [hAk₀, true_and, and_true, hJcard]
            split_ifs <;> ring
          · have hlt_k₀ : #A.1 < k₀ := lt_of_le_of_ne hle_k₀ hAk₀
            have hssub_L : L.filter (· ≤ #A.1) ⊂ L_le :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub_L, fun heq ↦ by
                have hk₀_in : k₀ ∈ L.filter (· ≤ #A.1) :=
                  heq.symm ▸ mem_filter.mpr ⟨hk₀_L, le_rfl⟩
                have := (mem_filter.mp hk₀_in).2
                omega⟩
            have hcard_lt : #(L.filter (· ≤ #A.1)) < #J :=
              hJcard ▸ card_lt_card hssub_L
            simp [hAk₀, hcard_lt.ne]
        rw [sum_congr rfl htermA] at hmob
        have hfact_ne : (Nat.factorial r : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hsum_top : (∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0)) *
            (Nat.factorial r : ℚ) = 0 := by
          have h1 : (∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0)) *
              (Nat.factorial r : ℚ) =
              ∑ A ∈ supp3,
                if #A.1 = k₀ ∧ J ⊆ A.1 then c (Sum.inl A) * (Nat.factorial r : ℚ) else 0 := by
            rw [sum_mul, sum_filter]
            refine sum_congr rfl fun A _ ↦ ?_
            by_cases hk : #A.1 = k₀ <;> by_cases hJA : J ⊆ A.1 <;> simp [hk, hJA]
          rw [h1]
          exact hmob
        exact (mul_eq_zero.mp hsum_top).resolve_right hfact_ne
      -- Descend from `#J = r` to any `I ⊆ M` with `#I ≤ r - 1`:
      have hI_zero : ∀ I ⊆ M, #I ≤ r - 1 →
          ∑ A ∈ 𝒞_top, (if I ⊆ A.1 then c (Sum.inl A) else 0) = 0 := by
        intro I hIM hI_le
        have hdouble : ∑ J ∈ powersetCard r M,
            (if I ⊆ J then ∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0) else 0) = 0 := by
          refine sum_eq_zero fun J hJ ↦ ?_
          rw [hJ_zero J hJ, ite_self]
        have hswap2 : (∑ J ∈ powersetCard r M,
            (if I ⊆ J then ∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0) else 0)) =
            ∑ A ∈ 𝒞_top, c (Sum.inl A) *
              (#((powersetCard r M).filter fun J ↦ I ⊆ J ∧ J ⊆ A.1) : ℚ) := by
          have h1 : ∀ J ∈ powersetCard r M,
              (if I ⊆ J then ∑ A ∈ 𝒞_top, (if J ⊆ A.1 then c (Sum.inl A) else 0) else 0) =
              ∑ A ∈ 𝒞_top, if I ⊆ J ∧ J ⊆ A.1 then c (Sum.inl A) else 0 := by
            intro J _
            by_cases hIJ : I ⊆ J <;> simp [hIJ]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl fun A _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        rw [hswap2] at hdouble
        have hcount : ∀ A ∈ 𝒞_top,
            #((powersetCard r M).filter fun J ↦ I ⊆ J ∧ J ⊆ A.1) =
              if I ⊆ A.1 then (k₀ - #I).choose (r - #I) else 0 := by
          intro A hA
          have hAM : A.1 ⊆ M := fun y hy ↦
            mem_erase.mpr ⟨fun hyx ↦ (mem_filter.mp (mem_filter.mp hA).1).2.1 (hyx ▸ hy),
              mem_univ y⟩
          have hAk₀ : #A.1 = k₀ := (mem_filter.mp hA).2
          split_ifs with hIA
          · have hbij : #((powersetCard r M).filter fun J ↦ I ⊆ J ∧ J ⊆ A.1) =
                #(powersetCard (r - #I) (A.1 \ I)) := by
              refine Finset.card_bij (fun J _ ↦ J \ I) ?_ ?_ ?_
              · intro J hJ
                have hJ' := mem_filter.mp hJ
                have hJr := (mem_powersetCard.mp hJ'.1).2
                exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hJ'.2.2 Subset.rfl,
                  by rw [card_sdiff_of_subset hJ'.2.1, hJr]⟩
              · intro J₁ hJ₁ J₂ hJ₂ heq
                have h₁ := (mem_filter.mp hJ₁).2.1
                have h₂ := (mem_filter.mp hJ₂).2.1
                rw [← sdiff_union_of_subset h₁, ← sdiff_union_of_subset h₂, heq]
              · intro U hU
                have hU' := mem_powersetCard.mp hU
                have hdisj : Disjoint U I := disjoint_sdiff_self_left.mono_left hU'.1
                have hUsubA : U ⊆ A.1 := hU'.1.trans sdiff_subset
                have hcard_UI : #(U ∪ I) = r := by
                  rw [card_union_of_disjoint hdisj, hU'.2]
                  have := card_le_card hIA
                  omega
                refine ⟨U ∪ I, mem_filter.mpr ⟨mem_powersetCard.mpr
                  ⟨(union_subset hUsubA hIA).trans hAM, hcard_UI⟩,
                  subset_union_right, union_subset hUsubA hIA⟩, ?_⟩
                exact union_sdiff_cancel_right hdisj
            rw [hbij, card_powersetCard, card_sdiff_of_subset hIA, hAk₀]
          · rw [card_eq_zero, filter_eq_empty_iff]
            intro J _ ⟨hIJ, hJA⟩
            exact hIA (hIJ.trans hJA)
        have hch_ne : ((k₀ - #I).choose (r - #I) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : r - #I ≤ k₀ - #I)).ne'
        have hmul_eq : (∑ A ∈ 𝒞_top, if I ⊆ A.1 then c (Sum.inl A) else 0) *
            ((k₀ - #I).choose (r - #I) : ℚ) = 0 := by
          have h1 : (∑ A ∈ 𝒞_top, if I ⊆ A.1 then c (Sum.inl A) else 0) *
              ((k₀ - #I).choose (r - #I) : ℚ) =
              ∑ A ∈ 𝒞_top, c (Sum.inl A) *
                (#((powersetCard r M).filter fun J ↦ I ⊆ J ∧ J ⊆ A.1) : ℚ) := by
            rw [sum_mul]
            refine sum_congr rfl fun A hA ↦ ?_
            rw [hcount A hA]
            split_ifs <;> simp
          rw [h1]
          exact hdouble
        exact (mul_eq_zero.mp hmul_eq).resolve_right hch_ne
      -- Express `∏_{l ∈ L_lt} (z - l)` in Newton's falling-binomial basis.
      let L_lt : Finset ℕ := L.filter (· < k₀)
      have hL_lt_card : #L_lt = r - 1 := by
        have h_eq : L_lt = L_le.erase k₀ := by
          ext l; simp only [L_lt, L_le, mem_filter, mem_erase]
          exact ⟨fun ⟨hl, hlt⟩ ↦ ⟨hlt.ne, hl, hlt.le⟩,
            fun ⟨hne, hl, hle⟩ ↦ ⟨hl, lt_of_le_of_ne hle hne⟩⟩
        have hk₀_mem : k₀ ∈ L_le := mem_filter.mpr ⟨hk₀_L, le_rfl⟩
        rw [h_eq, card_erase_of_mem hk₀_mem]
      have hnewton : ∃ d : ℕ → ℚ, ∀ n : ℕ,
          (∏ l ∈ L_lt, ((n : ℚ) - (l : ℚ))) =
            ∑ i ∈ range r, d i * (n.choose i : ℚ) := by
        suffices hgen : ∀ (m : ℕ) (P : Polynomial ℚ), P.natDegree ≤ m →
            ∃ d : ℕ → ℚ, ∀ n : ℕ, P.eval (n : ℚ) = ∑ i ∈ range (m + 1), d i * (n.choose i : ℚ) by
          let P : Polynomial ℚ := ∏ l ∈ L_lt, (Polynomial.X - Polynomial.C (l : ℚ))
          have hdeg : P.natDegree ≤ r - 1 := by
            rw [natDegree_prod_X_sub_C_nat, hL_lt_card]
          obtain ⟨d, hd⟩ := hgen (r - 1) P hdeg
          refine ⟨d, fun n ↦ ?_⟩
          have h1 := hd n
          simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, show r - 1 + 1 = r by omega] at h1
          exact h1
        intro m
        induction m with
        | zero =>
          intro P hdeg
          rw [Polynomial.eq_C_of_natDegree_le_zero hdeg]
          exact ⟨fun _ ↦ P.coeff 0, fun n ↦ by simp⟩
        | succ m ihm =>
          intro P hdeg
          let fall : Polynomial ℚ := ∏ j ∈ range (m + 1), (Polynomial.X - Polynomial.C (j : ℚ))
          have hfall_eval : ∀ n : ℕ, fall.eval (n : ℚ) =
              ((m + 1).factorial : ℚ) * (n.choose (m + 1) : ℚ) := by
            intro n
            simp only [fall, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            have hnat : (∏ j ∈ range (m + 1), ((n : ℚ) - (j : ℚ))) =
                ((m + 1).factorial * n.choose (m + 1) : ℕ) := by
              by_cases hnm : m + 1 ≤ n
              · rw [Nat.choose_eq_descFactorial_div_factorial,
                  Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial n (m + 1)),
                  Nat.descFactorial_eq_prod_range]
                push_cast
                refine prod_congr rfl fun j hj ↦ ?_
                have hjn : j ≤ n := (mem_range.mp hj).le.trans hnm
                rw [Nat.cast_sub hjn]
              · have h0 : n.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                rw [h0, mul_zero, Nat.cast_zero]
                exact Finset.prod_eq_zero (mem_range.mpr (by omega : n < m + 1)) (by simp)
            rw [hnat, Nat.cast_mul]
          let c_top : ℚ := P.coeff (m + 1)
          let P' : Polynomial ℚ := P - Polynomial.C c_top * fall
          have hP'_deg : P'.natDegree ≤ m := by
            by_cases hP'0 : P' = 0
            · simp [hP'0]
            refine Nat.lt_succ_iff.mp (lt_of_le_of_ne ?_ ?_)
            · refine (Polynomial.natDegree_sub_le P (Polynomial.C c_top * fall)).trans
                (max_le hdeg ?_)
              by_cases hc0 : c_top = 0
              · simp [hc0]
              · rw [Polynomial.natDegree_C_mul hc0, natDegree_prod_X_sub_C_nat, card_range]
            · intro heq
              have hcoeff : P'.coeff (m + 1) = 0 := by
                have hfall_monic : fall.Monic :=
                  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
                have hfall_deg : fall.natDegree = m + 1 := by
                  rw [natDegree_prod_X_sub_C_nat, card_range]
                have hfall_lead : fall.coeff (m + 1) = 1 := by
                  rw [← hfall_deg]
                  exact hfall_monic.leadingCoeff
                simp [P', c_top, hfall_lead]
              have hlead0 : P'.leadingCoeff = 0 := by
                rw [Polynomial.leadingCoeff, heq, hcoeff]
              exact Polynomial.leadingCoeff_ne_zero.mpr hP'0 hlead0
          obtain ⟨d₀, hd₀⟩ := ihm P' hP'_deg
          refine ⟨fun i ↦ if i = m + 1 then c_top * ((m + 1).factorial : ℚ) else d₀ i, fun n ↦ ?_⟩
          rw [sum_range_succ]
          have hP_split : P.eval (n : ℚ) = P'.eval (n : ℚ) + c_top * fall.eval (n : ℚ) := by
            simp [P']
          rw [hP_split, hd₀ n, hfall_eval n]
          have hsum_eq : (∑ x ∈ range (m + 1),
              (if x = m + 1 then c_top * ((m + 1).factorial : ℚ) else d₀ x) *
                (n.choose x : ℚ)) =
              ∑ x ∈ range (m + 1), d₀ x * (n.choose x : ℚ) := by
            refine sum_congr rfl fun x hx ↦ ?_
            have hxne : x ≠ m + 1 := (mem_range.mp hx).ne
            simp [hxne]
          rw [hsum_eq]
          simp only [↓reduceIte]
          ring
      obtain ⟨d, hd⟩ := hnewton
      -- Now evaluate `∑ A ∈ 𝒞_top, c(A) * ∏_{l ∈ L_lt} (#(A ∩ B₀) - l)`:
      have hB₀_in_top : B₀ ∈ 𝒞_top := mem_filter.mpr ⟨hB₀_mem, rfl⟩
      have hB₀_M : B₀.1 ⊆ M := fun y hy ↦
        mem_erase.mpr ⟨fun hyx ↦ hB₀_props.1 (hyx ▸ hy), mem_univ y⟩
      have hQ_zero : ∑ A ∈ 𝒞_top, c (Sum.inl A) *
          (∏ l ∈ L_lt, ((#(A.1 ∩ B₀.1) : ℚ) - (l : ℚ))) = 0 := by
        simp_rw [hd]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ r - 1 := Nat.lt_succ_iff.mp (by have := mem_range.mp hi; omega)
        -- Rewrite `(#(A.1 ∩ B₀.1)).choose i` via `powersetCard i B₀.1`.
        have hch_expand : ∀ A ∈ 𝒞_top,
            ((#(A.1 ∩ B₀.1)).choose i : ℚ) =
              ∑ I ∈ powersetCard i B₀.1, if I ⊆ A.1 then (1 : ℚ) else 0 := by
          intro A _
          rw [← card_powersetCard i (A.1 ∩ B₀.1)]
          have hfilt : powersetCard i (A.1 ∩ B₀.1) =
              (powersetCard i B₀.1).filter (fun I ↦ I ⊆ A.1) := by
            ext I
            simp only [mem_powersetCard, subset_inter_iff, mem_filter]
            tauto
          rw [hfilt, sum_boole]
        have hinner_i : ∑ A ∈ 𝒞_top, c (Sum.inl A) * (d i * ((#(A.1 ∩ B₀.1)).choose i : ℚ)) =
            d i * ∑ I ∈ powersetCard i B₀.1,
              ∑ A ∈ 𝒞_top, (if I ⊆ A.1 then c (Sum.inl A) else 0) := by
          have h1 : ∀ A ∈ 𝒞_top,
              c (Sum.inl A) * (d i * ((#(A.1 ∩ B₀.1)).choose i : ℚ)) =
              d i * ∑ I ∈ powersetCard i B₀.1, (if I ⊆ A.1 then c (Sum.inl A) else 0) := by
            intro A hA
            rw [hch_expand A hA, ← mul_assoc, mul_comm (c (Sum.inl A)) (d i), mul_assoc, mul_sum]
            congr 1
            refine sum_congr rfl fun I _ ↦ ?_
            split_ifs <;> simp
          rw [sum_congr rfl h1, ← mul_sum, sum_comm]
        rw [hinner_i]
        suffices h0 : (∑ I ∈ powersetCard i B₀.1,
            ∑ A ∈ 𝒞_top, if I ⊆ A.1 then c (Sum.inl A) else 0) = 0 by
          rw [h0, mul_zero]
        refine sum_eq_zero fun I hI ↦ ?_
        have hI' := mem_powersetCard.mp hI
        exact hI_zero I (hI'.1.trans hB₀_M) (hI'.2 ▸ hi_le)
      -- On `𝒞_top`, for `A ≠ B₀`, `#(A.1 ∩ B₀.1) ∈ L_lt` so the product is `0`, isolating `B₀`!
      rw [Finset.sum_eq_single B₀] at hQ_zero
      · have hprod_ne : (∏ l ∈ L_lt, ((#(B₀.1 ∩ B₀.1) : ℚ) - (l : ℚ))) ≠ 0 := by
          rw [inter_self]
          exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (Nat.cast_lt.mpr (mem_filter.mp hl).2).ne'
        exact hB₀_props.2.2 ((mul_eq_zero.mp hQ_zero).resolve_right hprod_ne)
      · intro A hA hAB₀
        have hAk₀ : #A.1 = k₀ := (mem_filter.mp hA).2
        have hnsub : ¬ A.1 ⊆ B₀.1 := fun hsub ↦
          hAB₀ (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [hAk₀])))
        have hlt : #(A.1 ∩ B₀.1) < k₀ :=
          hAk₀ ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩)
        have hinter_L : #(A.1 ∩ B₀.1) ∈ L :=
          mem_coe.mp (h𝒜 A.2 B₀.2 fun h ↦ hAB₀ (Subtype.ext h))
        have hprod0 : (∏ l ∈ L_lt, ((#(A.1 ∩ B₀.1) : ℚ) - (l : ℚ))) = 0 :=
          Finset.prod_eq_zero (mem_filter.mpr ⟨hinter_L, hlt⟩) (by simp)
        rw [hprod0, mul_zero]
      · exact fun h ↦ absurd hB₀_in_top h
    have hc_left : ∀ A : ↥𝒜, c (Sum.inl A) = 0 := by
      intro A
      by_cases hxA : x₀ ∈ A.1
      · exact hstage1 A hxA
      · by_cases hAL : #A.1 ∈ L
        · exact hstage3 A hxA hAL
        · exact hstage2 A hxA hAL
    -- Stage 4: `c (Sum.inr I) = 0` for all `I ∈ ℐ`.
    have hc_right : ∀ m : ℕ, ∀ I : ↥ℐ, #I.1 = m → c (Sum.inr I) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro J hJ
        have hxJ : x₀ ∉ J.1 :=
          fun hx ↦ (mem_erase.mp (mem_powerset.mp (mem_filter.mp J.2).1 hx)).1 rfl
        have heval : ∑ A : ↥𝒜, c (Sum.inl A) * F A J.1 +
            ∑ I : ↥ℐ, c (Sum.inr I) * G I J.1 = 0 := by
          simpa [FG, Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type] using congr_fun hc J.1
        have hF0 : ∑ A : ↥𝒜, c (Sum.inl A) * F A J.1 = 0 :=
          Finset.sum_eq_zero fun A _ ↦ by simp [hc_left A]
        rw [hF0, zero_add, Finset.sum_eq_single J] at heval
        · simpa [G, hxJ] using heval
        · intro I _ hIJ
          by_cases hsub : I.1 ⊆ J.1
          · have hssub : I.1 ⊂ J.1 :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hIJ (Subtype.ext h)⟩
            rw [ih #I.1 (hJ ▸ card_lt_card hssub) I rfl, zero_mul]
          · simp [G, Finset.subsetMonomial_apply, hsub]
        · exact fun h ↦ absurd (mem_univ J) h
    exact Sum.rec hc_left fun I ↦ hc_right #I.1 I rfl
  let gSub : ↥𝒜 ⊕ ↥ℐ → Finset.multilinearSubmodule ℚ α s := fun u ↦ ⟨FG u, hFG_mem u⟩
  have hgSub_li : LinearIndependent ℚ gSub := by
    rw [Fintype.linearIndependent_iff] at hFG_li ⊢
    exact fun c hc u ↦ hFG_li c (by simpa [gSub] using congrArg Subtype.val hc) u
  have hdim := hgSub_li.fintype_card_le_finrank
  rw [Finset.finrank_multilinearSubmodule, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe] at hdim
  have hM_card : #M = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ x₀), card_univ]
  have hℐ_card : #ℐ = ∑ j ∈ range s, (Fintype.card α - 1).choose j := by
    have hpart : ℐ = (range s).biUnion (fun j ↦ powersetCard j M) := by
      ext I
      simp only [ℐ, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun ⟨hIM, hle⟩ ↦ ⟨#I, by omega, hIM, rfl⟩,
        fun ⟨j, hj, hIM, hcard⟩ ↦ ⟨hIM, by omega⟩⟩
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [card_powersetCard, hM_card]
    · intro j₁ _ j₂ _ hne
      exact disjoint_left.mpr fun I h₁ h₂ ↦
        hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
  have hpascal_sum : ∑ j ∈ range (s + 1), (Fintype.card α).choose j =
      (∑ j ∈ range s, (Fintype.card α - 1).choose j) +
        ∑ j ∈ range (s + 1), (Fintype.card α - 1).choose j := by
    obtain ⟨n', hn'⟩ : ∃ n', Fintype.card α = n' + 1 := ⟨Fintype.card α - 1, by
      have := Fintype.card_pos (α := α); omega⟩
    rw [hn', Nat.add_sub_cancel]
    induction s with
    | zero => simp
    | succ m ihm =>
      rw [sum_range_succ (n := m + 1), ihm, Nat.choose_succ_succ' n' m]
      conv_rhs => rw [sum_range_succ, sum_range_succ]
      ring
  rw [hℐ_card, hpascal_sum] at hdim
  omega

/-- **Conjecture 1.7** (`\label{conj1.7}`, `main.tex:200-204`, Snevily 1995): Snevily's conjecture
in Section 1 is equivalent to the canonical `Finset.SnevilyIntersectingConjecture` predicate. -/
theorem conj1_7_iff :
    Finset.SnevilyIntersectingConjecture ↔
      ∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
        (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
        ∀ (𝒜 : Finset (Finset (Fin n))),
          Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
          (∀ A ∈ 𝒜, #A ∈ K) →
          #𝒜 ≤ n.choose #L :=
  Finset.snevilyIntersectingConjecture_iff

/-- **Theorem 1.8** (`\label{thm1.8}`, `main.tex:208-212`, Snevily 1995): if `L = range s`,
`K : Finset ℕ` is a nonempty set of positive integers with `s ≤ K.min' hK`, and `𝒜` is an
`L`-intersecting family of subsets of `α` with `#A ∈ K` for all `A ∈ 𝒜`, then
`#𝒜 ≤ (Fintype.card α).choose s`. -/
theorem thm1_8 {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} {K : Finset ℕ} (hK : K.Nonempty)
    (hsK : s ≤ K.min' hK) {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf ((range s : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)))
    (hAK : ∀ A ∈ 𝒜, #A ∈ K) :
    #𝒜 ≤ (Fintype.card α).choose s :=
  Finset.card_le_choose_of_isIntersectingOf_range h𝒜
    fun A hA ↦ hsK.trans (min'_le K #A (hAK A hA))

end SnevilyPositiveAndConjecture

end Papers.arxiv_2403_04139
end
