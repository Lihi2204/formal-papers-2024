module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.BoundarySwap

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 2 Structure, Lemma `maximal-f`, and General Upper Bound

This module completes the upper-bound proof of Theorem `\ref{maintheorem}` in Section 3 of
Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang, *"Non-uniform Cross-intersecting Families"*
(`arXiv:2411.18426`):

1. `case2_structure`: in Case 2 (`1 < l`, `({⟨l - 1, _⟩} ∈ 𝒢_γ)`), every `α ≠ γ` satisfies
   `𝒢_α = {finInitialSegment n l}`, `l ≤ otherMaxMin m R γ`, `ℒ_α = M2Init n l (R α)`,
   `ℒ_γ = M1Init n l (R γ)`, and `∑ j, #(ℒ j) = mConfigSum m n l R γ`.
2. `mConfigSum_succ_identity`, `maximalF_choose_mul_le`, `maximalF_choose_mul_lt`, `maximal_f`:
   discrete difference identities `(equ-3)`/`(equ-4)`, cross-binomial bounds `(equ-6)`, and
   maximization of `F_γ(l) = mConfigSum m n l R γ` over `1 ≤ l ≤ otherMaxMin m R γ`.
3. `mConfigSum_lt_starSumBound_of_add_eq`, `case1_at_lex_maximizer_implies_add_eq`: unconditional
   comparison when `n = a₀ + b₀` with `R γ = {a₀}` and `b₀ ∈ R α₀`, and exact `n = k₁ + k₂`
   reduction when Case 1 occurs at an arbitrary slicewise L-initial maximizer.
4. `maintheorem_upper_bound`: general upper bound `∑ j, #(ℱ j) ≤ mainBound m n R` for all
   `2 ≤ m`, `0 < n`, `R j ⊆ Icc 1 n`, `(R j).Nonempty`, `k₁ + k₂ ≤ n`, and
   `IsNonemptyCrossIntersecting R ℱ`.

## Source correspondence

From `main.tex` (Section 3, Proof of Theorem `\ref{maintheorem}`):
- `case2_structure`: Case 2 (`u = 1`, `u = l` ruled out by `{0} ∈ 𝒢_γ`).
- `maximal_f`: Lemma `\ref{maximal-f}` and `n = k_1 + k_2` endpoint analysis.
- `maintheorem_upper_bound`: upper bound inequality of Theorem `\ref{maintheorem}`.

## Formalization Notes

Lemma `\ref{maximal-f}` and the upper bound use the repaired threshold `otherMaxMin m R γ` in place
of `paperKMin m R γ`, and the `n = k_1 + k_2` boundary analysis allows either index ordering of
`{k_1}` and `{k_2}` when `m = 2`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Case 2 (`u = 1`): exact extremal `M1Init`/`M2Init` structure -/

section CaseTwo

/-- **Case 2 structure (`u = 1`)**: at a monotone, left-compressed maximizer `ℒ` of extent
`l > 1` with `{0} ∈ 𝒢_γ` and `(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) 1).Nonempty`,
we have `l ≤ otherMaxMin m R γ`, `ℒ γ = M1Init n l (R γ)`, `ℒ α = M2Init n l (R α)` for all
`α ≠ γ`, and `∑ j, #(ℒ j) = mConfigSum m n l R γ`. -/
theorem case2_structure {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hl1 : 1 < l) {γ : Fin m}
    (h1_mem : (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) 1).Nonempty) :
    l ≤ otherMaxMin m R γ ∧
      ℒ γ = M1Init n l (R γ) ∧
      (∀ α : Fin m, α ≠ γ → ℒ α = M2Init n l (R α)) ∧
      ∑ j : Fin m, #(ℒ j) = mConfigSum m n l R γ := by
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  obtain ⟨E₁, hE₁⟩ := h1_mem
  have hE₁_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE₁).1
  have hE₁_card : #E₁ = 1 := (mem_sliceFamily.mp hE₁).2
  have hpred_mem : ⟨l - 1, by omega⟩ ∈ E₁ :=
    pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem hE₁_bd.1) hE₁_bd.2
  have hpred_gen : {⟨l - 1, by omega⟩} ∈ generatingFamily n (R γ) (ℒ γ) := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hE₁_card
    have hxeq : x = ⟨l - 1, by omega⟩ := (mem_singleton.mp (hx ▸ hpred_mem)).symm
    have hE₁_eq : E₁ = {⟨l - 1, by omega⟩} := hx.trans (congrArg singleton hxeq)
    exact hE₁_eq ▸ hE₁_bd.1
  have hgen_other : ∀ α : Fin m, α ≠ γ →
      generatingFamily n (R α) (ℒ α) = {finInitialSegment n l} := by
    intro α hαγ
    have hall : ∀ F ∈ generatingFamily n (R α) (ℒ α), F = finInitialSegment n l := by
      intro F hF
      have hF_le : setMax F ≤ l := hl_eq ▸ (setMax_le_familyExtent hF).trans
        (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ α))
      have hF_sub : F ⊆ finInitialSegment n l :=
        (subset_finInitialSegment_setMax F).trans (finInitialSegment_mono hF_le)
      refine Subset.antisymm hF_sub fun x hx ↦ ?_
      by_contra hxnot
      have hnd := two_lemma_i (hRne γ) (hRne α)
        ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
        (hmax.valid.crossIntersecting_of_ne hαγ.symm) hpred_gen hF
      have hpred_F : ⟨l - 1, by omega⟩ ∈ F := not_not.mp (disjoint_singleton_left.not.mp hnd)
      have hxlt_l : x.val < l := mem_finInitialSegment.mp hx
      have hx_ne : x ≠ ⟨l - 1, by omega⟩ := fun h ↦ hxnot (h ▸ hpred_F)
      have hne_val : x.val ≠ l - 1 := fun h ↦ hx_ne (Fin.ext h)
      have hx_lt : x < ⟨l - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
      obtain ⟨F₀, hF₀, hF₀_sub⟩ := two_lemma_ii (hlc α) hx_lt hF
      rw [coordShiftSingle_of_mem hpred_F hxnot] at hF₀_sub
      have hdisj : Disjoint ({⟨l - 1, by omega⟩} : Finset (Fin n)) F₀ :=
        disjoint_singleton_left.mpr fun hmem ↦ by
          rcases mem_insert.mp (hF₀_sub hmem) with heq | heq
          · exact hx_ne heq.symm
          · exact (mem_erase.mp heq).1 rfl
      exact two_lemma_i (hRne γ) (hRne α)
        ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
        (hmax.valid.crossIntersecting_of_ne hαγ.symm) hpred_gen hF₀ hdisj
    obtain ⟨B₀, hB₀⟩ := hmax.valid.nonempty α
    have hB₀_up : B₀ ∈ upSet n (R α) (generatingFamily n (R α) (ℒ α)) := by
      rwa [upSet_generatingFamily_eq (hR α) (hmono α)]
    rcases mem_upSet.mp hB₀_up with ⟨_, F₀, hF₀, _⟩
    have hI_gen : finInitialSegment n l ∈ generatingFamily n (R α) (ℒ α) :=
      hall F₀ hF₀ ▸ hF₀
    ext F
    exact ⟨fun hF ↦ mem_singleton.mpr (hall F hF), fun hF ↦ mem_singleton.mp hF ▸ hI_gen⟩
  have hl_le_other : l ≤ otherMaxMin m R γ := by
    obtain ⟨α₀, hα₀γ, hα₀_max⟩ := exists_eq_otherMaxMin hm hRne γ
    have hI_gen : finInitialSegment n l ∈ generatingFamily n (R α₀) (ℒ α₀) := by
      rw [hgen_other α₀ hα₀γ]; exact mem_singleton_self _
    have hspec := (isGeneratingSet_iff_max' (hRne α₀)).mp (mem_generatingFamily.mp hI_gen)
    rw [card_finInitialSegment_of_le hln, hα₀_max] at hspec
    exact hspec.2.1
  have hℒ_ne : ∀ α : Fin m, α ≠ γ → ℒ α = M2Init n l (R α) := by
    intro α hαγ
    calc ℒ α = upSet n (R α) (generatingFamily n (R α) (ℒ α)) :=
          (upSet_generatingFamily_eq (hR α) (hmono α)).symm
      _ = upSet n (R α) {finInitialSegment n l} := by rw [hgen_other α hαγ]
      _ = upSetSingleton n (R α) (finInitialSegment n l) := (upSetSingleton_def _ _ _).symm
      _ = M2Init n l (R α) := by rw [upSetSingleton_eq_M2Family, M2Init_def]
  have hℒγ_sub : ℒ γ ⊆ M1Init n l (R γ) := by
    intro A hA
    have hA_up : A ∈ upSet n (R γ) (generatingFamily n (R γ) (ℒ γ)) := by
      rwa [upSet_generatingFamily_eq (hR γ) (hmono γ)]
    rcases mem_upSet.mp hA_up with ⟨hAR, G, hG, hGA⟩
    obtain ⟨x, hxG⟩ := generatingFamily_nonempty_of_mem hG
    have hx_le : setMax G ≤ l := hl_eq ▸ (setMax_le_familyExtent hG).trans
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ γ))
    have hxI : x ∈ finInitialSegment n l :=
      finInitialSegment_mono hx_le (subset_finInitialSegment_setMax G hxG)
    exact mem_M1Init.mpr ⟨hAR, x, mem_inter.mpr ⟨hGA hxG, hxI⟩⟩
  have hM1_card : #(M1Init n l (R γ)) ≤ #(ℒ γ) := by
    let ℱ' : Fin m → Finset (Finset (Fin n)) := fun j ↦ if j = γ then M1Init n l (R γ) else ℒ j
    have hℱ'_valid : IsNonemptyCrossIntersecting R ℱ' := by
      rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
      · by_cases hj : j = γ
        · subst hj; simp only [ℱ', ite_true]; exact M1Init_subset_uniformFamily n l (R j)
        · simp only [ℱ', hj, ite_false]; exact hmax.valid.subset j
      · by_cases hj : j = γ
        · subst hj; simp only [ℱ', ite_true]
          obtain ⟨a, ha⟩ := hRne j
          have ha_bd := mem_Icc.mp (hR j ha)
          refine ⟨finInitialSegment n a, mem_M1Init.mpr
            ⟨by rwa [card_finInitialSegment_of_le ha_bd.2], ⟨0, hn⟩, mem_inter.mpr
              ⟨mem_finInitialSegment.mpr (by dsimp; omega),
               mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩⟩
        · simp only [ℱ', hj, ite_false]; exact hmax.valid.nonempty j
      · rw [mem_coe] at hA hB
        by_cases hi : i = γ
        · subst hi
          have hj : j ≠ i := hij.symm
          simp only [ℱ', ite_true, hj, ite_false] at hA hB
          rw [hℒ_ne j hj] at hB
          exact crossIntersecting_M1Init_M2Init n l (R i) (R j) hA hB
        · by_cases hj : j = γ
          · subst hj
            simp only [ℱ', hi, ite_false, ite_true] at hA hB
            rw [hℒ_ne i hi] at hA
            exact fun hdisj ↦ crossIntersecting_M1Init_M2Init n l (R j) (R i) hB hA hdisj.symm
          · simp only [ℱ', hi, hj, ite_false] at hA hB
            exact hmax.valid.crossIntersecting_of_ne hij hA hB
    have hsum_le := hmax.sum_le hℱ'_valid
    rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℱ' j)) (mem_univ γ),
      ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℒ j)) (mem_univ γ)] at hsum_le
    have hrest : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ' α) =
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) :=
      sum_congr rfl fun α hα ↦ by simp only [ℱ', ite_eq_right (mem_erase.mp hα).1]
    have hγ_eq : #(ℱ' γ) = #(M1Init n l (R γ)) := by simp [ℱ']
    omega
  have hℒ_γ : ℒ γ = M1Init n l (R γ) := eq_of_subset_of_card_le hℒγ_sub hM1_card
  refine ⟨hl_le_other, hℒ_γ, hℒ_ne, ?_⟩
  rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℒ j)) (mem_univ γ), hℒ_γ, mConfigSum_def]
  congr 1
  exact sum_congr rfl fun α hα ↦ by rw [hℒ_ne α (mem_erase.mp hα).1]

end CaseTwo

/-! ### 2. Lemma `maximal-f` and `mConfigSum` vs `starSumBound` comparisons -/

section MaximalF

/-- Discrete first-difference identity for `F_γ(l) = mConfigSum m n l R γ` (`(equ-3)`/`(equ-4)`):
for `l + 1 ≤ n` and `R γ ⊆ Icc 1 n`,
`F_γ(l + 1) + ∑_{α ≠ γ} ∑_{b ∈ R α} guardedChoose (n - l - 1) (b - l) = F_γ(l) + ∑_{a ∈ R γ}
(n - l - 1).choose (a - 1)`. -/
theorem mConfigSum_succ_identity {m n l : ℕ} (hln : l + 1 ≤ n) {R : Fin m → Finset ℕ}
    {γ : Fin m} (hRγ : R γ ⊆ Icc 1 n) :
    mConfigSum m n (l + 1) R γ +
        ∑ α ∈ (univ : Finset (Fin m)).erase γ,
          ∑ b ∈ R α, guardedChoose (n - l - 1) ((b : ℤ) - l) =
      mConfigSum m n l R γ + ∑ a ∈ R γ, (n - l - 1).choose (a - 1) := by
  rw [mConfigSum_eq_guardedChoose hln, mConfigSum_eq_guardedChoose (by omega : l ≤ n)]
  have hM1 : ∑ a ∈ R γ, (n.choose a - (n - (l + 1)).choose a) =
      (∑ a ∈ R γ, (n.choose a - (n - l).choose a)) + ∑ a ∈ R γ, (n - l - 1).choose (a - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (mem_Icc.mp (hRγ ha)).1
    have hp : (n - l).choose a = (n - l - 1).choose (a - 1) + (n - l - 1).choose a := by
      simpa [show n - l - 1 + 1 = n - l by omega, Nat.sub_add_cancel ha1] using
        Nat.choose_succ_succ (n - l - 1) (a - 1)
    have hle : (n - l).choose a ≤ n.choose a := Nat.choose_le_choose a (Nat.sub_le n l)
    rw [show n - (l + 1) = n - l - 1 by omega]
    omega
  have hM2 : ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l) =
      (∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - (l + 1)) ((b : ℤ) - ↑(l + 1))) +
      ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - l - 1) ((b : ℤ) - l) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    have hsucc := guardedChoose_succ_left (n - l - 1) ((b : ℤ) - l)
    rw [show n - l - 1 + 1 = n - l by omega] at hsucc
    rw [show n - (l + 1) = n - l - 1 by omega,
      show (b : ℤ) - ↑(l + 1) = (b : ℤ) - l - 1 by push_cast; ring]
    exact hsucc
  omega

/-- Weak cross-binomial inequality `(equ-6)` for `maximal-f`: if `1 ≤ a`, `l + 1 ≤ n`, `a + l ≤ n`,
and `a + b ≤ n`, then
`guardedChoose (n - l - 1) (b - l) * (n - l).choose (a - 1) ≤ (n - l - 1).choose (a - 1) *
guardedChoose (n - l) (b - l + 1)`. -/
theorem maximalF_choose_mul_le {n l a b : ℕ} (ha : 1 ≤ a) (hln : l + 1 ≤ n)
    (hal : a + l ≤ n) (hab : a + b ≤ n) :
    guardedChoose (n - l - 1) ((b : ℤ) - l) * (n - l).choose (a - 1) ≤
      (n - l - 1).choose (a - 1) * guardedChoose (n - l) ((b : ℤ) - l + 1) := by
  set N : ℕ := n - l - 1
  set p : ℤ := (a : ℤ) - 1
  set q : ℤ := (b : ℤ) - l
  have hp0 : 0 ≤ p := by omega
  have hNp : (N : ℤ) + 1 = n - l := by omega
  have hN1_p : (n - l).choose (a - 1) = guardedChoose (N + 1) p := by
    rw [guardedChoose_of_nonneg (N + 1) hp0, show p.toNat = a - 1 by omega,
      show N + 1 = n - l by omega]
  have hN_p : (n - l - 1).choose (a - 1) = guardedChoose N p := by
    rw [guardedChoose_of_nonneg N hp0, show p.toNat = a - 1 by omega]
  rw [hN1_p, hN_p, show n - l = N + 1 by omega]
  by_cases hq : q < 0
  · rw [guardedChoose_of_neg N hq]; simp
  · push Not at hq
    have hm1 := guardedChoose_mul_succ N p
    have hm2 := succ_mul_guardedChoose N q
    have heq_mul : ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p) =
        (q + 1) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by
      calc ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p)
          = (guardedChoose N q : ℤ) * ((guardedChoose (N + 1) p : ℤ) * ((N : ℤ) + 1 - p)) := by
            ring
        _ = (guardedChoose N q : ℤ) * ((guardedChoose N p : ℤ) * ((N : ℤ) + 1)) := by
            rw [← hm1]
        _ = (guardedChoose N p : ℤ) * (((N : ℤ) + 1) * (guardedChoose N q : ℤ)) := by ring
        _ = (guardedChoose N p : ℤ) * ((q + 1) * (guardedChoose (N + 1) (q + 1) : ℤ)) := by
            rw [hm2]
        _ = (q + 1) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by ring
    have hcoef : q + 1 ≤ (N : ℤ) + 1 - p := by omega
    have hpos : (0 : ℤ) < (N : ℤ) + 1 - p := by omega
    have hmul : ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p) ≤
        ((N : ℤ) + 1 - p) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by
      rw [heq_mul]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    exact_mod_cast le_of_mul_le_mul_left hmul hpos

/-- Strict cross-binomial inequality `(equ-6)` for `maximal-f` when `a + b < n` and either
`l ≤ b` or `b + 1 = l` (assuming `a + l ≤ n`, `l + 1 ≤ n`). -/
theorem maximalF_choose_mul_lt {n l a b : ℕ} (ha : 1 ≤ a) (hln : l + 1 ≤ n) (hal : a + l ≤ n)
    (hab : a + b < n) (hlb : l ≤ b ∨ b + 1 = l) :
    guardedChoose (n - l - 1) ((b : ℤ) - l) * (n - l).choose (a - 1) <
      (n - l - 1).choose (a - 1) * guardedChoose (n - l) ((b : ℤ) - l + 1) := by
  rcases hlb with hlb | hbl
  · set N : ℕ := n - l - 1
    set p : ℤ := (a : ℤ) - 1
    set q : ℤ := (b : ℤ) - l
    have hp0 : 0 ≤ p := by omega
    have hq0 : 0 ≤ q := by omega
    have hN1_p : (n - l).choose (a - 1) = guardedChoose (N + 1) p := by
      rw [guardedChoose_of_nonneg (N + 1) hp0, show p.toNat = a - 1 by omega,
        show N + 1 = n - l by omega]
    have hN_p : (n - l - 1).choose (a - 1) = guardedChoose N p := by
      rw [guardedChoose_of_nonneg N hp0, show p.toNat = a - 1 by omega]
    rw [hN1_p, hN_p, show n - l = N + 1 by omega]
    have hm1 := guardedChoose_mul_succ N p
    have hm2 := succ_mul_guardedChoose N q
    have heq_mul : ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p) =
        (q + 1) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by
      calc ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p)
          = (guardedChoose N q : ℤ) * ((guardedChoose (N + 1) p : ℤ) * ((N : ℤ) + 1 - p)) := by
            ring
        _ = (guardedChoose N q : ℤ) * ((guardedChoose N p : ℤ) * ((N : ℤ) + 1)) := by
            rw [← hm1]
        _ = (guardedChoose N p : ℤ) * (((N : ℤ) + 1) * (guardedChoose N q : ℤ)) := by ring
        _ = (guardedChoose N p : ℤ) * ((q + 1) * (guardedChoose (N + 1) (q + 1) : ℤ)) := by
            rw [hm2]
        _ = (q + 1) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by ring
    have hNp_pos : 0 < guardedChoose N p := by
      rw [guardedChoose_of_nonneg N hp0]; exact Nat.choose_pos (by omega)
    have hNq_pos : 0 < guardedChoose (N + 1) (q + 1) := by
      rw [guardedChoose_of_nonneg (N + 1) (by omega)]; exact Nat.choose_pos (by omega)
    have hRHS_pos : (0 : ℤ) < (guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1) := by
      positivity
    have hcoef : q + 1 < (N : ℤ) + 1 - p := by omega
    have hpos : (0 : ℤ) < (N : ℤ) + 1 - p := by omega
    have hmul : ((N : ℤ) + 1 - p) * ((guardedChoose N q : ℤ) * guardedChoose (N + 1) p) <
        ((N : ℤ) + 1 - p) * ((guardedChoose N p : ℤ) * guardedChoose (N + 1) (q + 1)) := by
      rw [heq_mul]
      exact mul_lt_mul_of_pos_right hcoef hRHS_pos
    exact_mod_cast lt_of_mul_lt_mul_left hmul hpos.le
  · rw [guardedChoose_of_neg (n - l - 1) (by omega), zero_mul,
      show (b : ℤ) - l + 1 = 0 by omega, guardedChoose_zero_right, mul_one]
    exact Nat.choose_pos (by omega)

private lemma choose_sub_lt_choose_pred {n b l : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (hl2 : 2 ≤ l) (hln : l ≤ n) :
    guardedChoose (n - l) ((b : ℤ) - l) < (n - 1).choose (b - 1) := by
  by_cases hbl : b < l
  · rw [guardedChoose_of_neg (n - l) (by omega)]
    exact Nat.choose_pos (by omega)
  · push Not at hbl
    rw [guardedChoose_of_nonneg (n - l) (by omega), show ((b : ℤ) - l).toNat = b - l by omega]
    have hstep : ∀ (d r N : ℕ), 1 ≤ d → r < N → N.choose r < (N + d).choose (r + d) := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        intro r N _ hrN
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
        · have hpos : 0 < N.choose (r + 1) := Nat.choose_pos (by omega)
          have hp := Nat.choose_succ_succ N r
          rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hp
          rw [Nat.zero_add]
          omega
        · have hlt1 := ih r N hd_pos hrN
          have hpos : 0 < (N + d).choose (r + d + 1) := Nat.choose_pos (by omega)
          have hp := Nat.choose_succ_succ (N + d) (r + d)
          rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hp
          rw [show N + (d + 1) = N + d + 1 by omega, show r + (d + 1) = r + d + 1 by omega]
          omega
    have h := hstep (l - 1) (b - l) (n - l) (by omega) (by omega)
    rwa [show n - l + (l - 1) = n - 1 by omega, show b - l + (l - 1) = b - 1 by omega] at h

/-- **Boundary comparison (`n = a₀ + b₀`)**: when `2 ≤ m`, `hn_k : k₁ + k₂ ≤ n`, `R γ = {a₀}`,
`b₀ ∈ R α₀` (`α₀ ≠ γ`), `a₀ + b₀ = n`, and `2 ≤ l ≤ min(b₀, otherMaxMin m R γ)`, we have
`mConfigSum m n l R γ < starSumBound m n R` unless `m = 2 ∧ R α₀ = {b₀}`. -/
theorem mConfigSum_lt_starSumBound_of_add_eq {m n l a₀ b₀ : ℕ} (hm : 2 ≤ m)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {γ α₀ : Fin m} (hαγ : α₀ ≠ γ) (hRγ : R γ = {a₀}) (hb₀ : b₀ ∈ R α₀) (hab : a₀ + b₀ = n)
    (hl2 : 2 ≤ l) (hlb₀ : l ≤ b₀) (hnot_iii : ¬ (m = 2 ∧ R α₀ = {b₀})) :
    mConfigSum m n l R γ < starSumBound m n R := by
  have ha₀_bd := mem_Icc.mp (hR γ (hRγ ▸ mem_singleton_self a₀))
  have hb₀_bd := mem_Icc.mp (hR α₀ hb₀)
  have hln : l ≤ n := by omega
  have hbn_all : ∀ α : Fin m, α ≠ γ → ∀ b ∈ R α, b < n := by
    intro α hαγ' b hb
    have hsum := (Nat.add_le_add_left (le_max' (R α) b hb) a₀).trans
      ((Nat.add_le_add_right (le_max' (R γ) a₀ (hRγ ▸ mem_singleton_self a₀)) _).trans
        ((max'_add_max'_le_twoLargestMax hm hRne hαγ'.symm).trans hn_k))
    omega
  rw [mConfigSum_eq_guardedChoose hln, starSumBound_def]
  rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ ∑ a ∈ R j, (n - 1).choose (a - 1))
    (mem_univ γ)]
  have hM1_eq : ∑ a ∈ R γ, (n.choose a - (n - l).choose a) = n.choose a₀ - (n - l).choose a₀ := by
    rw [hRγ, sum_singleton]
  have hstar_γ : ∑ a ∈ R γ, (n - 1).choose (a - 1) = (n - 1).choose (a₀ - 1) := by
    rw [hRγ, sum_singleton]
  have hα₀_mem : α₀ ∈ (univ : Finset (Fin m)).erase γ := mem_erase.mpr ⟨hαγ, mem_univ α₀⟩
  have hM2_split : ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l) =
      guardedChoose (n - l) ((b₀ : ℤ) - l) +
        ((∑ b ∈ (R α₀).erase b₀, guardedChoose (n - l) ((b : ℤ) - l)) +
          ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
            ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l)) := by
    rw [← add_sum_erase _ _ hα₀_mem, ← add_sum_erase (R α₀) _ hb₀, add_assoc]
  have hstar_split : ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, (n - 1).choose (b - 1) =
      (n - 1).choose (b₀ - 1) +
        ((∑ b ∈ (R α₀).erase b₀, (n - 1).choose (b - 1)) +
          ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
            ∑ b ∈ R α, (n - 1).choose (b - 1)) := by
    rw [← add_sum_erase _ _ hα₀_mem, ← add_sum_erase (R α₀) _ hb₀, add_assoc]
  have hcancel : (n.choose a₀ - (n - l).choose a₀) + guardedChoose (n - l) ((b₀ : ℤ) - l) =
      (n - 1).choose (a₀ - 1) + (n - 1).choose (b₀ - 1) := by
    rw [guardedChoose_of_nonneg (n - l) (by omega), show ((b₀ : ℤ) - l).toNat = b₀ - l by omega,
      ← Nat.choose_symm (by omega : b₀ - l ≤ n - l), show n - l - (b₀ - l) = a₀ by omega]
    have hle_choose : (n - l).choose a₀ ≤ n.choose a₀ := Nat.choose_le_choose a₀ (Nat.sub_le n l)
    have hsymm2 : (n - 1).choose (b₀ - 1) = (n - 1).choose a₀ := by
      rw [← Nat.choose_symm (by omega : b₀ - 1 ≤ n - 1), show n - 1 - (b₀ - 1) = a₀ by omega]
    have hp : n.choose a₀ = (n - 1).choose (a₀ - 1) + (n - 1).choose a₀ := by
      simpa [show n - 1 + 1 = n by omega, Nat.sub_add_cancel ha₀_bd.1] using
        Nat.choose_succ_succ (n - 1) (a₀ - 1)
    omega
  have hα₀_le : ∑ b ∈ (R α₀).erase b₀, guardedChoose (n - l) ((b : ℤ) - l) ≤
      ∑ b ∈ (R α₀).erase b₀, (n - 1).choose (b - 1) :=
    sum_le_sum fun b hb ↦ (choose_sub_lt_choose_pred
      (mem_Icc.mp (hR α₀ (mem_of_mem_erase hb))).1 (hbn_all α₀ hαγ b (mem_of_mem_erase hb))
      hl2 hln).le
  have hrest_le : ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
        ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l) ≤
      ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
        ∑ b ∈ R α, (n - 1).choose (b - 1) :=
    sum_le_sum fun α hα ↦ sum_le_sum fun b hb ↦ (choose_sub_lt_choose_pred
      (mem_Icc.mp (hR α hb)).1 (hbn_all α (mem_erase.mp (mem_erase.mp hα).2).1 b hb)
      hl2 hln).le
  rw [hM1_eq, hstar_γ, hM2_split, hstar_split]
  by_cases hm2 : m = 2
  · have her_ne : ((R α₀).erase b₀).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hemp
      apply hnot_iii; refine ⟨hm2, ?_⟩
      ext b; rw [mem_singleton]
      refine ⟨fun hb ↦ ?_, fun heq ↦ heq ▸ hb₀⟩
      by_contra hne
      have hmem : b ∈ (R α₀).erase b₀ := mem_erase.mpr ⟨hne, hb⟩
      rw [hemp] at hmem; exact notMem_empty b hmem
    obtain ⟨b₁, hb₁⟩ := her_ne
    have hα₀_lt : ∑ b ∈ (R α₀).erase b₀, guardedChoose (n - l) ((b : ℤ) - l) <
        ∑ b ∈ (R α₀).erase b₀, (n - 1).choose (b - 1) :=
      sum_lt_sum (fun b hb ↦ (choose_sub_lt_choose_pred
        (mem_Icc.mp (hR α₀ (mem_of_mem_erase hb))).1 (hbn_all α₀ hαγ b (mem_of_mem_erase hb))
        hl2 hln).le)
        ⟨b₁, hb₁, choose_sub_lt_choose_pred
          (mem_Icc.mp (hR α₀ (mem_of_mem_erase hb₁))).1
          (hbn_all α₀ hαγ b₁ (mem_of_mem_erase hb₁)) hl2 hln⟩
    omega
  · have h3 : (((univ : Finset (Fin m)).erase γ).erase α₀).Nonempty := by
      refine card_pos.mp ?_
      rw [card_erase_of_mem hα₀_mem, card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]
      omega
    obtain ⟨α₁, hα₁⟩ := h3
    obtain ⟨b₁, hb₁⟩ := hRne α₁
    have hrest_lt : ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
          ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l) <
        ∑ α ∈ ((univ : Finset (Fin m)).erase γ).erase α₀,
          ∑ b ∈ R α, (n - 1).choose (b - 1) :=
      sum_lt_sum (fun α hα ↦ sum_le_sum fun b hb ↦ (choose_sub_lt_choose_pred
        (mem_Icc.mp (hR α hb)).1 (hbn_all α (mem_erase.mp (mem_erase.mp hα).2).1 b hb)
        hl2 hln).le)
        ⟨α₁, hα₁, sum_lt_sum (fun b hb ↦ (choose_sub_lt_choose_pred
          (mem_Icc.mp (hR α₁ hb)).1 (hbn_all α₁ (mem_erase.mp (mem_erase.mp hα₁).2).1 b hb)
          hl2 hln).le)
          ⟨b₁, hb₁, choose_sub_lt_choose_pred (mem_Icc.mp (hR α₁ hb₁)).1
            (hbn_all α₁ (mem_erase.mp (mem_erase.mp hα₁).2).1 b₁ hb₁) hl2 hln⟩⟩
    omega

/-- **Lemma `maximal-f`**: for `2 ≤ m`, `0 < n`, `R j ⊆ Icc 1 n`, `(R j).Nonempty`,
`(twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n`, and `1 ≤ l ≤ otherMaxMin m R γ`:
1. `mConfigSum m n l R γ ≤ max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R γ) R γ)`.
2. If an interior `1 < l < otherMaxMin m R γ` attains the maximum, then
   `n = (twoLargestMax m R).1 + (twoLargestMax m R).2`, `m = 2`, and `R` consists of `{k₁}` and
   `{k₂}` at the two indices. -/
theorem maximal_f {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n) (γ : Fin m)
    (hl1 : 1 ≤ l) (hl_le : l ≤ otherMaxMin m R γ) :
    mConfigSum m n l R γ ≤
        max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R γ) R γ) ∧
      (1 < l → l < otherMaxMin m R γ →
        mConfigSum m n l R γ =
          max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R γ) R γ) →
        n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
          ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
            R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2}) := by
  set kTilde := otherMaxMin m R γ
  have hk1 : 1 ≤ kTilde := one_le_otherMaxMin hm hRne hR γ
  have hkn : kTilde ≤ n := by
    obtain ⟨a₀, ha₀⟩ := hRne γ
    have ha₀1 : 1 ≤ a₀ := (mem_Icc.mp (hR γ ha₀)).1
    have hsum := (add_otherMaxMin_le_twoLargestMax hm hRne ha₀).trans hn_k
    omega
  have hprod_le_fn : ∀ (t : ℕ), 1 < t → t < kTilde →
      let AN := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - t - 1) ((b : ℤ) - t)
      let BN := ∑ a ∈ R γ, (n - t - 1).choose (a - 1)
      let AN1 := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - t) ((b : ℤ) - t + 1)
      let BN1 := ∑ a ∈ R γ, (n - t).choose (a - 1)
      1 ≤ BN ∧ 1 ≤ BN1 ∧ AN * BN1 ≤ BN * AN1 := by
    intro t ht1 htk AN BN AN1 BN1
    have htn : t + 1 ≤ n := by omega
    have ha_max := max'_mem (R γ) (hRne γ)
    have ha_sum_t : (R γ).max' (hRne γ) + t ≤ n := by
      have h1 := add_otherMaxMin_le_twoLargestMax hm hRne ha_max
      omega
    have hBN_pos : 1 ≤ BN := by
      have hterm : 1 ≤ (n - t - 1).choose ((R γ).max' (hRne γ) - 1) := Nat.choose_pos (by omega)
      exact hterm.trans (single_le_sum (s := R γ)
        (f := fun a : ℕ ↦ (n - t - 1).choose (a - 1)) (fun _ _ ↦ Nat.zero_le _) ha_max)
    have hBN1_pos : 1 ≤ BN1 := by
      have hterm : 1 ≤ (n - t).choose ((R γ).max' (hRne γ) - 1) := Nat.choose_pos (by omega)
      exact hterm.trans (single_le_sum (s := R γ)
        (f := fun a : ℕ ↦ (n - t).choose (a - 1)) (fun _ _ ↦ Nat.zero_le _) ha_max)
    have hLHS_eq : AN * BN1 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
        guardedChoose (n - t - 1) ((b : ℤ) - t) * (n - t).choose (a - 1) := by
      dsimp only [AN, BN1]
      rw [sum_mul]; refine sum_congr rfl fun α _ ↦ ?_
      rw [sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_sum]
    have hRHS_eq : BN * AN1 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
        (n - t - 1).choose (a - 1) * guardedChoose (n - t) ((b : ℤ) - t + 1) := by
      rw [mul_comm BN AN1]
      dsimp only [AN1, BN]
      rw [sum_mul]; refine sum_congr rfl fun α _ ↦ ?_
      rw [sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ mul_comm _ _
    refine ⟨hBN_pos, hBN1_pos, ?_⟩
    rw [hLHS_eq, hRHS_eq]
    refine sum_le_sum fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (mem_Icc.mp (hR γ ha)).1
    have hal : a + t ≤ n := by
      have h1 := add_otherMaxMin_le_twoLargestMax hm hRne ha
      omega
    have hab : a + b ≤ n := (Nat.add_le_add (le_max' (R γ) a ha) (le_max' (R α) b hb)).trans
      ((max'_add_max'_le_twoLargestMax hm hRne (mem_erase.mp hα).1.symm).trans hn_k)
    exact maximalF_choose_mul_le ha1 htn hal hab
  have hmax_all : ∀ t : ℕ, 1 ≤ t → t ≤ kTilde →
      mConfigSum m n t R γ ≤
        max (starSumBound m n R) (mConfigSum m n kTilde R γ) := by
    let S : Finset ℕ := Icc 1 kTilde
    have hSne : S.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
    obtain ⟨t₀, ht₀, ht₀_max⟩ := exists_max_image S (fun t ↦ mConfigSum m n t R γ) hSne
    let M := mConfigSum m n t₀ R γ
    let Smin : Finset ℕ := S.filter fun t ↦ mConfigSum m n t R γ = M
    have hSmin : Smin.Nonempty := ⟨t₀, mem_filter.mpr ⟨ht₀, rfl⟩⟩
    set l₁ := Smin.min' hSmin
    have hl₁_mem := mem_filter.mp (min'_mem Smin hSmin)
    have hl₁_Icc := mem_Icc.mp hl₁_mem.1
    have hM_le_bd : M ≤ max (starSumBound m n R) (mConfigSum m n kTilde R γ) := by
      by_cases h1 : l₁ = 1
      · calc M = mConfigSum m n l₁ R γ := hl₁_mem.2.symm
          _ = mConfigSum m n 1 R γ := by rw [h1]
          _ = starSumBound m n R := mConfigSum_one_eq_starSumBound hn hR γ
          _ ≤ max _ _ := le_max_left _ _
      · by_cases hk : l₁ = kTilde
        · calc M = mConfigSum m n l₁ R γ := hl₁_mem.2.symm
            _ = mConfigSum m n kTilde R γ := by rw [hk]
            _ ≤ max _ _ := le_max_right _ _
        · exfalso
          have hl₁_gt : 1 < l₁ := by omega
          have hl₁_lt : l₁ < kTilde := by omega
          have hl₁_n : l₁ + 1 ≤ n := by omega
          have hge_succ : mConfigSum m n (l₁ + 1) R γ ≤ mConfigSum m n l₁ R γ := by
            rw [hl₁_mem.2]
            exact ht₀_max (l₁ + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
          have hlt_pred : mConfigSum m n (l₁ - 1) R γ < mConfigSum m n l₁ R γ := by
            by_contra! hle_pred
            have hmem_pred : l₁ - 1 ∈ S := mem_Icc.mpr ⟨by omega, by omega⟩
            have hle_M_pred := ht₀_max (l₁ - 1) hmem_pred
            have hl₁_eq_M : mConfigSum m n l₁ R γ = M := hl₁_mem.2
            have heq_pred : mConfigSum m n (l₁ - 1) R γ = M := by omega
            have hmin_le := min'_le Smin (l₁ - 1) (mem_filter.mpr ⟨hmem_pred, heq_pred⟩)
            change l₁ ≤ l₁ - 1 at hmin_le
            omega
          have hid1 := mConfigSum_succ_identity hl₁_n (hR γ) (m := m)
          have hid2 := mConfigSum_succ_identity (show (l₁ - 1) + 1 ≤ n by omega) (hR γ)
            (m := m) (R := R) (γ := γ)
          rw [show l₁ - 1 + 1 = l₁ by omega, show n - (l₁ - 1) - 1 = n - l₁ by omega] at hid2
          have hid2' : mConfigSum m n l₁ R γ +
              ∑ α ∈ (univ : Finset (Fin m)).erase γ,
                ∑ b ∈ R α, guardedChoose (n - l₁) ((b : ℤ) - l₁ + 1) =
              mConfigSum m n (l₁ - 1) R γ + ∑ a ∈ R γ, (n - l₁).choose (a - 1) := by
            rw [← hid2]
            congr 1
            refine sum_congr rfl fun α _ ↦ sum_congr rfl fun b _ ↦ ?_
            rw [show (b : ℤ) - ↑(l₁ - 1) = (b : ℤ) - l₁ + 1 by push_cast [hl₁_gt.le]; ring]
          obtain ⟨hBN_pos, _, hprod⟩ := hprod_le_fn l₁ hl₁_gt hl₁_lt
          set AN := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
            ∑ b ∈ R α, guardedChoose (n - l₁ - 1) ((b : ℤ) - l₁)
          set BN := ∑ a ∈ R γ, (n - l₁ - 1).choose (a - 1)
          set AN1 := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
            ∑ b ∈ R α, guardedChoose (n - l₁) ((b : ℤ) - l₁ + 1)
          set BN1 := ∑ a ∈ R γ, (n - l₁).choose (a - 1)
          have hBN_le_AN : BN ≤ AN := by omega
          have hAN1_lt_BN1 : AN1 < BN1 := by omega
          have hmul₁ := Nat.mul_lt_mul_of_pos_left hAN1_lt_BN1 (hBN_pos.trans hBN_le_AN)
          have hmul₂ := Nat.mul_le_mul_right AN1 hBN_le_AN
          omega
    exact fun t ht1 htk ↦ (ht₀_max t (mem_Icc.mpr ⟨ht1, htk⟩)).trans hM_le_bd
  refine ⟨hmax_all l hl1 hl_le, fun hl1_lt hl_lt heq_max ↦ ?_⟩
  have hln1 : l + 1 ≤ n := by omega
  have hge_succ : mConfigSum m n (l + 1) R γ ≤ mConfigSum m n l R γ := by
    rw [heq_max]; exact hmax_all (l + 1) (by omega) (by omega)
  have hge_pred : mConfigSum m n (l - 1) R γ ≤ mConfigSum m n l R γ := by
    rw [heq_max]; exact hmax_all (l - 1) (by omega) (by omega)
  have hid1 := mConfigSum_succ_identity hln1 (hR γ) (m := m)
  have hid2 := mConfigSum_succ_identity (show (l - 1) + 1 ≤ n by omega) (hR γ)
    (m := m) (R := R) (γ := γ)
  rw [show l - 1 + 1 = l by omega, show n - (l - 1) - 1 = n - l by omega] at hid2
  have hid2' : mConfigSum m n l R γ +
      ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l + 1) =
      mConfigSum m n (l - 1) R γ + ∑ a ∈ R γ, (n - l).choose (a - 1) := by
    rw [← hid2]
    congr 1
    refine sum_congr rfl fun α _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [show (b : ℤ) - ↑(l - 1) = (b : ℤ) - l + 1 by push_cast [hl1_lt.le]; ring]
  obtain ⟨hBN_pos, hBN1_pos, hprod⟩ := hprod_le_fn l hl1_lt hl_lt
  set AN := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
    ∑ b ∈ R α, guardedChoose (n - l - 1) ((b : ℤ) - l)
  set BN := ∑ a ∈ R γ, (n - l - 1).choose (a - 1)
  set AN1 := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
    ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - l + 1)
  set BN1 := ∑ a ∈ R γ, (n - l).choose (a - 1)
  have hBN_le_AN : BN ≤ AN := by omega
  have hAN1_le_BN1 : AN1 ≤ BN1 := by omega
  have hprod_eq : AN * BN1 = BN * AN1 := by
    refine le_antisymm hprod ?_
    calc BN * AN1 ≤ AN * AN1 := Nat.mul_le_mul_right AN1 hBN_le_AN
      _ ≤ AN * BN1 := Nat.mul_le_mul_left AN hAN1_le_BN1
  obtain ⟨α₀, hα₀γ, hα₀_max⟩ := exists_eq_otherMaxMin hm hRne γ
  have hb₀_mem : (R α₀).max' (hRne α₀) ∈ R α₀ := max'_mem (R α₀) (hRne α₀)
  have hl_le_b₀ : l ≤ (R α₀).max' (hRne α₀) := by omega
  have ha_eq_n : ∀ a ∈ R γ, a + (R α₀).max' (hRne α₀) = n := by
    intro a ha
    have hab : a + (R α₀).max' (hRne α₀) ≤ n :=
      (Nat.add_le_add (le_max' (R γ) a ha) le_rfl).trans
        ((max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm).trans hn_k)
    by_contra hne
    have hlt_ab : a + (R α₀).max' (hRne α₀) < n := lt_of_le_of_ne hab hne
    have hLHS_eq : AN * BN1 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a' ∈ R γ,
        guardedChoose (n - l - 1) ((b : ℤ) - l) * (n - l).choose (a' - 1) := by
      dsimp only [AN, BN1]
      rw [sum_mul]; refine sum_congr rfl fun α _ ↦ ?_
      rw [sum_mul]; refine sum_congr rfl fun b _ ↦ mul_sum _ _ _
    have hRHS_eq : BN * AN1 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a' ∈ R γ,
        (n - l - 1).choose (a' - 1) * guardedChoose (n - l) ((b : ℤ) - l + 1) := by
      rw [mul_comm BN AN1]; dsimp only [AN1, BN]
      rw [sum_mul]; refine sum_congr rfl fun α _ ↦ ?_
      rw [sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun a' _ ↦ mul_comm _ _
    have hterm_le : ∀ α ∈ (univ : Finset (Fin m)).erase γ, ∀ b ∈ R α, ∀ a' ∈ R γ,
        guardedChoose (n - l - 1) ((b : ℤ) - l) * (n - l).choose (a' - 1) ≤
          (n - l - 1).choose (a' - 1) * guardedChoose (n - l) ((b : ℤ) - l + 1) := by
      intro α hα b hb a' ha'
      have ha'1 : 1 ≤ a' := (mem_Icc.mp (hR γ ha')).1
      have ha'l : a' + l ≤ n := by
        have := add_otherMaxMin_le_twoLargestMax hm hRne ha'; omega
      have ha'b : a' + b ≤ n := (Nat.add_le_add (le_max' (R γ) a' ha') (le_max' (R α) b hb)).trans
        ((max'_add_max'_le_twoLargestMax hm hRne (mem_erase.mp hα).1.symm).trans hn_k)
      exact maximalF_choose_mul_le ha'1 hln1 ha'l ha'b
    have hstrict : AN * BN1 < BN * AN1 := by
      rw [hLHS_eq, hRHS_eq]
      refine sum_lt_sum (fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a' ha' ↦
          hterm_le α hα b hb a' ha')
        ⟨α₀, mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩, ?_⟩
      refine sum_lt_sum (fun b hb ↦ sum_le_sum fun a' ha' ↦
          hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) b hb a' ha')
        ⟨(R α₀).max' (hRne α₀), hb₀_mem, ?_⟩
      refine sum_lt_sum (fun a' ha' ↦
          hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) _ hb₀_mem a' ha')
        ⟨a, ha, maximalF_choose_mul_lt (mem_Icc.mp (hR γ ha)).1 hln1
          (by have := add_otherMaxMin_le_twoLargestMax hm hRne ha; omega) hlt_ab (Or.inl hl_le_b₀)⟩
    omega
  set a₀ := (R γ).max' (hRne γ)
  set b₀ := (R α₀).max' (hRne α₀)
  have ha₀_mem : a₀ ∈ R γ := max'_mem (R γ) (hRne γ)
  have hab_eq : a₀ + b₀ = n := ha_eq_n a₀ ha₀_mem
  have hRγ_eq : R γ = {a₀} := by
    ext a; rw [mem_singleton]
    exact ⟨fun ha ↦ by have := ha_eq_n a ha; omega, fun heq ↦ heq ▸ ha₀_mem⟩
  have hiii : m = 2 ∧ R α₀ = {b₀} := by
    by_contra hnot_iii
    have hlt_star := mConfigSum_lt_starSumBound_of_add_eq hm hRne hR hn_k hα₀γ hRγ_eq hb₀_mem
      hab_eq (by omega) hl_le_b₀ hnot_iii
    have hle_max : starSumBound m n R ≤
        max (starSumBound m n R) (mConfigSum m n kTilde R γ) := le_max_left _ _
    omega
  have hn_eq_k : n = (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
    have hsum_le := max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm
    change a₀ + b₀ ≤ (twoLargestMax m R).1 + (twoLargestMax m R).2 at hsum_le
    omega
  obtain ⟨i₁, i₂, hi₁₂, hi₁_max, hi₂_max, _⟩ := twoLargestMax_spec hm hRne
  refine ⟨hn_eq_k, hiii.1, i₁, i₂, hi₁₂, ?_, ?_⟩
  · have hm_eq := hiii.1
    have hi₁_or : i₁ = γ ∨ i₁ = α₀ := by
      by_contra! hne; have : 3 ≤ m := by
        have hc : #({i₁, γ, α₀} : Finset (Fin m)) = 3 := by
          rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair hα₀γ.symm]
        have hle := card_le_univ ({i₁, γ, α₀} : Finset (Fin m))
        rw [hc, Fintype.card_fin] at hle; exact hle
      omega
    rcases hi₁_or with rfl | rfl
    · exact hRγ_eq.trans (congrArg singleton hi₁_max)
    · exact hiii.2.trans (congrArg singleton hi₁_max)
  · have hm_eq := hiii.1
    have hi₂_or : i₂ = γ ∨ i₂ = α₀ := by
      by_contra! hne; have : 3 ≤ m := by
        have hc : #({i₂, γ, α₀} : Finset (Fin m)) = 3 := by
          rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair hα₀γ.symm]
        have hle := card_le_univ ({i₂, γ, α₀} : Finset (Fin m))
        rw [hc, Fintype.card_fin] at hle; exact hle
      omega
    rcases hi₂_or with rfl | rfl
    · exact hRγ_eq.trans (congrArg singleton hi₂_max)
    · exact hiii.2.trans (congrArg singleton hi₂_max)

/-- **Case 1 boundary classification at `n = k₁ + k₂`**: if an arbitrary slicewise L-initial,
monotone, left-compressed maximizer `ℒ` has a boundary generating set in `\overline{𝒢_γ}` of
cardinality `1 < u < l` (together with `{0} ∈ 𝒢_γ` and `0 ∈ F` for `α ≠ γ`), then necessarily
`n = k₁ + k₂` and either `(iii)` (`m = 2` with singleton `R`s) or `(iv)` (`m ≥ 3` with
`∀ j, R j = {k}`) holds — in fact, `n = k₁ + k₂` and there exists `α₀ ≠ γ` such that
`R γ = {a₀}`, `R α₀ = {b₀}`, and `a₀ + b₀ = n`, and for every `j` either `2 = m` or `R j = {k}`.
-/
theorem case1_at_lex_maximizer_implies_add_eq {m n l u : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l) {γ : Fin m}
    (hB_ne : (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty)
    (h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F)
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) :
    n = (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
  by_contra hne
  have hlt : (twoLargestMax m R).1 + (twoLargestMax m R).2 < n := lt_of_le_of_ne hn_k (Ne.symm hne)
  exact case1_impossible_of_lt hm hn hRne hR hlt hmax hmono hlc hl_eq hu1 hul hB_ne
    h0_in_F h0_gen h0_in_gen

end MaximalF

/-! ### 3. General upper bound of Theorem `maintheorem` -/

section MainUpperBound

/-- **General Upper Bound (Theorem `maintheorem`, Part 1)**: for `2 ≤ m`, `0 < n`,
`R j ⊆ Icc 1 n`, `(R j).Nonempty`, and `(twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n`, every
non-empty cross-intersecting sequence `ℱ` satisfies `∑ j : Fin m, #(ℱ j) ≤ mainBound m n R`. -/
theorem maintheorem_upper_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsNonemptyCrossIntersecting R ℱ) :
    ∑ j : Fin m, #(ℱ j) ≤ mainBound m n R := by
  obtain ⟨ℱ₀, hℱ₀_max⟩ := exists_isMaxCrossIntersectingSum hn hRne hR
  have hle_max₀ : ∑ j : Fin m, #(ℱ j) ≤ ∑ j : Fin m, #(ℱ₀ j) := hℱ₀_max.sum_le hℱ
  obtain ⟨γ, hγ_star⟩ := exists_star_le_of_isMaxCrossIntersectingSum (by omega) hn hRne hR hℱ₀_max
  obtain ⟨ℒ, hℒ_max, hℒ_γ, hmono, hlc, hlex, hmin⟩ :=
    exists_min_other_sum_lex_monotone_maximizer hℱ₀_max hγ_star
  have hsum_eq : ∑ j : Fin m, #(ℱ₀ j) = ∑ j : Fin m, #(ℒ j) :=
    le_antisymm (hℒ_max.sum_le hℱ₀_max.valid) (hℱ₀_max.sum_le hℒ_max.valid)
  set l := (univ : Finset (Fin m)).sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j)
  obtain ⟨h0_in_F, h0_gen, h0_in_gen, hl_le1⟩ :=
    l319_properties hm hn hRne hR hn_k hℒ_max (hlex γ) hℒ_γ
  by_cases hl : l ≤ 1
  · have hext_all : ∀ j : Fin m, familyExtent n (R j) (ℒ j) ≤ 1 := fun j ↦
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ j)).trans hl
    have hstar_all := hl_le1 hext_all
    have hsum_star : ∑ j : Fin m, #(ℒ j) = starSumBound m n R := by
      rw [starSumBound_eq_sum_card_starFamily hn hR]
      exact sum_congr rfl fun j _ ↦ by rw [hstar_all j]
    exact hle_max₀.trans (hsum_eq.le.trans (hsum_star.le.trans (starSumBound_le_mainBound m n R)))
  · have hl1 : 1 < l := by omega
    obtain ⟨u, hu1_le, hul_lt, hBu_ne⟩ := exists_boundary_gamma_lt hm hn hRne hR hn_k hℒ_max
      hmono hlc rfl hl1 h0_gen h0_in_gen
    rcases eq_or_lt_of_le hu1_le with rfl | hu1_gt
    · obtain ⟨hl_other, _, _, hsum_m⟩ :=
        case2_structure hm hn hRne hR hn_k hℒ_max hmono hlc rfl hl1 hBu_ne
      have hmf := (maximal_f hm hn hRne hR hn_k γ (by omega) hl_other).1
      have hmax_sub : max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R γ) R γ) ≤
          mainBound m n R :=
        max_le (starSumBound_le_mainBound m n R) (mConfigSum_otherMaxMin_le_mainBound m n R γ)
      exact hle_max₀.trans (hsum_eq.le.trans (hsum_m.le.trans (hmf.trans hmax_sub)))
    · exact False.elim (case1_impossible_of_min_other_sum hm hn hRne hR hn_k hℒ_max hℒ_γ hmin
        hmono hlc rfl hu1_gt hul_lt hBu_ne h0_in_F h0_gen h0_in_gen)

end MainUpperBound

end Papers.arxiv_2411_18426
end
