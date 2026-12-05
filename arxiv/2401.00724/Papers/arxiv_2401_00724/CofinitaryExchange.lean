module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "A Note on Matching Variables
   to Equations", arXiv:2401.00724, https://arxiv.org/abs/2401.00724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import PaperLib.Combinatorics.Matroid.FinitaryBaseExchange
public import Mathlib.Combinatorics.Matroid.Basic

import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Delete

/-!
# Cofinitary Base Exchange and Reduced Exchange Corollary (`arXiv:2401.00724`)

This module formalizes Section 2's Aharoni–Pouzet base-exchange citation and Section 3 of
Attila Joó, *"A Note on Matching Variables to Equations"* (`arXiv:2401.00724`), proving all
results under standard Lean axioms:

- `Papers.arxiv_2401_00724.thm_AP_base_exch`: Theorem 2.1 for
  finitary matroids, derived from `Matroid.IsBase.exists_exchange_equiv_of_finitary`.
- `Papers.arxiv_2401_00724.thm_dual_of_AP`: Theorem 3.1 for
  cofinitary matroids, via contraction of `B₀ ∩ B₁`, deletion of `M.E \ (B₀ ∪ B₁)`, and
  dualization to `M✶`.
- `Papers.arxiv_2401_00724.obs_reform`: Observation 3.2, equivalence of
  the forward and reverse bijective base-exchange properties.
- `Papers.arxiv_2401_00724.cor_reduced_dual_of_AP`: Corollary 3.3, with the domain typo `x ∈ B`
  in the source statement
  repaired to `x ∈ J` matching the proof and Section 3 application (see
  `README.md#formalization-notes`).
- `Papers.arxiv_2401_00724.cor_reduced_dual_of_AP_base_not_subset_indep` and
  `Papers.arxiv_2401_00724.thm_dual_of_AP_infinite_witness`: non-vacuity and domain-separation
  witnesses on the infinite cofinitary non-finitary matroid `(unifOn Set.univ 1)✶` on `ℕ`.
-/

public section

namespace Papers.arxiv_2401_00724

open Matroid Set

section CofinitaryExchange

variable {α : Type*}

/-- **Aharoni–Pouzet Base Exchange Theorem** (`\label{thm: AP Base exch}`, Theorem 2.1): for any
two bases `B₀` and `B₁` of a finitary matroid `M`, there is a bijection `f : B₀ ≃ B₁` such that
`(B₀ \ {x}) ∪ {f x}` is a base of `M` for every `x : B₀`. -/
theorem thm_AP_base_exch (M : Matroid α) [M.Finitary] {B₀ B₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) :
    ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : α) (B₀ \ {(x : α)})) :=
  hB₀.exists_exchange_equiv_of_finitary hB₁

private theorem thm_dual_of_AP_disjoint (M : Matroid α) [M.Cofinitary] {B₀ B₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdj : Disjoint B₀ B₁) (huniv : B₀ ∪ B₁ = M.E) :
    ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : α) (B₀ \ {(x : α)})) := by
  have hcompl₀ : M.E \ B₀ = B₁ := by
    rw [← huniv, union_sdiff_left, hdj.symm.sdiff_eq_left]
  have hcompl₁ : M.E \ B₁ = B₀ := by
    rw [← huniv, union_sdiff_right, hdj.sdiff_eq_left]
  have hB₁_dual : M✶.IsBase B₁ := by
    rw [← hcompl₀]
    exact hB₀.compl_isBase_dual
  have hB₀_dual : M✶.IsBase B₀ := by
    rw [← hcompl₁]
    exact hB₁.compl_isBase_dual
  obtain ⟨g, hg⟩ := thm_AP_base_exch M✶ hB₁_dual hB₀_dual
  refine ⟨g.symm, fun x ↦ ?_⟩
  have hdual_ex : M✶.IsBase (insert (g (g.symm x) : α) (B₁ \ {(g.symm x : α)})) :=
    hg (g.symm x)
  rw [g.apply_symm_apply x] at hdual_ex
  have hbase_compl : M.IsBase (M.E \ insert (x : α) (B₁ \ {(g.symm x : α)})) :=
    hdual_ex.compl_isBase_of_dual
  convert hbase_compl using 1
  have hxB₀ : (x : α) ∈ B₀ := x.2
  have hgxB₁ : (g.symm x : α) ∈ B₁ := (g.symm x).2
  ext z
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hzB₀, hzx⟩)
    · refine ⟨hB₁.subset_ground hgxB₁, ?_⟩
      rintro (hEq | ⟨_, hne⟩)
      · exact disjoint_left.mp hdj hxB₀ (hEq ▸ hgxB₁)
      · exact hne rfl
    · refine ⟨hB₀.subset_ground hzB₀, ?_⟩
      rintro (rfl | ⟨hzB₁, _⟩)
      · exact hzx rfl
      · exact disjoint_left.mp hdj hzB₀ hzB₁
  · rintro ⟨hzE, hnot⟩
    have hz_union : z ∈ B₀ ∪ B₁ := huniv ▸ hzE
    rcases hz_union with hzB₀ | hzB₁
    · by_cases hzx : z = (x : α)
      · exact (hnot (Or.inl hzx)).elim
      · exact Or.inr ⟨hzB₀, hzx⟩
    · by_cases hzg : z = (g.symm x : α)
      · exact Or.inl hzg
      · exact (hnot (Or.inr ⟨hzB₁, hzg⟩)).elim

/-- **Dual Aharoni–Pouzet Base Exchange Theorem** (`\label{thm: dual of AP}`, Theorem 3.1): if
`M` is a cofinitary matroid and `B₀`, `B₁` are bases of `M`, then there exists a bijection
`f : B₀ ≃ B₁` such that `(B₀ \ {x}) ∪ {f x}` is a base of `M` for every `x : B₀`. -/
theorem thm_dual_of_AP (M : Matroid α) [M.Cofinitary] {B₀ B₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) :
    ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : α) (B₀ \ {(x : α)})) := by
  classical
  let I : Set α := B₀ ∩ B₁
  let D : Set α := M.E \ (B₀ ∪ B₁)
  let D₀ : Set α := B₀ \ B₁
  let D₁ : Set α := B₁ \ B₀
  let N : Matroid α := M ／ I
  let M' : Matroid α := N ＼ D
  have hI_ind : M.Indep I := hB₀.indep.inter_right B₁
  have hD₀_N : N.IsBase D₀ := by
    rw [hI_ind.contract_isBase_iff]
    refine ⟨?_, disjoint_of_subset_right inter_subset_right disjoint_sdiff_left⟩
    rwa [sdiff_union_inter]
  have hD₁_N : N.IsBase D₁ := by
    rw [hI_ind.contract_isBase_iff]
    refine ⟨?_, disjoint_of_subset_right inter_subset_left disjoint_sdiff_left⟩
    dsimp only [D₁, I]
    rwa [inter_comm B₀ B₁, sdiff_union_inter]
  have hD_sub : D ⊆ N.E := fun z hz ↦ ⟨hz.1, fun hI ↦ hz.2 (Or.inl hI.1)⟩
  have hD_coind : N.Coindep D := by
    rw [coindep_iff_exists]
    refine ⟨D₀, hD₀_N, subset_sdiff.mpr ⟨hD₀_N.subset_ground, ?_⟩⟩
    exact disjoint_sdiff_right.mono_left (sdiff_subset.trans subset_union_left)
  have hD₀_M' : M'.IsBase D₀ := by
    rw [hD_coind.delete_isBase_iff]
    exact ⟨hD₀_N, disjoint_sdiff_right.mono_left (sdiff_subset.trans subset_union_left)⟩
  have hD₁_M' : M'.IsBase D₁ := by
    rw [hD_coind.delete_isBase_iff]
    exact ⟨hD₁_N, disjoint_sdiff_right.mono_left (sdiff_subset.trans subset_union_right)⟩
  have hM'_ground : D₀ ∪ D₁ = M'.E := by
    change D₀ ∪ D₁ = (M.E \ I) \ D
    ext z
    simp only [mem_union, mem_sdiff, mem_inter_iff, D₀, D₁, I, D]
    constructor
    · rintro (⟨hz₀, hz₁⟩ | ⟨hz₁, hz₀⟩)
      · exact ⟨⟨hB₀.subset_ground hz₀, fun h ↦ hz₁ h.2⟩, fun h ↦ h.2 (Or.inl hz₀)⟩
      · exact ⟨⟨hB₁.subset_ground hz₁, fun h ↦ hz₀ h.1⟩, fun h ↦ h.2 (Or.inr hz₁)⟩
    · rintro ⟨⟨hzE, hzI⟩, hzD⟩
      have hzU : z ∈ B₀ ∪ B₁ := by
        by_contra hnot
        exact hzD ⟨hzE, hnot⟩
      rcases hzU with hz₀ | hz₁
      · exact Or.inl ⟨hz₀, fun h ↦ hzI ⟨hz₀, h⟩⟩
      · exact Or.inr ⟨hz₁, fun h ↦ hzI ⟨h, hz₁⟩⟩
  obtain ⟨f', hf'⟩ := thm_dual_of_AP_disjoint M' hD₀_M' hD₁_M' disjoint_sdiff_sdiff hM'_ground
  let toFun : B₀ → B₁ := fun x ↦
    if hx : x.1 ∈ B₁ then ⟨x.1, hx⟩ else ⟨(f' ⟨x.1, x.2, hx⟩).1, (f' ⟨x.1, x.2, hx⟩).2.1⟩
  let invFun : B₁ → B₀ := fun y ↦
    if hy : y.1 ∈ B₀ then ⟨y.1, hy⟩
    else ⟨(f'.symm ⟨y.1, y.2, hy⟩).1, (f'.symm ⟨y.1, y.2, hy⟩).2.1⟩
  let f : B₀ ≃ B₁ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        dsimp only [toFun, invFun]
        by_cases hx : x.1 ∈ B₁
        · simp [hx, x.2]
        · have hy_not : (f' ⟨x.1, x.2, hx⟩).1 ∉ B₀ := (f' ⟨x.1, x.2, hx⟩).2.2
          simp only [hx, ↓reduceDIte, hy_not]
          exact Subtype.ext (by
            change (f'.symm (f' ⟨x.1, x.2, hx⟩)).1 = x.1
            rw [f'.symm_apply_apply])
      right_inv := fun y ↦ by
        dsimp only [toFun, invFun]
        by_cases hy : y.1 ∈ B₀
        · simp [hy, y.2]
        · have hx_not : (f'.symm ⟨y.1, y.2, hy⟩).1 ∉ B₁ := (f'.symm ⟨y.1, y.2, hy⟩).2.2
          simp only [hy, ↓reduceDIte, hx_not]
          exact Subtype.ext (by
            change (f' (f'.symm ⟨y.1, y.2, hy⟩)).1 = y.1
            rw [f'.apply_symm_apply]) }
  refine ⟨f, fun x ↦ ?_⟩
  dsimp only [f, Equiv.coe_fn_mk, toFun]
  by_cases hx : x.1 ∈ B₁
  · simp only [hx, ↓reduceDIte]
    rwa [insert_sdiff_self_of_mem x.2]
  · simp only [hx, ↓reduceDIte]
    have hbas_M' := hf' ⟨x.1, x.2, hx⟩
    have hbas_N : N.IsBase (insert (f' ⟨x.1, x.2, hx⟩ : α) (D₀ \ {(x : α)})) :=
      (hD_coind.delete_isBase_iff.mp hbas_M').1
    have hbas_M := (hI_ind.contract_isBase_iff.mp hbas_N).1
    convert hbas_M using 1
    ext z
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, D₀, I]
    by_cases hzx : z = (x : α)
    · subst hzx
      simp [hx]
    · tauto

/-- **Exchange Direction Reformulation** (`\label{obs: reform}`, Observation 3.2): for any
matroid `M`, the forward bijective base-exchange property holds for all bases `(B₀, B₁)` if and
only if the reverse bijective base-exchange property holds for all bases `(B₀, B₁)`. -/
theorem obs_reform (M : Matroid α) :
    (∀ ⦃B₀ B₁ : Set α⦄, M.IsBase B₀ → M.IsBase B₁ →
      ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : α) (B₀ \ {(x : α)}))) ↔
    (∀ ⦃B₀ B₁ : Set α⦄, M.IsBase B₀ → M.IsBase B₁ →
      ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (x : α) (B₁ \ {(f x : α)}))) := by
  refine ⟨fun h B₀ B₁ hB₀ hB₁ ↦ ?_, fun h B₀ B₁ hB₀ hB₁ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h hB₁ hB₀
    exact ⟨g.symm, fun x ↦ by simpa using hg (g.symm x)⟩
  · obtain ⟨g, hg⟩ := h hB₁ hB₀
    exact ⟨g.symm, fun x ↦ by simpa using hg (g.symm x)⟩

/-- **Reduced Dual Aharoni–Pouzet Exchange Corollary** (`\label{cor: reduced dual of AP}`,
Corollary 3.3, repaired domain): if `M` is a cofinitary matroid, `J` is independent in `M`, and
`B` is a base of `M`, then there exists an injection `f : J → B` such that `(B \ {f x}) ∪ {x}`
is a base of `M` for every `x : J`. (Note: the source text prints `x ∈ B` for the domain of the
universal quantifier; see `README.md#formalization-notes` and
`cor_reduced_dual_of_AP_base_not_subset_indep`.) -/
theorem cor_reduced_dual_of_AP (M : Matroid α) [M.Cofinitary] {J B : Set α}
    (hJ : M.Indep J) (hB : M.IsBase B) :
    ∃ f : J → B, Function.Injective f ∧
      ∀ x : J, M.IsBase (insert (x : α) (B \ {(f x : α)})) := by
  obtain ⟨B₀, hB₀, hJB₀⟩ := hJ.exists_isBase_superset
  have hrev := (obs_reform M).mp (fun _ _ h0 h1 ↦ thm_dual_of_AP M h0 h1) hB₀ hB
  obtain ⟨g, hg⟩ := hrev
  let ι : J → B₀ := Set.inclusion hJB₀
  refine ⟨g ∘ ι, g.injective.comp (Set.inclusion_injective hJB₀), fun x ↦ ?_⟩
  exact hg (ι x)

private theorem dual_unifOne_nat_properties :
    let U : Matroid ℕ := unifOn (Set.univ : Set ℕ) 1
    let M : Matroid ℕ := U✶
    M.Cofinitary ∧ ¬ M.Finitary ∧ ∀ n : ℕ, M.IsBase (Set.univ \ {n}) := by
  let U : Matroid ℕ := unifOn (Set.univ : Set ℕ) 1
  let M : Matroid ℕ := U✶
  have hU_fin : U.Finitary := by
    refine ⟨fun I hI ↦ ?_⟩
    rw [unifOn_indep_iff]
    refine ⟨subset_univ I, ?_⟩
    by_contra hgt
    have hlt : (1 : ℕ∞) < I.encard := lt_of_not_ge hgt
    obtain ⟨F, hFI, hF⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hF_ind := hI F hFI (finite_of_encard_eq_coe hF)
    rw [unifOn_indep_iff, hF] at hF_ind
    exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hF_ind.2
  have hM_cofin : M.Cofinitary := by
    rw [cofinitary_def, dual_dual]
    exact hU_fin
  have hM_not_fin : ¬ M.Finitary := by
    intro hfin
    have huniv_ind : M.Indep Set.univ := by
      refine indep_of_forall_finite_subset_indep Set.univ fun F _ hFfin ↦ ?_
      obtain ⟨n, -, hnF⟩ := (infinite_univ.sdiff hFfin).nonempty
      rw [show M = U✶ from rfl, dual_indep_iff_exists]
      refine ⟨{n}, ?_, disjoint_singleton_right.mpr hnF⟩
      rw [unifOn_isBase_iff_of_le (by simp)]
      exact ⟨subset_univ _, encard_singleton n⟩
    rw [show M = U✶ from rfl, dual_indep_iff_exists] at huniv_ind
    obtain ⟨B, hB, hdj⟩ := huniv_ind
    have hB_eq : B = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      disjoint_left.mp hdj (mem_univ x) hx
    rw [hB_eq, unifOn_isBase_iff_of_le (by simp)] at hB
    simp at hB
  have hbase : ∀ n : ℕ, M.IsBase (Set.univ \ {n}) := fun n ↦ by
    have hn_base : U.IsBase ({n} : Set ℕ) := by
      rw [unifOn_isBase_iff_of_le (by simp)]
      exact ⟨subset_univ _, encard_singleton n⟩
    simpa [M, U, unifOn_ground] using hn_base.compl_isBase_dual
  exact ⟨hM_cofin, hM_not_fin, hbase⟩

/-- Domain-separation witness for `cor_reduced_dual_of_AP`: there exist an infinite cofinitary
(non-finitary) matroid `M` on `ℕ`, an infinite independent set `J`, and an infinite base `B`
such that `¬ (B ⊆ J)`, showing why the universal quantifier in `\label{cor: reduced dual of AP}`
must range over `J` (the domain of `f : J → B`) rather than `B`. -/
theorem cor_reduced_dual_of_AP_base_not_subset_indep :
    ∃ (M : Matroid ℕ) (J B : Set ℕ),
      M.Cofinitary ∧ ¬ M.Finitary ∧ J.Infinite ∧ B.Infinite ∧
        M.Indep J ∧ M.IsBase B ∧ ¬ (B ⊆ J) ∧
        (∃ f : J → B, Function.Injective f ∧
          ∀ x : J, M.IsBase (insert (x : ℕ) (B \ {(f x : ℕ)}))) := by
  let U : Matroid ℕ := unifOn (Set.univ : Set ℕ) 1
  let M : Matroid ℕ := U✶
  obtain ⟨hM_cofin, hM_not_fin, hbase⟩ := dual_unifOne_nat_properties
  let J : Set ℕ := Set.range (2 * ·)
  let B : Set ℕ := Set.univ \ {0}
  have hJ_inf : J.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by omega
  have hB_inf : B.Infinite := infinite_univ.sdiff (finite_singleton 0)
  have hJ_ind : M.Indep J := by
    rw [show M = U✶ from rfl, dual_indep_iff_exists]
    refine ⟨{1}, ?_, ?_⟩
    · rw [unifOn_isBase_iff_of_le (by simp)]
      exact ⟨subset_univ _, encard_singleton 1⟩
    · rw [disjoint_singleton_right]
      rintro ⟨a, ha⟩
      dsimp only at ha
      omega
  have hB_base : M.IsBase B := hbase 0
  have hnot_sub : ¬ (B ⊆ J) := by
    intro hsub
    have h1 : (1 : ℕ) ∈ J := hsub ⟨mem_univ 1, by decide⟩
    rcases h1 with ⟨a, ha⟩
    dsimp only at ha
    omega
  exact ⟨M, J, B, hM_cofin, hM_not_fin, hJ_inf, hB_inf, hJ_ind, hB_base, hnot_sub,
    cor_reduced_dual_of_AP M hJ_ind hB_base⟩

/-- Non-vacuity witness for `thm_dual_of_AP`: there exist an infinite cofinitary non-finitary
matroid `M` on `ℕ` and two distinct infinite bases `B₀` and `B₁` satisfying the bijective base
exchange conclusion of `thm_dual_of_AP`. -/
theorem thm_dual_of_AP_infinite_witness :
    ∃ (M : Matroid ℕ) (B₀ B₁ : Set ℕ),
      M.Cofinitary ∧ ¬ M.Finitary ∧ B₀ ≠ B₁ ∧ B₀.Infinite ∧ B₁.Infinite ∧
        M.IsBase B₀ ∧ M.IsBase B₁ ∧
        (∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : ℕ) (B₀ \ {(x : ℕ)}))) := by
  let U : Matroid ℕ := unifOn (Set.univ : Set ℕ) 1
  let M : Matroid ℕ := U✶
  obtain ⟨hM_cofin, hM_not_fin, hbase⟩ := dual_unifOne_nat_properties
  let B₀ : Set ℕ := Set.univ \ {0}
  let B₁ : Set ℕ := Set.univ \ {1}
  have hne : B₀ ≠ B₁ := by
    intro heq
    have h0 : (0 : ℕ) ∈ B₀ := heq.symm ▸ ⟨mem_univ 0, by decide⟩
    exact h0.2 rfl
  exact ⟨M, B₀, B₁, hM_cofin, hM_not_fin, hne,
    infinite_univ.sdiff (finite_singleton 0), infinite_univ.sdiff (finite_singleton 1),
    hbase 0, hbase 1, thm_dual_of_AP M (hbase 0) (hbase 1)⟩

end CofinitaryExchange

end Papers.arxiv_2401_00724
