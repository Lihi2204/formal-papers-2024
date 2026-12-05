module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import Papers.arxiv_2411_02197.Defs

import Mathlib.Tactic.Linarith

/-!
# Matroid Tensor Products and Ingleton's Inequality via $U_{2,3}$

This module formalizes Section 3.3.2 (`\label{sec:tensor}`) and Theorem 3.16 of Kristóf Bérczi,
Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products
via Submodular Coupling* (`arXiv:2411.02197v3`), under standard Lean axioms. Polymorphic
$U_{2,3}$-isomorphism extensions, linear matroid tensor products, and the Vámos matroid corollaries
are formalized in `Papers.«arxiv-2411.02197».VamosIngleton`.

## Main declarations

* `IsMatroidCoupling.restrict_prod_eq_disjointSigma_left`,
  `IsMatroidCoupling.restrict_prod_eq_disjointSigma_right`,
  `IsMatroidCoupling.rk_indep_prod_eq_sum_toFinset`,
  `IsMatroidCoupling.rk_prod_indep_eq_sum_toFinset`: direct-sum decomposition of fiber
  restrictions over independent sets and additive fiber-rank formulas for matroid couplings
  (Claim 3.14, `\label{cl:direct_sum}`).
* `isMatroidTensorProduct_tfae`, `isMatroidTensorProduct_iff_fiber_rk`,
  `isMatroidTensorProduct_iff_isMatroidCoupling_and_singleton_rk`,
  `fiber_rk_iff_isMatroidCoupling_and_singleton_rk`: characterizations of matroid tensor products
  via fiber ranks and singleton-faithful couplings (Theorem 3.13, `\label{thm:tensor}`).
* `IsMatroidCoupling.isLoop_of_or`, `IsMatroidCoupling.isMatroidTensorProduct_of_loopless`: loop
  propagation and equivalence of loopless couplings with tensor products (Corollary 3.15).
* `u23Rank`, `satisfiesDisjointIngleton_of_submodular_tensorProduct_u23Rank`,
  `satisfiesIngleton_of_polymatroid_tensorProduct_u23Rank`: Ingleton's inequality from submodular
  and polymatroid tensor products with $U_{2,3}$ (Theorem 3.16, `\label{thm:tensor_ingleton}`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function
open scoped BigOperators Function Matroid

/-! ### 1. Direct-Sum Decomposition of Matroid Couplings (Claim 3.14) -/

section DirectSumCoupling

variable {S₁ S₂ : Type*}

/-- Every matroid coupling of two finite matroids is itself a finite matroid. -/
theorem IsMatroidCoupling.finite {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂) : M.Finite :=
  ⟨(isMatroidCoupling_iff.mp hc).1 ▸ M₁.ground_finite.prod M₂.ground_finite⟩

/-- Pairwise disjointness of the horizontal fiber restrictions `M ↾ ({e₁} ×ˢ Y₂)` indexed by
elements `e₁ : ↥J₁`. -/
lemma pairwise_disjoint_restrict_singleton_prod (M : Matroid (S₁ × S₂)) (J₁ : Set S₁)
    (Y₂ : Set S₂) :
    Pairwise (Disjoint on fun e₁ : ↥J₁ ↦ (M ↾ ({(e₁ : S₁)} ×ˢ Y₂)).E) := by
  intro a b hab; dsimp only [Function.onFun]
  rw [Matroid.restrict_ground_eq, Matroid.restrict_ground_eq, Set.disjoint_left]
  rintro ⟨x, _⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩
  exact hab (Subtype.ext ((mem_singleton_iff.mp hx₁).symm.trans (mem_singleton_iff.mp hx₂)))

/-- Pairwise disjointness of the vertical fiber restrictions `M ↾ (Y₁ ×ˢ {e₂})` indexed by
elements `e₂ : ↥J₂`. -/
lemma pairwise_disjoint_restrict_prod_singleton (M : Matroid (S₁ × S₂)) (Y₁ : Set S₁)
    (J₂ : Set S₂) :
    Pairwise (Disjoint on fun e₂ : ↥J₂ ↦ (M ↾ (Y₁ ×ˢ {(e₂ : S₂)})).E) := by
  intro a b hab; dsimp only [Function.onFun]
  rw [Matroid.restrict_ground_eq, Matroid.restrict_ground_eq, Set.disjoint_left]
  rintro ⟨_, y⟩ ⟨_, hy₁⟩ ⟨_, hy₂⟩
  exact hab (Subtype.ext ((mem_singleton_iff.mp hy₁).symm.trans (mem_singleton_iff.mp hy₂)))

private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (B : ι → Set α) :
    (⋃ i ∈ s, B i).ncard ≤ ∑ i ∈ s, (B i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have hu := ncard_union_le (B a) (⋃ i ∈ t, B i); omega

private lemma eq_disjointSigma_restrict_of_sum_rk_le {α ι : Type*} [Fintype ι] (N : Matroid α)
    [N.Finite] (E : ι → Set α) (hdisj : Pairwise (Disjoint on fun i ↦ (N ↾ E i).E))
    (hunion : (⋃ i, E i) = N.E) (hrk : (∑ i : ι, N.rk (E i)) ≤ N.rank) :
    N = Matroid.disjointSigma (fun i ↦ N ↾ E i) hdisj := by
  have hE_eq : N.E = (Matroid.disjointSigma (fun i ↦ N ↾ E i) hdisj).E := by
    rw [Matroid.disjointSigma_ground_eq]; simpa [Matroid.restrict_ground_eq] using hunion.symm
  refine Matroid.ext_indep hE_eq fun I hIE ↦ ?_
  rw [Matroid.disjointSigma_indep_iff]
  refine ⟨fun hI ↦ ⟨fun i ↦ Matroid.restrict_indep_iff.mpr
      ⟨hI.inter_right (E i), inter_subset_right⟩,
    by simpa [Matroid.restrict_ground_eq, hunion] using hIE⟩, fun ⟨hIi, _⟩ ↦ ?_⟩
  choose B hB using fun i ↦ ((Matroid.restrict_indep_iff.mp (hIi i)).1).subset_isBasis_of_subset
    (inter_subset_right : I ∩ E i ⊆ E i) (hunion ▸ subset_iUnion E i)
  have hB_fin : (⋃ i, B i).Finite :=
    finite_iUnion fun i ↦ N.set_finite (B i) (hB i).1.indep.subset_ground
  have hcl : N.E ⊆ N.closure (⋃ i, B i) := hunion ▸ iUnion_subset fun i ↦
    (hB i).1.subset_closure.trans (N.closure_mono (subset_iUnion B i))
  have hcard_le : (⋃ i, B i).ncard ≤ ∑ i : ι, N.rk (E i) := by
    rw [show (⋃ i, B i) = ⋃ i ∈ (Finset.univ : Finset ι), B i by simp]
    exact (ncard_biUnion_finset_le Finset.univ B).trans
      (Finset.sum_le_sum fun i _ ↦ le_of_eq (hB i).1.rk_eq_ncard.symm)
  have hrk_B : N.rank ≤ N.rk (⋃ i, B i) := by
    rw [← N.rk_ground, ← N.rk_closure_eq (⋃ i, B i)]; exact N.rk_mono hcl
  have hrk_le_card : N.rk (⋃ i, B i) ≤ (⋃ i, B i).ncard := Matroid.rk_le_ncard hB_fin
  obtain ⟨J, hJ⟩ := N.exists_isBasis' (⋃ i, B i)
  have hBind : N.Indep (⋃ i, B i) :=
    (eq_of_subset_of_ncard_le hJ.subset (by rw [← hJ.rk_eq_ncard]; omega) hB_fin) ▸ hJ.indep
  refine hBind.subset fun x hxI ↦ ?_
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hunion ▸ hIE hxI)
  exact mem_iUnion.mpr ⟨i, (hB i).2 ⟨hxI, hxi⟩⟩

/-- Direct-sum decomposition of horizontal fiber restrictions over an independent set `J₁` of `M₁`
in any finite matroid coupling `M` of `M₁` and `M₂`. -/
theorem IsMatroidCoupling.restrict_prod_eq_disjointSigma_left {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    (hc : IsMatroidCoupling M M₁ M₂) {J₁ : Set S₁} (hJ₁ : M₁.Indep J₁) :
    M ↾ (J₁ ×ˢ M₂.E) =
      Matroid.disjointSigma (fun e₁ : ↥J₁ ↦ M ↾ ({(e₁ : S₁)} ×ˢ M₂.E))
        (pairwise_disjoint_restrict_singleton_prod M J₁ M₂.E) := by
  have : M.Finite := hc.finite
  obtain ⟨_, hc₁, _⟩ := isMatroidCoupling_iff.mp hc
  have hJ₁fin : J₁.Finite := M₁.set_finite J₁ hJ₁.subset_ground
  let instJ₁ : Fintype ↥J₁ := hJ₁fin.fintype
  let N := M ↾ (J₁ ×ˢ M₂.E)
  have : N.Finite := ⟨hJ₁fin.prod M₂.ground_finite⟩
  let E : ↥J₁ → Set (S₁ × S₂) := fun e₁ ↦ {(e₁ : S₁)} ×ˢ M₂.E
  have hsub : ∀ e₁ : ↥J₁, E e₁ ⊆ J₁ ×ˢ M₂.E :=
    fun e₁ ↦ prod_mono_left (singleton_subset_iff.mpr e₁.2)
  have hunion : (⋃ e₁ : ↥J₁, E e₁) = N.E := by ext ⟨x, y⟩; simp [N, E]
  have hsum_le : (@Finset.univ ↥J₁ instJ₁).sum (fun e₁ ↦ N.rk (E e₁)) ≤ N.rank := by
    have hNrank : N.rank = J₁.ncard * M₂.rk M₂.E := by
      rw [← N.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq M Subset.rfl,
        hc₁ J₁ hJ₁.subset_ground, hJ₁.rk_eq_ncard]
    have hterm : ∀ e₁ : ↥J₁, N.rk (E e₁) = M₂.rk M₂.E := fun e₁ ↦ by
      rw [Matroid.restrict_rk_eq M (hsub e₁),
        hc₁ {(e₁ : S₁)} (singleton_subset_iff.mpr (hJ₁.subset_ground e₁.2)),
        (hJ₁.subset (singleton_subset_iff.mpr e₁.2)).rk_eq_ncard, ncard_singleton, one_mul]
    have hcard : (@Finset.univ ↥J₁ instJ₁).card = J₁.ncard := by
      change @Fintype.card ↥J₁ instJ₁ = J₁.ncard
      rw [@Fintype.card_congr ↥J₁ ↥hJ₁fin.toFinset instJ₁ _
        ⟨fun x ↦ ⟨x.1, hJ₁fin.mem_toFinset.mpr x.2⟩, fun y ↦ ⟨y.1, hJ₁fin.mem_toFinset.mp y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_coe, ← ncard_eq_toFinset_card J₁ hJ₁fin]
    simp only [hterm, Finset.sum_const, smul_eq_mul, hcard, hNrank, le_rfl]
  have hN := @eq_disjointSigma_restrict_of_sum_rk_le _ _ instJ₁ N _ E
    (pairwise_disjoint_restrict_singleton_prod N J₁ M₂.E) hunion hsum_le
  have hrest : (fun e₁ : ↥J₁ ↦ N ↾ E e₁) = fun e₁ : ↥J₁ ↦ M ↾ E e₁ :=
    funext fun e₁ ↦ Matroid.restrict_restrict_eq M (hsub e₁)
  simpa [N, E, hrest] using hN

/-- Direct-sum decomposition of vertical fiber restrictions over an independent set `J₂` of `M₂`
in any finite matroid coupling `M` of `M₁` and `M₂`. -/
theorem IsMatroidCoupling.restrict_prod_eq_disjointSigma_right {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    (hc : IsMatroidCoupling M M₁ M₂) {J₂ : Set S₂} (hJ₂ : M₂.Indep J₂) :
    M ↾ (M₁.E ×ˢ J₂) =
      Matroid.disjointSigma (fun e₂ : ↥J₂ ↦ M ↾ (M₁.E ×ˢ {(e₂ : S₂)}))
        (pairwise_disjoint_restrict_prod_singleton M M₁.E J₂) := by
  have : M.Finite := hc.finite
  obtain ⟨_, _, hc₂⟩ := isMatroidCoupling_iff.mp hc
  have hJ₂fin : J₂.Finite := M₂.set_finite J₂ hJ₂.subset_ground
  let instJ₂ : Fintype ↥J₂ := hJ₂fin.fintype
  let N := M ↾ (M₁.E ×ˢ J₂)
  have : N.Finite := ⟨M₁.ground_finite.prod hJ₂fin⟩
  let E : ↥J₂ → Set (S₁ × S₂) := fun e₂ ↦ M₁.E ×ˢ {(e₂ : S₂)}
  have hsub : ∀ e₂ : ↥J₂, E e₂ ⊆ M₁.E ×ˢ J₂ :=
    fun e₂ ↦ prod_mono_right (singleton_subset_iff.mpr e₂.2)
  have hunion : (⋃ e₂ : ↥J₂, E e₂) = N.E := by ext ⟨x, y⟩; simp [N, E]
  have hsum_le : (@Finset.univ ↥J₂ instJ₂).sum (fun e₂ ↦ N.rk (E e₂)) ≤ N.rank := by
    have hNrank : N.rank = M₁.rk M₁.E * J₂.ncard := by
      rw [← N.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq M Subset.rfl,
        hc₂ J₂ hJ₂.subset_ground, hJ₂.rk_eq_ncard]
    have hterm : ∀ e₂ : ↥J₂, N.rk (E e₂) = M₁.rk M₁.E := fun e₂ ↦ by
      rw [Matroid.restrict_rk_eq M (hsub e₂),
        hc₂ {(e₂ : S₂)} (singleton_subset_iff.mpr (hJ₂.subset_ground e₂.2)),
        (hJ₂.subset (singleton_subset_iff.mpr e₂.2)).rk_eq_ncard, ncard_singleton, mul_one]
    have hcard : (@Finset.univ ↥J₂ instJ₂).card = J₂.ncard := by
      change @Fintype.card ↥J₂ instJ₂ = J₂.ncard
      rw [@Fintype.card_congr ↥J₂ ↥hJ₂fin.toFinset instJ₂ _
        ⟨fun x ↦ ⟨x.1, hJ₂fin.mem_toFinset.mpr x.2⟩, fun y ↦ ⟨y.1, hJ₂fin.mem_toFinset.mp y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_coe, ← ncard_eq_toFinset_card J₂ hJ₂fin]
    simp only [hterm, Finset.sum_const, smul_eq_mul, hcard, hNrank, mul_comm, le_rfl]
  have hN := @eq_disjointSigma_restrict_of_sum_rk_le _ _ instJ₂ N _ E
    (pairwise_disjoint_restrict_prod_singleton N M₁.E J₂) hunion hsum_le
  have hrest : (fun e₂ : ↥J₂ ↦ N ↾ E e₂) = fun e₂ : ↥J₂ ↦ M ↾ E e₂ :=
    funext fun e₂ ↦ Matroid.restrict_restrict_eq M (hsub e₂)
  simpa [N, E, hrest] using hN

/-- Additivity of `M.rk (J₁ ×ˢ Y₂)` across horizontal fibers `{e₁} ×ˢ Y₂` for an independent set
`J₁` of `M₁` and any subset `Y₂ ⊆ M₂.E` in a finite matroid coupling. -/
theorem IsMatroidCoupling.rk_indep_prod_eq_sum_toFinset {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    (hc : IsMatroidCoupling M M₁ M₂) {J₁ : Set S₁} (hJ₁ : M₁.Indep J₁) {Y₂ : Set S₂}
    (hY₂ : Y₂ ⊆ M₂.E) :
    M.rk (J₁ ×ˢ Y₂) = ∑ e₁ ∈ hJ₁.finite.toFinset, M.rk ({e₁} ×ˢ Y₂) := by
  have : M.Finite := hc.finite
  let instJ₁ : Fintype ↥J₁ := hJ₁.finite.fintype
  rw [← Matroid.restrict_rk_eq M (prod_mono_right hY₂ : J₁ ×ˢ Y₂ ⊆ J₁ ×ˢ M₂.E),
    hc.restrict_prod_eq_disjointSigma_left hJ₁,
    @Matroid.disjointSigma_rk _ _ instJ₁ _ _ _
      fun e₁ ↦ (M ↾ ({(e₁ : S₁)} ×ˢ M₂.E)).isRkFinite_set _]
  have hterm : ∀ e₁ : ↥J₁,
      (M ↾ ({(e₁ : S₁)} ×ˢ M₂.E)).rk (J₁ ×ˢ Y₂) = M.rk ({(e₁ : S₁)} ×ˢ Y₂) := fun e₁ ↦ by
    rw [Matroid.restrict_rk_eq']; congr 1; ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨⟨_, hy⟩, hx, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨hx.symm ▸ e₁.2, hy⟩, hx, hY₂ hy⟩⟩
  simp only [hterm]
  rw [← Finset.sum_attach (s := hJ₁.finite.toFinset)]
  exact @Fintype.sum_equiv ↥J₁ ↥hJ₁.finite.toFinset ℕ instJ₁ _ _
    ⟨fun x ↦ ⟨x.1, hJ₁.finite.mem_toFinset.mpr x.2⟩,
     fun y ↦ ⟨y.1, hJ₁.finite.mem_toFinset.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl

/-- Additivity of `M.rk (Y₁ ×ˢ J₂)` across vertical fibers `Y₁ ×ˢ {e₂}` for an independent set
`J₂` of `M₂` and any subset `Y₁ ⊆ M₁.E` in a finite matroid coupling. -/
theorem IsMatroidCoupling.rk_prod_indep_eq_sum_toFinset {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    (hc : IsMatroidCoupling M M₁ M₂) {Y₁ : Set S₁} (hY₁ : Y₁ ⊆ M₁.E) {J₂ : Set S₂}
    (hJ₂ : M₂.Indep J₂) :
    M.rk (Y₁ ×ˢ J₂) = ∑ e₂ ∈ hJ₂.finite.toFinset, M.rk (Y₁ ×ˢ {e₂}) := by
  have : M.Finite := hc.finite
  let instJ₂ : Fintype ↥J₂ := hJ₂.finite.fintype
  rw [← Matroid.restrict_rk_eq M (prod_mono_left hY₁ : Y₁ ×ˢ J₂ ⊆ M₁.E ×ˢ J₂),
    hc.restrict_prod_eq_disjointSigma_right hJ₂,
    @Matroid.disjointSigma_rk _ _ instJ₂ _ _ _
      fun e₂ ↦ (M ↾ (M₁.E ×ˢ {(e₂ : S₂)})).isRkFinite_set _]
  have hterm : ∀ e₂ : ↥J₂,
      (M ↾ (M₁.E ×ˢ {(e₂ : S₂)})).rk (Y₁ ×ˢ J₂) = M.rk (Y₁ ×ˢ {(e₂ : S₂)}) := fun e₂ ↦ by
    rw [Matroid.restrict_rk_eq']; congr 1; ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨⟨hx, _⟩, _, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy.symm ▸ e₂.2⟩, hY₁ hx, hy⟩⟩
  simp only [hterm]
  rw [← Finset.sum_attach (s := hJ₂.finite.toFinset)]
  exact @Fintype.sum_equiv ↥J₂ ↥hJ₂.finite.toFinset ℕ instJ₂ _ _
    ⟨fun x ↦ ⟨x.1, hJ₂.finite.mem_toFinset.mpr x.2⟩,
     fun y ↦ ⟨y.1, hJ₂.finite.mem_toFinset.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl

end DirectSumCoupling

/-! ### 2. Characterizations of Matroid Tensor Products and Loopless Couplings (Theorem 3.13) -/

section TensorProductCharacterization

variable {S₁ S₂ : Type*}

private lemma indep_singleton_of_rk_ne_zero {α : Type*} {N : Matroid α} {e : α}
    (h : N.rk {e} ≠ 0) : N.rk {e} = 1 ∧ N.Indep {e} := by
  have hle1 : N.rk {e} ≤ 1 := by simpa using Matroid.rk_le_ncard (finite_singleton e)
  have hrk1 : N.rk {e} = 1 := by omega
  obtain ⟨J, hJ⟩ := N.exists_isBasis' {e}
  have hJeq : J = {e} := eq_of_subset_of_ncard_le hJ.subset
    (by rw [← hJ.rk_eq_ncard, hrk1, ncard_singleton]) (finite_singleton e)
  exact ⟨hrk1, hJeq ▸ hJ.indep⟩

private lemma circuit_subset_component_of_disjointSigma {α ι : Type*} {N : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (N i).E)) {C : Set α}
    (hC : (Matroid.disjointSigma N hdisj).IsCircuit C) :
    ∃ i : ι, C ⊆ (N i).E := by
  have hsub : C ⊆ ⋃ i, (N i).E := by simpa using hC.subset_ground
  have hnot_indep : ¬ (Matroid.disjointSigma N hdisj).Indep C := hC.not_indep
  rw [Matroid.disjointSigma_indep_iff, and_iff_left hsub] at hnot_indep
  push Not at hnot_indep
  obtain ⟨i, hi⟩ := hnot_indep
  have hdep_cap : (Matroid.disjointSigma N hdisj).Dep (C ∩ (N i).E) := by
    rw [Matroid.dep_iff, Matroid.disjointSigma_indep_iff, Matroid.disjointSigma_ground_eq]
    exact ⟨fun h ↦ hi (by simpa [inter_assoc] using h.1 i),
      inter_subset_right.trans (subset_iUnion (fun j ↦ (N j).E) i)⟩
  exact ⟨i, (hC.eq_of_dep_subset hdep_cap inter_subset_left) ▸ inter_subset_right⟩

private lemma indep_prod_of_coupling_singleton_rk {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂)
    (hsing : ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂})
    {I₁ : Set S₁} {I₂ : Set S₂} (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) :
    M.Indep (I₁ ×ˢ I₂) := by
  have : M.Finite := hc.finite
  obtain ⟨hcE, _, _⟩ := isMatroidCoupling_iff.mp hc
  by_contra hnot
  obtain ⟨C, hCI, hC⟩ := ((Matroid.not_indep_iff
    (hcE ▸ prod_mono hI₁.subset_ground hI₂.subset_ground)).mp hnot).exists_isCircuit_subset
  have hC₁ : (M ↾ (I₁ ×ˢ M₂.E)).IsCircuit C :=
    (Matroid.restrict_isCircuit_iff (hcE ▸ prod_mono_left hI₁.subset_ground)).mpr
      ⟨hC, hCI.trans (prod_mono_right hI₂.subset_ground)⟩
  rw [hc.restrict_prod_eq_disjointSigma_left hI₁] at hC₁
  obtain ⟨e₁, he₁C⟩ := circuit_subset_component_of_disjointSigma _ hC₁
  rw [Matroid.restrict_ground_eq] at he₁C
  have hC₂ : (M ↾ (M₁.E ×ˢ I₂)).IsCircuit C :=
    (Matroid.restrict_isCircuit_iff (hcE ▸ prod_mono_right hI₂.subset_ground)).mpr
      ⟨hC, hCI.trans (prod_mono_left hI₁.subset_ground)⟩
  rw [hc.restrict_prod_eq_disjointSigma_right hI₂] at hC₂
  obtain ⟨e₂, he₂C⟩ := circuit_subset_component_of_disjointSigma _ hC₂
  rw [Matroid.restrict_ground_eq] at he₂C
  have hCsub : C ⊆ {((e₁ : S₁), (e₂ : S₂))} := fun ⟨x, y⟩ hxy ↦
    mem_singleton_iff.mpr (Prod.ext (mem_singleton_iff.mp (he₁C hxy).1)
      (mem_singleton_iff.mp (he₂C hxy).2))
  obtain ⟨p, hpC⟩ := hC.nonempty
  have hCeq : C = {((e₁ : S₁), (e₂ : S₂))} :=
    Subset.antisymm hCsub (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hCsub hpC)) ▸ hpC))
  have hrk0 : M.rk {((e₁ : S₁), (e₂ : S₂))} = 0 :=
    by_contra fun hne0 ↦ (hCeq ▸ hC.not_indep) (indep_singleton_of_rk_ne_zero hne0).2
  have hrk_prod := hsing e₁ (hI₁.subset_ground e₁.2) e₂ (hI₂.subset_ground e₂.2)
  rw [hrk0, (hI₁.subset (singleton_subset_iff.mpr e₁.2)).rk_eq_ncard,
    (hI₂.subset (singleton_subset_iff.mpr e₂.2)).rk_eq_ncard, ncard_singleton,
    ncard_singleton] at hrk_prod
  omega

private lemma rk_prod_ge_of_coupling_singleton_rk {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂)
    (hsing : ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂})
    {Y₁ : Set S₁} {Y₂ : Set S₂} :
    M₁.rk Y₁ * M₂.rk Y₂ ≤ M.rk (Y₁ ×ˢ Y₂) := by
  have : M.Finite := hc.finite
  obtain ⟨I₁, hI₁⟩ := M₁.exists_isBasis' Y₁
  obtain ⟨I₂, hI₂⟩ := M₂.exists_isBasis' Y₂
  have hind := indep_prod_of_coupling_singleton_rk hc hsing hI₁.indep hI₂.indep
  rw [hI₁.rk_eq_ncard, hI₂.rk_eq_ncard, ← ncard_prod, ← hind.rk_eq_ncard]
  exact M.rk_mono (prod_mono hI₁.subset hI₂.subset)

private lemma eq_of_sum_le_sum_of_le {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x) :
    ∀ x ∈ s, g x = f x := by
  classical
  intro x hx; by_contra hne
  have := Finset.sum_lt_sum hle ⟨x, hx, lt_of_le_of_ne (hle x hx) (Ne.symm hne)⟩; omega

private lemma coupling_singleton_rk_imp_fiber_rk {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂)
    (hsing : ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂}) :
    (∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂) ∧
      (∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂}) ∧
      M.rk M.E = M₁.rk M₁.E * M₂.rk M₂.E := by
  have : M.Finite := hc.finite
  obtain ⟨hcE, hc₁, hc₂⟩ := isMatroidCoupling_iff.mp hc
  refine ⟨?_, ?_, hcE ▸ hc₁ M₁.E Subset.rfl⟩
  · intro Y₂ hY₂ e₁ he₁
    rcases Nat.eq_zero_or_pos (M₁.rk {e₁}) with hrk0 | hrk_pos
    · have hle := M.rk_mono (prod_mono_right hY₂ : {e₁} ×ˢ Y₂ ⊆ {e₁} ×ˢ M₂.E)
      rw [hc₁ {e₁} (singleton_subset_iff.mpr he₁), hrk0, zero_mul] at hle
      rw [hrk0, zero_mul]; omega
    · obtain ⟨hrk1, hind_e₁⟩ := indep_singleton_of_rk_ne_zero (Nat.pos_iff_ne_zero.mp hrk_pos)
      obtain ⟨B₁, hB₁, he₁B₁⟩ := hind_e₁.exists_isBase_superset
      have hb_ge : ∀ b₁ ∈ hB₁.indep.finite.toFinset, M₂.rk Y₂ ≤ M.rk ({b₁} ×ˢ Y₂) :=
        fun b₁ hb₁ ↦ by
          have hb₁_ind := hB₁.indep.subset
            (singleton_subset_iff.mpr (hB₁.indep.finite.mem_toFinset.mp hb₁))
          have hge : M₁.rk {b₁} * M₂.rk Y₂ ≤ M.rk ({b₁} ×ˢ Y₂) :=
            rk_prod_ge_of_coupling_singleton_rk hc hsing
          rwa [hb₁_ind.rk_eq_ncard, ncard_singleton, one_mul] at hge
      have hsum_le : ∑ b₁ ∈ hB₁.indep.finite.toFinset, M.rk ({b₁} ×ˢ Y₂) ≤
          ∑ _b₁ ∈ hB₁.indep.finite.toFinset, M₂.rk Y₂ := by
        rw [← hc.rk_indep_prod_eq_sum_toFinset hB₁.indep hY₂, Finset.sum_const, smul_eq_mul,
          ← ncard_eq_toFinset_card B₁ hB₁.indep.finite, hB₁.ncard_eq_rank, ← M₁.rk_ground,
          ← hc₂ Y₂ hY₂]
        exact M.rk_mono (prod_mono_left hB₁.subset_ground)
      rw [eq_of_sum_le_sum_of_le hb_ge hsum_le e₁
        (hB₁.indep.finite.mem_toFinset.mpr (he₁B₁ (mem_singleton e₁))), hrk1, one_mul]
  · intro Y₁ hY₁ e₂ he₂
    rcases Nat.eq_zero_or_pos (M₂.rk {e₂}) with hrk0 | hrk_pos
    · have hle := M.rk_mono (prod_mono_left hY₁ : Y₁ ×ˢ {e₂} ⊆ M₁.E ×ˢ {e₂})
      rw [hc₂ {e₂} (singleton_subset_iff.mpr he₂), hrk0, mul_zero] at hle
      rw [hrk0, mul_zero]; omega
    · obtain ⟨hrk1, hind_e₂⟩ := indep_singleton_of_rk_ne_zero (Nat.pos_iff_ne_zero.mp hrk_pos)
      obtain ⟨B₂, hB₂, he₂B₂⟩ := hind_e₂.exists_isBase_superset
      have hb_ge : ∀ b₂ ∈ hB₂.indep.finite.toFinset, M₁.rk Y₁ ≤ M.rk (Y₁ ×ˢ {b₂}) :=
        fun b₂ hb₂ ↦ by
          have hb₂_ind := hB₂.indep.subset
            (singleton_subset_iff.mpr (hB₂.indep.finite.mem_toFinset.mp hb₂))
          have hge : M₁.rk Y₁ * M₂.rk {b₂} ≤ M.rk (Y₁ ×ˢ {b₂}) :=
            rk_prod_ge_of_coupling_singleton_rk hc hsing
          rwa [hb₂_ind.rk_eq_ncard, ncard_singleton, mul_one] at hge
      have hsum_le : ∑ b₂ ∈ hB₂.indep.finite.toFinset, M.rk (Y₁ ×ˢ {b₂}) ≤
          ∑ _b₂ ∈ hB₂.indep.finite.toFinset, M₁.rk Y₁ := by
        rw [← hc.rk_prod_indep_eq_sum_toFinset hY₁ hB₂.indep, Finset.sum_const, smul_eq_mul,
          ← ncard_eq_toFinset_card B₂ hB₂.indep.finite, hB₂.ncard_eq_rank, ← M₂.rk_ground,
          mul_comm, ← hc₁ Y₁ hY₁]
        exact M.rk_mono (prod_mono_right hB₂.subset_ground)
      rw [eq_of_sum_le_sum_of_le hb_ge hsum_le e₂
        (hB₂.indep.finite.mem_toFinset.mpr (he₂B₂ (mem_singleton e₂))), hrk1, mul_one]

private lemma prod_subset_closure_isBasis_of_fiber_rk {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hE : M.E = M₁.E ×ˢ M₂.E)
    (h1 : ∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂)
    (h2 : ∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂})
    {Y₁ I₁ : Set S₁} {Y₂ I₂ : Set S₂} (hY₁ : Y₁ ⊆ M₁.E) (hY₂ : Y₂ ⊆ M₂.E)
    (hI₁ : M₁.IsBasis I₁ Y₁) (hI₂ : M₂.IsBasis I₂ Y₂) :
    Y₁ ×ˢ Y₂ ⊆ M.closure (I₁ ×ˢ I₂) := by
  have : M.Finite := ⟨hE ▸ M₁.ground_finite.prod M₂.ground_finite⟩
  have hstep1 : Y₁ ×ˢ Y₂ ⊆ M.closure (I₁ ×ˢ Y₂) := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    refine M.closure_mono (prod_mono_right (singleton_subset_iff.mpr hx₂)) ?_
    rw [Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hE ▸ ⟨hY₁ hx₁, hY₂ hx₂⟩),
      show insert (x₁, x₂) (I₁ ×ˢ {x₂}) = (insert x₁ I₁) ×ˢ {x₂} by
        ext ⟨a, b⟩; simp only [mem_insert_iff, Prod.mk.injEq, mem_prod, mem_singleton_iff]; tauto,
      h2 (insert x₁ I₁) (insert_subset (hY₁ hx₁) hI₁.indep.subset_ground) x₂ (hY₂ hx₂),
      h2 I₁ hI₁.indep.subset_ground x₂ (hY₂ hx₂),
      (Matroid.mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set _) (hY₁ hx₁)).mp
        (hI₁.subset_closure hx₁)]
  have hstep2 : I₁ ×ˢ Y₂ ⊆ M.closure (I₁ ×ˢ I₂) := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have hx₁E : x₁ ∈ M₁.E := hI₁.indep.subset_ground hx₁
    refine M.closure_mono (prod_mono_left (singleton_subset_iff.mpr hx₁)) ?_
    rw [Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hE ▸ ⟨hx₁E, hY₂ hx₂⟩),
      show insert (x₁, x₂) ({x₁} ×ˢ I₂) = {x₁} ×ˢ (insert x₂ I₂) by
        ext ⟨a, b⟩; simp only [mem_insert_iff, Prod.mk.injEq, mem_prod, mem_singleton_iff]; tauto,
      h1 (insert x₂ I₂) (insert_subset (hY₂ hx₂) hI₂.indep.subset_ground) x₁ hx₁E,
      h1 I₂ hI₂.indep.subset_ground x₁ hx₁E,
      (Matroid.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) (hY₂ hx₂)).mp
        (hI₂.subset_closure hx₂)]
  exact hstep1.trans ((M.closure_mono hstep2).trans (M.closure_closure (I₁ ×ˢ I₂)).subset)

private lemma fiber_rk_imp_isMatroidTensorProduct {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hE : M.E = M₁.E ×ˢ M₂.E)
    (h1 : ∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂)
    (h2 : ∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂})
    (hfull : M.rk M.E = M₁.rk M₁.E * M₂.rk M₂.E) :
    IsMatroidTensorProduct M M₁ M₂ := by
  have : M.Finite := ⟨hE ▸ M₁.ground_finite.prod M₂.ground_finite⟩
  rw [isMatroidTensorProduct_iff]
  refine ⟨hE, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  obtain ⟨I₁, hI₁⟩ := M₁.exists_isBasis Y₁
  obtain ⟨I₂, hI₂⟩ := M₂.exists_isBasis Y₂
  have hcl_Y := prod_subset_closure_isBasis_of_fiber_rk hE h1 h2 hY₁ hY₂ hI₁ hI₂
  have hI₁fin : I₁.Finite := M₁.set_finite I₁ hI₁.indep.subset_ground
  have hI₂fin : I₂.Finite := M₂.set_finite I₂ hI₂.indep.subset_ground
  have hle : M.rk (Y₁ ×ˢ Y₂) ≤ M₁.rk Y₁ * M₂.rk Y₂ := by
    rw [hI₁.rk_eq_ncard, hI₂.rk_eq_ncard, ← ncard_prod]
    exact (M.rk_mono hcl_Y).trans
      ((M.rk_closure_eq _).trans_le (Matroid.rk_le_ncard (hI₁fin.prod hI₂fin)))
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.indep.exists_isBase_superset
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.indep.exists_isBase_superset
  have hcl_B := prod_subset_closure_isBasis_of_fiber_rk hE h1 h2 Subset.rfl Subset.rfl
    hB₁.isBasis_ground hB₂.isBasis_ground
  have hBfin : (B₁ ×ˢ B₂).Finite :=
    (M₁.set_finite B₁ hB₁.subset_ground).prod (M₂.set_finite B₂ hB₂.subset_ground)
  have hrk_B_ge : (B₁ ×ˢ B₂).ncard ≤ M.rk (B₁ ×ˢ B₂) := by
    rw [ncard_prod, ← hB₁.isBasis_ground.rk_eq_ncard, ← hB₂.isBasis_ground.rk_eq_ncard, ← hfull,
      hE, ← M.rk_closure_eq (B₁ ×ˢ B₂)]
    exact M.rk_mono hcl_B
  have hrk_B_eq : M.rk (B₁ ×ˢ B₂) = (B₁ ×ˢ B₂).ncard :=
    le_antisymm (Matroid.rk_le_ncard hBfin) hrk_B_ge
  obtain ⟨J, hJ⟩ := M.exists_isBasis' (B₁ ×ˢ B₂)
  have hBind : M.Indep (B₁ ×ˢ B₂) :=
    (eq_of_subset_of_ncard_le hJ.subset (by rw [← hJ.rk_eq_ncard, hrk_B_eq]) hBfin) ▸ hJ.indep
  have hIind : M.Indep (I₁ ×ˢ I₂) := hBind.subset (prod_mono hI₁B₁ hI₂B₂)
  have hge : M₁.rk Y₁ * M₂.rk Y₂ ≤ M.rk (Y₁ ×ˢ Y₂) := by
    rw [hI₁.rk_eq_ncard, hI₂.rk_eq_ncard, ← ncard_prod, ← hIind.rk_eq_ncard]
    exact M.rk_mono (prod_mono hI₁.subset hI₂.subset)
  exact le_antisymm hle hge

/-- Equivalence of the three characterizations of a matroid tensor product on ground set
`M₁.E ×ˢ M₂.E`: full rectangle multiplicativity, horizontal/vertical fiber multiplicativity plus
ambient rank multiplicativity, and coupling plus singleton rank multiplicativity. -/
theorem isMatroidTensorProduct_tfae {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    [M₁.Finite] [M₂.Finite] (hE : M.E = M₁.E ×ˢ M₂.E) :
    List.TFAE
      [ IsMatroidTensorProduct M M₁ M₂,
        (∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂) ∧
          (∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂}) ∧
          M.rk M.E = M₁.rk M₁.E * M₂.rk M₂.E,
        IsMatroidCoupling M M₁ M₂ ∧
          ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂} ] := by
  tfae_have 1 → 3 := fun ht ↦ ⟨ht.isMatroidCoupling, fun e₁ he₁ e₂ he₂ ↦ by
    rw [show ({(e₁, e₂)} : Set (S₁ × S₂)) = {e₁} ×ˢ {e₂} by ext ⟨a, b⟩; simp]
    exact (isMatroidTensorProduct_iff.mp ht).2 {e₁} (singleton_subset_iff.mpr he₁)
      {e₂} (singleton_subset_iff.mpr he₂)⟩
  tfae_have 3 → 2 := fun ⟨hc, hsing⟩ ↦ coupling_singleton_rk_imp_fiber_rk hc hsing
  tfae_have 2 → 1 := fun ⟨h1, h2, hfull⟩ ↦ fiber_rk_imp_isMatroidTensorProduct hE h1 h2 hfull
  tfae_finish

/-- Las Vergnas fiber-rank characterization of matroid tensor products on `M₁.E ×ˢ M₂.E`. -/
theorem isMatroidTensorProduct_iff_fiber_rk {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hE : M.E = M₁.E ×ˢ M₂.E) :
    IsMatroidTensorProduct M M₁ M₂ ↔
      (∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂) ∧
        (∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂}) ∧
        M.rk M.E = M₁.rk M₁.E * M₂.rk M₂.E :=
  (isMatroidTensorProduct_tfae hE).out 1 2

/-- Coupling characterization of matroid tensor products: `M` is a tensor product of finite
matroids `M₁` and `M₂` if and only if `M` is a coupling of `M₁` and `M₂` satisfying
`M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂}` on `M₁.E ×ˢ M₂.E`. -/
theorem isMatroidTensorProduct_iff_isMatroidCoupling_and_singleton_rk
    {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] :
    IsMatroidTensorProduct M M₁ M₂ ↔
      IsMatroidCoupling M M₁ M₂ ∧
        ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂} :=
  ⟨fun ht ↦ ((isMatroidTensorProduct_tfae (isMatroidTensorProduct_iff.mp ht).1).out 1 3).mp ht,
   fun h ↦ ((isMatroidTensorProduct_tfae (isMatroidCoupling_iff.mp h.1).1).out 1 3).mpr h⟩

/-- Equivalence between the fiber-rank conditions and the singleton-faithful coupling condition on
`M₁.E ×ˢ M₂.E`. -/
theorem fiber_rk_iff_isMatroidCoupling_and_singleton_rk {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hE : M.E = M₁.E ×ˢ M₂.E) :
    ((∀ Y₂ ⊆ M₂.E, ∀ e₁ ∈ M₁.E, M.rk ({e₁} ×ˢ Y₂) = M₁.rk {e₁} * M₂.rk Y₂) ∧
      (∀ Y₁ ⊆ M₁.E, ∀ e₂ ∈ M₂.E, M.rk (Y₁ ×ˢ {e₂}) = M₁.rk Y₁ * M₂.rk {e₂}) ∧
      M.rk M.E = M₁.rk M₁.E * M₂.rk M₂.E) ↔
      (IsMatroidCoupling M M₁ M₂ ∧
        ∀ e₁ ∈ M₁.E, ∀ e₂ ∈ M₂.E, M.rk {(e₁, e₂)} = M₁.rk {e₁} * M₂.rk {e₂}) :=
  (isMatroidTensorProduct_tfae hE).out 2 3

/-- If `e₁` is a loop in `M₁` or `e₂` is a loop in `M₂`, then `(e₁, e₂)` is a loop in any finite
matroid coupling `M` of `M₁` and `M₂`. -/
theorem IsMatroidCoupling.isLoop_of_or {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁}
    {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂)
    {e₁ : S₁} {e₂ : S₂} (he₁ : e₁ ∈ M₁.E) (he₂ : e₂ ∈ M₂.E)
    (hloop : M₁.IsLoop e₁ ∨ M₂.IsLoop e₂) : M.IsLoop (e₁, e₂) := by
  have : M.Finite := hc.finite
  obtain ⟨hcE, hc₁, hc₂⟩ := isMatroidCoupling_iff.mp hc
  rw [← Matroid.singleton_dep, Matroid.dep_iff,
    and_iff_left (singleton_subset_iff.mpr (hcE ▸ ⟨he₁, he₂⟩))]
  intro hind
  have hrk1 : M.rk {(e₁, e₂)} = 1 := by rw [hind.rk_eq_ncard, ncard_singleton]
  rcases hloop with hl₁ | hl₂
  · have hrk₁ : M₁.rk {e₁} = 0 := by rw [Matroid.rk_def, hl₁.eRk_eq, ENat.toNat_zero]
    have hle : M.rk {(e₁, e₂)} ≤ M.rk ({e₁} ×ˢ M₂.E) :=
      M.rk_mono (singleton_subset_iff.mpr ⟨rfl, he₂⟩)
    rw [hc₁ {e₁} (singleton_subset_iff.mpr he₁), hrk₁, zero_mul, hrk1] at hle; omega
  · have hrk₂ : M₂.rk {e₂} = 0 := by rw [Matroid.rk_def, hl₂.eRk_eq, ENat.toNat_zero]
    have hle : M.rk {(e₁, e₂)} ≤ M.rk (M₁.E ×ˢ {e₂}) :=
      M.rk_mono (singleton_subset_iff.mpr ⟨he₁, rfl⟩)
    rw [hc₂ {e₂} (singleton_subset_iff.mpr he₂), hrk₂, mul_zero, hrk1] at hle; omega

/-- Every loopless coupling of two finite matroids is a matroid tensor product. -/
theorem IsMatroidCoupling.isMatroidTensorProduct_of_loopless {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite] [M.Loopless]
    (hc : IsMatroidCoupling M M₁ M₂) : IsMatroidTensorProduct M M₁ M₂ := by
  rw [isMatroidTensorProduct_iff_isMatroidCoupling_and_singleton_rk]
  refine ⟨hc, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  have hnl : M.IsNonloop (e₁, e₂) :=
    M.isNonloop_of_loopless ((isMatroidCoupling_iff.mp hc).1 ▸ ⟨he₁, he₂⟩)
  have hnl₁ : M₁.IsNonloop e₁ := (Matroid.not_isLoop_iff he₁).mp fun hl₁ ↦
    M.not_isLoop (e₁, e₂) (hc.isLoop_of_or he₁ he₂ (Or.inl hl₁))
  have hnl₂ : M₂.IsNonloop e₂ := (Matroid.not_isLoop_iff he₂).mp fun hl₂ ↦
    M.not_isLoop (e₁, e₂) (hc.isLoop_of_or he₁ he₂ (Or.inr hl₂))
  rw [hnl.indep.rk_eq_ncard, hnl₁.indep.rk_eq_ncard, hnl₂.indep.rk_eq_ncard,
    ncard_singleton, ncard_singleton, ncard_singleton, mul_one]

end TensorProductCharacterization

/-! ### 3. Tensor Products with $U_{2,3}$ and Ingleton's Inequality (Theorem 3.16) -/

section TensorIngleton

/-- Real-valued subset rank function of the canonical uniform matroid `Matroid.unif 2 3`
($U_{2,3}$) on `Fin 3`. -/
noncomputable def u23Rank (Y : Set (Fin 3)) : ℝ :=
  ((Matroid.unif 2 3).rk Y : ℝ)

lemma u23Rank_def : u23Rank = fun Y : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk Y : ℝ) := by rfl

@[simp, grind =] lemma u23Rank_apply (Y : Set (Fin 3)) :
    u23Rank Y = ((Matroid.unif 2 3).rk Y : ℝ) := by rfl

private lemma u23Rank_singleton (i : Fin 3) : u23Rank {i} = 1 := by
  rw [u23Rank_apply, Matroid.unif_rk_eq, ncard_singleton]; norm_num

private lemma u23Rank_pair {i j : Fin 3} (hij : i ≠ j) : u23Rank {i, j} = 2 := by
  rw [u23Rank_apply, Matroid.unif_rk_eq, ncard_pair hij]; norm_num

private lemma u23Rank_univ : u23Rank univ = 2 := by
  have hcard : (univ : Set (Fin 3)).ncard = 3 := by simp
  rw [u23Rank_apply, Matroid.unif_rk_eq, hcard]; norm_num

/-- Any set function satisfying Ingleton's inequality on all quadruples satisfies Ingleton's
inequality on pairwise disjoint quadruples. -/
lemma SatisfiesIngleton.satisfiesDisjointIngleton {S : Type*} {φ : Set S → ℝ}
    (h : SatisfiesIngleton φ) : SatisfiesDisjointIngleton φ := by
  rw [satisfiesIngleton_iff] at h; rw [satisfiesDisjointIngleton_iff]
  exact fun A B C D _ _ _ _ _ _ ↦ h A B C D

private lemma fin3_eq_or (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private def IngletonStep {S₁ : Type*} (φ : Set (S₁ × Fin 3) → ℝ) (A B C D : Set S₁) : Prop :=
  ∀ Y₁ Y₂ Z U : Set (S₁ × Fin 3), Y₁ ∪ Y₂ = U → Z ⊆ Y₁ ∩ Y₂ →
    (Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → Y₁ ∩ Y₂ = Z) →
    φ Z + φ U ≤ φ Y₁ + φ Y₂

private lemma IngletonStep.of_eq {S₁ : Type*} {φ : Set (S₁ × Fin 3) → ℝ} {A B C D : Set S₁}
    (h : IngletonStep φ A B C D) {Y₁ Y₂ Z U : Set (S₁ × Fin 3)} (hU : Y₁ ∪ Y₂ = U)
    (hZ : Y₁ ∩ Y₂ = Z) : φ Z + φ U ≤ φ Y₁ + φ Y₂ :=
  h Y₁ Y₂ Z U hU hZ.ge fun _ _ _ _ _ _ ↦ hZ

private lemma ingleton_chain_abc {S₁ : Type*} {φ : Set (S₁ × Fin 3) → ℝ} {A B C D : Set S₁}
    (hineq : IngletonStep φ A B C D) :
    φ (A ×ˢ {1}) + φ (A ×ˢ {0}) + φ ((A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})) +
        φ ((A ∪ B ∪ C) ×ˢ univ) + φ ((B ∪ C) ×ˢ {2}) ≤
      φ ((A ∪ B) ×ˢ {1}) + φ ((A ∪ C) ×ˢ {0}) + φ (A ×ˢ univ) +
        φ ((A ∪ B ∪ C) ×ˢ {2}) + φ ((B ∪ C) ×ˢ univ) := by
  set M₁ : Set (S₁ × Fin 3) := (A ×ˢ univ) ∪ (C ×ˢ {0})
  set M₂ : Set (S₁ × Fin 3) := (A ×ˢ univ) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})
  set M₃ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})
  set M₆ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ ((B ∪ C) ×ˢ univ)
  have h1 := hineq.of_eq (Y₁ := (A ∪ B) ×ˢ {1}) (Y₂ := M₁) (Z := A ×ˢ {1}) (U := M₂)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁, M₂]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁]); tauto)
  have h2 := hineq.of_eq (Y₁ := (A ∪ C) ×ˢ {0}) (Y₂ := A ×ˢ univ) (Z := A ×ˢ {0}) (U := M₁)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp); tauto)
  have h5 := hineq.of_eq (Y₁ := (A ∪ B ∪ C) ×ˢ {2}) (Y₂ := (B ∪ C) ×ˢ univ)
    (Z := (B ∪ C) ×ˢ {2}) (U := M₆)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₆]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp); tauto)
  have h9 : φ M₃ + φ ((A ∪ B ∪ C) ×ˢ univ) ≤ φ M₂ + φ M₆ :=
    hineq _ _ _ _
      (by ext ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₂, M₆] <;> tauto)
      (by rintro ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₂, M₃, M₆] <;> tauto)
      fun hdAB hdAC _ hdBC _ _ ↦ by
        ext ⟨x, j⟩
        have : x ∈ A → x ∉ B := fun h ↦ Set.disjoint_left.mp hdAB h
        have : x ∈ A → x ∉ C := fun h ↦ Set.disjoint_left.mp hdAC h
        have : x ∈ B → x ∉ C := fun h ↦ Set.disjoint_left.mp hdBC h
        rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₂, M₃, M₆] <;> tauto
  clear_value M₁ M₂ M₃ M₆; linarith

private lemma ingleton_chain_d {S₁ : Type*} {φ : Set (S₁ × Fin 3) → ℝ} {A B C D : Set S₁}
    (hineq : IngletonStep φ A B C D) :
    φ (A ×ˢ {2}) + φ (B ×ˢ {1}) + φ (D ×ˢ {1, 2}) +
        φ ((A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)) ≤
      φ ((A ∪ D) ×ˢ {2}) + φ ((B ∪ D) ×ˢ {1}) + φ (D ×ˢ univ) +
        φ ((A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})) := by
  set M₃ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})
  set M₄ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ {2})
  set M₅ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ {1, 2})
  set M₇ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)
  have h3 := hineq.of_eq (Y₁ := (A ∪ D) ×ˢ {2}) (Y₂ := M₃) (Z := A ×ˢ {2}) (U := M₄)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₃, M₄]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₃]); tauto)
  have h4 := hineq.of_eq (Y₁ := (B ∪ D) ×ˢ {1}) (Y₂ := M₄) (Z := B ×ˢ {1}) (U := M₅)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₄, M₅]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₄]); tauto)
  have h10 : φ (D ×ˢ {1, 2}) + φ M₇ ≤ φ (D ×ˢ univ) + φ M₅ :=
    hineq _ _ _ _
      (by ext ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₅, M₇] <;> tauto)
      (by rintro ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₅] <;> tauto)
      fun _ _ hdAD _ hdBD hdCD ↦ by
        ext ⟨x, j⟩
        have : x ∈ A → x ∉ D := fun h ↦ Set.disjoint_left.mp hdAD h
        have : x ∈ B → x ∉ D := fun h ↦ Set.disjoint_left.mp hdBD h
        have : x ∈ C → x ∉ D := fun h ↦ Set.disjoint_left.mp hdCD h
        rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₅] <;> tauto
  clear_value M₃ M₄ M₅ M₇; linarith

private lemma ingleton_chain_abcd {S₁ : Type*} {φ : Set (S₁ × Fin 3) → ℝ} {A B C D : Set S₁}
    (hineq : IngletonStep φ A B C D) :
    φ ((C ∪ D) ×ˢ {0}) + φ (A ×ˢ {0, 2}) + φ ((A ∪ B ∪ D) ×ˢ {1}) +
        φ ((B ∪ C) ×ˢ {0, 1}) + φ ((A ∪ B ∪ C ∪ D) ×ˢ univ) ≤
      φ ((A ∪ B ∪ C ∪ D) ×ˢ {0}) + φ (A ×ˢ univ) + φ ((A ∪ B ∪ C ∪ D) ×ˢ {1}) +
        φ ((B ∪ C) ×ˢ univ) + φ ((A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)) := by
  set M₇ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)
  set M₈ : Set (S₁ × Fin 3) := (A ×ˢ {0, 2}) ∪ (B ×ˢ {0, 1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)
  set M₉ : Set (S₁ × Fin 3) := (A ×ˢ univ) ∪ (B ×ˢ {0, 1}) ∪ (C ×ˢ {0}) ∪ (D ×ˢ univ)
  set M₁₀ : Set (S₁ × Fin 3) := (A ×ˢ univ) ∪ (B ×ˢ {0, 1}) ∪ (C ×ˢ {0, 1}) ∪ (D ×ˢ univ)
  have h6 := hineq.of_eq (Y₁ := (A ∪ B ∪ C ∪ D) ×ˢ {0}) (Y₂ := M₇) (Z := (C ∪ D) ×ˢ {0}) (U := M₈)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₇, M₈]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₇]); tauto)
  have h7 := hineq.of_eq (Y₁ := (A ∪ B ∪ C ∪ D) ×ˢ {1}) (Y₂ := M₉)
    (Z := (A ∪ B ∪ D) ×ˢ {1}) (U := M₁₀)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₉, M₁₀]); tauto)
    (by ext ⟨x, j⟩; (rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₉]); tauto)
  have h8 : φ (A ×ˢ {0, 2}) + φ M₉ ≤ φ (A ×ˢ univ) + φ M₈ :=
    hineq _ _ _ _
      (by ext ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₈, M₉] <;> tauto)
      (by rintro ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₈] <;> tauto)
      fun hdAB hdAC hdAD _ _ _ ↦ by
        ext ⟨x, j⟩
        have : x ∈ A → x ∉ B := fun h ↦ Set.disjoint_left.mp hdAB h
        have : x ∈ A → x ∉ C := fun h ↦ Set.disjoint_left.mp hdAC h
        have : x ∈ A → x ∉ D := fun h ↦ Set.disjoint_left.mp hdAD h
        rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₈] <;> tauto
  have h11 : φ ((B ∪ C) ×ˢ {0, 1}) + φ ((A ∪ B ∪ C ∪ D) ×ˢ univ) ≤
      φ ((B ∪ C) ×ˢ univ) + φ M₁₀ :=
    hineq _ _ _ _
      (by ext ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁₀] <;> tauto)
      (by rintro ⟨x, j⟩; rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁₀] <;> tauto)
      fun hdAB hdAC _ _ hdBD hdCD ↦ by
        ext ⟨x, j⟩
        have : x ∈ A → x ∉ B := fun h ↦ Set.disjoint_left.mp hdAB h
        have : x ∈ A → x ∉ C := fun h ↦ Set.disjoint_left.mp hdAC h
        have : x ∈ B → x ∉ D := fun h ↦ Set.disjoint_left.mp hdBD h
        have : x ∈ C → x ∉ D := fun h ↦ Set.disjoint_left.mp hdCD h
        rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [M₁₀] <;> tauto
  clear_value M₇ M₈ M₉ M₁₀; linarith

private lemma ingleton_quadruple_of_eleven {S₁ : Type*} {φ : Set (S₁ × Fin 3) → ℝ}
    {φ₁ : Set S₁ → ℝ} (htp : IsTensorProduct φ φ₁ u23Rank) (A B C D : Set S₁)
    (hineq : IngletonStep φ A B C D) :
    φ₁ A + φ₁ B + φ₁ (A ∪ B ∪ C) + φ₁ (A ∪ B ∪ D) + φ₁ (C ∪ D) ≤
      φ₁ (A ∪ B) + φ₁ (A ∪ C) + φ₁ (A ∪ D) + φ₁ (B ∪ C) + φ₁ (B ∪ D) := by
  rw [isTensorProduct_iff] at htp
  have hc₁ := ingleton_chain_abc hineq
  have hc₂ := ingleton_chain_d hineq
  have hc₃ := ingleton_chain_abcd hineq
  set M₃ : Set (S₁ × Fin 3) := (A ×ˢ {2}) ∪ (B ×ˢ {1}) ∪ (C ×ˢ {0})
  set M₇ : Set (S₁ × Fin 3) := M₃ ∪ (D ×ˢ univ)
  clear_value M₇ M₃
  simp only [htp, u23Rank_singleton, u23Rank_univ,
    u23Rank_pair (by decide : (0 : Fin 3) ≠ 2), u23Rank_pair (by decide : (1 : Fin 3) ≠ 2),
    u23Rank_pair (by decide : (0 : Fin 3) ≠ 1)] at hc₁ hc₂ hc₃
  linarith

/-- Disjoint Ingleton's inequality for any set function `φ₁` admitting a submodular tensor product
with the rank function `u23Rank` of `Matroid.unif 2 3`. -/
theorem satisfiesDisjointIngleton_of_submodular_tensorProduct_u23Rank {S₁ : Type*}
    {φ₁ : Set S₁ → ℝ}
    (h : ∃ φ : Set (S₁ × Fin 3) → ℝ, TauCeti.IsSubmodular φ ∧ IsTensorProduct φ φ₁ u23Rank) :
    SatisfiesDisjointIngleton φ₁ := by
  obtain ⟨φ, hsub, htp⟩ := h
  rw [TauCeti.isSubmodular_def] at hsub; rw [satisfiesDisjointIngleton_iff]
  intro A B C D hdAB hdAC hdAD hdBC hdBD hdCD
  refine ingleton_quadruple_of_eleven htp A B C D fun Y₁ Y₂ Z U hU _ hZeq ↦ ?_
  rw [← hU, ← hZeq hdAB hdAC hdAD hdBC hdBD hdCD, add_comm]
  exact hsub Y₁ Y₂

/-- Full Ingleton's inequality for any set function `φ₁` admitting a polymatroid tensor product
with the rank function `u23Rank` of `Matroid.unif 2 3`. -/
theorem satisfiesIngleton_of_polymatroid_tensorProduct_u23Rank {S₁ : Type*} {φ₁ : Set S₁ → ℝ}
    (h : ∃ φ : Set (S₁ × Fin 3) → ℝ, IsPolymatroidSetFn φ ∧ IsTensorProduct φ φ₁ u23Rank) :
    SatisfiesIngleton φ₁ := by
  obtain ⟨φ, hpoly, htp⟩ := h
  obtain ⟨-, hmono, hsub⟩ := isPolymatroidSetFn_iff.mp hpoly
  rw [TauCeti.isSubmodular_def] at hsub; rw [satisfiesIngleton_iff]
  intro A B C D
  refine ingleton_quadruple_of_eleven htp A B C D fun Y₁ Y₂ Z U hU hZsub _ ↦ ?_
  have hm := hmono hZsub; have hs := hsub Y₁ Y₂; rw [← hU]; linarith

end TensorIngleton

end Papers.arxiv_2411_02197
