module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v5),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2405_07979.ClusterDefs

/-!
# Completely Randomized Designs: Design Matrix and Pseudoinverse

Cluster-level inclusion moments, determinant and invertibility criterion, and closed-form
Moore–Penrose pseudoinverse and estimator formulas under completely randomized designs (`CRD(k)`)
at order `β = 1` (`a2_CRD.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07979.clusterSubsetsOneEquiv`, `integral_prod_treatInd_crdClusterMeasure`,
  `integral_prod_treatInd_crdClusterMeasure_eq_prod`, `crd_clusterDesignMatrix_apply` — `β = 1`
  index equivalence and `CRD(k)` design moments.
* `Papers.arxiv_2405_07979.det_clusterDesignMatrix_crd`, `isUnit_clusterDesignMatrix_crd_iff` —
  determinant and `#(clusterNbhd G C i) < #C.parts` invertibility criterion (`lem:crd_det`).
* `Papers.arxiv_2405_07979.crdClusterInvLt`, `crdClusterPinvEq`, `crdNullVec`,
  `pinv_clusterDesignMatrix_crd_of_lt`, `pinv_clusterDesignMatrix_crd_of_eq`,
  `clusterUnitEst_crd_of_lt`, `clusterUnitEst_crd_of_eq`, `clusterTteHat_crd_eq` — explicit
  inverse, pseudoinverse, and closed-form `CRD(k)` estimator (`lem:pi_crd_form`).

## Source correspondence & errata

* `a2_CRD.tex` (`arXiv:2405.07979v5`): `sec:crd`,
  `subsec:crd_pseudo`, `lem:crd_det`, `lem:pi_crd_form`. In `a2_CRD.tex:52-61` and `137`, `n`
  appears in place of `m = #C.parts`; see `CRDBias.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section CRDMoments

/-- Every singleton `{K}` for `K ∈ clusterNbhd G C i` belongs to `clusterSubsets G C 1 i`. -/
theorem singleton_mem_clusterSubsets_one {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {i : V} {K : Finset V}
    (hK : K ∈ clusterNbhd G C i) : ({K} : Finset (Finset V)) ∈ clusterSubsets G C 1 i :=
  mem_clusterSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hK, by simp⟩

private lemma singleton_clusterSubset_eq_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {i : V} (K₁ K₂ : clusterNbhd G C i) :
    (⟨{K₁.1}, singleton_mem_clusterSubsets_one K₁.2⟩ : clusterSubsets G C 1 i) =
      ⟨{K₂.1}, singleton_mem_clusterSubsets_one K₂.2⟩ ↔ K₁ = K₂ :=
  ⟨fun h ↦ Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h)), fun h ↦ h ▸ rfl⟩

/-- The `∅` coordinate of `wTilde G C β i w` equals `1`. -/
theorem wTilde_empty (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool) :
    wTilde G C β i w ⟨∅, empty_mem_clusterSubsets G C β i⟩ = 1 := by simp [wTilde_apply]

/-- A singleton `{K}` coordinate of `wTilde G C 1 i w` equals `treatInd (w K)`. -/
theorem wTilde_singleton_one (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) (w : C.parts → Bool)
    (K : clusterNbhd G C i) :
    wTilde G C 1 i w ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ =
      treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) := by
  rw [wTilde_apply, Finset.prod_eq_single ⟨K.1, Finset.mem_singleton_self K.1⟩]
  · exact fun x _ hx ↦ False.elim (hx (Subtype.ext (Finset.mem_singleton.mp x.2)))
  · exact fun h ↦ False.elim (h (Finset.mem_attach _ _))

/-- Canonical equivalence `Unit ⊕ clusterNbhd G C i ≃ clusterSubsets G C 1 i` decomposing
first-order cluster subsets into `∅` and singletons `{K}` for `K ∈ clusterNbhd G C i`. -/
noncomputable def clusterSubsetsOneEquiv (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    Unit ⊕ clusterNbhd G C i ≃ clusterSubsets G C 1 i where
  toFun | Sum.inl () => ⟨∅, empty_mem_clusterSubsets G C 1 i⟩
        | Sum.inr K => ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩
  invFun U := if h : U.1 = ∅ then Sum.inl () else
    let hne := Finset.nonempty_iff_ne_empty.mpr h
    Sum.inr ⟨hne.choose, (mem_clusterSubsets_iff.mp U.2).1 hne.choose_spec⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr K => by
      have hne : ({K.1} : Finset (Finset V)) ≠ ∅ := Finset.singleton_ne_empty K.1
      simp only [hne, ↓reduceDIte, Sum.inr.injEq]
      exact Subtype.ext (Finset.mem_singleton.mp (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)
  right_inv U := by
    by_cases h : U.1 = ∅
    · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
    · simp only [h, ↓reduceDIte]; have hne := Finset.nonempty_iff_ne_empty.mpr h
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (le_antisymm (mem_clusterSubsets_iff.mp U.2).2 (Finset.one_le_card.mpr hne))
      exact Subtype.ext (hy.trans (congrArg singleton
        (Finset.mem_singleton.mp (hy ▸ hne.choose_spec)).symm)).symm

/-- `clusterSubsetsOneEquiv` maps `Sum.inl u` to `∅`. -/
@[simp] theorem clusterSubsetsOneEquiv_inl (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) (u : Unit) :
    clusterSubsetsOneEquiv G C i (Sum.inl u) = ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ := by rfl

/-- `clusterSubsetsOneEquiv` maps `Sum.inr K` to `{K}`. -/
@[simp] theorem clusterSubsetsOneEquiv_inr (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) (K : clusterNbhd G C i) :
    clusterSubsetsOneEquiv G C i (Sum.inr K) =
      ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ := by rfl

/-- Cardinality `#(clusterSubsets G C 1 i) = #(clusterNbhd G C i) + 1`. -/
theorem card_clusterSubsets_one (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    #(clusterSubsets G C 1 i) = #(clusterNbhd G C i) + 1 := by
  have h := Fintype.card_congr (clusterSubsetsOneEquiv G C i)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] at h; omega

/-- Summation over `clusterSubsets G C 1 i` splits into `∅` plus singletons `{K}`. -/
theorem sum_clusterSubsets_one {α : Type*} [AddCommMonoid α] (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) (f : clusterSubsets G C 1 i → α) :
    ∑ U : clusterSubsets G C 1 i, f U = f ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ +
      ∑ K ∈ (clusterNbhd G C i).attach, f ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ := by
  rw [← (clusterSubsetsOneEquiv G C i).sum_comp, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]; rfl

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {M A : Finset α}
    (hA : A ⊆ M) (k : ℕ) :
    #((M.powersetCard k).filter fun S ↦ A ⊆ S) =
      if #A ≤ k then (#M - #A).choose (k - #A) else 0 := by
  split_ifs with hAk
  · have hbij : #((M.powersetCard k).filter fun S ↦ A ⊆ S) = #((M \ A).powersetCard (k - #A)) := by
      refine Finset.card_bij (fun S _ ↦ S \ A) ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hS.1.1 subset_rfl,
          by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1.2]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq; rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq]
      · intro T hT; rw [Finset.mem_powersetCard] at hT
        have hdisj : Disjoint T A := Disjoint.mono_left hT.1 Finset.sdiff_disjoint
        refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hA,
            by rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega⟩,
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun S hS hAS ↦ hAk ((Finset.mem_powersetCard.mp hS).2 ▸ Finset.card_le_card hAS)

private lemma choose_sub_div_choose_eq_prod {m k a : ℕ} (hk : k ≤ m) (ha : a ≤ m) :
    (if a ≤ k then (((m - a).choose (k - a) : ℕ) : ℝ) / ((m.choose k : ℕ) : ℝ) else 0) =
      ∏ l ∈ Finset.range a, ((k : ℝ) - l) / ((m : ℝ) - l) := by
  induction a with
  | zero => simp [div_self (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos hk)).ne']
  | succ a ih =>
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le ha)]
    have hma_pos : (0 : ℝ) < (m : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr ha)
    by_cases hak1 : a + 1 ≤ k
    · have hak : a ≤ k := Nat.le_of_succ_le hak1
      simp only [hak1, hak, ↓reduceIte]
      have hnat : (m - a) * (m - (a + 1)).choose (k - (a + 1)) =
          (m - a).choose (k - a) * (k - a) := by
        rw [show m - a = (m - (a + 1)) + 1 by omega, show k - a = (k - (a + 1)) + 1 by omega]
        exact Nat.add_one_mul_choose_eq _ _
      have hreal : (((m : ℝ) - a) * ((m - (a + 1)).choose (k - (a + 1)) : ℕ)) =
          (((m - a).choose (k - a) : ℕ) : ℝ) * ((k : ℝ) - a) := by
        rw [← Nat.cast_sub (Nat.le_of_succ_le ha), ← Nat.cast_mul, hnat, Nat.cast_mul,
          Nat.cast_sub hak]
      have hmc_ne : ((m.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
      field_simp [hma_pos.ne', hmc_ne]; linarith
    · simp only [hak1, ↓reduceIte]; by_cases hak : a ≤ k
      · obtain rfl : k = a := by omega
        simp
      · simp [hak]

/-- Joint cluster-inclusion moment under `crdClusterMeasure C k` in binomial-coefficient form. -/
theorem integral_prod_treatInd_crdClusterMeasure {C : Finpartition (Finset.univ : Finset V)}
    (k : ℕ) {A : Finset (Finset V)} (hA : A ⊆ C.parts) :
    ∫ w, (∏ K ∈ A.attach, treatInd (w ⟨K.1, hA K.2⟩)) ∂crdClusterMeasure C k = if #A ≤ k then
      (((#C.parts - #A).choose (k - #A) : ℕ) : ℝ) / (((#C.parts).choose k : ℕ) : ℝ) else 0 := by
  rw [integral_crdClusterMeasure]
  have hterm : ∀ S ∈ C.parts.powersetCard k,
      (∏ K ∈ A.attach, treatInd (subsetToClusterTreat C S ⟨K.1, hA K.2⟩)) =
        if A ⊆ S then 1 else 0 := fun S _ ↦ by
    by_cases hAS : A ⊆ S
    · simp only [hAS, ↓reduceIte]; exact Finset.prod_eq_one fun K _ ↦ by simp [hAS K.2]
    · simp only [hAS, ↓reduceIte]; obtain ⟨x, hxA, hxS⟩ := Finset.not_subset.mp hAS
      exact Finset.prod_eq_zero (Finset.mem_attach A ⟨x, hxA⟩) (by simp [hxS])
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, card_powersetCard_filter_subset hA k]
  split_ifs <;> ring

/-- Falling-factorial product form of the joint cluster-inclusion moment under
`crdClusterMeasure C k` (`k ≤ #C.parts`, `A ⊆ C.parts`). -/
theorem integral_prod_treatInd_crdClusterMeasure_eq_prod
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts)
    {A : Finset (Finset V)} (hA : A ⊆ C.parts) :
    ∫ w, (∏ K ∈ A.attach, treatInd (w ⟨K.1, hA K.2⟩)) ∂crdClusterMeasure C k =
      ∏ l ∈ Finset.range #A, ((k : ℝ) - l) / ((#C.parts : ℝ) - l) := by
  rw [integral_prod_treatInd_crdClusterMeasure k hA]
  exact choose_sub_div_choose_eq_prod hk (Finset.card_le_card hA)

private lemma wTilde_mul_wTilde_eq_prod_union (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool)
    (U W : clusterSubsets G C β i) :
    wTilde G C β i w U * wTilde G C β i w W = ∏ K ∈ (U.1 ∪ W.1).attach,
      treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd
        (Finset.union_subset (mem_clusterSubsets_iff.mp U.2).1
          (mem_clusterSubsets_iff.mp W.2).1 K.2)⟩) := by
  simp only [wTilde_apply]
  have hUW :=
    Finset.union_subset (mem_clusterSubsets_iff.mp U.2).1 (mem_clusterSubsets_iff.mp W.2).1
  by_cases hall : ∀ K (hK : K ∈ U.1 ∪ W.1), w ⟨K, subset_parts_of_mem_clusterNbhd (hUW hK)⟩ = true
  · rw [Finset.prod_eq_one fun K _ ↦ by simp [hall K.1 (Finset.mem_union_left _ K.2)],
      Finset.prod_eq_one fun K _ ↦ by simp [hall K.1 (Finset.mem_union_right _ K.2)],
      Finset.prod_eq_one fun K _ ↦ by simp [hall K.1 K.2], mul_one]
  · push Not at hall; obtain ⟨K₀, hK₀, hne⟩ := hall
    have hf : w ⟨K₀, subset_parts_of_mem_clusterNbhd (hUW hK₀)⟩ = false := Bool.eq_false_iff.mpr hne
    rw [Finset.prod_eq_zero (Finset.mem_attach _ ⟨K₀, hK₀⟩) (by simp [hf])]
    rcases Finset.mem_union.mp hK₀ with hKU | hKW
    · rw [Finset.prod_eq_zero (Finset.mem_attach _ ⟨K₀, hKU⟩) (by simp [hf]), zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_attach _ ⟨K₀, hKW⟩) (by simp [hf]), mul_zero]

/-- Entry `(U, W)` of `clusterDesignMatrix` under `crdClusterMeasure C k` (`k ≤ #C.parts`) equals
`∏_{l = 0}^{|U ∪ W| - 1} (k - l) / (m - l)`. -/
theorem clusterDesignMatrix_crd_eq_prod {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts)
    (β : ℕ) (i : V) (U W : clusterSubsets G C β i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) β i U W =
      ∏ l ∈ Finset.range #(U.1 ∪ W.1), ((k : ℝ) - l) / ((#C.parts : ℝ) - l) := by
  rw [clusterDesignMatrix_apply]
  have hsub : U.1 ∪ W.1 ⊆ C.parts := (Finset.union_subset (mem_clusterSubsets_iff.mp U.2).1
    (mem_clusterSubsets_iff.mp W.2).1).trans (clusterNbhd_subset_parts G C i)
  rw [show (fun w ↦ wTilde G C β i w U * wTilde G C β i w W) =
      fun w ↦ ∏ K ∈ (U.1 ∪ W.1).attach, treatInd (w ⟨K.1, hsub K.2⟩) from
    funext fun w ↦ wTilde_mul_wTilde_eq_prod_union G C β i w U W]
  exact integral_prod_treatInd_crdClusterMeasure_eq_prod hk hsub

/-- Entry `(∅, ∅)` of the `β = 1` CRD cluster design matrix is `1`. -/
theorem clusterDesignMatrix_crd_empty_empty {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
      ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ = 1 := by
  rw [clusterDesignMatrix_crd_eq_prod hk]; simp

/-- Entry `(∅, {K})` of the `β = 1` CRD cluster design matrix is `k / m`. -/
theorem clusterDesignMatrix_crd_empty_singleton {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    (K : clusterNbhd G C i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩
      ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ = (k : ℝ) / (#C.parts : ℝ) := by
  rw [clusterDesignMatrix_crd_eq_prod hk]; simp

/-- Entry `({K}, ∅)` of the `β = 1` CRD cluster design matrix is `k / m`. -/
theorem clusterDesignMatrix_crd_singleton_empty {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    (K : clusterNbhd G C i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
      ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ =
      (k : ℝ) / (#C.parts : ℝ) := by rw [clusterDesignMatrix_crd_eq_prod hk]; simp

/-- Diagonal entry `({K}, {K})` of the `β = 1` CRD cluster design matrix is `k / m`. -/
theorem clusterDesignMatrix_crd_singleton_self {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    (K : clusterNbhd G C i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
      ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩
      ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ =
      (k : ℝ) / (#C.parts : ℝ) := by rw [clusterDesignMatrix_crd_eq_prod hk]; simp

/-- Off-diagonal entry `({K₁}, {K₂})` (`K₁ ≠ K₂`) of the `β = 1` CRD cluster design matrix. -/
theorem clusterDesignMatrix_crd_singleton_ne {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    {K₁ K₂ : clusterNbhd G C i} (hK : K₁ ≠ K₂) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
      ⟨{K₁.1}, singleton_mem_clusterSubsets_one K₁.2⟩
      ⟨{K₂.1}, singleton_mem_clusterSubsets_one K₂.2⟩ =
        (k : ℝ) * ((k : ℝ) - 1) / ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1)) := by
  rw [clusterDesignMatrix_crd_eq_prod hk]
  have hcard : #(({K₁.1} : Finset (Finset V)) ∪ {K₂.1}) = 2 := by
    simpa [Finset.singleton_union] using Finset.card_pair (fun h ↦ hK (Subtype.ext h))
  rw [hcard, Finset.prod_range_succ, Finset.prod_range_one]; simp [div_mul_div_comm]

private lemma clusterDesignMatrix_crd_singleton_singleton {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    (K₁ K₂ : clusterNbhd G C i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
      ⟨{K₁.1}, singleton_mem_clusterSubsets_one K₁.2⟩
      ⟨{K₂.1}, singleton_mem_clusterSubsets_one K₂.2⟩ =
    if K₁ = K₂ then (k : ℝ) / (#C.parts : ℝ)
    else (k : ℝ) * ((k : ℝ) - 1) / ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1)) := by
  split_ifs with h
  · subst h; exact clusterDesignMatrix_crd_singleton_self hk i K₁
  · exact clusterDesignMatrix_crd_singleton_ne hk i h

/-- Complete entrywise characterization of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i`
for `k ≤ #C.parts`, including the two-cluster `3 × 3` matrix with `m = #C.parts`. -/
theorem crd_clusterDesignMatrix_apply {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts) (i : V)
    (U W : clusterSubsets G C 1 i) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i U W =
      if U.1 = ∅ ∧ W.1 = ∅ then 1
      else if U.1 = ∅ ∨ W.1 = ∅ ∨ U = W then (k : ℝ) / (#C.parts : ℝ)
      else (k : ℝ) * ((k : ℝ) - 1) / ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1)) := by
  obtain ⟨u₁ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    obtain ⟨u₂ | K₂, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective W
  · simp only [clusterSubsetsOneEquiv_inl, and_self, ↓reduceIte,
      clusterDesignMatrix_crd_empty_empty hk]
  · simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, Finset.singleton_ne_empty,
      and_false, true_or, ↓reduceIte, clusterDesignMatrix_crd_empty_singleton hk]
  · simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, Finset.singleton_ne_empty,
      false_and, true_or, or_true, ↓reduceIte, clusterDesignMatrix_crd_singleton_empty hk]
  · simp only [clusterSubsetsOneEquiv_inr, Finset.singleton_ne_empty, and_false, false_or,
      singleton_clusterSubset_eq_iff, ↓reduceIte, clusterDesignMatrix_crd_singleton_singleton hk]

end CRDMoments

section CRDDeterminant

/-- Determinant of the `β = 1` cluster design matrix under `crdClusterMeasure C k` (`k ≤ #C.parts`,
`2 ≤ #C.parts`): `det E[w̃_i w̃_iᵀ] = k^d (m - k)^d (m - d) / (m^(d + 1) (m - 1)^d)`. -/
theorem det_clusterDesignMatrix_crd {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk : k ≤ #C.parts)
    (hm : 2 ≤ #C.parts) (i : V) :
    let m : ℝ := #C.parts; let d : ℕ := #(clusterNbhd G C i)
    (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).det =
      (k : ℝ) ^ d * (m - k) ^ d * (m - d) / (m ^ (d + 1) * (m - 1) ^ d) := by
  intro m d; let e := clusterSubsetsOneEquiv G C i
  let B : Matrix Unit (clusterNbhd G C i) ℝ := Matrix.replicateRow Unit fun _ ↦ (k : ℝ) / m
  let C_col : Matrix (clusterNbhd G C i) Unit ℝ := Matrix.replicateCol Unit fun _ ↦ (k : ℝ) / m
  let D := (Matrix.reindex e.symm e.symm
    (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i)).toBlocks₂₂
  have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (show #C.parts ≠ 0 by omega)
  have hm1 : m - 1 ≠ 0 := by have := Nat.ofNat_le_cast (α := ℝ).mpr hm; linarith
  have hblocks : Matrix.reindex e.symm e.symm
      (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i) = Matrix.fromBlocks 1 B C_col D := by
    ext x y; rcases x with ⟨⟩ | K₁ <;> rcases y with ⟨⟩ | K₂
    · exact clusterDesignMatrix_crd_empty_empty hk i
    · exact clusterDesignMatrix_crd_empty_singleton hk i K₂
    · exact clusterDesignMatrix_crd_singleton_empty hk i K₁
    · rfl
  let a : ℝ := (k : ℝ) * (m - k) / (m * (m - 1))
  let M₀ : Matrix (clusterNbhd G C i) (clusterNbhd G C i) ℝ :=
    1 + Matrix.replicateCol Unit (fun _ ↦ -m⁻¹) * Matrix.replicateRow Unit (fun _ ↦ (1 : ℝ))
  have hschur : D - C_col * B = a • M₀ := by
    ext K₁ K₂
    simp only [D, B, C_col, M₀, a, Matrix.sub_apply, Matrix.toBlocks₂₂, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, e,
      clusterSubsetsOneEquiv_inr, clusterDesignMatrix_crd_singleton_singleton hk, Matrix.one_apply]
    dsimp only [m] at hm0 hm1 ⊢; split_ifs <;> · field_simp [hm0, hm1]; ring
  have hdetM₀ : M₀.det = (m - d) / m := by
    dsimp only [M₀]; rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]; dsimp only [d]; field_simp [hm0]; ring
  rw [← Matrix.det_reindex_self e.symm, hblocks, Matrix.det_fromBlocks_one₁₁, hschur,
    Matrix.det_smul, Fintype.card_coe, hdetM₀]
  dsimp only [a, d]; rw [div_pow, mul_pow, mul_pow]; field_simp [hm0, hm1]; ring

/-- For `0 < k` and `k < #C.parts`, `clusterDesignMatrix` is invertible iff `#(clusterNbhd G C i) <
#C.parts`. -/
theorem isUnit_clusterDesignMatrix_crd_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    (i : V) : IsUnit (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i) ↔
      #(clusterNbhd G C i) < #C.parts := by
  have hm : 2 ≤ #C.parts := by omega
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_clusterDesignMatrix_crd (le_of_lt hkm) hm i]
  let m : ℝ := #C.parts; let d : ℕ := #(clusterNbhd G C i)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : 0 < m - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hm1_pos : 0 < m - 1 := by have := Nat.ofNat_le_cast (α := ℝ).mpr hm; linarith
  rw [div_ne_zero_iff, and_iff_left (by positivity : m ^ (d + 1) * (m - 1) ^ d ≠ 0),
    mul_ne_zero_iff, and_iff_right (by positivity : (k : ℝ) ^ d * (m - k) ^ d ≠ 0), sub_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (card_clusterNbhd_le_parts G C i)
      fun hEq ↦ hne (congrArg Nat.cast hEq.symm),
    fun hlt hEq ↦ absurd (Nat.cast_injective hEq).symm hlt.ne⟩

/-- When `#(clusterNbhd G C i) = #C.parts` and `0 < k < #C.parts`, the CRD design matrix is
singular. -/
theorem not_isUnit_clusterDesignMatrix_crd_of_card_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    ¬ IsUnit (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i) := by
  rw [isUnit_clusterDesignMatrix_crd_iff hk0 hkm i, hd]; exact lt_irrefl _

end CRDDeterminant

section CRDPseudoinverse

private lemma sum_attach_ite_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (x₀ : s) (a b : ℝ) :
    (∑ x ∈ s.attach, if x = x₀ then a else b) = a + ((#s : ℝ) - 1) * b := by
  simp_rw [show ∀ x : s, (if x = x₀ then a else b) = (if x = x₀ then a - b else 0) + b from
    fun x ↦ by split_ifs <;> ring]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_attach, ↓reduceIte,
    Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring

private lemma sum_attach_ite_mul_ite {ι : Type*} [DecidableEq ι] (s : Finset ι) (x₁ x₂ : s)
    (a₁ b₁ a₂ b₂ : ℝ) :
    (∑ x ∈ s.attach, (if x = x₁ then a₁ else b₁) * (if x = x₂ then a₂ else b₂)) =
      (if x₁ = x₂ then (a₁ - b₁) * (a₂ - b₂) else 0) +
        (a₁ - b₁) * b₂ + b₁ * (a₂ - b₂) + (#s : ℝ) * (b₁ * b₂) := by
  simp_rw [show ∀ x : s, (if x = x₁ then a₁ else b₁) * (if x = x₂ then a₂ else b₂) =
    (if x = x₁ then if x = x₂ then (a₁ - b₁) * (a₂ - b₂) else 0 else 0) +
      (if x = x₁ then (a₁ - b₁) * b₂ else 0) + (if x = x₂ then b₁ * (a₂ - b₂) else 0) + b₁ * b₂
    from fun x ↦ by split_ifs <;> ring]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_attach, ↓reduceIte,
    Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-- Explicit inverse of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i` when
`#(clusterNbhd G C i) < #C.parts` (`0 < k < #C.parts`). -/
noncomputable def crdClusterInvLt (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    Matrix (clusterSubsets G C 1 i) (clusterSubsets G C 1 i) ℝ :=
  let m : ℝ := #C.parts; let d : ℝ := #(clusterNbhd G C i)
  Matrix.of fun U W ↦ m * (m - 1) / ((k : ℝ) * (m - k) * (m - d)) *
    if U.1 = ∅ then
      if W.1 = ∅ then (k : ℝ) * (m + d * ((k : ℝ) - 1) - k) / (m - 1) else -(k : ℝ)
    else if W.1 = ∅ then -(k : ℝ) else if U = W then m - (d - 1) else 1

/-- Definitional unfolding of `crdClusterInvLt`. -/
lemma crdClusterInvLt_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    crdClusterInvLt G C k i = let m : ℝ := #C.parts; let d : ℝ := #(clusterNbhd G C i)
      Matrix.of fun U W ↦ m * (m - 1) / ((k : ℝ) * (m - k) * (m - d)) *
        if U.1 = ∅ then
          if W.1 = ∅ then (k : ℝ) * (m + d * ((k : ℝ) - 1) - k) / (m - 1) else -(k : ℝ)
        else if W.1 = ∅ then -(k : ℝ) else if U = W then m - (d - 1) else 1 := by rfl

/-- Entry `(U, W)` of `crdClusterInvLt G C k i`. -/
@[simp] theorem crdClusterInvLt_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) (U W : clusterSubsets G C 1 i) :
    crdClusterInvLt G C k i U W = let m : ℝ := #C.parts; let d : ℝ := #(clusterNbhd G C i)
      m * (m - 1) / ((k : ℝ) * (m - k) * (m - d)) *
        if U.1 = ∅ then
          if W.1 = ∅ then (k : ℝ) * (m + d * ((k : ℝ) - 1) - k) / (m - 1) else -(k : ℝ)
        else if W.1 = ∅ then -(k : ℝ) else if U = W then m - (d - 1) else 1 := by rfl

/-- Right-inverse identity `clusterDesignMatrix * crdClusterInvLt = 1` when
`#(clusterNbhd G C i) < #C.parts` (`0 < k < #C.parts`). -/
theorem clusterDesignMatrix_crd_mul_crdClusterInvLt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i * crdClusterInvLt G C k i = 1 := by
  have hk : k ≤ #C.parts := le_of_lt hkm
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hmk_ne : (#C.parts : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkm)).ne'
  have hmd_ne : (#C.parts : ℝ) - #(clusterNbhd G C i) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne'
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  ext U W
  obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    obtain ⟨⟨⟩ | K₂, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective W <;>
    rw [Matrix.mul_apply, sum_clusterSubsets_one]
  · simp only [clusterSubsetsOneEquiv_inl, Matrix.one_apply_eq,
      clusterDesignMatrix_crd_empty_empty hk, clusterDesignMatrix_crd_empty_singleton hk,
      crdClusterInvLt_apply, Finset.singleton_ne_empty, ↓reduceIte, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul]; field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne, hm1_ne]; ring
  · have hne0 : (⟨∅, empty_mem_clusterSubsets G C 1 i⟩ : clusterSubsets G C 1 i) ≠
        ⟨{K₂.1}, singleton_mem_clusterSubsets_one K₂.2⟩ :=
      fun h ↦ Finset.singleton_ne_empty K₂.1 (congrArg Subtype.val h).symm
    simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, Matrix.one_apply, hne0,
      clusterDesignMatrix_crd_empty_empty hk, clusterDesignMatrix_crd_empty_singleton hk,
      crdClusterInvLt_apply, Finset.singleton_ne_empty, ↓reduceIte, singleton_clusterSubset_eq_iff,
      ← Finset.mul_sum, sum_attach_ite_eq]; field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne, hm1_ne]; ring
  · have hne0 : (⟨{K₁.1}, singleton_mem_clusterSubsets_one K₁.2⟩ : clusterSubsets G C 1 i) ≠
        ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ :=
      fun h ↦ Finset.singleton_ne_empty K₁.1 (congrArg Subtype.val h)
    simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, Matrix.one_apply, hne0,
      clusterDesignMatrix_crd_singleton_empty hk, clusterDesignMatrix_crd_singleton_singleton hk,
      crdClusterInvLt_apply, Finset.singleton_ne_empty, ↓reduceIte, ← Finset.sum_mul,
      eq_comm (a := K₁), sum_attach_ite_eq]; field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne, hm1_ne]; ring
  · simp only [clusterSubsetsOneEquiv_inr, clusterDesignMatrix_crd_singleton_empty hk,
      clusterDesignMatrix_crd_singleton_singleton hk, crdClusterInvLt_apply,
      Finset.singleton_ne_empty, ↓reduceIte, singleton_clusterSubset_eq_iff, Matrix.one_apply]
    simp_rw [mul_left_comm _ ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1) /
        ((k : ℝ) * ((#C.parts : ℝ) - k) * ((#C.parts : ℝ) - #(clusterNbhd G C i)))),
      ← Finset.mul_sum, eq_comm (a := K₁), sum_attach_ite_mul_ite]
    by_cases hK : K₁ = K₂
    · subst hK; simp only [↓reduceIte]; field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne, hm1_ne]; ring
    · simp only [hK, Ne.symm hK, ↓reduceIte]
      field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne, hm1_ne]; ring

/-- Nonsingular inverse of `clusterDesignMatrix` when `#(clusterNbhd G C i) < #C.parts`. -/
theorem inv_clusterDesignMatrix_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i)⁻¹ = crdClusterInvLt G C k i :=
  Matrix.inv_eq_right_inv (clusterDesignMatrix_crd_mul_crdClusterInvLt hk0 hkm hd)

/-- Moore–Penrose pseudoinverse of `clusterDesignMatrix` when `#(clusterNbhd G C i) < #C.parts`. -/
theorem pinv_clusterDesignMatrix_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).pinv = crdClusterInvLt G C k i := by
  rw [((isUnit_clusterDesignMatrix_crd_iff hk0 hkm i).mpr hd).pinv_eq_inv,
    inv_clusterDesignMatrix_crd_of_lt hk0 hkm hd]

/-- Closed form of `E[w̃_i w̃_iᵀ]† ψ_i` when `#(clusterNbhd G C i) < #C.parts`. -/
theorem pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) (U : clusterSubsets G C 1 i) :
    let m : ℝ := #C.parts; let d : ℝ := #(clusterNbhd G C i)
    ((clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).pinv *ᵥ psiVec G C 1 i) U =
      m * (m - 1) / ((k : ℝ) * (m - k) * (m - d)) * if U.1 = ∅ then -d * (k : ℝ) else m := by
  intro m d
  obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    rw [pinv_clusterDesignMatrix_crd_of_lt hk0 hkm hd, mulVec, dotProduct, sum_clusterSubsets_one]
  · simp only [clusterSubsetsOneEquiv_inl, crdClusterInvLt_apply, psiVec_apply, ↓reduceIte,
      mul_zero, zero_add, Finset.singleton_ne_empty, mul_one, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul]; dsimp only [m, d]; ring
  · simp only [clusterSubsetsOneEquiv_inr, crdClusterInvLt_apply, psiVec_apply,
      Finset.singleton_ne_empty, ↓reduceIte, mul_zero, zero_add, mul_one,
      singleton_clusterSubset_eq_iff, ← Finset.mul_sum, eq_comm (a := K₁), sum_attach_ite_eq]
    dsimp only [m, d]; ring

/-- Unit estimator `clusterUnitEst` under `crdClusterMeasure C k` when `#(clusterNbhd G C i) <
#C.parts` (`0 < k < #C.parts`). -/
theorem clusterUnitEst_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {i : V} (hd : #(clusterNbhd G C i) < #C.parts)
    (w : C.parts → Bool) :
    let m : ℝ := #C.parts; let d : ℝ := #(clusterNbhd G C i)
    clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w = Y i (clusterToUnit C w) *
      (m ^ 2 * (m - 1) / ((k : ℝ) * (m - k) * (m - d)) * ∑ K ∈ (clusterNbhd G C i).attach,
        (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) - (k : ℝ) / m)) := by
  intro m d
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hmk_ne : m - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkm)).ne'
  have hmd_ne : m - d ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne'
  have hm_ne : m ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  rw [clusterUnitEst_def]; congr 1; rw [dotProduct, sum_clusterSubsets_one]
  simp_rw [pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_lt hk0 hkm hd]
  simp only [Finset.singleton_ne_empty, ↓reduceIte, wTilde_empty, mul_one, wTilde_singleton_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← Finset.mul_sum]
  dsimp only [m, d] at *; field_simp [hk_ne, hmk_ne, hmd_ne, hm_ne]; ring

/-- Explicit Moore–Penrose pseudoinverse of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i`
when `#(clusterNbhd G C i) = #C.parts` (`0 < k < #C.parts`). -/
noncomputable def crdClusterPinvEq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    Matrix (clusterSubsets G C 1 i) (clusterSubsets G C 1 i) ℝ :=
  let m : ℝ := #C.parts; let kf : ℝ := k
  let starVal : ℝ := (m - 2) * kf ^ 4 + kf ^ 3 + 2 * (m - 1) ^ 2 * kf ^ 2 + m * (m - 1) ^ 2
  let diamVal : ℝ := -kf ^ 4 + kf ^ 3 - 2 * (m - 1) * kf ^ 2 - m * (m - 1)
  Matrix.of fun U W ↦ m / (kf * (m - kf) * (kf ^ 2 + m) ^ 2) *
    if U.1 = ∅ then if W.1 = ∅ then m * kf * (m - kf) else kf ^ 2 * (m - kf)
    else if W.1 = ∅ then kf ^ 2 * (m - kf) else if U = W then starVal else diamVal

/-- Definitional unfolding of `crdClusterPinvEq`. -/
lemma crdClusterPinvEq_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    crdClusterPinvEq G C k i = let m : ℝ := #C.parts; let kf : ℝ := k
      let starVal : ℝ := (m - 2) * kf ^ 4 + kf ^ 3 + 2 * (m - 1) ^ 2 * kf ^ 2 + m * (m - 1) ^ 2
      let diamVal : ℝ := -kf ^ 4 + kf ^ 3 - 2 * (m - 1) * kf ^ 2 - m * (m - 1)
      Matrix.of fun U W ↦ m / (kf * (m - kf) * (kf ^ 2 + m) ^ 2) *
        if U.1 = ∅ then if W.1 = ∅ then m * kf * (m - kf) else kf ^ 2 * (m - kf)
        else if W.1 = ∅ then kf ^ 2 * (m - kf) else if U = W then starVal else diamVal := by rfl

/-- Entry `(U, W)` of `crdClusterPinvEq G C k i`. -/
@[simp] theorem crdClusterPinvEq_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) (U W : clusterSubsets G C 1 i) :
    crdClusterPinvEq G C k i U W = let m : ℝ := #C.parts; let kf : ℝ := k
      let starVal : ℝ := (m - 2) * kf ^ 4 + kf ^ 3 + 2 * (m - 1) ^ 2 * kf ^ 2 + m * (m - 1) ^ 2
      let diamVal : ℝ := -kf ^ 4 + kf ^ 3 - 2 * (m - 1) * kf ^ 2 - m * (m - 1)
      m / (kf * (m - kf) * (kf ^ 2 + m) ^ 2) *
        if U.1 = ∅ then if W.1 = ∅ then m * kf * (m - kf) else kf ^ 2 * (m - kf)
        else if W.1 = ∅ then kf ^ 2 * (m - kf) else if U = W then starVal else diamVal := by rfl

/-- Null-space vector `[k, -1, ..., -1]ᵀ` of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i`
when `#(clusterNbhd G C i) = #C.parts`. -/
def crdNullVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    clusterSubsets G C 1 i → ℝ := fun U ↦ if U.1 = ∅ then (k : ℝ) else -1

/-- Definitional unfolding of `crdNullVec`. -/
lemma crdNullVec_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    crdNullVec G C k i = fun U ↦ if U.1 = ∅ then (k : ℝ) else -1 := by rfl

/-- Coordinate `U` of `crdNullVec G C k i`. -/
@[simp] theorem crdNullVec_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) (U : clusterSubsets G C 1 i) :
    crdNullVec G C k i U = if U.1 = ∅ then (k : ℝ) else -1 := by rfl

/-- `crdClusterPinvEq G C k i` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_crdClusterPinvEq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) (i : V) :
    (crdClusterPinvEq G C k i).IsHermitian := by
  ext U W; simp only [conjTranspose_apply, star_trivial, crdClusterPinvEq_apply]
  by_cases hU : U.1 = ∅ <;> by_cases hW : W.1 = ∅ <;> simp [hU, hW, eq_comm]

/-- When `#(clusterNbhd G C i) = #C.parts` and `0 < k < #C.parts`, `crdNullVec G C k i` lies in the
kernel of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i`. -/
theorem clusterDesignMatrix_crd_mulVec_crdNullVec {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    clusterDesignMatrix G C (crdClusterMeasure C k) 1 i *ᵥ crdNullVec G C k i = 0 := by
  have hk : k ≤ #C.parts := le_of_lt hkm
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  ext U; obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    rw [Pi.zero_apply, mulVec, dotProduct, sum_clusterSubsets_one]
  · simp only [clusterSubsetsOneEquiv_inl, clusterDesignMatrix_crd_empty_empty hk,
      clusterDesignMatrix_crd_empty_singleton hk, crdNullVec_apply, ↓reduceIte,
      Finset.singleton_ne_empty, Finset.sum_const, Finset.card_attach, hd, nsmul_eq_mul]
    field_simp [hm_ne]; ring
  · simp only [clusterSubsetsOneEquiv_inr, clusterDesignMatrix_crd_singleton_empty hk,
      clusterDesignMatrix_crd_singleton_singleton hk, crdNullVec_apply, ↓reduceIte,
      Finset.singleton_ne_empty, ← Finset.sum_mul, eq_comm (a := K₁), sum_attach_ite_eq, hd]
    field_simp [hm_ne, hm1_ne]; ring

private lemma crdClusterPinvEq_mulVec_crdNullVec {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} {i : V}
    (hd : #(clusterNbhd G C i) = #C.parts) :
    crdClusterPinvEq G C k i *ᵥ crdNullVec G C k i = 0 := by
  ext U; obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    rw [Pi.zero_apply, mulVec, dotProduct, sum_clusterSubsets_one]
  · simp only [clusterSubsetsOneEquiv_inl, crdClusterPinvEq_apply, crdNullVec_apply, ↓reduceIte,
      Finset.singleton_ne_empty, Finset.sum_const, Finset.card_attach, hd, nsmul_eq_mul]; ring
  · simp only [clusterSubsetsOneEquiv_inr, crdClusterPinvEq_apply, crdNullVec_apply,
      Finset.singleton_ne_empty, ↓reduceIte, singleton_clusterSubset_eq_iff, ← Finset.sum_mul,
      ← Finset.mul_sum, eq_comm (a := K₁), sum_attach_ite_eq, hd]; ring

/-- Orthogonal projection identity `crdClusterPinvEq * clusterDesignMatrix = I - (k^2 + m)⁻¹ u uᵀ`
onto the orthogonal complement of `crdNullVec G C k i` when `#(clusterNbhd G C i) = #C.parts`. -/
theorem crdClusterPinvEq_mul_clusterDesignMatrix {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    crdClusterPinvEq G C k i * clusterDesignMatrix G C (crdClusterMeasure C k) 1 i =
      1 - ((k : ℝ) ^ 2 + (#C.parts : ℝ))⁻¹ •
        vecMulVec (crdNullVec G C k i) (crdNullVec G C k i) := by
  have hk : k ≤ #C.parts := le_of_lt hkm
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hmk_ne : (#C.parts : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkm)).ne'
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hm_ne : (#C.parts : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  have hkm2_ne : (k : ℝ) ^ 2 + (#C.parts : ℝ) ≠ 0 := by positivity
  ext U W
  obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    obtain ⟨⟨⟩ | K₂, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective W <;>
    rw [Matrix.mul_apply, sum_clusterSubsets_one, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
  · simp only [clusterSubsetsOneEquiv_inl, crdClusterPinvEq_apply,
      clusterDesignMatrix_crd_empty_empty hk, clusterDesignMatrix_crd_singleton_empty hk,
      Finset.singleton_ne_empty, ↓reduceIte, Finset.sum_const, Finset.card_attach, hd,
      nsmul_eq_mul, Matrix.one_apply_eq, crdNullVec_apply]
    field_simp [hk_ne, hmk_ne, hm_ne, hkm2_ne]; ring
  · have hne0 : (⟨∅, empty_mem_clusterSubsets G C 1 i⟩ : clusterSubsets G C 1 i) ≠
        ⟨{K₂.1}, singleton_mem_clusterSubsets_one K₂.2⟩ :=
      fun h ↦ Finset.singleton_ne_empty K₂.1 (congrArg Subtype.val h).symm
    simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, crdClusterPinvEq_apply,
      clusterDesignMatrix_crd_empty_singleton hk, clusterDesignMatrix_crd_singleton_singleton hk,
      Finset.singleton_ne_empty, ↓reduceIte, Matrix.one_apply, hne0, crdNullVec_apply,
      ← Finset.mul_sum, sum_attach_ite_eq, hd]
    field_simp [hk_ne, hmk_ne, hm_ne, hm1_ne, hkm2_ne]; ring
  · have hne0 : (⟨{K₁.1}, singleton_mem_clusterSubsets_one K₁.2⟩ : clusterSubsets G C 1 i) ≠
        ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ :=
      fun h ↦ Finset.singleton_ne_empty K₁.1 (congrArg Subtype.val h)
    simp only [clusterSubsetsOneEquiv_inl, clusterSubsetsOneEquiv_inr, crdClusterPinvEq_apply,
      clusterDesignMatrix_crd_empty_empty hk, clusterDesignMatrix_crd_singleton_empty hk,
      Finset.singleton_ne_empty, ↓reduceIte, Matrix.one_apply, hne0, crdNullVec_apply,
      singleton_clusterSubset_eq_iff, ← Finset.sum_mul, ← Finset.mul_sum, eq_comm (a := K₁),
      sum_attach_ite_eq, hd]; field_simp [hk_ne, hmk_ne, hm_ne, hkm2_ne]; ring
  · simp only [clusterSubsetsOneEquiv_inr, crdClusterPinvEq_apply,
      clusterDesignMatrix_crd_empty_singleton hk, clusterDesignMatrix_crd_singleton_singleton hk,
      Finset.singleton_ne_empty, ↓reduceIte, crdNullVec_apply, singleton_clusterSubset_eq_iff,
      Matrix.one_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum, eq_comm (a := K₁), sum_attach_ite_mul_ite, hd]
    by_cases hK : K₁ = K₂
    · subst hK; simp only [↓reduceIte]; field_simp [hk_ne, hmk_ne, hm_ne, hm1_ne, hkm2_ne]; ring
    · simp only [hK, Ne.symm hK, ↓reduceIte]
      field_simp [hk_ne, hmk_ne, hm_ne, hm1_ne, hkm2_ne]; ring

private lemma mul_vecMulVec_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (h : M *ᵥ u = 0) : M * vecMulVec u u = 0 := by
  ext x y; simp only [Matrix.mul_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul,
    Matrix.zero_apply]; change (M *ᵥ u) x * u y = 0; rw [h, Pi.zero_apply, zero_mul]

/-- Moore–Penrose pseudoinverse of `clusterDesignMatrix` when `#(clusterNbhd G C i) = #C.parts`. -/
theorem pinv_clusterDesignMatrix_crd_of_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    (clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).pinv = crdClusterPinvEq G C k i := by
  let W_mat := clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
  let G_mat := crdClusterPinvEq G C k i; let u := crdNullVec G C k i
  let P := (1 : Matrix (clusterSubsets G C 1 i) (clusterSubsets G C 1 i) ℝ) -
    ((k : ℝ) ^ 2 + (#C.parts : ℝ))⁻¹ • vecMulVec u u
  have hW : W_mat.IsHermitian := isHermitian_clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
  have hG : G_mat.IsHermitian := isHermitian_crdClusterPinvEq G C k i
  have hU : (vecMulVec u u).IsHermitian := by
    ext x y; simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hP : P.IsHermitian := by
    ext x y; simp [P, conjTranspose_apply, Matrix.one_apply, vecMulVec_apply, mul_comm, eq_comm]
  have hGW : G_mat * W_mat = P := crdClusterPinvEq_mul_clusterDesignMatrix hk0 hkm hd
  have hWG : W_mat * G_mat = P := by rw [← hW.eq, ← hG.eq, ← conjTranspose_mul, hGW, hP.eq]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
    ⟨?_, ?_, hWG ▸ hP, hGW ▸ hP⟩)
  · rw [Matrix.mul_assoc, hGW, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      mul_vecMulVec_eq_zero (clusterDesignMatrix_crd_mulVec_crdNullVec hk0 hkm hd),
      smul_zero, sub_zero]
  · have hUG : vecMulVec u u * G_mat = 0 := by
      rw [← hU.eq, ← hG.eq, ← conjTranspose_mul,
        mul_vecMulVec_eq_zero (crdClusterPinvEq_mulVec_crdNullVec hd), conjTranspose_zero]
    rw [hGW, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hUG, smul_zero, sub_zero]

/-- Closed form of `E[w̃_i w̃_iᵀ]† ψ_i` when `#(clusterNbhd G C i) = #C.parts`. -/
theorem pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) (U : clusterSubsets G C 1 i) :
    let m : ℝ := #C.parts
    ((clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).pinv *ᵥ psiVec G C 1 i) U =
      m * (k : ℝ) / ((k : ℝ) ^ 2 + m) ^ 2 * if U.1 = ∅ then m else k := by
  intro m
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hmk_ne : (#C.parts : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkm)).ne'
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hkm2_ne : (k : ℝ) ^ 2 + (#C.parts : ℝ) ≠ 0 := by positivity
  obtain ⟨⟨⟩ | K₁, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U <;>
    rw [pinv_clusterDesignMatrix_crd_of_eq hk0 hkm hd, mulVec, dotProduct, sum_clusterSubsets_one]
  · simp only [clusterSubsetsOneEquiv_inl, crdClusterPinvEq_apply, psiVec_apply, ↓reduceIte,
      mul_zero, zero_add, Finset.singleton_ne_empty, mul_one, Finset.sum_const,
      Finset.card_attach, hd, nsmul_eq_mul]; dsimp only [m]; field_simp [hk_ne, hmk_ne, hkm2_ne]
  · simp only [clusterSubsetsOneEquiv_inr, crdClusterPinvEq_apply, psiVec_apply,
      Finset.singleton_ne_empty, ↓reduceIte, mul_zero, zero_add, mul_one,
      singleton_clusterSubset_eq_iff, ← Finset.mul_sum, eq_comm (a := K₁), sum_attach_ite_eq, hd]
    dsimp only [m]; field_simp [hk_ne, hmk_ne, hkm2_ne]; ring

/-- Unit estimator `clusterUnitEst` under `crdClusterMeasure C k` when `#(clusterNbhd G C i) =
#C.parts` (`0 < k < #C.parts`). -/
theorem clusterUnitEst_crd_of_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {i : V} (hd : #(clusterNbhd G C i) = #C.parts)
    (w : C.parts → Bool) :
    let m : ℝ := #C.parts
    clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w = Y i (clusterToUnit C w) *
      (m * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + m) ^ 2 * ∑ K ∈ (clusterNbhd G C i).attach,
        (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) + (k : ℝ)⁻¹)) := by
  intro m; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  rw [clusterUnitEst_def]; congr 1; rw [dotProduct, sum_clusterSubsets_one]
  simp_rw [pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_eq hk0 hkm hd]
  simp only [Finset.singleton_ne_empty, ↓reduceIte, wTilde_empty, mul_one, wTilde_singleton_one,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, hd, nsmul_eq_mul,
    ← Finset.mul_sum]; dsimp only [m]; field_simp [hk_ne]; ring

/-- Closed-form `β = 1` pseudoinverse estimator `clusterTteHat` under `crdClusterMeasure C k`
(`0 < k < #C.parts`), with `m - #(clusterNbhd G C i)` in the invertible-regime denominator. -/
theorem clusterTteHat_crd_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (w : C.parts → Bool) :
    let m : ℝ := #C.parts
    clusterTteHat G C Y (crdClusterMeasure C k) 1 w =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i (clusterToUnit C w) *
        if #(clusterNbhd G C i) < #C.parts then m ^ 2 * (m - 1) /
          ((k : ℝ) * (m - k) * (m - #(clusterNbhd G C i))) * ∑ K ∈ (clusterNbhd G C i).attach,
            (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) - (k : ℝ) / m)
        else m * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + m) ^ 2 * ∑ K ∈ (clusterNbhd G C i).attach,
          (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) + (k : ℝ)⁻¹) := by
  intro m; rw [clusterTteHat_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hd : #(clusterNbhd G C i) < #C.parts
  · simp only [hd, ↓reduceIte]; exact clusterUnitEst_crd_of_lt Y hk0 hkm hd w
  · simp only [hd, ↓reduceIte]; exact clusterUnitEst_crd_of_eq Y hk0 hkm
      (le_antisymm (card_clusterNbhd_le_parts G C i) (Nat.le_of_not_lt hd)) w

end CRDPseudoinverse

end Papers.arxiv_2405_07979
