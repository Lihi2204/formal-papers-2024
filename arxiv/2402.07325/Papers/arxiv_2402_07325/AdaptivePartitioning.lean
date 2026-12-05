module

/- Source paper attribution (adapted work):
Title: Adaptive Voronoi-based Column Selection Methods for Interpretable
Dimensionality Reduction
Authors: Maria Emelianenko, Guy B. Oldaker IV
Source: arXiv:2402.07325 (publication date 2024-02-11), https://arxiv.org/abs/2402.07325
Copyright: Copyright (c) 2024 Maria Emelianenko, Guy B. Oldaker IV
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_07325.Partitioning

import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Adaptive Voronoi Subspace Clustering (`adaptCVOD` and `adaptVQPCA`)

Formalization of Section 4 of Emelianenko and Oldaker IV, *Adaptive Voronoi-based Column
Selection Methods for Interpretable Dimensionality Reduction* (`arXiv:2402.07325`, 2024-02-11),
developing the adaptive centroid-update routine `UpdateCentroidsAdapt`, global
Eckart–Young optimality of the resulting block-diagonal projector over all matrices of rank at most
`r`, cluster rank bounds, and monotone energy descent and finite stopping of `adaptCVOD` and
`adaptVQPCA`.

## Main declarations

* `Papers.arxiv_2402_07325.clusterSingularOrderEquiv`: deterministic global sorting equivalence
  `Fin (k * m) ≃ Fin k × Fin m` ordering singular values nonincreasingly with lexicographic
  tie-breaking.
* `adaptClusterRanks`, `adaptCentroids`: adaptive block ranks and
  centroids produced by `UpdateCentroidsAdapt`.
* `sum_adaptClusterRanks`, `adaptClusterRanks_le_rank_of_le`,
  `rank_le_sum_rank_clusterMatrix`, `rank_adaptCentroids_blockDiagonal`:
  exact rank accounting and subadditivity bounds across cluster blocks.
* `Papers.arxiv_2402_07325.adaptCentroids_global_optimal`: global Eckart–Young optimality of
  `diag(Uᵢ Uᵢᵀ)` over all matrices `Ψ` of rank at most `r`.
* `Papers.arxiv_2402_07325.adaptCvodStep`, `Papers.arxiv_2402_07325.cvodEnergy_adaptCvodStep_le`,
  `adaptCvodIter`, `exists_adaptCvod_delta_le`: monotone descent and
  guaranteed stopping for `adaptCVOD`.
* `Papers.arxiv_2402_07325.adaptVqpcaStep`, `Papers.arxiv_2402_07325.vqpcaEnergy_adaptVqpcaStep_le`,
  `adaptVqpcaIter`, `exists_adaptVqpca_delta_le`: monotone descent and
  guaranteed stopping for `adaptVQPCA`.

## Source correspondence

* Section 4.1 (`adaptCVOD`, lines 341–397): `Papers.arxiv_2402_07325.adaptCvodStep`,
  `sum_adaptCvodStep_ranks_le`, `cvodEnergy_adaptCvodStep_le`,
  `Papers.arxiv_2402_07325.adaptCvodIter`, `Papers.arxiv_2402_07325.exists_adaptCvod_delta_le`.
* Section 4.2 (`adaptVQPCA`, lines 400–416) & `UpdateCentroidsAdapt` (lines 419–453):
  `Papers.arxiv_2402_07325.clusterSingularOrderEquiv`, `Papers.arxiv_2402_07325.adaptClusterRanks`,
  `sum_adaptClusterRanks`, `adaptClusterRanks_le_rank_of_le`,
  `rank_le_sum_rank_clusterMatrix`, `adaptCentroids`,
  `rank_adaptCentroids_blockDiagonal`, `adaptCentroids_global_optimal`,
  `Papers.arxiv_2402_07325.adaptVqpcaStep`, `Papers.arxiv_2402_07325.sum_adaptVqpcaStep_ranks_le`,
  `Papers.arxiv_2402_07325.vqpcaEnergy_adaptVqpcaStep_le`, `Papers.arxiv_2402_07325.adaptVqpcaIter`,
  `Papers.arxiv_2402_07325.exists_adaptVqpca_delta_le`.

## Formalization notes

Deterministic tie-breaking of `UpdateCentroidsAdapt` (lines 438–448) is documented in `README.md`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2402_07325

section AdaptiveCentroids

/-- Lexicographic sort key `(OrderDual (s p.1 p.2), (p.1, p.2))` for ordering singular values
nonincreasingly with deterministic tie-breaking. -/
def singularKey {k m : ℕ} (s : Fin k → Fin m → ℝ) (p : Fin k × Fin m) :
    OrderDual ℝ ×ₗ Fin k ×ₗ Fin m :=
  toLex (OrderDual.toDual (s p.1 p.2), toLex (p.1, p.2))

/-- Definitional formula for `Papers.arxiv_2402_07325.singularKey`. -/
theorem singularKey_def {k m : ℕ} (s : Fin k → Fin m → ℝ) (p : Fin k × Fin m) :
    singularKey s p = toLex (OrderDual.toDual (s p.1 p.2), toLex (p.1, p.2)) := rfl

/-- `singularKey s` is injective on `Fin k × Fin m`. -/
lemma singularKey_injective {k m : ℕ} (s : Fin k → Fin m → ℝ) :
    Function.Injective (singularKey s) := by
  intro p q hpq
  have hpq' := Prod.ext_iff.mp (congrArg ofLex hpq)
  have hpq'' := Prod.ext_iff.mp (congrArg ofLex hpq'.2)
  exact Prod.ext hpq''.1 hpq''.2

/-- Order isomorphism between `Fin (k * m)` and the sorted image of `singularKey s`. -/
noncomputable def singularOrderIso {k m : ℕ} (s : Fin k → Fin m → ℝ) :
    Fin (k * m) ≃o ↥(Finset.univ.image (singularKey s)) :=
  (Finset.univ.image (singularKey s)).orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ (singularKey_injective s), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])

/-- Deterministic global ordering `Fin (k * m) ≃ Fin k × Fin m` sorting singular values in
nonincreasing order and breaking ties lexicographically by cluster and index. -/
noncomputable def clusterSingularOrderEquiv {k m : ℕ} (s : Fin k → Fin m → ℝ) :
    Fin (k * m) ≃ Fin k × Fin m where
  toFun t := (Finset.mem_image.mp ((singularOrderIso s t).2)).choose
  invFun p :=
    (singularOrderIso s).symm
      ⟨singularKey s p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  left_inv t := by
    apply (singularOrderIso s).injective
    dsimp only
    rw [OrderIso.apply_symm_apply]
    ext1
    exact (Finset.mem_image.mp ((singularOrderIso s t).2)).choose_spec.2
  right_inv p := by
    apply singularKey_injective s
    dsimp only
    rw [OrderIso.apply_symm_apply]
    exact (Finset.mem_image.mp
      (Finset.mem_image_of_mem (singularKey s) (Finset.mem_univ p))).choose_spec.2

/-- Evaluation of `(clusterSingularOrderEquiv s).symm` via `singularOrderIso`. -/
theorem clusterSingularOrderEquiv_symm_apply {k m : ℕ} (s : Fin k → Fin m → ℝ)
    (p : Fin k × Fin m) :
    (clusterSingularOrderEquiv s).symm p =
      (singularOrderIso s).symm
        ⟨singularKey s p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ := rfl

private lemma clusterSingularOrderEquiv_antitone {k m : ℕ} (s : Fin k → Fin m → ℝ) :
    Antitone (fun t : Fin (k * m) ↦
      s (clusterSingularOrderEquiv s t).1 (clusterSingularOrderEquiv s t).2) := by
  intro a b hab
  have hle : ((singularOrderIso s a).1) ≤ ((singularOrderIso s b).1) :=
    (singularOrderIso s).monotone hab
  have ha_spec := (Finset.mem_image.mp ((singularOrderIso s a).2)).choose_spec.2
  have hb_spec := (Finset.mem_image.mp ((singularOrderIso s b).2)).choose_spec.2
  have ha_eq : singularKey s (clusterSingularOrderEquiv s a) = (singularOrderIso s a).1 := ha_spec
  have hb_eq : singularKey s (clusterSingularOrderEquiv s b) = (singularOrderIso s b).1 := hb_spec
  rw [← ha_eq, ← hb_eq] at hle
  rw [singularKey, singularKey, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt (OrderDual.ofDual_lt_ofDual.mp hlt)
  · exact le_of_eq (OrderDual.ofDual_inj.mp heq).symm

private lemma clusterSingularOrderEquiv_symm_strictMono_second {k m : ℕ} {s : Fin k → Fin m → ℝ}
    (hs : ∀ i, Antitone (s i)) (i : Fin k) :
    StrictMono (fun j : Fin m ↦ (clusterSingularOrderEquiv s).symm (i, j)) := by
  intro a b hab
  change (singularOrderIso s).symm ⟨singularKey s (i, a), _⟩ <
      (singularOrderIso s).symm ⟨singularKey s (i, b), _⟩
  refine (singularOrderIso s).symm.strictMono (Subtype.mk_lt_mk.mpr ?_)
  rw [singularKey, singularKey, Prod.Lex.toLex_lt_toLex]
  rcases (hs i (le_of_lt hab)).eq_or_lt with heq | hlt
  · refine Or.inr ⟨congrArg OrderDual.toDual heq.symm, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, hab⟩
  · exact Or.inl (OrderDual.toDual_lt_toDual.mpr hlt)

/-- Adaptive block ranks `dᵢ ≤ m` assigned by `UpdateCentroidsAdapt` to each cluster `i`
by taking the globally largest `min r (k * m)` singular values across all blocks `{Yᵢ}`. -/
noncomputable def adaptClusterRanks {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) : ℕ :=
  let s : Fin k → Fin m → ℝ := fun i j ↦
    let : DecidableEq (Col i) := Classical.decEq (Col i)
    (Matrix.toEuclideanLin (Y i)).singularValues j
  let π := clusterSingularOrderEquiv s
  (Finset.univ.filter fun j : Fin m ↦ (π.symm (i, j) : ℕ) < r).card

/-- Definitional formula for `Papers.arxiv_2402_07325.adaptClusterRanks`. -/
theorem adaptClusterRanks_def {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) :
    adaptClusterRanks Y r i =
      let s : Fin k → Fin m → ℝ := fun i j ↦
        let : DecidableEq (Col i) := Classical.decEq (Col i)
        (Matrix.toEuclideanLin (Y i)).singularValues j
      let π := clusterSingularOrderEquiv s
      (Finset.univ.filter fun j : Fin m ↦ (π.symm (i, j) : ℕ) < r).card := rfl

/-- Each adaptive cluster rank is at most the ambient dimension `m`. -/
theorem adaptClusterRanks_le {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) :
    adaptClusterRanks Y r i ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- The adaptive cluster ranks sum to `min r (k * m)` (`= r` whenever `r ≤ k * m`). -/
theorem sum_adaptClusterRanks {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) :
    ∑ i : Fin k, adaptClusterRanks Y r i = min r (k * m) := by
  classical
  let s : Fin k → Fin m → ℝ := fun i j ↦
    let : DecidableEq (Col i) := Classical.decEq (Col i)
    (Matrix.toEuclideanLin (Y i)).singularValues j
  let π := clusterSingularOrderEquiv s
  have h1 : (∑ i : Fin k, adaptClusterRanks Y r i) =
      (Finset.univ.filter fun p : Fin k × Fin m ↦ (π.symm p : ℕ) < r).card := by
    simp only [adaptClusterRanks, Finset.card_filter, Fintype.sum_prod_type]
    rfl
  have h2 : (Finset.univ.filter fun p : Fin k × Fin m ↦ (π.symm p : ℕ) < r).card =
      (Finset.univ.filter fun t : Fin (k * m) ↦ (t : ℕ) < r).card := by
    refine Finset.card_bij (fun p _ ↦ π.symm p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ π.symm.injective h)
      (fun t ht ↦ ⟨π t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp ht).2⟩, by simp⟩)
    simpa using (Finset.mem_filter.mp hp).2
  rw [h1, h2, Fin.card_filter_val_lt, min_comm]

private lemma lt_adaptClusterRanks_iff {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) (j : Fin m) :
    (j : ℕ) < adaptClusterRanks Y r i ↔
      ((clusterSingularOrderEquiv fun i j ↦
        let : DecidableEq (Col i) := Classical.decEq (Col i)
        (Matrix.toEuclideanLin (Y i)).singularValues j).symm (i, j) : ℕ) < r := by
  classical
  let s : Fin k → Fin m → ℝ := fun i j ↦
    let : DecidableEq (Col i) := Classical.decEq (Col i)
    (Matrix.toEuclideanLin (Y i)).singularValues j
  let π := clusterSingularOrderEquiv s
  have hmono : StrictMono (fun t : Fin m ↦ π.symm (i, t)) :=
    clusterSingularOrderEquiv_symm_strictMono_second
      (fun c a b hab ↦ (Matrix.toEuclideanLin (Y c)).singularValues_antitone hab) i
  let f : Fin m → Prop := fun t ↦ (π.symm (i, t) : ℕ) < r
  have hanti : ∀ ⦃a b : Fin m⦄, a ≤ b → f b → f a := fun a b hab hb ↦
    lt_of_le_of_lt (hmono.monotone hab) hb
  let filt := Finset.univ.filter f
  have hsub : ∀ t : Fin m, t ∈ filt ↔ (t : ℕ) < filt.card := fun t ↦ by
    constructor
    · intro ht
      have hsub1 : (Finset.univ.filter fun a : Fin m ↦ a ≤ t) ⊆ filt := fun a ha ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          hanti (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ht).2⟩
      have hcard := Finset.card_le_card hsub1
      have hle_card : (Finset.univ.filter fun a : Fin m ↦ a ≤ t).card = (t : ℕ) + 1 := by
        have hlt : (Finset.univ.filter fun a : Fin m ↦ (a : ℕ) < (t : ℕ) + 1) =
            Finset.univ.filter fun a : Fin m ↦ a ≤ t := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff
        rw [← hlt, Fin.card_filter_val_lt (n := m) (m := (t : ℕ) + 1), min_eq_right t.isLt]
      rw [hle_card] at hcard
      omega
    · intro hlt
      by_contra hnot
      have hsub2 : filt ⊆ Finset.univ.filter fun a : Fin m ↦ (a : ℕ) < (t : ℕ) := fun a ha ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
          hanti (not_lt.mp hge) (Finset.mem_filter.mp ha).2⟩)
      have hcard := Finset.card_le_card hsub2
      rw [Fin.card_filter_val_lt (n := m) (m := (t : ℕ))] at hcard
      have := min_le_right m (t : ℕ)
      omega
  simpa [adaptClusterRanks, filt, f] using (hsub j).symm

/-- Whenever `r ≤ ∑ i, (Y i).rank` (i.e. `r` does not exceed the rank of `diag(Yᵢ)`), every
adaptive block rank satisfies `adaptClusterRanks Y r i ≤ (Y i).rank`. -/
theorem adaptClusterRanks_le_rank_of_le {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) {r : ℕ}
    (hr : r ≤ ∑ i : Fin k, (Y i).rank) (i : Fin k) :
    adaptClusterRanks Y r i ≤ (Y i).rank := by
  classical
  let s : Fin k → Fin m → ℝ := fun c j ↦
    let : DecidableEq (Col c) := Classical.decEq (Col c)
    (Matrix.toEuclideanLin (Y c)).singularValues j
  let π := clusterSingularOrderEquiv s
  have hpos_iff : ∀ c : Fin k, ∀ j : Fin m, 0 < s c j ↔ (j : ℕ) < (Y c).rank := fun c j ↦ by
    dsimp only [s]
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hpos_card :
      (Finset.univ.filter fun t : Fin (k * m) ↦ 0 < s (π t).1 (π t).2).card =
        ∑ c : Fin k, (Y c).rank := by
    have hbij :
        (Finset.univ.filter fun t : Fin (k * m) ↦ 0 < s (π t).1 (π t).2).card =
          (Finset.univ.filter fun p : Fin k × Fin m ↦ 0 < s p.1 p.2).card :=
      Finset.card_bij (fun t _ ↦ π t) (fun t ht ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun p hp ↦ ⟨π.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hp).2⟩, by simp⟩)
    rw [hbij]
    simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ 0 < s c j) =
        Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (Y c).rank := by
      ext j; simp [hpos_iff c j]
    rw [← Finset.card_filter, hfilt, Fin.card_filter_val_lt, min_eq_right]
    simpa using (Y c).rank_le_card_height
  have hrank_le : adaptClusterRanks Y r i ≤ m := adaptClusterRanks_le Y r i
  by_contra hgt
  have hlt_rank : (Y i).rank < adaptClusterRanks Y r i := lt_of_not_ge hgt
  have hj_lt_m : (Y i).rank < m := lt_of_lt_of_le hlt_rank hrank_le
  let j0 : Fin m := ⟨(Y i).rank, hj_lt_m⟩
  have hpi_lt : (π.symm (i, j0) : ℕ) < r :=
    (lt_adaptClusterRanks_iff Y r i j0).mp hlt_rank
  have hs0 : s (π (π.symm (i, j0))).1 (π (π.symm (i, j0))).2 = 0 := by
    rw [Equiv.apply_symm_apply]
    by_contra hne
    have hpos : 0 < s i j0 :=
      lt_of_le_of_ne ((Matrix.toEuclideanLin (Y i)).singularValues_nonneg _) (Ne.symm hne)
    exact (Nat.lt_irrefl _) ((hpos_iff i j0).mp hpos)
  have hsub :
      (Finset.univ.filter fun t : Fin (k * m) ↦ 0 < s (π t).1 (π t).2) ⊆
        Finset.univ.filter fun t : Fin (k * m) ↦ (t : ℕ) < (π.symm (i, j0) : ℕ) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    by_contra hge
    have hle_s : s (π t).1 (π t).2 ≤ s (π (π.symm (i, j0))).1 (π (π.symm (i, j0))).2 :=
      clusterSingularOrderEquiv_antitone s (not_lt.mp hge)
    rw [hs0] at hle_s
    exact absurd (Finset.mem_filter.mp ht).2 (not_lt.mpr hle_s)
  have hcard := Finset.card_le_card hsub
  rw [hpos_card, Fin.card_filter_val_lt] at hcard
  have := min_le_right (k * m) (π.symm (i, j0) : ℕ)
  omega

/-- Subadditivity of matrix rank over column partitions:
`A.rank ≤ ∑ i, (clusterMatrix A part i).rank`. -/
theorem rank_le_sum_rank_clusterMatrix {m n k : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] (A : Matrix m n ℝ) (part : n → k) :
    A.rank ≤ ∑ i : k, (clusterMatrix A part i).rank := by
  classical
  let P : (∀ i : k, m → ℝ) →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun f row ↦ ∑ i : k, f i row
      map_add' := fun f g ↦ funext fun row ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a f ↦ funext fun row ↦ by simp [Finset.mul_sum] }
  let F := LinearMap.pi fun i : k ↦ (clusterMatrix A part i).mulVecLin.comp (LinearMap.proj i)
  have hle : LinearMap.range A.mulVecLin ≤ Submodule.map P (LinearMap.range F) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i ↦ (clusterMatrix A part i) *ᵥ (fun j ↦ v j.1),
      ⟨fun i j ↦ v j.1, rfl⟩, funext fun row ↦ ?_⟩
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, clusterMatrix_apply]
    let e : (Σ i : k, {j : n // part j = i}) ≃ n := Equiv.sigmaFiberEquiv part
    calc ∑ i : k, ∑ j : {j : n // part j = i}, A row j.1 * v j.1
        = ∑ p : Σ i : k, {j : n // part j = i}, A row p.2.1 * v p.2.1 :=
          (Fintype.sum_sigma (f := fun p : Σ i : k, {j : n // part j = i} ↦
            A row p.2.1 * v p.2.1)).symm
      _ = ∑ j : n, A row j * v j := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hmap := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rw [← Matrix.rank] at hmap
  have hrange_F : LinearMap.range F =
      Submodule.pi Set.univ fun i ↦ LinearMap.range (clusterMatrix A part i).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left, F]
    constructor
    · rintro ⟨v, rfl⟩ i; exact ⟨v i, rfl⟩
    · intro h; choose v hv using h; exact ⟨v, funext hv⟩
  let eRange :
      ↥(Submodule.pi Set.univ fun i ↦ LinearMap.range (clusterMatrix A part i).mulVecLin) ≃ₗ[ℝ]
        ∀ i : k, ↥(LinearMap.range (clusterMatrix A part i).mulVecLin) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_block : ∀ i : k, Module.Finite ℝ (LinearMap.range (clusterMatrix A part i).mulVecLin) :=
    fun i ↦ Module.Finite.range (clusterMatrix A part i).mulVecLin
  have hF_rank : Module.finrank ℝ (LinearMap.range F) =
      ∑ i : k, (clusterMatrix A part i).rank := by
    rw [hrange_F, LinearEquiv.finrank_eq eRange, Module.finrank_pi_fintype]
    rfl
  exact hmap.trans_eq hF_rank

/-- Subroutine `UpdateCentroidsAdapt`: produces block centroids `Uᵢ : m × dᵢ` (`dᵢ`
given by `adaptClusterRanks`) from the globally largest `min r (k * m)` singular directions of the
block-diagonal matrix `diag(Yᵢ)`. -/
noncomputable def adaptCentroids {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) :
    Matrix (Fin m) (Fin (adaptClusterRanks Y r i)) ℝ :=
  topLeftSingularCols (Y i) (adaptClusterRanks_le Y r i)

/-- Definitional formula for `Papers.arxiv_2402_07325.adaptCentroids`. -/
theorem adaptCentroids_def {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) (i : Fin k) :
    adaptCentroids Y r i = topLeftSingularCols (Y i) (adaptClusterRanks_le Y r i) := rfl

/-- The block-diagonal orthogonal projector built from `adaptCentroids Y r` has rank
`min r (k * m)`. -/
theorem rank_adaptCentroids_blockDiagonal {k m : ℕ} {Col : Fin k → Type*} [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ) :
    (Matrix.blockDiagonal' fun i : Fin k ↦
        adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ).rank = min r (k * m) := by
  rw [rank_blockDiagonal']
  simp_rw [adaptCentroids, rank_topLeftSingularCols_proj]
  exact sum_adaptClusterRanks Y r

section GlobalOptimal
open scoped Matrix.Norms.Frobenius

/-- **Global Eckart–Young optimality of `UpdateCentroidsAdapt` (Section 4.1, lines
349–353)**: the block-diagonal projector `Φ = diag(Uᵢ Uᵢᵀ)` returned by `adaptCentroids Y r`
minimizes `‖diag(Yᵢ) - Ψ diag(Yᵢ)‖_F²` globally over **all** (even non-block-diagonal)
matrices `Ψ : Matrix (Σ _ : Fin k, Fin m)` of rank at most `r`. -/
theorem adaptCentroids_global_optimal {k m : ℕ} {Col : Fin k → Type*}
    [∀ i, Fintype (Col i)]
    (Y : ∀ i : Fin k, Matrix (Fin m) (Col i) ℝ) (r : ℕ)
    (Ψ : Matrix (Σ _ : Fin k, Fin m) (Σ _ : Fin k, Fin m) ℝ) (hΨ : Ψ.rank ≤ r) :
    let Φ := Matrix.blockDiagonal' fun i : Fin k ↦ adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ
    let D := Matrix.blockDiagonal' Y
    ‖D - Φ * D‖ ^ 2 ≤ ‖D - Ψ * D‖ ^ 2 := by
  classical
  let D := Matrix.blockDiagonal' Y
  let Φ := Matrix.blockDiagonal' fun i : Fin k ↦ adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ
  by_cases hkm : 0 < k * m
  swap
  · have hempty : IsEmpty (Σ _ : Fin k, Fin m) := by
      rw [Nat.not_lt, Nat.le_zero, mul_eq_zero] at hkm
      rcases hkm with rfl | rfl <;> infer_instance
    have hzero : D - Φ * D = 0 := by ext ⟨i, j⟩ _; exact hempty.elim ⟨i, j⟩
    change ‖D - Φ * D‖ ^ 2 ≤ ‖D - Ψ * D‖ ^ 2
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  let : Nonempty (Fin (k * m)) := ⟨⟨0, hkm⟩⟩
  let s : Fin k → Fin m → ℝ := fun i j ↦ (Matrix.toEuclideanLin (Y i)).singularValues j
  let π := clusterSingularOrderEquiv s
  let hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let b : ∀ i : Fin k, OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := fun i ↦
    (Y i).toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvectorBasis hm
  let embed : ∀ i : Fin k,
      EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Σ _ : Fin k, Fin m) := fun i ↦
    { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ if p.1 = i then v.ofLp p.2 else 0
      map_add' := fun u v ↦ by ext ⟨c, j⟩; by_cases h : c = i <;> simp [h]
      map_smul' := fun a v ↦ by ext ⟨c, j⟩; by_cases h : c = i <;> simp [h]
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun j _ ↦ by simp
        · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  let e_raw : Fin k × Fin m → EuclideanSpace ℝ (Σ _ : Fin k, Fin m) := fun p ↦
    embed p.1 (b p.1 p.2)
  have he_orth : Orthonormal ℝ e_raw := by
    rw [orthonormal_iff_ite]
    intro p q
    simp only [e_raw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fintype.sum_sigma, embed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hpq1 : p.1 = q.1
    · rw [Finset.sum_eq_single p.1]
      · simp only [hpq1, ↓reduceIte]
        have horth := orthonormal_iff_ite.mp (b q.1).orthonormal p.2 q.2
        rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
        simp only [dotProduct, star_trivial] at horth
        have hpeq : (p = q) ↔ p.2 = q.2 := by
          constructor
          · intro h; exact congrArg Prod.snd h
          · intro h; exact Prod.ext hpq1 h
        simp only [hpeq]
        exact horth
      · intro c _ hc; exact Finset.sum_eq_zero fun x _ ↦ by simp [hc]
      · intro hi; exact absurd (Finset.mem_univ p.1) hi
    · have hne : p ≠ q := fun h ↦ hpq1 (congrArg Prod.fst h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hcp : c = p.1
      · subst hcp; simp [hpq1]
      · simp [hcp]
  have hcard_km : Module.finrank ℝ (EuclideanSpace ℝ (Σ _ : Fin k, Fin m)) =
      Fintype.card (Fin (k * m)) := by
    rw [finrank_euclideanSpace, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_fin]
  let e_onb : OrthonormalBasis (Fin (k * m)) ℝ (EuclideanSpace ℝ (Σ _ : Fin k, Fin m)) :=
    (basisOfOrthonormalOfCardEqFinrank (he_orth.comp _ π.injective)
      hcard_km.symm).toOrthonormalBasis
      (by convert he_orth.comp _ π.injective; funext t; simp)
  have he_onb_apply : ∀ t, e_onb t = e_raw (π t) := fun t ↦ by simp [e_onb]
  have heig : ∀ t : Fin (k * m),
      (LinearMap.adjoint Dᵀ.toEuclideanLin ∘ₗ Dᵀ.toEuclideanLin) (e_onb t) =
        (s (π t).1 (π t).2 ^ 2) • e_onb t := by
    intro t
    have hcomp : LinearMap.adjoint Dᵀ.toEuclideanLin ∘ₗ Dᵀ.toEuclideanLin =
        (D * Dᵀ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        ← Matrix.toLpLin_mul_same]
    rw [hcomp, he_onb_apply]
    let i := (π t).1
    let j := (π t).2
    have hDmul : D * Dᵀ = Matrix.blockDiagonal' (fun c : Fin k ↦ Y c * (Y c)ᵀ) := by
      simp [D, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    have hblock : ∀ v : EuclideanSpace ℝ (Fin m),
        (D * Dᵀ).toEuclideanLin (embed i v) = embed i ((Y i * (Y i)ᵀ).toEuclideanLin v) := by
      intro v
      ext ⟨c, r⟩
      rw [hDmul]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sigma, embed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hci : c = i
      · subst hci
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun x _ ↦ by simp [Matrix.blockDiagonal'_apply_eq]
        · intro c' _ hc'; exact Finset.sum_eq_zero fun x _ ↦ by simp [hc']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hci, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hci, zero_mul]
        · intro c' _ hc'; exact Finset.sum_eq_zero fun x _ ↦ by simp [hc']
        · intro hi; exact absurd (Finset.mem_univ i) hi
    have hb_eig : (Y i * (Y i)ᵀ).toEuclideanLin (b i j) = (s i j ^ 2) • b i j := by
      have hself_i : (Y i).toEuclideanLin ∘ₗ LinearMap.adjoint (Y i).toEuclideanLin =
          (Y i * (Y i)ᵀ).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same]
      rw [← hself_i]
      have hsq := ((Y i).toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm
        j.isLt).symm
      simpa only [s, hsq, RCLike.ofReal_real_eq_id, id_eq] using
        (Y i).toEuclideanLin.isSymmetric_self_comp_adjoint.apply_eigenvectorBasis hm j
    change (D * Dᵀ).toEuclideanLin (embed i (b i j)) = (s i j ^ 2) • embed i (b i j)
    rw [hblock, hb_eig, map_smul]
  have hanti_sq : Antitone (fun t : Fin (k * m) ↦ s (π t).1 (π t).2 ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ ((Matrix.toEuclideanLin (Y _)).singularValues_nonneg _)
      (clusterSingularOrderEquiv_antitone s hab) 2
  have hsing_D : ∀ t : Fin (k * m),
      (Matrix.toEuclideanLin D).singularValues t = s (π t).1 (π t).2 := fun t ↦ by
    have hadj :
        (Matrix.toEuclideanLin Dᵀ).singularValues = (Matrix.toEuclideanLin D).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hsq := Dᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e_onb
      hanti_sq heig t
    rw [hadj] at hsq
    exact (sq_eq_sq₀ ((Matrix.toEuclideanLin D).singularValues_nonneg t)
      ((Matrix.toEuclideanLin (Y (π t).1)).singularValues_nonneg (π t).2)).mp hsq
  change ‖D - Φ * D‖ ^ 2 ≤ ‖D - Ψ * D‖ ^ 2
  have hLHS : ‖D - Φ * D‖ ^ 2 =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (k * m) ↦ r ≤ (t : ℕ)),
        ((Matrix.toEuclideanLin D).singularValues t) ^ 2 := by
    rw [frobenius_norm_sub_blockDiagonal'_mul_sq]
    have hblock_err : ∀ i : Fin k,
        ‖Y i - adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ * Y i‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ adaptClusterRanks Y r i ≤ (j : ℕ)),
            (s i j) ^ 2 := fun i ↦ by
      have hsub : Y i - adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ * Y i =
          (1 - adaptCentroids Y r i * (adaptCentroids Y r i)ᵀ) * Y i := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      rw [hsub, adaptCentroids, frobenius_norm_sub_topLeftSingularCols_sq (Y i)
        (adaptClusterRanks_le Y r i)]
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩)
        (fun j hj _ ↦ by simpa using (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj hne ↦ by
          refine ⟨⟨j.1, lt_min (lt_of_not_ge fun hge ↦ hne ?_) j.2⟩,
            by simpa using (Finset.mem_filter.mp hj).2, ?_, Fin.ext rfl⟩
          · have hzero : (Matrix.toEuclideanLin (Y i)).singularValues j = 0 := by
              rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin]
              exact (Y i).rank_le_card_width.trans hge
            simp [s, hzero]
          · simpa [s] using hne)
        (fun _ _ _ ↦ rfl)
    simp_rw [hblock_err, Finset.sum_filter]
    have hswap :
        (∑ i : Fin k, ∑ j : Fin m, if adaptClusterRanks Y r i ≤ (j : ℕ) then s i j ^ 2 else 0) =
          ∑ p : Fin k × Fin m, if adaptClusterRanks Y r p.1 ≤ (p.2 : ℕ) then s p.1 p.2 ^ 2 else 0 :=
      (Fintype.sum_prod_type
        (fun p : Fin k × Fin m ↦
          if adaptClusterRanks Y r p.1 ≤ (p.2 : ℕ) then s p.1 p.2 ^ 2 else 0)).symm
    rw [hswap, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hs_eq : (fun (i : Fin k) (j : Fin m) ↦
        let : DecidableEq (Col i) := Classical.decEq (Col i)
        (Matrix.toEuclideanLin (Y i)).singularValues (j : ℕ)) = s := by
      funext i j
      exact congrArg (fun inst : DecidableEq (Col i) ↦
        let _ := inst; (Matrix.toEuclideanLin (Y i)).singularValues (j : ℕ))
        (Subsingleton.elim _ _)
    have hiff : adaptClusterRanks Y r (π t).1 ≤ ((π t).2 : ℕ) ↔ r ≤ (t : ℕ) := by
      have hlt := lt_adaptClusterRanks_iff Y r (π t).1 (π t).2
      rw [hs_eq] at hlt
      have hsymm : π.symm (π t) = t := π.symm_apply_apply t
      rw [← not_lt, hlt, hsymm, ← not_lt]
    simp only [hiff, hsing_D t]
  have hcard_D : Fintype.card (Σ _ : Fin k, Fin m) = k * m := by
    rw [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hRHS :
      ∑ t ∈ Finset.univ.filter (fun t : Fin (k * m) ↦ r ≤ (t : ℕ)),
        ((Matrix.toEuclideanLin D).singularValues t) ^ 2 ≤ ‖D - Ψ * D‖ ^ 2 := by
    have hmey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le D (B := Ψ * D)
      ((Matrix.rank_mul_le_left Ψ D).trans hΨ)
    have hnD : min (Fintype.card (Σ i, Col i)) (Fintype.card (Σ _ : Fin k, Fin m)) ≤ k * m :=
      (min_le_right _ _).trans_eq hcard_D
    have hsum_eq :
        (∑ t ∈ Finset.univ.filter (fun t : Fin (k * m) ↦ r ≤ (t : ℕ)),
            ((Matrix.toEuclideanLin D).singularValues t) ^ 2) =
          ∑ j ∈ Finset.univ.filter
              (fun j : Fin (min (Fintype.card (Σ i, Col i)) (Fintype.card (Σ _ : Fin k, Fin m))) ↦
                r ≤ (j : ℕ)),
            ((Matrix.toEuclideanLin D).singularValues j) ^ 2 := by
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hnD j)
        (fun j hj _ ↦ by simpa using (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hnD h)
        (fun t ht hne ↦ by
          refine ⟨⟨t.1, lt_min (lt_of_not_ge fun hge ↦ hne ?_)
              (lt_of_lt_of_le t.2 (le_of_eq hcard_D.symm))⟩,
            by simpa using (Finset.mem_filter.mp ht).2, hne, Fin.ext rfl⟩
          have hzero : (Matrix.toEuclideanLin D).singularValues t = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← Matrix.rank_eq_finrank_range_toEuclideanLin]
            exact D.rank_le_card_width.trans hge
          rw [hzero, zero_pow two_ne_zero])
        (fun _ _ _ ↦ rfl)
    exact hsum_eq.trans_le hmey
  rw [hLHS]
  exact hRHS

end GlobalOptimal

/-- One alternating-minimization step of `UpdateCentroidsAdapt` for `adaptCVOD`
(Section 4.1). -/
noncomputable def adaptCvodStep {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ :=
  let Y := fun i : Fin k ↦ clusterMatrix A state.1 i
  let d' := adaptClusterRanks Y r
  let U' := adaptCentroids Y r
  (findVoronoiSets hk A d' U' 0, ⟨d', U'⟩)

/-- Definitional formula for `Papers.arxiv_2402_07325.adaptCvodStep`. -/
theorem adaptCvodStep_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    adaptCvodStep hk A r state =
      let Y := fun i : Fin k ↦ clusterMatrix A state.1 i
      let d' := adaptClusterRanks Y r
      let U' := adaptCentroids Y r
      (findVoronoiSets hk A d' U' 0, ⟨d', U'⟩) := rfl

/-- The cluster ranks produced by `adaptCvodStep` always sum to `min r (k * m) ≤ r`. -/
theorem sum_adaptCvodStep_ranks_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    ∑ i : Fin k, (adaptCvodStep hk A r state).2.1 i ≤ r := by
  rw [adaptCvodStep_def]
  rw [sum_adaptClusterRanks]
  exact min_le_left _ _

section AdaptiveDescent
open scoped Matrix.Norms.Frobenius

/-- **Monotone energy descent of `adaptCVOD` (Section 4.1)**: whenever the current centroids satisfy
`∑ i, (Uᵢ Uᵢᵀ).rank ≤ r` (which holds automatically at all steps after the first), `adaptCvodStep`
never increases `cvodEnergy`. -/
theorem cvodEnergy_adaptCvodStep_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
    (hrank : ∑ i : Fin k, (U i * (U i)ᵀ).rank ≤ r) :
    let next := adaptCvodStep hk A r (part, ⟨d, U⟩)
    cvodEnergy A next.1 (fun i ↦ next.2.2 i * (next.2.2 i)ᵀ) ≤
      cvodEnergy A part (fun i ↦ U i * (U i)ᵀ) := by
  classical
  rw [adaptCvodStep_def]
  let Y := fun i : Fin k ↦ clusterMatrix A part i
  let d' := adaptClusterRanks Y r
  let U' := adaptCentroids Y r
  calc cvodEnergy A (findVoronoiSets hk A d' U' 0) (fun i ↦ U' i * (U' i)ᵀ)
      ≤ cvodEnergy A part (fun i ↦ U' i * (U' i)ᵀ) :=
        cvodEnergy_findVoronoiSets_le hk A part d' U'
    _ ≤ cvodEnergy A part (fun i ↦ U i * (U i)ᵀ) := by
        rw [cvodEnergy_eq_sum_frobenius_sq, cvodEnergy_eq_sum_frobenius_sq]
        have hΨ_rank :
            (Matrix.blockDiagonal' fun i : Fin k ↦ U i * (U i)ᵀ).rank ≤ r := by
          rw [rank_blockDiagonal']
          exact hrank
        have hopt := adaptCentroids_global_optimal Y r
          (Matrix.blockDiagonal' fun i : Fin k ↦ U i * (U i)ᵀ) hΨ_rank
        dsimp only at hopt
        rw [frobenius_norm_sub_blockDiagonal'_mul_sq, frobenius_norm_sub_blockDiagonal'_mul_sq]
          at hopt
        refine le_trans ?_ (hopt.trans ?_)
        · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

end AdaptiveDescent

/-- Iterated `adaptCVOD` states starting from `init`. -/
noncomputable def adaptCvodIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ)
    (init : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    ℕ → (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ
  | 0 => init
  | j + 1 => adaptCvodStep hk A r (adaptCvodIter hk A r init j)

private lemma exists_seq_delta_le {g : ℕ → ℝ} (hnn : ∀ j, 0 ≤ g j) {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1, g j - g (j + 1) ≤ ε := by
  by_contra h
  push Not at h
  have hdrop : ∀ N : ℕ, g (N + 1) ≤ g 1 - (N : ℝ) * ε := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hgt : ε < g (N + 1) - g (N + 1 + 1) := h (N + 1) (Nat.succ_pos N)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (g 1 / ε)
  have hmul : g 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith [hdrop N, hnn (N + 1)]

/-- Guaranteed stopping of `adaptCVOD` for every positive tolerance `ε > 0`. -/
theorem exists_adaptCvod_delta_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ)
    (init : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1,
      let s := adaptCvodIter hk A r init j
      let s' := adaptCvodIter hk A r init (j + 1)
      cvodEnergy A s.1 (fun i ↦ s.2.2 i * (s.2.2 i)ᵀ) -
        cvodEnergy A s'.1 (fun i ↦ s'.2.2 i * (s'.2.2 i)ᵀ) ≤ ε :=
  exists_seq_delta_le (g := fun j ↦
    let s := adaptCvodIter hk A r init j
    cvodEnergy A s.1 (fun i ↦ s.2.2 i * (s.2.2 i)ᵀ))
    (fun _ ↦ cvodEnergy_nonneg _ _ _) hε

/-- One alternating-minimization step of `adaptVQPCA` (Section 4.2). -/
noncomputable def adaptVqpcaStep {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ :=
  let z := clusterMean A state.1
  let Y := fun i : Fin k ↦ matrixSubCol (clusterMatrix A state.1 i) (z i)
  let d' := adaptClusterRanks Y r
  let U' := adaptCentroids Y r
  (findVoronoiSets hk A d' U' z, ⟨d', U'⟩)

/-- Definitional formula for `Papers.arxiv_2402_07325.adaptVqpcaStep`. -/
theorem adaptVqpcaStep_def {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    adaptVqpcaStep hk A r state =
      let z := clusterMean A state.1
      let Y := fun i : Fin k ↦ matrixSubCol (clusterMatrix A state.1 i) (z i)
      let d' := adaptClusterRanks Y r
      let U' := adaptCentroids Y r
      (findVoronoiSets hk A d' U' z, ⟨d', U'⟩) := rfl

/-- The cluster ranks produced by `adaptVqpcaStep` always sum to `min r (k * m) ≤ r`. -/
theorem sum_adaptVqpcaStep_ranks_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (state : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    ∑ i : Fin k, (adaptVqpcaStep hk A r state).2.1 i ≤ r := by
  rw [adaptVqpcaStep_def]
  rw [sum_adaptClusterRanks]
  exact min_le_left _ _

section AdaptiveVqpcaDescent
open scoped Matrix.Norms.Frobenius

/-- **Monotone energy descent of `adaptVQPCA` (Section 4.2)**: whenever the current centroids
satisfy `∑ i, (Uᵢ Uᵢᵀ).rank ≤ r`, `adaptVqpcaStep` never increases `vqpcaEnergy` at optimal
mean-residual shifts. -/
theorem vqpcaEnergy_adaptVqpcaStep_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (part : Fin n → Fin k) (d : Fin k → ℕ)
    (U : ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
    (hrank : ∑ i : Fin k, (U i * (U i)ᵀ).rank ≤ r) :
    let next := adaptVqpcaStep hk A r (part, ⟨d, U⟩)
    vqpcaEnergy A next.1 (fun i ↦ next.2.2 i * (next.2.2 i)ᵀ)
        (fun i ↦ (1 - next.2.2 i * (next.2.2 i)ᵀ) *ᵥ clusterMean A next.1 i) ≤
      vqpcaEnergy A part (fun i ↦ U i * (U i)ᵀ)
        (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ clusterMean A part i) := by
  classical
  rw [adaptVqpcaStep_def]
  let z := clusterMean A part
  let Y := fun i : Fin k ↦ matrixSubCol (clusterMatrix A part i) (z i)
  let d' := adaptClusterRanks Y r
  let U' := adaptCentroids Y r
  let part' := findVoronoiSets hk A d' U' z
  calc vqpcaEnergy A part' (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ clusterMean A part' i)
      ≤ vqpcaEnergy A part' (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ z i) :=
        vqpcaEnergy_optimalShift_le A part' _ _
    _ ≤ vqpcaEnergy A part (fun i ↦ U' i * (U' i)ᵀ)
          (fun i ↦ (1 - U' i * (U' i)ᵀ) *ᵥ z i) :=
        vqpcaEnergy_findVoronoiSets_le hk A part d' U' z
    _ ≤ vqpcaEnergy A part (fun i ↦ U i * (U i)ᵀ)
          (fun i ↦ (1 - U i * (U i)ᵀ) *ᵥ z i) := by
        rw [vqpcaEnergy_optimalShift_eq_frobenius, vqpcaEnergy_optimalShift_eq_frobenius]
        have hΨ_rank :
            (Matrix.blockDiagonal' fun i : Fin k ↦ U i * (U i)ᵀ).rank ≤ r := by
          rw [rank_blockDiagonal']
          exact hrank
        have hopt := adaptCentroids_global_optimal Y r
          (Matrix.blockDiagonal' fun i : Fin k ↦ U i * (U i)ᵀ) hΨ_rank
        dsimp only at hopt
        rw [frobenius_norm_sub_blockDiagonal'_mul_sq, frobenius_norm_sub_blockDiagonal'_mul_sq]
          at hopt
        refine le_trans ?_ (hopt.trans ?_)
        · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        · refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

end AdaptiveVqpcaDescent

/-- Iterated `adaptVQPCA` states starting from `init`. -/
noncomputable def adaptVqpcaIter {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ)
    (init : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ) :
    ℕ → (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ
  | 0 => init
  | j + 1 => adaptVqpcaStep hk A r (adaptVqpcaIter hk A r init j)

/-- Guaranteed stopping of `adaptVQPCA` for every positive tolerance `ε > 0`. -/
theorem exists_adaptVqpca_delta_le {m n k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ)
    (init : (Fin n → Fin k) × Σ d : Fin k → ℕ, ∀ i : Fin k, Matrix (Fin m) (Fin (d i)) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1,
      let s := adaptVqpcaIter hk A r init j
      let s' := adaptVqpcaIter hk A r init (j + 1)
      vqpcaEnergy A s.1 (fun i ↦ s.2.2 i * (s.2.2 i)ᵀ)
          (fun i ↦ (1 - s.2.2 i * (s.2.2 i)ᵀ) *ᵥ clusterMean A s.1 i) -
        vqpcaEnergy A s'.1 (fun i ↦ s'.2.2 i * (s'.2.2 i)ᵀ)
          (fun i ↦ (1 - s'.2.2 i * (s'.2.2 i)ᵀ) *ᵥ clusterMean A s'.1 i) ≤ ε :=
  exists_seq_delta_le (g := fun j ↦
    let s := adaptVqpcaIter hk A r init j
    vqpcaEnergy A s.1 (fun i ↦ s.2.2 i * (s.2.2 i)ᵀ)
      (fun i ↦ (1 - s.2.2 i * (s.2.2 i)ᵀ) *ᵥ clusterMean A s.1 i))
    (fun _ ↦ vqpcaEnergy_nonneg _ _ _ _) hε

end AdaptiveCentroids

end Papers.arxiv_2402_07325
