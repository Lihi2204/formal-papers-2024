module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.UmbrellaDigraphs
public import Mathlib.Data.Matrix.Block

/-!
# Block Growth Matrices, Minimal Access Classes, Height, and Reachable Tails

Establishes Lemma 4.1 (`lem:2`), Fact 1 (`eq:13`), existence of minimal access classes,
Remark 4.3 (`rem:1`), Fact 2, and the subdigraph chain/height transfer theory needed for
Theorem 4.4 (`thr:1`) and §4.2 recursive residual computation (`2024-FCT-arxiv.tex`).

## Main declarations

* Partition equivalences & block matrix growth (`lem:2`, `eq:13`):
  `WeightedDigraph.complSumEquiv`, `WeightedDigraph.sumComplEquiv`,
  `WeightedDigraph.pow_adjMatrix_reindex_of_isFinalSet`,
  `WeightedDigraph.pow_adjMatrix_of_isFinalSet`,
  `WeightedDigraph.growthMatrix_reindex_of_isFinalSet`,
  `WeightedDigraph.growthMatrix_of_isFinalSet`,
  `WeightedDigraph.isFinalSet_compl_iff_minimal_accessClass`,
  `WeightedDigraph.exists_minimal_accessClass`,
  `WeightedDigraph.growthMatrix_reindex_of_isFinalSet_compl`,
  `WeightedDigraph.growthMatrix_of_isFinalSet_compl`,
  `WeightedDigraph.growthMatrix_peel_final_subset`.
* Basic chains, height, augmented umbrella equivalence (`rem:1`), and Fact 2:
  `WeightedDigraph.IsBasicChain.nodup`, `WeightedDigraph.IsBasicChain.length_le_height`,
  `WeightedDigraph.height_pos_of_spectralRadius_pos`,
  `WeightedDigraph.height_eq_one_iff_isAugmentedUmbrella`,
  `WeightedDigraph.residualMatrix_of_height_eq_one`.
* Final-subdigraph transfer, equivalence invariance, and reachable tail `T*` for §4.2 Case 1b:
  `WeightedDigraph.hasAccess_subdigraph_of_isFinalSet`,
  `WeightedDigraph.isStronglyConnected_subdigraph_of_isAccessClass`,
  `WeightedDigraph.spectralRadius_eq_of_equiv`, `WeightedDigraph.height_eq_of_equiv`,
  `WeightedDigraph.isBasicChain_subdigraph_map_of_isFinalSet`,
  `WeightedDigraph.isBasicChain_preimage_of_isFinalSet`,
  `WeightedDigraph.height_subdigraph_le_of_isFinalSet`,
  `WeightedDigraph.height_le_succ_subdigraph_compl`,
  `WeightedDigraph.reachableFromCompl`, `WeightedDigraph.reachableFromInCompl`,
  `WeightedDigraph.isFinalSet_reachableFrom_in_compl`,
  `WeightedDigraph.isFinalSet_reachableFromCompl`,
  `WeightedDigraph.height_subdigraph_reachableFrom_lt`,
  `WeightedDigraph.height_subdigraph_reachableFrom_in_compl_lt`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Block powers and growth matrix for final and initial partitions (`lem:2`, `eq:13`) -/

section BlockGrowth

variable {V : Type*}

/-- Classical equivalence `((Tᶜ : Set V) ⊕ T) ≃ V` placing `Tᶜ` in the top-left block and `T` in
the bottom-right block. -/
noncomputable def complSumEquiv (T : Set V) : ((Tᶜ : Set V) ⊕ T) ≃ V := by
  classical exact (Equiv.sumComm (Tᶜ : Set V) T).trans (Equiv.Set.sumCompl T)

theorem complSumEquiv_def (T : Set V) :
    complSumEquiv T =
      by classical exact (Equiv.sumComm (Tᶜ : Set V) T).trans (Equiv.Set.sumCompl T) := by rfl

@[simp]
theorem complSumEquiv_apply_inl (T : Set V) (x : (Tᶜ : Set V)) :
    complSumEquiv T (Sum.inl x) = x.1 := by
  classical simp [complSumEquiv_def]

@[simp]
theorem complSumEquiv_apply_inr (T : Set V) (y : T) :
    complSumEquiv T (Sum.inr y) = y.1 := by
  classical simp [complSumEquiv_def]

/-- Classical equivalence `(D ⊕ (Dᶜ : Set V)) ≃ V` placing `D` in the top-left block and `Dᶜ` in
the bottom-right block. -/
noncomputable def sumComplEquiv (D : Set V) : (D ⊕ (Dᶜ : Set V)) ≃ V := by
  classical exact Equiv.Set.sumCompl D

theorem sumComplEquiv_def (D : Set V) :
    sumComplEquiv D = by classical exact Equiv.Set.sumCompl D := by rfl

@[simp]
theorem sumComplEquiv_apply_inl (D : Set V) (x : D) :
    sumComplEquiv D (Sum.inl x) = x.1 := by
  classical simp [sumComplEquiv_def]

@[simp]
theorem sumComplEquiv_apply_inr (D : Set V) (y : (Dᶜ : Set V)) :
    sumComplEquiv D (Sum.inr y) = y.1 := by
  classical simp [sumComplEquiv_def]

private theorem adjMatrix_reindex_of_isFinalSet
    {W : WeightedDigraph V} {T : Set V} (hT : W.IsFinalSet T) :
    let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    W.adjMatrix.reindex (complSumEquiv T).symm (complSumEquiv T).symm =
      Matrix.fromBlocks (W.subdigraph Tᶜ).adjMatrix X 0 (W.subdigraph T).adjMatrix := by
  have hT' := (W.isFinalSet_def T).mp hT
  ext (x | x) (y | y)
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrixClass_apply]
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      complSumEquiv_apply_inr, complSumEquiv_apply_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, adjMatrix_apply]
    by_contra hne
    exact y.2 (hT' x.1 x.2 y.1 (W.hasAccess_of_edge ((W.edge_iff x.1 y.1).mpr
      (lt_of_le_of_ne (W.weight_nonneg x.1 y.1) (Ne.symm hne)))))
  · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrixClass_apply]

private theorem fromBlocks_upper_pow {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (A : Matrix α α R) (X : Matrix α β R) (B : Matrix β β R) (n : ℕ) :
    (Matrix.fromBlocks A X 0 B) ^ n =
      Matrix.fromBlocks (A ^ n)
        (∑ k ∈ Finset.range n, A ^ k * X * B ^ (n - 1 - k)) 0 (B ^ n) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ]
    congr 1
    rw [Matrix.sum_mul, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Matrix.mul_assoc, ← pow_succ, show n - 1 - k + 1 = n - k by omega]

/-- Block-matrix formula for `W.adjMatrix ^ n` along a final set `T` and its complement `Tᶜ`. -/
theorem pow_adjMatrix_reindex_of_isFinalSet [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)]
    (hT : W.IsFinalSet T) (n : ℕ) :
    let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (W.adjMatrix ^ n).reindex (complSumEquiv T).symm (complSumEquiv T).symm =
      Matrix.fromBlocks ((W.subdigraph Tᶜ).adjMatrix ^ n)
        (∑ k ∈ Finset.range n,
          (W.subdigraph Tᶜ).adjMatrix ^ k * X * (W.subdigraph T).adjMatrix ^ (n - 1 - k))
        0 ((W.subdigraph T).adjMatrix ^ n) := by
  classical
  have hpow : (W.adjMatrix ^ n).reindex (complSumEquiv T).symm (complSumEquiv T).symm =
      (W.adjMatrix.reindex (complSumEquiv T).symm (complSumEquiv T).symm) ^ n := by
    change Matrix.reindexAlgEquiv ℝ ℝ (complSumEquiv T).symm (W.adjMatrix ^ n) =
      (Matrix.reindexAlgEquiv ℝ ℝ (complSumEquiv T).symm W.adjMatrix) ^ n
    exact map_pow (Matrix.reindexAlgEquiv ℝ ℝ (complSumEquiv T).symm) W.adjMatrix n
  rw [hpow, adjMatrix_reindex_of_isFinalSet hT, fromBlocks_upper_pow]

/-- Entrywise block formulas for `W.adjMatrix ^ n` along a final set `T` and its complement `Tᶜ`.
-/
theorem pow_adjMatrix_of_isFinalSet [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)] (hT : W.IsFinalSet T) (n : ℕ) :
    let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (∀ x y : (Tᶜ : Set V), (W.adjMatrix ^ n) x.1 y.1 = ((W.subdigraph Tᶜ).adjMatrix ^ n) x y) ∧
      (∀ (x : T) (y : (Tᶜ : Set V)), (W.adjMatrix ^ n) x.1 y.1 = 0) ∧
      (∀ x y : T, (W.adjMatrix ^ n) x.1 y.1 = ((W.subdigraph T).adjMatrix ^ n) x y) ∧
      (∀ (x : (Tᶜ : Set V)) (y : T),
        (W.adjMatrix ^ n) x.1 y.1 =
          (∑ k ∈ Finset.range n,
            (W.subdigraph Tᶜ).adjMatrix ^ k * X * (W.subdigraph T).adjMatrix ^ (n - 1 - k)) x y)
    := by
  have h := pow_adjMatrix_reindex_of_isFinalSet hT n
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inr y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inr y)

/-- **Lemma 4.1 (`lem:2`, eq. (4))**: block-matrix formula for the growth matrix `H(s)` along a
final set `T` and its complement `Tᶜ`. -/
theorem growthMatrix_reindex_of_isFinalSet [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)]
    (hT : W.IsFinalSet T) {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (W.growthMatrix s).reindex (complSumEquiv T).symm (complSumEquiv T).symm =
      Matrix.fromBlocks ((W.subdigraph Tᶜ).growthMatrix s)
        (s • ((W.subdigraph Tᶜ).growthMatrix s * X * (W.subdigraph T).growthMatrix s))
        0 ((W.subdigraph T).growthMatrix s) := by
  classical
  let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
  set e := complSumEquiv T
  set A := (W.subdigraph Tᶜ).adjMatrix
  set B := (W.subdigraph T).adjMatrix
  set HS := (W.subdigraph Tᶜ).growthMatrix s
  set HT := (W.subdigraph T).growthMatrix s
  have hsS : s * (W.subdigraph Tᶜ).spectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le Tᶜ) hs0).trans_lt hs
  have hsT : s * (W.subdigraph T).spectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le T) hs0).trans_lt hs
  have hLS : (1 - s • A) * HS = 1 := (W.subdigraph Tᶜ).one_sub_smul_mul_growthMatrix hs0 hsS
  have hLT : (1 - s • B) * HT = 1 := (W.subdigraph T).one_sub_smul_mul_growthMatrix hs0 hsT
  have hRW : W.growthMatrix s * (1 - s • W.adjMatrix) = 1 :=
    W.growthMatrix_mul_one_sub_smul hs0 hs
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have hR_re : (W.growthMatrix s).reindex e.symm e.symm *
      (1 - s • W.adjMatrix.reindex e.symm e.symm) = 1 := by
    have h1 := congrArg φ hRW
    simpa [φ, Matrix.coe_reindexAlgEquiv, map_mul, map_sub, map_smul, map_one] using h1
  let M : Matrix ((Tᶜ : Set V) ⊕ T) ((Tᶜ : Set V) ⊕ T) ℝ :=
    Matrix.fromBlocks HS (s • (HS * X * HT)) 0 HT
  have hL_M : (1 - s • W.adjMatrix.reindex e.symm e.symm) * M = 1 := by
    rw [adjMatrix_reindex_of_isFinalSet hT]
    have hsub : 1 - s • Matrix.fromBlocks A X 0 B =
        Matrix.fromBlocks (1 - s • A) (-(s • X)) 0 (1 - s • B) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      ext (x | x) (y | y) <;> simp [Matrix.one_apply]
    rw [hsub, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, zero_add, hLS, hLT]
    have h12 : (1 - s • A) * (s • (HS * X * HT)) + -(s • X) * HT = 0 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLS, Matrix.one_mul,
        Matrix.neg_mul, Matrix.smul_mul, add_neg_cancel]
    rw [h12, Matrix.fromBlocks_one]
  calc (W.growthMatrix s).reindex e.symm e.symm
      = (W.growthMatrix s).reindex e.symm e.symm *
          ((1 - s • W.adjMatrix.reindex e.symm e.symm) * M) := by rw [hL_M, Matrix.mul_one]
    _ = ((W.growthMatrix s).reindex e.symm e.symm *
          (1 - s • W.adjMatrix.reindex e.symm e.symm)) * M := (Matrix.mul_assoc _ _ _).symm
    _ = M := by rw [hR_re, Matrix.one_mul]

/-- **Lemma 4.1 (`lem:2`, eq. (4), entrywise)**: entrywise block formulas for the growth matrix
along a final set `T` and its complement `Tᶜ`. -/
theorem growthMatrix_of_isFinalSet [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)] (hT : W.IsFinalSet T)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    let X : Matrix (Tᶜ : Set V) T ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (∀ x y : (Tᶜ : Set V), W.growthMatrix s x.1 y.1 = (W.subdigraph Tᶜ).growthMatrix s x y) ∧
      (∀ (x : T) (y : (Tᶜ : Set V)), W.growthMatrix s x.1 y.1 = 0) ∧
      (∀ x y : T, W.growthMatrix s x.1 y.1 = (W.subdigraph T).growthMatrix s x y) ∧
      (∀ (x : (Tᶜ : Set V)) (y : T),
        W.growthMatrix s x.1 y.1 =
          s * ((W.subdigraph Tᶜ).growthMatrix s * X * (W.subdigraph T).growthMatrix s) x y) := by
  have h := growthMatrix_reindex_of_isFinalSet hT hs0 hs
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inr y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inr y)

/-- An access class `D` has final complement `Dᶜ` if and only if `D` is minimal in the poset of
access classes. -/
theorem isFinalSet_compl_iff_minimal_accessClass {W : WeightedDigraph V} {D : Set V}
    (hD : W.IsAccessClass D) :
    W.IsFinalSet Dᶜ ↔ ∀ D' : Set V, W.IsAccessClass D' → W.ClassAccess D' D → D' = D := by
  rw [← isInitialSet_compl_iff, compl_compl]
  constructor
  · intro hinit D' hD' hacc
    obtain ⟨x, hx, y, hy, hxy⟩ := (W.classAccess_def D' D).mp hacc
    exact hD'.eq_of_mem_of_mem hD hx ((W.isInitialSet_def D).mp hinit y hy x hxy)
  · intro hmin
    rw [W.isInitialSet_def]
    intro x hx y hyx
    have hacc : W.ClassAccess (W.accessClass y) D :=
      (W.classAccess_def _ _).mpr ⟨y, W.mem_accessClass_self y, x, hx, hyx⟩
    rw [← hmin (W.accessClass y) (W.isAccessClass_accessClass y) hacc]
    exact W.mem_accessClass_self y

/-- Every finite nonempty weighted digraph possesses a minimal (initial) access class `D` whose
complement `Dᶜ` is final in `V`. -/
theorem exists_minimal_accessClass [Finite V] [Nonempty V] (W : WeightedDigraph V) :
    ∃ D : Set V, W.IsAccessClass D ∧ W.IsFinalSet Dᶜ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let backwardSet : V → Finset V :=
    fun v ↦ (Finset.univ : Finset V).filter (fun z ↦ W.HasAccess z v)
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun v : V ↦ (backwardSet v).card) Finset.univ_nonempty
  refine ⟨W.accessClass x, W.isAccessClass_accessClass x,
    (W.isFinalSet_def (W.accessClass x)ᶜ).mpr fun a ha y hay hy ↦ ha ?_⟩
  have hax : W.HasAccess a x :=
    hay.trans ((W.communicates_def x y).mp ((W.mem_accessClass_iff x y).mp hy)).2
  have hsub : backwardSet a ⊆ backwardSet x := fun z hz ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, backwardSet] at hz ⊢
    exact hz.trans hax
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin a (Finset.mem_univ a))
  have hxmem : x ∈ backwardSet a := by
    rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, backwardSet]
    exact W.hasAccess_refl x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, backwardSet] at hxmem
  exact (W.mem_accessClass_iff x a).mpr ((W.communicates_def x a).mpr ⟨hxmem, hax⟩)

private theorem growthMatrix_subdigraph_compl_compl_apply [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {D : Set V} [Fintype D] [Fintype ((Dᶜ : Set V)ᶜ : Set V)]
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1)
    (x y : D) (hx : x.1 ∈ (Dᶜ : Set V)ᶜ) (hy : y.1 ∈ (Dᶜ : Set V)ᶜ) :
    (W.subdigraph D).growthMatrix s x y =
      (W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  classical
  let eqD : D ≃ ((Dᶜ : Set V)ᶜ : Set V) :=
    ⟨fun z ↦ ⟨z.1, by simp⟩,
     fun w ↦ ⟨w.1, by simpa using w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hLH := (W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix_mul_one_sub_smul hs0
    ((mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le _) hs0).trans_lt hs)
  have hR := (W.subdigraph D).one_sub_smul_mul_growthMatrix hs0
    ((mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le D) hs0).trans_lt hs)
  have hadj : (W.subdigraph D).adjMatrix =
      ((W.subdigraph (Dᶜ : Set V)ᶜ).adjMatrix).reindex eqD.symm eqD.symm := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrixClass_apply, eqD]
  have h1 : (((W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s).reindex eqD.symm eqD.symm) *
      (1 - s • (W.subdigraph D).adjMatrix) = 1 := by
    rw [hadj]
    have h1' := congrArg (Matrix.reindexAlgEquiv ℝ ℝ eqD.symm) hLH
    simpa [Matrix.coe_reindexAlgEquiv, map_mul, map_sub, map_smul, map_one] using h1'
  have hsub_mat : (W.subdigraph D).growthMatrix s =
      ((W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s).reindex eqD.symm eqD.symm := by
    calc (W.subdigraph D).growthMatrix s
        = 1 * (W.subdigraph D).growthMatrix s := (Matrix.one_mul _).symm
      _ = (((W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s).reindex eqD.symm eqD.symm *
            (1 - s • (W.subdigraph D).adjMatrix)) * (W.subdigraph D).growthMatrix s := by
            rw [h1]
      _ = ((W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s).reindex eqD.symm eqD.symm := by
            rw [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [hsub_mat]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, eqD]

/-- **Fact 1 (`eq:13`, block form)**: recursive block form of the growth matrix when peeling a
subset `D` whose complement `Dᶜ` is final (in particular, a minimal access class `D`). -/
theorem growthMatrix_reindex_of_isFinalSet_compl [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    (hfin : W.IsFinalSet Dᶜ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (W.growthMatrix s).reindex (sumComplEquiv D).symm (sumComplEquiv D).symm =
      Matrix.fromBlocks ((W.subdigraph D).growthMatrix s)
        (s • ((W.subdigraph D).growthMatrix s * X * (W.subdigraph Dᶜ).growthMatrix s))
        0 ((W.subdigraph Dᶜ).growthMatrix s) := by
  classical
  have h := growthMatrix_reindex_of_isFinalSet hfin hs0 hs
  let eqD : D ≃ ((Dᶜ : Set V)ᶜ : Set V) :=
    ⟨fun z ↦ ⟨z.1, by simp⟩,
     fun w ↦ ⟨w.1, by simpa using w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext (x | x) (y | y)
  · have hxy := congrFun₂ h (Sum.inl (eqD x)) (Sum.inl (eqD y))
    have hsub := growthMatrix_subdigraph_compl_compl_apply (W := W) (D := D) hs0 hs x y
      (eqD x).2 (eqD y).2
    simpa [eqD, Matrix.reindex_apply, Matrix.submatrix_apply] using hxy.trans hsub.symm
  · have hxy := congrFun₂ h (Sum.inl (eqD x)) (Sum.inr y)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      complSumEquiv_apply_inl, complSumEquiv_apply_inr, sumComplEquiv_apply_inl,
      sumComplEquiv_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply] at hxy ⊢
    simp_rw [Finset.sum_mul] at hxy ⊢
    have hsum : (∑ x_1 : (Dᶜ : Set V), ∑ x_2 : ((Dᶜ : Set V)ᶜ : Set V),
        (W.subdigraph (Dᶜ : Set V)ᶜ).growthMatrix s (eqD x) x_2 * W.adjMatrix x_2.1 x_1.1 *
          (W.subdigraph Dᶜ).growthMatrix s x_1 y) =
        ∑ x_1 : (Dᶜ : Set V), ∑ x_2 : D,
          (W.subdigraph D).growthMatrix s x x_2 * W.adjMatrix x_2.1 x_1.1 *
            (W.subdigraph Dᶜ).growthMatrix s x_1 y := by
      refine Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv eqD.symm _ _ fun a ↦ ?_
      have ha := growthMatrix_subdigraph_compl_compl_apply (W := W) (D := D) hs0 hs x (eqD.symm a)
        (eqD x).2 a.2
      have ha_eq : (⟨(eqD.symm a).1, a.2⟩ : ((Dᶜ : Set V)ᶜ : Set V)) = a := Subtype.ext rfl
      have ha_x : (⟨x.1, (eqD x).2⟩ : ((Dᶜ : Set V)ᶜ : Set V)) = eqD x := Subtype.ext rfl
      rw [ha_eq, ha_x] at ha
      have hval : (eqD.symm a).1 = a.1 := rfl
      rw [← ha, hval]
    exact hxy.trans (congrArg (s * ·) hsum)
  · simpa [eqD, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun₂ h (Sum.inr x) (Sum.inl (eqD y))
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun₂ h (Sum.inr x) (Sum.inr y)

/-- **Fact 1 (`eq:13`, entrywise)**: entrywise block growth-matrix formulas when peeling a subset
`D` with final complement `Dᶜ`. -/
theorem growthMatrix_of_isFinalSet_compl [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)] (hfin : W.IsFinalSet Dᶜ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    (∀ x y : D, W.growthMatrix s x.1 y.1 = (W.subdigraph D).growthMatrix s x y) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.growthMatrix s x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.growthMatrix s x.1 y.1 = (W.subdigraph Dᶜ).growthMatrix s x y) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)),
        W.growthMatrix s x.1 y.1 =
          s * ((W.subdigraph D).growthMatrix s * X * (W.subdigraph Dᶜ).growthMatrix s) x y) := by
  have h := growthMatrix_reindex_of_isFinalSet_compl hfin hs0 hs
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inr x) (Sum.inr y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using congrFun₂ h (Sum.inl x) (Sum.inr y)

/-- **Fact 1 (`eq:13`) on a final subset `U ⊆ V`**: peeling a minimal access class `D ⊆ U` leaves
`Dᶜ` final in `W.subdigraph U` and gives eq. `(13)` for `H_U(s)`. -/
theorem growthMatrix_peel_final_subset {W : WeightedDigraph V}
    {U : Set V} [Fintype U] [DecidableEq U] {D : Set U} [Fintype D] [Fintype (Dᶜ : Set U)]
    (hfinD : (W.subdigraph U).IsFinalSet Dᶜ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s * (W.subdigraph U).spectralRadius < 1) :
    let X : Matrix D (Dᶜ : Set U) ℝ := Matrix.of fun a b ↦ (W.subdigraph U).adjMatrix a.1 b.1
    ((W.subdigraph U).growthMatrix s).reindex (sumComplEquiv D).symm (sumComplEquiv D).symm =
      Matrix.fromBlocks (((W.subdigraph U).subdigraph D).growthMatrix s)
        (s • (((W.subdigraph U).subdigraph D).growthMatrix s * X *
          ((W.subdigraph U).subdigraph Dᶜ).growthMatrix s))
        0 (((W.subdigraph U).subdigraph Dᶜ).growthMatrix s) :=
  growthMatrix_reindex_of_isFinalSet_compl hfinD hs0 hs

end BlockGrowth

/-! ### 2. Basic chains, height, Remark 4.3 (`rem:1`), and Fact 2 -/

section HeightAndRemark

variable {V : Type*}

private theorem isBasicChain_head_access_tail [Fintype V] {W : WeightedDigraph V} :
    ∀ (D : Set V) (L : List (Set V)),
      W.IsBasicChain (D :: L) → ∀ B ∈ L, D ≠ B ∧ W.ClassAccess D B := by
  intro D L
  induction L generalizing D with
  | nil => intro _ B hB; simp at hB
  | cons B₁ L' ih =>
    intro hchain B hB
    obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hchain
    rw [List.isChain_cons_cons] at hch
    have hD_acc : W.IsAccessClass D := ((W.isBasicClass_def D).mp (hbasic D (by simp))).1
    have hB₁_acc : W.IsAccessClass B₁ := ((W.isBasicClass_def B₁).mp (hbasic B₁ (by simp))).1
    have hchain' : W.IsBasicChain (B₁ :: L') := (W.isBasicChain_def _).mpr
      ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact hch.1
    · have h1 := ih B₁ hchain' B hB'
      have hDB : W.ClassAccess D B := hch.1.2.trans hB₁_acc h1.2
      refine ⟨fun hEq ↦ ?_, hDB⟩
      subst hEq
      exact hch.1.1 (ClassAccess.antisymm hD_acc hB₁_acc hch.1.2 h1.2)

/-- Every basic chain has no duplicate classes. -/
theorem IsBasicChain.nodup [Fintype V] {W : WeightedDigraph V} {L : List (Set V)}
    (hL : W.IsBasicChain L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons D L' ih =>
    refine List.nodup_cons.mpr ⟨fun hmem ↦ (isBasicChain_head_access_tail D L' hL D hmem).1 rfl, ?_⟩
    cases L' with
    | nil => exact List.nodup_nil
    | cons B₁ L'' =>
      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
      rw [List.isChain_cons_cons] at hch
      exact ih ((W.isBasicChain_def _).mpr
        ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩)

/-- Any basic chain has length at most the cardinality of `W.basicClassFinset`. -/
theorem IsBasicChain.length_le_basicClassFinset_card [Fintype V] {W : WeightedDigraph V}
    {L : List (Set V)} (hL : W.IsBasicChain L) : L.length ≤ W.basicClassFinset.card := by
  classical
  have hsub : L.toFinset ⊆ W.basicClassFinset := fun D hD ↦
    (W.mem_basicClassFinset_iff D).mpr
      (((W.isBasicChain_def L).mp hL).2.1 D (List.mem_toFinset.mp hD))
  simpa [List.toFinset_card_of_nodup hL.nodup] using Finset.card_le_card hsub

/-- Any basic chain has length at most `W.height`. -/
theorem IsBasicChain.length_le_height [Fintype V] {W : WeightedDigraph V}
    {L : List (Set V)} (hL : W.IsBasicChain L) : L.length ≤ W.height := by
  rw [W.height_def]
  refine le_csSup ⟨W.basicClassFinset.card, ?_⟩ ⟨L, hL, rfl⟩
  rintro n ⟨L', hL', rfl⟩
  exact hL'.length_le_basicClassFinset_card

/-- If `ρ(W) > 0`, then `1 ≤ W.height` and there exists at least one dominant chain. -/
theorem height_pos_of_spectralRadius_pos [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    1 ≤ W.height ∧ ∃ L : List (Set V), W.IsDominantChain L := by
  classical
  have : Nonempty V := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).1
  obtain ⟨D, hD⟩ := W.exists_isBasicClass
  have h1 : W.IsBasicChain [D] :=
    (W.isBasicChain_def [D]).mpr
      ⟨by simp, fun B hB ↦ by rw [List.mem_singleton.mp hB]; exact hD, List.isChain_singleton D⟩
  have hle : 1 ≤ W.height := by simpa using h1.length_le_height
  let S : Set ℕ := {n : ℕ | ∃ L : List (Set V), W.IsBasicChain L ∧ L.length = n}
  have hne : S.Nonempty := ⟨1, [D], h1, rfl⟩
  have hbdd : BddAbove S := ⟨W.basicClassFinset.card, fun n ⟨L, hL, hn⟩ ↦
    hn ▸ hL.length_le_basicClassFinset_card⟩
  have hmem : W.height ∈ S := by
    rw [W.height_def]
    exact Nat.sSup_mem hne hbdd
  obtain ⟨L, hL, hlen⟩ := hmem
  exact ⟨hle, L, (W.isDominantChain_def L).mpr ⟨hL, hlen⟩⟩

/-- **Remark 4.3 (`rem:1`)**: for a weighted digraph of positive spectral radius, `W.height = 1` if
and only if `W` is an augmented umbrella digraph. -/
theorem height_eq_one_iff_isAugmentedUmbrella [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : W.height = 1 ↔ W.IsAugmentedUmbrella := by
  constructor
  · intro hh
    refine (W.isAugmentedUmbrella_def).mpr ⟨hρ, fun D₁ D₂ h₁ h₂ hacc ↦ ?_⟩
    by_contra hne
    have hchain : W.IsBasicChain [D₁, D₂] := (W.isBasicChain_def [D₁, D₂]).mpr
      ⟨by simp, fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact h₁
          · rw [List.mem_singleton.mp hB']; exact h₂,
        List.isChain_cons_cons.mpr ⟨⟨hne, hacc⟩, List.isChain_singleton D₂⟩⟩
    have h2 := hchain.length_le_height
    rw [hh] at h2
    norm_num at h2
  · intro haug
    obtain ⟨h1, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
    obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
    have hle1 : L.length ≤ 1 := by
      cases L with
      | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
      | cons D₁ t =>
        cases t with
        | nil => simp
        | cons D₂ t' =>
          obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
          rw [List.isChain_cons_cons] at hch
          have h₁ : W.IsBasicClass D₁ := hbasic D₁ (by simp)
          have h₂ : W.IsBasicClass D₂ := hbasic D₂ (by simp)
          exact absurd (((W.isAugmentedUmbrella_def).mp haug).2 D₁ D₂ h₁ h₂ hch.1.2) hch.1.1
    omega

/-- **Fact 2** (via Remark 4.3 + Theorem 3.6 `augmentedUmbrella_residualMatrix`): whenever
`ρ(W) > 0` and `W.height = 1`, `W` has subexponential degree `0`, residual order `1`, and residual
matrix equal to `W.augmentedProjector`. -/
theorem residualMatrix_of_height_eq_one [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (hh : W.height = 1) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧ W.residualMatrix = W.augmentedProjector ∧
      (∀ x y : V, 0 < W.residualMatrix x y ↔
        ∃ B : Set V, W.IsBasicClass B ∧
          (∃ b ∈ B, W.HasAccess x b) ∧ (∃ b' ∈ B, W.HasAccess b' y)) := by
  have haug : W.IsAugmentedUmbrella := (height_eq_one_iff_isAugmentedUmbrella hρ).mp hh
  have hord : W.residualOrder = 1 := augmentedUmbrella_residualOrder_eq_one haug
  have hdeg : W.subexpDegree = 0 := augmentedUmbrella_subexpDegree_eq_zero haug
  have hmat : W.residualMatrix = W.augmentedProjector :=
    augmentedUmbrella_residualMatrix_eq_augmentedProjector haug
  refine ⟨hdeg, hord, hmat, fun x y ↦ ?_⟩
  rw [hmat]
  exact augmentedProjector_pos_iff haug x y

end HeightAndRemark

/-! ### 3. Final-subdigraph transfer, equivalence invariance, and `T*` -/

section FinalSubdigraphTransfer

variable {V : Type*}

private theorem isChain_map {α β : Type*} {f : α → β} {r : α → α → Prop}
    {s : β → β → Prop} (hrs : ∀ a₁ a₂, r a₁ a₂ → s (f a₁) (f a₂)) :
    ∀ L : List α, L.IsChain r → (L.map f).IsChain s
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton (f a)
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hrs a b h.1, isChain_map hrs (b :: t) h.2⟩

/-- Access in a subdigraph on a final set `T` coincides with access in `W`. -/
theorem hasAccess_subdigraph_of_isFinalSet {W : WeightedDigraph V} {T : Set V}
    (hT : W.IsFinalSet T) {x y : T} :
    (W.subdigraph T).HasAccess x y ↔ W.HasAccess x.1 y.1 := by
  have hT' := (W.isFinalSet_def T).mp hT
  constructor
  · intro h
    rw [hasAccess_def] at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ((W.edge_iff b.1 c.1).mpr
        (by simpa [subdigraph_weight] using (edge_iff (W.subdigraph T) b c).mp hbc))
  · intro h
    rw [hasAccess_def] at h ⊢
    suffices ∀ a b : V, Relation.ReflTransGen W.Edge a b → ∀ (ha : a ∈ T) (hb : b ∈ T),
        Relation.ReflTransGen (W.subdigraph T).Edge ⟨a, ha⟩ ⟨b, hb⟩ from
      this x.1 y.1 h x.2 y.2
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @head a c hac _ ih =>
      intro ha hb
      have hc : c ∈ T := hT' a ha c (W.hasAccess_of_edge hac)
      exact Relation.ReflTransGen.head
        ((edge_iff (W.subdigraph T) ⟨a, ha⟩ ⟨c, hc⟩).mpr
          (by simpa [subdigraph_weight] using (edge_iff W a c).mp hac))
        (ih hc hb)

/-- Any induced subdigraph on an access class `D` is strongly connected. -/
theorem isStronglyConnected_subdigraph_of_isAccessClass {W : WeightedDigraph V} {D : Set V}
    (hD : W.IsAccessClass D) : (W.subdigraph D).IsStronglyConnected := by
  rw [WeightedDigraph.isStronglyConnected_def]
  intro x y
  have hxy : W.HasAccess x.1 y.1 :=
    ((W.communicates_def x.1 y.1).mp ((W.mem_accessClass_iff x.1 y.1).mp
      (hD.eq_accessClass x.2 ▸ y.2))).1
  rw [hasAccess_def] at hxy ⊢
  suffices ∀ a b : V, Relation.ReflTransGen W.Edge a b → ∀ (ha : a ∈ D) (hb : b ∈ D),
      Relation.ReflTransGen (W.subdigraph D).Edge ⟨a, ha⟩ ⟨b, hb⟩ from
    this x.1 y.1 hxy x.2 y.2
  intro a b hab
  induction hab with
  | refl => intro _ _; exact Relation.ReflTransGen.refl
  | @tail b c hab' hbc ih =>
    intro ha hc
    have hca : W.HasAccess c a :=
      ((W.communicates_def a c).mp ((W.mem_accessClass_iff a c).mp
        (hD.eq_accessClass ha ▸ hc))).2
    have hb : b ∈ D := by
      rw [hD.eq_accessClass ha, mem_accessClass_iff, communicates_def]
      exact ⟨(W.hasAccess_def a b).mpr hab', (W.hasAccess_of_edge hbc).trans hca⟩
    exact Relation.ReflTransGen.tail (ih ha hb) ((edge_iff (W.subdigraph D) _ _).mpr
      (by simpa [subdigraph_weight] using (edge_iff W b c).mp hbc))

/-- Any access class meeting a final set `T` is contained in `T`. -/
theorem subset_of_isAccessClass_inter_isFinalSet {W : WeightedDigraph V} {T C : Set V}
    (hT : W.IsFinalSet T) (hC : W.IsAccessClass C) {x : V} (hxC : x ∈ C) (hxT : x ∈ T) :
    C ⊆ T := fun y hyC ↦ by
  have hxy : W.HasAccess x y :=
    ((W.communicates_def x y).mp ((W.mem_accessClass_iff x y).mp (hC.eq_accessClass hxC ▸ hyC))).1
  exact (W.isFinalSet_def T).mp hT x hxT y hxy

/-- Access classes of `W.subdigraph T` (for `T` final) correspond bijectively via `Subtype.val ''`
to access classes of `W` contained in `T`. -/
theorem isAccessClass_subdigraph_iff_of_isFinalSet {W : WeightedDigraph V} {T : Set V}
    (hT : W.IsFinalSet T) (C : Set T) :
    (W.subdigraph T).IsAccessClass C ↔ W.IsAccessClass (Subtype.val '' C) := by
  constructor
  · intro hC
    obtain ⟨x, rfl⟩ := ((W.subdigraph T).isAccessClass_def C).mp hC
    refine (W.isAccessClass_def _).mpr ⟨x.1, ?_⟩
    ext y
    simp only [Set.mem_image, mem_accessClass_iff, communicates_def,
      hasAccess_subdigraph_of_isFinalSet hT, Subtype.exists]
    constructor
    · rintro ⟨a, _, ha, rfl⟩; exact ha
    · intro hy
      have hyT : y ∈ T := (W.isFinalSet_def T).mp hT x.1 x.2 y hy.1
      exact ⟨y, hyT, hy, rfl⟩
  · intro hC
    obtain ⟨z, hz⟩ := (W.isAccessClass_def _).mp hC
    have hzne : (Subtype.val '' C).Nonempty := hz ▸ ⟨z, W.mem_accessClass_self z⟩
    obtain ⟨_, ⟨x, hxC, rfl⟩⟩ := hzne
    refine ((W.subdigraph T).isAccessClass_def C).mpr ⟨x, ?_⟩
    have hz_eq : W.accessClass z = W.accessClass x.1 := by
      have hxmem : x.1 ∈ W.accessClass z := hz ▸ ⟨x, hxC, rfl⟩
      exact (W.accessClass_eq_of_mem hxmem).symm
    ext y
    rw [mem_accessClass_iff, communicates_def, hasAccess_subdigraph_of_isFinalSet hT,
      hasAccess_subdigraph_of_isFinalSet hT]
    constructor
    · intro hy
      have hyimg : y.1 ∈ Subtype.val '' C := ⟨y, hy, rfl⟩
      rw [hz, hz_eq, mem_accessClass_iff, communicates_def] at hyimg
      exact hyimg
    · intro hy
      have hyimg : y.1 ∈ Subtype.val '' C := by
        rw [hz, hz_eq, mem_accessClass_iff, communicates_def]
        exact hy
      obtain ⟨y', hy'C, hy'eq⟩ := hyimg
      rwa [show y = y' from Subtype.ext hy'eq.symm]

/-- Class access between access classes of `W.subdigraph T` agrees with class access in `W`. -/
theorem classAccess_subdigraph_iff_of_isFinalSet {W : WeightedDigraph V} {T : Set V}
    (hT : W.IsFinalSet T) (C₁ C₂ : Set T) :
    (W.subdigraph T).ClassAccess C₁ C₂ ↔
      W.ClassAccess (Subtype.val '' C₁) (Subtype.val '' C₂) := by
  rw [(W.subdigraph T).classAccess_def, W.classAccess_def]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩,
      (hasAccess_subdigraph_of_isFinalSet hT).mp hxy⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, hab⟩
    exact ⟨x, hx, y, hy, (hasAccess_subdigraph_of_isFinalSet hT).mpr hab⟩

section EquivInvariance

variable {V₁ V₂ : Type*}

private theorem hasAccess_equiv_of_weight_eq {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y))
    {x y : V₁} (h : W₁.HasAccess x y) : W₂.HasAccess (e x) (e y) := by
  rw [hasAccess_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    exact Relation.ReflTransGen.tail ih
      ((W₂.edge_iff (e c) (e d)).mpr (he c d ▸ (W₁.edge_iff c d).mp hcd))

private theorem hasAccess_equiv_iff {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y)) (x y : V₁) :
    W₁.HasAccess x y ↔ W₂.HasAccess (e x) (e y) :=
  ⟨hasAccess_equiv_of_weight_eq e he, fun h ↦ by
    simpa using hasAccess_equiv_of_weight_eq e.symm
      (fun a b ↦ by simpa using (he (e.symm a) (e.symm b)).symm) h⟩

/-- Spectral radius is invariant under weight-preserving vertex equivalences. -/
theorem spectralRadius_eq_of_equiv [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y)) :
    W₁.spectralRadius = W₂.spectralRadius := by
  classical
  have hmat : W₁.adjMatrix.map Complex.ofReal =
      (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (W₂.adjMatrix.map Complex.ofReal) := by
    ext i j; simp [he]
  have hspec : spectrum ℂ (W₁.adjMatrix.map Complex.ofReal) =
      spectrum ℂ (W₂.adjMatrix.map Complex.ofReal) := by
    rw [hmat, AlgEquiv.spectrum_eq]
  have hofReal : ENNReal.ofReal W₁.spectralRadius = ENNReal.ofReal W₂.spectralRadius := by
    rw [spectralRadius_def, spectralRadius_def,
      Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  exact (ENNReal.ofReal_eq_ofReal_iff W₁.spectralRadius_nonneg W₂.spectralRadius_nonneg).mp hofReal

private theorem height_le_of_equiv [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y)) :
    W₁.height ≤ W₂.height := by
  classical
  rw [W₁.height_def]
  refine csSup_le' ?_
  rintro n ⟨L, hL, rfl⟩
  obtain ⟨hne, hbasic, hch⟩ := (W₁.isBasicChain_def L).mp hL
  have hL' : W₂.IsBasicChain (L.map (e '' ·)) := by
    refine (W₂.isBasicChain_def _).mpr ⟨by simp [hne], fun C hC ↦ ?_, ?_⟩
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      have hC₀_acc := (W₁.isBasicClass_def C₀).mp (hbasic C₀ hC₀) |>.1
      have hC₀_sr := (W₁.isBasicClass_iff_of_fintype C₀).mp (hbasic C₀ hC₀) |>.2
      obtain ⟨x₀, rfl⟩ := (W₁.isAccessClass_def C₀).mp hC₀_acc
      have hacc_img : W₂.IsAccessClass (e '' W₁.accessClass x₀) := by
        refine (W₂.isAccessClass_def _).mpr ⟨e x₀, ?_⟩
        ext y
        simp only [Set.mem_image, mem_accessClass_iff, communicates_def,
          hasAccess_equiv_iff e he]
        exact ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ ha,
          fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩
      refine (W₂.isBasicClass_iff_of_fintype _).mpr ⟨hacc_img, ?_⟩
      rw [← spectralRadius_eq_of_equiv e he, ← hC₀_sr]
      let f : W₁.accessClass x₀ ≃ (e '' W₁.accessClass x₀ : Set V₂) :=
        ⟨fun z ↦ ⟨e z.1, z.1, z.2, rfl⟩,
         fun w ↦ ⟨e.symm w.1, by rcases w.2 with ⟨z, hz, hzw⟩; rw [← hzw]; simpa using hz⟩,
         fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
      exact (spectralRadius_eq_of_equiv f (fun _ _ ↦ by simp [f, subdigraph_weight, he])).symm
    · refine isChain_map (fun C₁ C₂ h ↦ ⟨fun heq ↦ h.1 (e.injective.image_injective heq), ?_⟩)
        L hch
      obtain ⟨a, ha, b, hb, hab⟩ := (W₁.classAccess_def C₁ C₂).mp h.2
      exact (W₂.classAccess_def _ _).mpr
        ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (hasAccess_equiv_iff e he a b).mp hab⟩
  simpa using hL'.length_le_height

/-- Height is invariant under weight-preserving vertex equivalences. -/
theorem height_eq_of_equiv [Fintype V₁] [Fintype V₂]
    {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y)) :
    W₁.height = W₂.height :=
  le_antisymm (height_le_of_equiv e he)
    (height_le_of_equiv e.symm fun x y ↦ by simpa using (he (e.symm x) (e.symm y)).symm)

end EquivInvariance

/-- Induced subdigraph spectral radius agrees under `Subtype.val '' ·`. -/
theorem spectralRadius_subdigraph_image_eq {W : WeightedDigraph V} {T : Set V}
    (C : Set T) [Fintype C] [Fintype (Subtype.val '' C)] :
    ((W.subdigraph T).subdigraph C).spectralRadius =
      (W.subdigraph (Subtype.val '' C)).spectralRadius := by
  let e : C ≃ (Subtype.val '' C) :=
    ⟨fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩,
     fun y ↦ ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩, by
       have h := y.2.choose_spec
       rw [show (⟨y.1, h.2 ▸ y.2.choose.2⟩ : T) = y.2.choose from Subtype.ext h.2.symm]
       exact h.1⟩,
     fun _ ↦ Subtype.ext (Subtype.ext rfl),
     fun _ ↦ Subtype.ext rfl⟩
  exact spectralRadius_eq_of_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]

/-- When `T` is final with `(W.subdigraph T).spectralRadius = W.spectralRadius`, basic classes of
`W.subdigraph T` correspond to basic classes of `W` contained in `T`. -/
theorem isBasicClass_subdigraph_iff_of_isFinalSet [Fintype V] {W : WeightedDigraph V} {T : Set V}
    [Fintype T] (hT : W.IsFinalSet T) (hTρ : (W.subdigraph T).spectralRadius = W.spectralRadius)
    (C : Set T) :
    (W.subdigraph T).IsBasicClass C ↔ W.IsBasicClass (Subtype.val '' C) := by
  classical
  rw [(W.subdigraph T).isBasicClass_iff_of_fintype C, W.isBasicClass_iff_of_fintype _,
    isAccessClass_subdigraph_iff_of_isFinalSet hT C, spectralRadius_subdigraph_image_eq, hTρ]

/-- Basic chains of `W.subdigraph T` (when `T` is final with equal spectral radius) correspond
via `List.map (Subtype.val '' ·)` to basic chains of `W`. -/
theorem isBasicChain_subdigraph_map_of_isFinalSet [Fintype V] {W : WeightedDigraph V} {T : Set V}
    [Fintype T] (hT : W.IsFinalSet T) (hTρ : (W.subdigraph T).spectralRadius = W.spectralRadius)
    {L : List (Set T)} (hL : (W.subdigraph T).IsBasicChain L) :
    W.IsBasicChain (L.map (Subtype.val '' ·)) := by
  obtain ⟨hne, hbasic, hch⟩ := ((W.subdigraph T).isBasicChain_def L).mp hL
  refine (W.isBasicChain_def _).mpr ⟨by simp [hne], fun B hB ↦ ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    exact (isBasicClass_subdigraph_iff_of_isFinalSet hT hTρ C).mp (hbasic C hC)
  · refine isChain_map (fun C₁ C₂ h ↦ ?_) L hch
    exact ⟨fun heq ↦ h.1 (Subtype.val_injective.image_injective heq),
      (classAccess_subdigraph_iff_of_isFinalSet hT C₁ C₂).mp h.2⟩

/-- A basic chain of `W` whose classes all lie in a final set `T` (with equal spectral radius)
pulls back via `Subtype.val ⁻¹'` to a basic chain of `W.subdigraph T`. -/
theorem isBasicChain_preimage_of_isFinalSet [Fintype V] {W : WeightedDigraph V} {T : Set V}
    [Fintype T] (hT : W.IsFinalSet T) (hTρ : (W.subdigraph T).spectralRadius = W.spectralRadius)
    {L : List (Set V)} (hL : W.IsBasicChain L) (hsub : ∀ B ∈ L, B ⊆ T) :
    (W.subdigraph T).IsBasicChain (L.map (fun B ↦ (Subtype.val ⁻¹' B : Set T))) := by
  obtain ⟨hne, hbasic, hch⟩ := (W.isBasicChain_def L).mp hL
  have him : ∀ B ∈ L, Subtype.val '' (Subtype.val ⁻¹' B : Set T) = B := fun B hB ↦ by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hsub B hB hx, hx, rfl⟩⟩
  refine ((W.subdigraph T).isBasicChain_def _).mpr ⟨by simp [hne], fun C hC ↦ ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
    rw [isBasicClass_subdigraph_iff_of_isFinalSet hT hTρ, him B hB]
    exact hbasic B hB
  · suffices ∀ (L' : List (Set V)),
        (∀ B ∈ L', B ⊆ T) →
        L'.IsChain (fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ W.ClassAccess D₁ D₂) →
        (L'.map (fun B ↦ (Subtype.val ⁻¹' B : Set T))).IsChain
          (fun C₁ C₂ ↦ C₁ ≠ C₂ ∧ (W.subdigraph T).ClassAccess C₁ C₂) from
      this L hsub hch
    intro L'
    induction L' with
    | nil => intro _ _; exact List.isChain_nil
    | cons B₁ t ih =>
      intro hsub' hch'
      cases t with
      | nil => exact List.isChain_singleton _
      | cons B₂ t' =>
        rw [List.isChain_cons_cons] at hch'
        rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
        have him₁ : Subtype.val '' (Subtype.val ⁻¹' B₁ : Set T) = B₁ := by
          ext x
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
          exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hsub' B₁ (by simp) hx, hx, rfl⟩⟩
        have him₂ : Subtype.val '' (Subtype.val ⁻¹' B₂ : Set T) = B₂ := by
          ext x
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
          exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hsub' B₂ (by simp) hx, hx, rfl⟩⟩
        refine ⟨⟨fun heq ↦ hch'.1.1 (by rw [← him₁, ← him₂, heq]), ?_⟩, ?_⟩
        · rw [classAccess_subdigraph_iff_of_isFinalSet hT, him₁, him₂]
          exact hch'.1.2
        · exact ih (fun B hB ↦ hsub' B (List.mem_cons_of_mem B₁ hB)) hch'.2

/-- Every basic chain of `W` whose head class meets a final set `T` has all its classes contained
in `T`. -/
theorem basicChain_subset_of_isFinalSet_of_head [Fintype V] {W : WeightedDigraph V} {T : Set V}
    (hT : W.IsFinalSet T) {L : List (Set V)} (hL : W.IsBasicChain L)
    {B₁ : Set V} (hhead : L.head? = some B₁) (hB₁ : B₁ ⊆ T) :
    ∀ B ∈ L, B ⊆ T := by
  cases L with
  | nil => simp at hhead
  | cons B₀ t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hBt
    · exact hB₁
    · obtain ⟨_, hbasic, _⟩ := (W.isBasicChain_def _).mp hL
      have hBacc := ((W.isBasicClass_def B).mp (hbasic B (List.mem_cons_of_mem B₀ hBt))).1
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        (W.classAccess_def B₀ B).mp (isBasicChain_head_access_tail B₀ t hL B hBt).2
      exact subset_of_isAccessClass_inter_isFinalSet hT hBacc hy
        ((W.isFinalSet_def T).mp hT x (hB₁ hx) y hxy)

/-- If `T` is final with `(W.subdigraph T).spectralRadius = W.spectralRadius`, then
`(W.subdigraph T).height ≤ W.height`. -/
theorem height_subdigraph_le_of_isFinalSet [Fintype V] {W : WeightedDigraph V} {T : Set V}
    [Fintype T] (hT : W.IsFinalSet T) (hTρ : (W.subdigraph T).spectralRadius = W.spectralRadius) :
    (W.subdigraph T).height ≤ W.height := by
  by_cases hpos : 0 < (W.subdigraph T).spectralRadius
  · obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hpos
    obtain ⟨hL, hlen⟩ := ((W.subdigraph T).isDominantChain_def L).mp hLdom
    have hL' := isBasicChain_subdigraph_map_of_isFinalSet hT hTρ hL
    have hle := hL'.length_le_height
    simpa [hlen] using hle
  · rw [(W.subdigraph T).height_def]
    refine csSup_le' ?_
    rintro n ⟨L, hL, rfl⟩
    have hL' := isBasicChain_subdigraph_map_of_isFinalSet hT hTρ hL
    simpa using hL'.length_le_height

/-- Peeling a subset `D` with final complement `Dᶜ` satisfying
`(W.subdigraph Dᶜ).spectralRadius = W.spectralRadius` gives
`(W.subdigraph Dᶜ).height ≤ W.height ≤ (W.subdigraph Dᶜ).height + 1`. -/
theorem height_le_succ_subdigraph_compl [Fintype V] {W : WeightedDigraph V} {D : Set V}
    [Fintype (Dᶜ : Set V)] (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius) :
    (W.subdigraph Dᶜ).height ≤ W.height ∧ W.height ≤ (W.subdigraph Dᶜ).height + 1 := by
  refine ⟨height_subdigraph_le_of_isFinalSet hfin hDc_ρ, ?_⟩
  by_cases hρ : 0 < W.spectralRadius
  · obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
    obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
    cases L with
    | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
    | cons B₁ t =>
      by_cases hB₁D : B₁ = D
      · rw [hB₁D] at hL
        cases t with
        | nil =>
          have h1 : (1 : ℕ) ≤ (W.subdigraph Dᶜ).height :=
            (height_pos_of_spectralRadius_pos (hDc_ρ.symm ▸ hρ)).1
          simp only [List.length_singleton] at hlen
          omega
        | cons B₂ t' =>
          obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
          rw [List.isChain_cons_cons] at hch
          have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
            ⟨by simp, fun B hB ↦ hbasic B (List.mem_cons_of_mem D hB), hch.2⟩
          have hB₂sub : B₂ ⊆ Dᶜ := by
            have hB₂acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
            intro y hy hmemD
            exact hch.1.1 (hB₂acc.eq_of_mem_of_mem hD hy hmemD).symm
          have hsub : ∀ B ∈ (B₂ :: t'), B ⊆ Dᶜ :=
            basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂sub
          have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL hsub
          have hle := hpre.length_le_height
          simp only [List.length_map, List.length_cons] at hle hlen
          omega
      · have hB₁sub : B₁ ⊆ Dᶜ := by
          obtain ⟨_, hbasic, _⟩ := (W.isBasicChain_def _).mp hL
          have hB₁acc := ((W.isBasicClass_def B₁).mp (hbasic B₁ (by simp))).1
          intro y hy hmemD
          exact hB₁D (hB₁acc.eq_of_mem_of_mem hD hy hmemD)
        have hsub : ∀ B ∈ (B₁ :: t), B ⊆ Dᶜ :=
          basicChain_subset_of_isFinalSet_of_head hfin hL rfl hB₁sub
        have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL hsub
        have hle := hpre.length_le_height
        simp only [List.length_map] at hle
        omega
  · rw [W.height_def]
    refine csSup_le' ?_
    rintro n ⟨L, hL, rfl⟩
    cases L with
    | nil => exact Nat.zero_le _
    | cons B₁ t =>
      by_cases hB₁D : B₁ = D
      · rw [hB₁D] at hL
        cases t with
        | nil => simp
        | cons B₂ t' =>
          obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
          rw [List.isChain_cons_cons] at hch
          have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
            ⟨by simp, fun B hB ↦ hbasic B (List.mem_cons_of_mem D hB), hch.2⟩
          have hB₂sub : B₂ ⊆ Dᶜ := by
            have hB₂acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
            intro y hy hmemD
            exact hch.1.1 (hB₂acc.eq_of_mem_of_mem hD hy hmemD).symm
          have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL
            (basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂sub)
          simpa using Nat.succ_le_succ hpre.length_le_height
      · have hB₁sub : B₁ ⊆ Dᶜ := by
          obtain ⟨_, hbasic, _⟩ := (W.isBasicChain_def _).mp hL
          have hB₁acc := ((W.isBasicClass_def B₁).mp (hbasic B₁ (by simp))).1
          intro y hy hmemD
          exact hB₁D (hB₁acc.eq_of_mem_of_mem hD hy hmemD)
        have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL
          (basicChain_subset_of_isFinalSet_of_head hfin hL rfl hB₁sub)
        exact le_trans (by simpa using hpre.length_le_height) (Nat.le_succ _)

/-- Repaired §4.2 reachable tail `T* = {y ∈ Dᶜ | ∃ d ∈ D, W.HasAccess d y}` as a subset of `V`.
-/
def reachableFromCompl (W : WeightedDigraph V) (D : Set V) : Set V :=
  {y : V | y ∈ Dᶜ ∧ ∃ d ∈ D, W.HasAccess d y}

theorem reachableFromCompl_def (W : WeightedDigraph V) (D : Set V) :
    W.reachableFromCompl D = {y : V | y ∈ Dᶜ ∧ ∃ d ∈ D, W.HasAccess d y} := by rfl

@[simp]
theorem mem_reachableFromCompl_iff (W : WeightedDigraph V) (D : Set V) (y : V) :
    y ∈ W.reachableFromCompl D ↔ y ∈ Dᶜ ∧ ∃ d ∈ D, W.HasAccess d y := by rfl

/-- Repaired §4.2 reachable tail `T*` viewed as a subset of `(Dᶜ : Set V)`. -/
def reachableFromInCompl (W : WeightedDigraph V) (D : Set V) : Set (Dᶜ : Set V) :=
  {y : (Dᶜ : Set V) | ∃ d ∈ D, W.HasAccess d y.1}

theorem reachableFromInCompl_def (W : WeightedDigraph V) (D : Set V) :
    W.reachableFromInCompl D = {y : (Dᶜ : Set V) | ∃ d ∈ D, W.HasAccess d y.1} := by rfl

@[simp]
theorem mem_reachableFromInCompl_iff (W : WeightedDigraph V) (D : Set V) (y : (Dᶜ : Set V)) :
    y ∈ W.reachableFromInCompl D ↔ ∃ d ∈ D, W.HasAccess d y.1 := by rfl

/-- The reachable tail `T*` is final in `W.subdigraph Dᶜ`. -/
theorem isFinalSet_reachableFrom_in_compl (W : WeightedDigraph V) (D : Set V) :
    (W.subdigraph Dᶜ).IsFinalSet (W.reachableFromInCompl D) := by
  rw [WeightedDigraph.isFinalSet_def]
  intro y hy z hyz
  obtain ⟨d, hd, hdy⟩ := (W.mem_reachableFromInCompl_iff D y).mp hy
  have hyz' : W.HasAccess y.1 z.1 := by
    rw [hasAccess_def] at hyz ⊢
    induction hyz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ((W.edge_iff b.1 c.1).mpr
        (by simpa [subdigraph_weight] using (edge_iff (W.subdigraph Dᶜ) b c).mp hbc))
  exact (W.mem_reachableFromInCompl_iff D z).mpr ⟨d, hd, hdy.trans hyz'⟩

/-- When `Dᶜ` is final in `W`, the reachable tail `T*` is also final in `W`. -/
theorem isFinalSet_reachableFromCompl {W : WeightedDigraph V} {D : Set V}
    (hfin : W.IsFinalSet Dᶜ) : W.IsFinalSet (W.reachableFromCompl D) := by
  rw [W.isFinalSet_def]
  intro y hy z hyz
  obtain ⟨hyD, d, hd, hdy⟩ := (W.mem_reachableFromCompl_iff D y).mp hy
  exact ⟨(W.isFinalSet_def Dᶜ).mp hfin y hyD z hyz, d, hd, hdy.trans hyz⟩

/-- Repaired §4.2 height bound for `T*`: when `D` is a basic minimal access class with `Dᶜ` final
and `ρ(T*) = ρ(W)`, the subdigraph on `T*` satisfies `height(T*) + 1 ≤ height(W)` (and hence
`height(T*) < height(W)`). -/
theorem height_subdigraph_reachableFrom_lt [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    [Fintype (W.reachableFromCompl D)]
    (hDρ : ∀ [Fintype D], (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hTρ : (W.subdigraph (W.reachableFromCompl D)).spectralRadius = W.spectralRadius) :
    (W.subdigraph (W.reachableFromCompl D)).height + 1 ≤ W.height ∧
      (W.subdigraph (W.reachableFromCompl D)).height < W.height := by
  classical
  have hDbasic : W.IsBasicClass D := (W.isBasicClass_def D).mpr ⟨hD, fun {_} ↦ by convert hDρ⟩
  have hTfin : W.IsFinalSet (W.reachableFromCompl D) := isFinalSet_reachableFromCompl hfin
  obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos (hTρ.symm ▸ hρ)
  obtain ⟨hL, hlen⟩ := ((W.subdigraph (W.reachableFromCompl D)).isDominantChain_def L).mp hLdom
  have hL_W := isBasicChain_subdigraph_map_of_isFinalSet hTfin hTρ hL
  cases L with
  | nil => exact absurd rfl (((W.subdigraph _).isBasicChain_def []).mp hL).1
  | cons C₁ t =>
    have hC₁_ne : C₁.Nonempty :=
      (((W.subdigraph _).isBasicClass_def C₁).mp
        ((((W.subdigraph _).isBasicChain_def _).mp hL).2.1 C₁ (by simp))).1.nonempty
    obtain ⟨y₁, hy₁⟩ := hC₁_ne
    obtain ⟨hy₁D, d, hd, hdy₁⟩ := (W.mem_reachableFromCompl_iff D y₁.1).mp y₁.2
    let B₁ : Set V := Subtype.val '' C₁
    have hy₁_mem : y₁.1 ∈ B₁ := ⟨y₁, hy₁, rfl⟩
    have hDB₁_ne : D ≠ B₁ := fun heq ↦ hy₁D ((Set.ext_iff.mp heq y₁.1).mpr hy₁_mem)
    have hDB₁_acc : W.ClassAccess D B₁ :=
      (W.classAccess_def D B₁).mpr ⟨d, hd, y₁.1, hy₁_mem, hdy₁⟩
    obtain ⟨_, hbasicW, hchW⟩ := (W.isBasicChain_def _).mp hL_W
    have hDL : W.IsBasicChain (D :: (C₁ :: t).map (Subtype.val '' ·)) := by
      refine (W.isBasicChain_def _).mpr ⟨by simp, fun B hB ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact hDbasic
        · exact hbasicW B hB'
      · simp only [List.map_cons] at hchW ⊢
        exact List.isChain_cons_cons.mpr ⟨⟨hDB₁_ne, hDB₁_acc⟩, hchW⟩
    have hle := hDL.length_le_height
    simp only [List.length_cons, List.length_map] at hle hlen
    omega

/-- Companion height bound for `(W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)`. -/
theorem height_subdigraph_reachableFrom_in_compl_lt [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    [Fintype (W.reachableFromInCompl D)]
    (hDρ : ∀ [Fintype D], (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hTρ : ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).spectralRadius =
      W.spectralRadius) :
    ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).height + 1 ≤ W.height ∧
      ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).height < W.height := by
  classical
  let _ : Fintype (W.reachableFromCompl D) := Fintype.ofFinite _
  let e : (W.reachableFromInCompl D) ≃ (W.reachableFromCompl D) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
     fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hsr_eq : ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).spectralRadius =
      (W.subdigraph (W.reachableFromCompl D)).spectralRadius :=
    spectralRadius_eq_of_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]
  have hh_eq : ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).height =
      (W.subdigraph (W.reachableFromCompl D)).height :=
    height_eq_of_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]
  rw [hh_eq]
  exact height_subdigraph_reachableFrom_lt hρ hD hfin hDρ (hsr_eq.symm.trans hTρ)

end FinalSubdigraphTransfer

/-! ### 4. Chain access, reachable-tail growth entries, and minimal-class helpers -/

section ChainAndReachabilityHelpers

variable {V : Type*}

/-- If `x ∈ D`, `y ∉ D`, and `W.HasAccess x y`, there is an edge from `D` to `Dᶜ` along a path
reaching `y`. -/
theorem exists_edge_cross_of_hasAccess {W : WeightedDigraph V} {D : Set V} {x y : V}
    (hx : x ∈ D) (hy : y ∉ D) (hxy : W.HasAccess x y) :
    ∃ d ∈ D, ∃ u ∈ Dᶜ, W.Edge d u ∧ W.HasAccess u y := by
  rw [hasAccess_def] at hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hx hy
  | @head a c hac hcy ih =>
    by_cases hc : c ∈ D
    · exact ih hc
    · exact ⟨a, hx, c, hc, hac, (W.hasAccess_def c y).mpr hcy⟩

/-- In a strongly connected weighted digraph, every entry of `W.growthMatrix s` is strictly
positive for `0 < s` with `s * W.spectralRadius < 1`. -/
theorem growthMatrix_pos_of_isStronglyConnected [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) {s : ℝ} (hs0 : 0 < s)
    (hs : s * W.spectralRadius < 1) (x y : V) : 0 < W.growthMatrix s x y := by
  have hacc := (W.isStronglyConnected_def).mp hconn x y
  have hpow : ∃ k : ℕ, 0 < (W.adjMatrix ^ k) x y := by
    rw [hasAccess_def] at hacc
    induction hacc with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      have hbc_pos : 0 < W.adjMatrix b c := by
        simpa [adjMatrix_apply] using (W.edge_iff b c).mp hbc
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun z _ ↦
        mul_nonneg (pow_apply_nonneg W.adjMatrix_nonneg k x z) (W.adjMatrix_nonneg z c))
        ⟨b, Finset.mem_univ b, mul_pos hk hbc_pos⟩
  obtain ⟨k, hk⟩ := hpow
  have hsum := W.summable_growthMatrix hs0.le hs
  rw [W.growthMatrix_apply_eq_tsum s hsum x y]
  have heval : Continuous (fun M : Matrix V V ℝ ↦ M x y) :=
    (continuous_apply y).comp (continuous_apply x)
  let φ : Matrix V V ℝ →+ ℝ := AddMonoidHom.mk' (fun M : Matrix V V ℝ ↦ M x y) (fun _ _ ↦ rfl)
  have hsum_xy : Summable fun j : ℕ ↦ (W.adjMatrix ^ j) x y * s ^ j := by
    refine (hsum.hasSum.map φ heval).summable.congr fun j ↦ ?_
    change (s ^ j • (W.adjMatrix ^ j)) x y = (W.adjMatrix ^ j) x y * s ^ j
    simp [mul_comm]
  refine lt_of_lt_of_le (mul_pos hk (pow_pos hs0 k)) ?_
  exact le_hasSum hsum_xy.hasSum k fun j _ ↦
    mul_nonneg (pow_apply_nonneg W.adjMatrix_nonneg j x y) (pow_nonneg hs0.le j)

/-- When `Dᶜ` is final, `W.spectralRadius = max ρ(D) ρ(Dᶜ)`. -/
theorem spectralRadius_eq_max_of_isFinalSet_compl [Fintype V] {W : WeightedDigraph V}
    {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)] (hfin : W.IsFinalSet Dᶜ) :
    W.spectralRadius = max (W.subdigraph D).spectralRadius (W.subdigraph Dᶜ).spectralRadius := by
  classical
  let _ : Fintype ((Dᶜ : Set V)ᶜ : Set V) := Fintype.ofFinite _
  let eqD : D ≃ ((Dᶜ : Set V)ᶜ : Set V) :=
    ⟨fun z ↦ ⟨z.1, by simp⟩, fun w ↦ ⟨w.1, by simpa using w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hD_eq : (W.subdigraph D).spectralRadius = (W.subdigraph (Dᶜ : Set V)ᶜ).spectralRadius :=
    spectralRadius_eq_of_equiv eqD fun _ _ ↦ by simp [eqD, subdigraph_weight]
  rw [hD_eq]
  exact spectralRadius_eq_max_of_isFinalSet hfin

/-- When `2 ≤ W.height` and `D` is a minimal access class (`W.IsFinalSet Dᶜ`), the complement
subdigraph `W.subdigraph Dᶜ` retains spectral radius `W.spectralRadius`. -/
theorem minimal_accessClass_compl_spectralRadius_eq [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (hh : 2 ≤ W.height) {D : Set V} [Fintype (Dᶜ : Set V)]
    (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ) :
    (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius := by
  classical
  obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
  obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
  cases L with
  | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
  | cons B₁ t =>
    cases t with
    | nil => simp only [List.length_singleton] at hlen; omega
    | cons B₂ t' =>
      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
      rw [List.isChain_cons_cons] at hch
      have hB₁_acc := ((W.isBasicClass_def B₁).mp (hbasic B₁ (by simp))).1
      have hB₂_basic := hbasic B₂ (by simp)
      have hB₂_acc := ((W.isBasicClass_def B₂).mp hB₂_basic).1
      have hB₂_ne : B₂ ≠ D := by
        intro hEq
        rw [hEq] at hch
        exact hch.1.1 ((isFinalSet_compl_iff_minimal_accessClass hD).mp hfin B₁ hB₁_acc hch.1.2)
      have hB₂_sub : B₂ ⊆ Dᶜ := fun y hy hyD ↦ hB₂_ne (hB₂_acc.eq_of_mem_of_mem hD hy hyD)
      let C₂ : Set (Dᶜ : Set V) := Subtype.val ⁻¹' B₂
      have him : Subtype.val '' C₂ = B₂ := by
        ext x
        simp only [C₂, Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hB₂_sub hx, hx, rfl⟩⟩
      let _ : Fintype B₂ := Fintype.ofFinite _
      let _ : Fintype C₂ := Fintype.ofFinite _
      let _ : Fintype (Subtype.val '' C₂) := Fintype.ofFinite _
      have hB₂_sr : (W.subdigraph B₂).spectralRadius = W.spectralRadius :=
        ((W.isBasicClass_iff_of_fintype B₂).mp hB₂_basic).2
      have hC₂_sr : ((W.subdigraph Dᶜ).subdigraph C₂).spectralRadius = W.spectralRadius := by
        rw [spectralRadius_subdigraph_image_eq C₂]
        let e' : (Subtype.val '' C₂) ≃ B₂ :=
          ⟨fun x ↦ ⟨x.1, him ▸ x.2⟩, fun y ↦ ⟨y.1, him.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact (spectralRadius_eq_of_equiv e' fun _ _ ↦ by simp [e', subdigraph_weight]).trans
          hB₂_sr
      exact le_antisymm (W.spectralRadius_subdigraph_le Dᶜ)
        (hC₂_sr ▸ (W.subdigraph Dᶜ).spectralRadius_subdigraph_le C₂)

/-- The head class of a basic chain has class access to its last class. -/
theorem classAccess_head_getLast_of_isBasicChain [Fintype V] {W : WeightedDigraph V} :
    ∀ L : List (Set V), W.IsBasicChain L →
      ∀ B₁ Bh : Set V, L.head? = some B₁ → L.getLast? = some Bh → W.ClassAccess B₁ Bh := by
  intro L
  induction L with
  | nil => intro hL _ _ hhead _; exact absurd rfl ((W.isBasicChain_def []).mp hL).1
  | cons B₀ t ih =>
    intro hL B₁ Bh hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ClassAccess.refl ((W.isBasicClass_def B₀).mp
        (((W.isBasicChain_def _).mp hL).2.1 B₀ (by simp))).1
    | cons B₂ t' =>
      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
      rw [List.isChain_cons_cons] at hch
      have htail : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
        ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem B₀ hC), hch.2⟩
      have hB₂_acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
      exact hch.1.2.trans hB₂_acc (ih htail B₂ Bh rfl (by simpa using hlast))

/-- Every vertex in the head class of a basic chain accesses every vertex in its last class. -/
theorem hasAccess_of_isBasicChain [Fintype V] {W : WeightedDigraph V} {L : List (Set V)}
    (hL : W.IsBasicChain L) {B₁ Bh : Set V} (hhead : L.head? = some B₁)
    (hlast : L.getLast? = some Bh) {a b : V} (ha : a ∈ B₁) (hb : b ∈ Bh) :
    W.HasAccess a b := by
  have hbasic := ((W.isBasicChain_def L).mp hL).2.1
  have hB₁_acc := ((W.isBasicClass_def B₁).mp (hbasic B₁ (List.mem_of_head? hhead))).1
  have hBh_acc := ((W.isBasicClass_def Bh).mp (hbasic Bh (List.mem_of_getLast? hlast))).1
  exact (W.classAccess_iff_forall hB₁_acc hBh_acc).mp
    (classAccess_head_getLast_of_isBasicChain L hL B₁ Bh hhead hlast) a ha b hb

/-- In a `Nodup` list of length `≥ 2`, the head element differs from the last element. -/
theorem head_ne_getLast_of_nodup_ge_two {α : Type*} {L : List α} (hnd : L.Nodup)
    (hlen : 2 ≤ L.length) {a b : α} (ha : L.head? = some a) (hb : L.getLast? = some b) :
    a ≠ b := by
  cases L with
  | nil => simp at hlen
  | cons x t =>
    cases t with
    | nil => simp at hlen
    | cons y t' =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      rw [List.nodup_cons] at hnd
      intro heq
      subst heq
      exact hnd.1 (List.mem_of_getLast? (by simpa using hb))

/-- Equivalence between dominant-chain reachability and single-basic-class reachability when
`W.height = 1`. -/
theorem exists_dominantChain_iff_of_height_eq_one [Fintype V] {W : WeightedDigraph V}
    (hh : W.height = 1) (x y : V) :
    (∃ L : List (Set V), W.IsDominantChain L ∧
      (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x a) ∧
      (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y)) ↔
      ∃ B : Set V, W.IsBasicClass B ∧
        (∃ b ∈ B, W.HasAccess x b) ∧ (∃ b' ∈ B, W.HasAccess b' y) := by
  constructor
  · rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, ⟨Bh, hBh, b, hb, hby⟩⟩
    obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
    cases L with
    | nil => simp [hh] at hlen
    | cons B t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hBh
        subst hB₁ hBh
        exact ⟨B, ((W.isBasicChain_def [B]).mp hL).2.1 B (by simp),
          ⟨a, ha, hxa⟩, ⟨b, hb, hby⟩⟩
      | cons _ _ => simp [hh] at hlen
  · rintro ⟨B, hB, ⟨a, ha, hxa⟩, ⟨b, hb, hby⟩⟩
    refine ⟨[B], (W.isDominantChain_def [B]).mpr ⟨(W.isBasicChain_def [B]).mpr
      ⟨by simp, fun C hC ↦ by rw [List.mem_singleton.mp hC]; exact hB,
        List.isChain_singleton B⟩, by simp [hh]⟩,
      ⟨B, by simp, a, ha, hxa⟩, ⟨B, by simp, b, hb, hby⟩⟩

/-- When `2 ≤ W.height` and `D` is a minimal access class (`W.IsFinalSet Dᶜ`), no dominant chain
of `W` can reach a vertex `y ∈ D` from its terminal basic class. -/
theorem not_exists_dominantChain_last_access_of_isFinalSet_compl [Fintype V]
    {W : WeightedDigraph V} (hh2 : 2 ≤ W.height) {D : Set V} (hD : W.IsAccessClass D)
    (hfin : W.IsFinalSet Dᶜ) {y : V} (hyD : y ∈ D)
    {L : List (Set V)} (hLdom : W.IsDominantChain L)
    {Bh : Set V} (hBh : Bh ∈ L.getLast?) {b : V} (hb : b ∈ Bh) (hby : W.HasAccess b y) :
    False := by
  obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
  have ⟨B₁, hB₁⟩ : ∃ B₁, L.head? = some B₁ := by
    cases L with
    | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
    | cons B₁ _ => exact ⟨B₁, rfl⟩
  have hne_end := head_ne_getLast_of_nodup_ge_two hL.nodup (hlen ▸ hh2) hB₁ hBh
  have hBh_basic := ((W.isBasicChain_def L).mp hL).2.1 Bh (List.mem_of_getLast? hBh)
  have hBh_acc := ((W.isBasicClass_def Bh).mp hBh_basic).1
  have hBh_ne : Bh ≠ D := by
    intro hEq
    have hacc := classAccess_head_getLast_of_isBasicChain L hL B₁ Bh hB₁ hBh
    rw [hEq] at hacc hne_end
    have hB₁_acc := ((W.isBasicClass_def B₁).mp
      (((W.isBasicChain_def L).mp hL).2.1 B₁ (List.mem_of_head? hB₁))).1
    exact hne_end ((isFinalSet_compl_iff_minimal_accessClass hD).mp hfin B₁ hB₁_acc hacc)
  have hBh_sub : Bh ⊆ Dᶜ := fun z hz hzD ↦ hBh_ne (hBh_acc.eq_of_mem_of_mem hD hz hzD)
  exact ((W.isFinalSet_def Dᶜ).mp hfin b (hBh_sub hb) y hby) hyD

/-- Dominant-chain reachability between vertices `x, y ∈ Dᶜ` transfers to `W.subdigraph Dᶜ` when
`Dᶜ` is final with equal spectral radius and equal height. -/
theorem exists_dominantChain_subdigraph_compl_iff [Fintype V] {W : WeightedDigraph V}
    {D : Set V} [Fintype (Dᶜ : Set V)] (hfin : W.IsFinalSet Dᶜ)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hh_eq : W.height = (W.subdigraph Dᶜ).height) (x y : (Dᶜ : Set V)) :
    (∃ L' : List (Set (Dᶜ : Set V)), (W.subdigraph Dᶜ).IsDominantChain L' ∧
      (∃ C₁ ∈ L'.head?, ∃ a ∈ C₁, (W.subdigraph Dᶜ).HasAccess x a) ∧
      (∃ Ch ∈ L'.getLast?, ∃ b ∈ Ch, (W.subdigraph Dᶜ).HasAccess b y)) ↔
    (∃ L : List (Set V), W.IsDominantChain L ∧
      (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x.1 a) ∧
      (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y.1)) := by
  let WDc := W.subdigraph Dᶜ
  constructor
  · rintro ⟨L', hL'dom, ⟨C₁, hC₁, a, ha, hxa⟩, ⟨Ch, hCh, b, hb, hby⟩⟩
    obtain ⟨hL', hL'len⟩ := (WDc.isDominantChain_def L').mp hL'dom
    let L := L'.map (Subtype.val '' ·)
    refine ⟨L, (W.isDominantChain_def L).mpr
      ⟨isBasicChain_subdigraph_map_of_isFinalSet hfin hDc_ρ hL',
        by simp [L, hL'len, hh_eq, WDc]⟩, ?_, ?_⟩
    · exact ⟨Subtype.val '' C₁,
        (by rw [show L = _ from rfl, List.head?_map]; exact Option.mem_map_of_mem _ hC₁),
        a.1, ⟨a, ha, rfl⟩, (hasAccess_subdigraph_of_isFinalSet hfin).mp hxa⟩
    · exact ⟨Subtype.val '' Ch,
        (by rw [show L = _ from rfl, List.getLast?_map]; exact Option.mem_map_of_mem _ hCh),
        b.1, ⟨b, hb, rfl⟩, (hasAccess_subdigraph_of_isFinalSet hfin).mp hby⟩
  · rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, ⟨Bh, hBh, b, hb, hby⟩⟩
    obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
    have haDc : a ∈ Dᶜ := (W.isFinalSet_def Dᶜ).mp hfin x.1 x.2 a hxa
    have hB₁_acc := ((W.isBasicClass_def B₁).mp
      (((W.isBasicChain_def L).mp hL).2.1 B₁ (List.mem_of_head? hB₁))).1
    have hsub := basicChain_subset_of_isFinalSet_of_head hfin hL hB₁
      (subset_of_isAccessClass_inter_isFinalSet hfin hB₁_acc ha haDc)
    let L' := L.map (fun B ↦ (Subtype.val ⁻¹' B : Set (Dᶜ : Set V)))
    have hL'dom : WDc.IsDominantChain L' := (WDc.isDominantChain_def L').mpr
      ⟨isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL hsub, by simp [L', hlen, hh_eq, WDc]⟩
    have hbDc : b ∈ Dᶜ := hsub Bh (List.mem_of_getLast? hBh) hb
    exact ⟨L', hL'dom,
      ⟨Subtype.val ⁻¹' B₁,
        (by rw [show L' = _ from rfl, List.head?_map]; exact Option.mem_map_of_mem _ hB₁),
        ⟨a, haDc⟩, ha, (hasAccess_subdigraph_of_isFinalSet hfin).mpr hxa⟩,
      ⟨Subtype.val ⁻¹' Bh,
        (by rw [show L' = _ from rfl, List.getLast?_map]; exact Option.mem_map_of_mem _ hBh),
        ⟨b, hbDc⟩, hb, (hasAccess_subdigraph_of_isFinalSet hfin).mpr hby⟩⟩

/-- For `y ∈ Dᶜ \ T*`, the growth-matrix entry `W.growthMatrix s x.1 y.1` vanishes identically for
`0 ≤ s` with `s * W.spectralRadius < 1`. -/
theorem growthMatrix_entry_eq_zero_of_not_mem_reachableFromInCompl
    [Fintype V] [DecidableEq V] {W : WeightedDigraph V} {D : Set V}
    (hfin : W.IsFinalSet Dᶜ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s * W.spectralRadius < 1) {x : D} {y : (Dᶜ : Set V)}
    (hy : y ∉ W.reachableFromInCompl D) : W.growthMatrix s x.1 y.1 = 0 := by
  classical
  let _ : Fintype D := Fintype.ofFinite _
  let _ : Fintype (Dᶜ : Set V) := Fintype.ofFinite _
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let Tstar := W.reachableFromInCompl D
  let _ : Fintype Tstar := Fintype.ofFinite _
  let _ : Fintype (Tstarᶜ : Set (Dᶜ : Set V)) := Fintype.ofFinite _
  have hTfin := isFinalSet_reachableFrom_in_compl W D
  have hsDc : s * WDc.spectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le Dᶜ) hs0).trans_lt hs
  rw [(growthMatrix_of_isFinalSet_compl hfin hs0 hs).2.2.2 x y, Matrix.mul_apply]
  refine mul_eq_zero_of_right s (Finset.sum_eq_zero fun z _ ↦ ?_)
  by_cases hz : z ∈ Tstar
  · have hzc : WDc.growthMatrix s z y = 0 := by
      simpa using (growthMatrix_of_isFinalSet hTfin hs0 hsDc).2.1 ⟨z, hz⟩ ⟨y, hy⟩
    rw [hzc, mul_zero]
  · have hsum0 : (WD.growthMatrix s *
        (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)) x z = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hadj : W.adjMatrix d.1 z.1 = 0 := by
        rw [adjMatrix_apply]
        by_contra hne
        have hpos : 0 < W.weight d.1 z.1 :=
          lt_of_le_of_ne (W.weight_nonneg d.1 z.1) (Ne.symm hne)
        exact hz ((W.mem_reachableFromInCompl_iff D z).mpr
          ⟨d.1, d.2, W.hasAccess_of_edge ((W.edge_iff d.1 z.1).mpr hpos)⟩)
      rw [Matrix.of_apply, hadj, mul_zero]
    rw [hsum0, zero_mul]

/-- For `u ∈ T*`, the growth-matrix entry `W.growthMatrix s x.1 u.1.1` factors through
`W.subdigraph D` and `(W.subdigraph Dᶜ).subdigraph T*`. -/
theorem growthMatrix_entry_eq_reachableFromInCompl
    [Fintype V] [DecidableEq V] {W : WeightedDigraph V} {D : Set V}
    (hfin : W.IsFinalSet Dᶜ) [Fintype D] [Fintype (W.reachableFromInCompl D)]
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1)
    (x : D) (u : W.reachableFromInCompl D) :
    let A : Matrix D (W.reachableFromInCompl D) ℝ := Matrix.of fun d v ↦ W.adjMatrix d.1 v.1.1
    W.growthMatrix s x.1 u.1.1 =
      s * ((W.subdigraph D).growthMatrix s * A *
        ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).growthMatrix s) x u := by
  classical
  let _ : Fintype (Dᶜ : Set V) := Fintype.ofFinite _
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let Tstar := W.reachableFromInCompl D
  let _ : Fintype (Tstarᶜ : Set (Dᶜ : Set V)) := Fintype.ofFinite _
  have hTfin := isFinalSet_reachableFrom_in_compl W D
  have hsDc : s * WDc.spectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (W.spectralRadius_subdigraph_le Dᶜ) hs0).trans_lt hs
  rw [(growthMatrix_of_isFinalSet_compl hfin hs0 hs).2.2.2 x u.1]
  refine congrArg (s * ·) ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsplit := Fintype.sum_equiv (complSumEquiv Tstar) _
    (fun z : (Dᶜ : Set V) ↦
      (WD.growthMatrix s * (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)) x z *
        WDc.growthMatrix s z u.1)
    (fun _ ↦ rfl)
  rw [← hsplit, Fintype.sum_sum_type]
  have hleft : (∑ z : (Tstarᶜ : Set (Dᶜ : Set V)),
      (WD.growthMatrix s *
        (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)) x
          (complSumEquiv Tstar (Sum.inl z)) *
        WDc.growthMatrix s (complSumEquiv Tstar (Sum.inl z)) u.1) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hsum0 : (WD.growthMatrix s *
        (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)) x w.1 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hadj : W.adjMatrix d.1 w.1.1 = 0 := by
        rw [adjMatrix_apply]
        by_contra hne
        have hpos : 0 < W.weight d.1 w.1.1 :=
          lt_of_le_of_ne (W.weight_nonneg d.1 w.1.1) (Ne.symm hne)
        exact w.2 ((W.mem_reachableFromInCompl_iff D w.1).mpr
          ⟨d.1, d.2, W.hasAccess_of_edge ((W.edge_iff d.1 w.1.1).mpr hpos)⟩)
      rw [Matrix.of_apply, hadj, mul_zero]
    rw [complSumEquiv_apply_inl, hsum0, zero_mul]
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [complSumEquiv_apply_inr, (growthMatrix_of_isFinalSet hTfin hs0 hsDc).2.2.1 v u]
  simp only [Matrix.mul_apply, Matrix.of_apply, WD]

end ChainAndReachabilityHelpers

end WeightedDigraph

end Papers.arxiv_2410_01863
