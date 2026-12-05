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

public import Papers.arxiv_2410_01863.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Spectral Decomposition, Resolvent Asymptotics, and Residual Matrix

Block-triangular spectral decomposition of weighted digraphs into access classes, the generalized
eigenspace spectral projector at `ρ(W)`, the resolvent Laurent expansion near `ρ(W)⁻¹`,
Proposition 2.2 (`prop:1`) establishing existence and uniqueness of the residual triple
`(ρ(W)⁻¹, h, Θ)`, and the aperiodic matrix-power asymptotic `((C(k, h - 1) ρ^k)⁻¹ • F^k) → Θ`.

## Main declarations

* Block-triangular spectrum & access-class spectral radius:
  `WeightedDigraph.charpoly_eq_mul_of_isFinalSet`,
  `WeightedDigraph.spectrum_eq_union_of_isFinalSet`,
  `WeightedDigraph.spectralRadius_eq_max_of_isFinalSet`, `WeightedDigraph.exists_isFinalClass`,
  `WeightedDigraph.spectrum_eq_iUnion_accessClass`, `WeightedDigraph.spectralRadius_subdigraph_le`,
  `WeightedDigraph.spectralRadius_eq_sup_accessClass`, `WeightedDigraph.exists_isBasicClass`,
  `WeightedDigraph.isIrreducible_subdigraph_of_pos_spectralRadius`,
  `WeightedDigraph.spectrum_eq_rho_of_norm_eq_of_aperiodic`.
* Generalized eigenspace projector & resolvent limit:
  `WeightedDigraph.complexLin`, `WeightedDigraph.genEigenspaceRho`,
  `WeightedDigraph.genEigenspaceIndexRho`, `WeightedDigraph.genEigenspaceCompl`,
  `WeightedDigraph.spectralProjRho`, `WeightedDigraph.nilpotentRho`,
  `WeightedDigraph.isCompl_genEigenspaceRho`, `WeightedDigraph.one_le_genEigenspaceIndexRho`,
  `WeightedDigraph.nilpotentRho_pow_eq_zero`,
  `WeightedDigraph.nilpotentRho_pow_pred_mul_spectralProjRho_ne_zero`,
  `WeightedDigraph.tendsto_pow_sub_smul_growthMatrix_map_ofReal`.
* Proposition 2.2 (`prop:1`) & aperiodic power asymptotic:
  `WeightedDigraph.existsUnique_isResidualTriple`,
  `WeightedDigraph.isResidualTriple_residualMatrix`,
  `WeightedDigraph.residualOrder_eq_genEigenspaceIndexRho`,
  `WeightedDigraph.residualOrder_eq_minpoly_rootMultiplicity`,
  `WeightedDigraph.residualMatrix_map_ofReal`, `WeightedDigraph.adjMatrix_mul_residualMatrix`,
  `WeightedDigraph.residualMatrix_mul_adjMatrix`, `WeightedDigraph.residualMatrix_nonneg`,
  `WeightedDigraph.residualMatrix_ne_zero`, `WeightedDigraph.residualOrder_pos`,
  `WeightedDigraph.tendsto_residualMatrix`,
  `WeightedDigraph.tendsto_pow_sub_mul_growthMatrix_entry`,
  `WeightedDigraph.tendsto_pow_sub_mul_growthMatrix_entry_eq_zero_of_lt`,
  `WeightedDigraph.residualMatrix_pos_iff_exists_pos_limit`,
  `WeightedDigraph.tendsto_div_choose_pow_adjMatrix_of_aperiodic`.
-/

public section

open Filter Matrix Polynomial Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### Private matrix, spectrum, and continuity helpers -/

section PrivateHelpers

variable {V : Type*}

private theorem tendsto_finset_sum_aux {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem idem_pow_eq {R : Type*} [Monoid R] {e : R} (he : e * e = e) {k : ℕ} (hk : 1 ≤ k) :
    e ^ k = e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, he]

private theorem tendsto_one_sub_mul_pow_zero {r : ℝ} (hr : r ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d) (nhdsWithin r (Set.Ioo 0 r)) (𝓝 0) := by
  have hc : Continuous fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d :=
    (continuous_const.sub (continuous_const.mul continuous_id)).pow d
  have ht : Tendsto (fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d) (𝓝 r) (𝓝 0) := by
    simpa [inv_mul_cancel₀ hr, zero_pow hd] using (hc.continuousAt (x := r)).tendsto
  exact ht.mono_left nhdsWithin_le_nhds

private theorem map_ofReal_charpoly [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
  have hdet := RingHom.map_det (Polynomial.mapRingHom Complex.ofRealHom) (Matrix.charmatrix A)
  rw [Matrix.charpoly, Matrix.charpoly]
  change (Matrix.charmatrix (A.map Complex.ofReal)).det =
    (Polynomial.mapRingHom Complex.ofRealHom) (Matrix.charmatrix A).det
  rw [hdet]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_mapRingHom,
    Matrix.charmatrix_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem mem_spectrum_complex_iff_isRoot_charpoly [Fintype V] [DecidableEq V]
    (B : Matrix V V ℂ) (μ : ℂ) : μ ∈ spectrum ℂ B ↔ B.charpoly.IsRoot μ := by
  have heq : spectrum ℂ B = spectrum ℂ (Matrix.toLin' B) :=
    (AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := V)) B).symm
  rw [heq, ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_isRoot,
    ← LinearMap.isRoot_charpoly_iff_isRoot_minpoly, Matrix.charpoly_toLin']

private theorem mem_spectrum_map_ofReal_iff_aeval_charpoly [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) ↔ Polynomial.aeval μ A.charpoly = 0 := by
  rw [mem_spectrum_complex_iff_isRoot_charpoly, map_ofReal_charpoly, Polynomial.IsRoot,
    Polynomial.eval_map, Polynomial.aeval_def]; rfl

private theorem norm_le_spectralRadius_of_mem_spectrum [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.adjMatrix.map Complex.ofReal)) :
    ‖μ‖ ≤ W.spectralRadius := by
  have hle : (‖μ‖₊ : ENNReal) ≤ _root_.spectralRadius ℂ (W.adjMatrix.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (W.adjMatrix.map Complex.ofReal)) ↦
      (‖z‖₊ : ENNReal)) μ hμ
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← spectralRadius_def] at hle
  have hnn : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)]; rfl
  exact (ENNReal.ofReal_le_ofReal_iff W.spectralRadius_nonneg).mp (hnn ▸ hle)

private theorem continuousAt_matrix_inv_field {𝕜 α : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace α] [Fintype V] [DecidableEq V] {f : α → Matrix V V 𝕜} {a : α}
    (hf : ContinuousAt f a) (hdet : (f a).det ≠ 0) : ContinuousAt (fun x ↦ (f x)⁻¹) a :=
  (continuousAt_matrix_inv (f a) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp
    hf

private theorem matrix_eq_inv_of_mul_eq_one {𝕜 : Type*} [Field 𝕜] [Fintype V] [DecidableEq V]
    {A B : Matrix V V 𝕜} (hAB : A * B = 1) : B = A⁻¹ := by
  have hunit : IsUnit A.det :=
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hAB, Matrix.det_one])).isUnit
  calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mul]
    _ = A⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]

private theorem map_ofReal_pow [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private theorem map_ofReal_mul [Fintype V] (A B : Matrix V V ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_ofReal_sub (A B : Matrix V V ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext i j; simp

private theorem map_ofReal_smul (c : ℝ) (A : Matrix V V ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp

private theorem map_ofReal_one [DecidableEq V] :
    (1 : Matrix V V ℝ).map Complex.ofReal = (1 : Matrix V V ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem map_ofReal_injective :
    Function.Injective (Matrix.map · Complex.ofReal : Matrix V V ℝ → Matrix V V ℂ) := fun _ _ h ↦
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congrFun (congrFun h i) j)

private theorem spectralRadius_eq_zero_of_isEmpty [Fintype V] [IsEmpty V] (W : WeightedDigraph V) :
    W.spectralRadius = 0 := by
  rw [spectralRadius_def, Matrix.perronRoot_def]
  have hspec : spectrum ℂ (W.adjMatrix.map Complex.ofReal) = ∅ := by
    ext μ; simp only [Set.mem_empty_iff_false, iff_false]
    intro hμ; exact hμ ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, funext fun i ↦ isEmptyElim i⟩
  rw [spectralRadius_eq_of_unital, hspec]; simp

private theorem exists_nonneg_perron_eigenvector [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    ∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ W.adjMatrix *ᵥ v = W.spectralRadius • v := by
  have : Nonempty V := by
    by_contra hne; rw [not_nonempty_iff] at hne; linarith [spectralRadius_eq_zero_of_isEmpty W]
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg W.adjMatrix_nonneg
  have hr_eq : r = W.spectralRadius := by
    rw [W.spectralRadius_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact ⟨v, hv0, hvne, hr_eq ▸ hAv⟩

private theorem hasAccess_subdigraph_of_isInitialSet {W : WeightedDigraph V} {S : Set V}
    (hS : W.IsInitialSet S) {x y : S} :
    (W.subdigraph S).HasAccess x y ↔ W.HasAccess x.1 y.1 := by
  have hS' := (isInitialSet_def W S).mp hS
  constructor
  · intro h; rw [hasAccess_def] at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ((edge_iff W b.1 c.1).mpr
        (by simpa [subdigraph_weight] using (edge_iff (W.subdigraph S) b c).mp hbc))
  · intro h; rw [hasAccess_def] at h ⊢
    suffices ∀ a b : V, Relation.ReflTransGen W.Edge a b → ∀ (ha : a ∈ S) (hb : b ∈ S),
        Relation.ReflTransGen (W.subdigraph S).Edge ⟨a, ha⟩ ⟨b, hb⟩ from
      this x.1 y.1 h x.2 y.2
    intro a b hab
    induction hab with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      intro ha hc
      have hb : b ∈ S := hS' c hc b (hasAccess_of_edge hbc)
      exact Relation.ReflTransGen.tail (ih ha hb) ((edge_iff (W.subdigraph S) _ _).mpr
        (by simpa [subdigraph_weight] using (edge_iff W b c).mp hbc))

private theorem hasAccess_subdigraph_of_isAccessClass {W : WeightedDigraph V} {D : Set V}
    (hD : W.IsAccessClass D) {x y : D} : (W.subdigraph D).HasAccess x y := by
  have hxy : W.HasAccess x.1 y.1 :=
    ((communicates_def W x.1 y.1).mp ((mem_accessClass_iff W x.1 y.1).mp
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
      ((communicates_def W a c).mp ((mem_accessClass_iff W a c).mp
        (hD.eq_accessClass ha ▸ hc))).2
    have hb : b ∈ D := by
      rw [hD.eq_accessClass ha, mem_accessClass_iff, communicates_def]
      exact ⟨(hasAccess_def W a b).mpr hab', (hasAccess_of_edge hbc).trans hca⟩
    exact Relation.ReflTransGen.tail (ih ha hb) ((edge_iff (W.subdigraph D) _ _).mpr
      (by simpa [subdigraph_weight] using (edge_iff W b c).mp hbc))

private theorem spectrum_subdigraph_congr_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {W₁ : WeightedDigraph V₁} {W₂ : WeightedDigraph V₂}
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, W₁.weight x y = W₂.weight (e x) (e y)) :
    spectrum ℂ (W₁.adjMatrix.map Complex.ofReal) =
      spectrum ℂ (W₂.adjMatrix.map Complex.ofReal) := by
  have hmat : W₁.adjMatrix.map Complex.ofReal =
      (W₂.adjMatrix.map Complex.ofReal).reindex e.symm e.symm := by
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, he]
  rw [hmat]; exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) _

private theorem nhdsWithin_Ioo_neBot {r : ℝ} (hr : 0 < r) :
    (nhdsWithin r (Set.Ioo 0 r)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hr.ne]; exact ⟨hr.le, le_rfl⟩)

end PrivateHelpers

/-! ### Part 1: Block-triangular spectral decomposition and access-class spectral radius -/

section Part1

universe u
variable {V : Type u}

/-- Block-triangular characteristic polynomial factorization induced by a final vertex subset `T`
(eq. `(5)` of `arXiv:2410.01863`). -/
theorem charpoly_eq_mul_of_isFinalSet [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)] (hT : W.IsFinalSet T) :
    W.adjMatrix.charpoly =
      (W.subdigraph Tᶜ).adjMatrix.charpoly * (W.subdigraph T).adjMatrix.charpoly := by
  classical
  have hT' := (isFinalSet_def W T).mp hT
  let e : (T ⊕ (Tᶜ : Set V)) ≃ V := Equiv.Set.sumCompl T
  have hblock : W.adjMatrix.reindex e.symm e.symm =
      Matrix.fromBlocks (W.subdigraph T).adjMatrix 0
        (W.adjMatrix.submatrix Subtype.val Subtype.val) (W.subdigraph Tᶜ).adjMatrix := by
    ext (x | x) (y | y)
    · simp [e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Equiv.symm_symm, Equiv.Set.sumCompl_apply_inl,
        Equiv.Set.sumCompl_apply_inr, adjMatrix_apply]
      by_contra hne
      exact y.2 (hT' x.1 x.2 y.1 (hasAccess_of_edge ((edge_iff W x.1 y.1).mpr
        (lt_of_le_of_ne (W.weight_nonneg x.1 y.1) (Ne.symm hne)))))
    · simp [e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp [e, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Matrix.charpoly_reindex e.symm W.adjMatrix, hblock, Matrix.charpoly_fromBlocks_zero₁₂,
    mul_comm]

/-- Complex spectrum decomposition induced by a final vertex subset `T`. -/
theorem spectrum_eq_union_of_isFinalSet [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)] (hT : W.IsFinalSet T) :
    spectrum ℂ (W.adjMatrix.map Complex.ofReal) =
      spectrum ℂ ((W.subdigraph Tᶜ).adjMatrix.map Complex.ofReal) ∪
        spectrum ℂ ((W.subdigraph T).adjMatrix.map Complex.ofReal) := by
  ext μ; simp only [Set.mem_union, mem_spectrum_map_ofReal_iff_aeval_charpoly,
    charpoly_eq_mul_of_isFinalSet hT, map_mul, mul_eq_zero]

/-- Spectral radius decomposition induced by a final vertex subset `T`. -/
theorem spectralRadius_eq_max_of_isFinalSet [Fintype V] {W : WeightedDigraph V}
    {T : Set V} [Fintype T] [Fintype (Tᶜ : Set V)] (hT : W.IsFinalSet T) :
    W.spectralRadius = max (W.subdigraph Tᶜ).spectralRadius (W.subdigraph T).spectralRadius := by
  classical
  have hsr : _root_.spectralRadius ℂ (W.adjMatrix.map Complex.ofReal) =
      _root_.spectralRadius ℂ ((W.subdigraph Tᶜ).adjMatrix.map Complex.ofReal) ⊔
        _root_.spectralRadius ℂ ((W.subdigraph T).adjMatrix.map Complex.ofReal) := by
    simp only [spectralRadius_eq_of_unital, spectrum_eq_union_of_isFinalSet hT, Set.mem_union]
    rw [← iSup_sup_eq]; congr 1; ext μ; rw [iSup_or]
  have h1 : ENNReal.ofReal W.spectralRadius =
      ENNReal.ofReal (max (W.subdigraph Tᶜ).spectralRadius (W.subdigraph T).spectralRadius) := by
    rw [ENNReal.ofReal_max, spectralRadius_def, spectralRadius_def, spectralRadius_def,
      Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, hsr]
  exact (ENNReal.ofReal_eq_ofReal_iff W.spectralRadius_nonneg
    (le_max_of_le_left (W.subdigraph Tᶜ).spectralRadius_nonneg)).mp h1

/-- Every finite nonempty weighted digraph possesses at least one final access class. -/
theorem exists_isFinalClass [Finite V] [Nonempty V] (W : WeightedDigraph V) :
    ∃ D : Set V, W.IsFinalClass D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun v : V ↦ (W.accessibleVertices v).toFinset.card) Finset.univ_nonempty
  refine ⟨W.accessClass x, isFinalClass_iff_isFinalSet.mpr ⟨W.isAccessClass_accessClass x,
    (isFinalSet_def _ _).mpr fun a ha y hay ↦ ?_⟩⟩
  have hxy : W.HasAccess x y :=
    ((communicates_def W x a).mp ((mem_accessClass_iff W x a).mp ha)).1.trans hay
  have hsub : (W.accessibleVertices y).toFinset ⊆ (W.accessibleVertices x).toFinset := fun z hz ↦ by
    simp only [Set.mem_toFinset, mem_accessibleVertices_iff] at hz ⊢; exact hxy.trans hz
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin y (Finset.mem_univ y))
  have hxmem : x ∈ (W.accessibleVertices y).toFinset := by
    rw [heq, Set.mem_toFinset, mem_accessibleVertices_iff]; exact W.hasAccess_refl x
  rw [Set.mem_toFinset, mem_accessibleVertices_iff] at hxmem
  exact (mem_accessClass_iff W x y).mpr ((communicates_def W x y).mpr ⟨hxy, hxmem⟩)

/-- The complex spectrum of a finite weighted digraph is the union of the spectra of its access
classes. -/
theorem spectrum_eq_iUnion_accessClass [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    [∀ x : V, Fintype (W.accessClass x)] :
    spectrum ℂ (W.adjMatrix.map Complex.ofReal) =
      ⋃ x : V, spectrum ℂ ((W.subdigraph (W.accessClass x)).adjMatrix.map Complex.ofReal) := by
  classical
  suffices ∀ n : ℕ, ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : WeightedDigraph U)
      [∀ x : U, Fintype (G.accessClass x)], Fintype.card U = n →
      spectrum ℂ (G.adjMatrix.map Complex.ofReal) =
        ⋃ x : U, spectrum ℂ ((G.subdigraph (G.accessClass x)).adjMatrix.map Complex.ofReal) from
    this (Fintype.card V) W rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ G _ hcard
    by_cases hempty : IsEmpty U
    · ext μ; simp only [Set.mem_iUnion, IsEmpty.exists_iff, iff_false]
      intro hμ; exact hμ ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, funext fun i ↦ isEmptyElim i⟩
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨D, hDfin⟩ := G.exists_isFinalClass
      obtain ⟨hDacc, hDset⟩ := isFinalClass_iff_isFinalSet.mp hDfin
      obtain ⟨x₀, hx₀⟩ := hDacc.nonempty
      have hcard_lt : Fintype.card (Dᶜ : Set U) < n :=
        hcard ▸ Fintype.card_subtype_lt (by simpa using hx₀)
      have hInit : G.IsInitialSet Dᶜ := isInitialSet_compl_iff.mpr hDset
      have hInit' := (isInitialSet_def G Dᶜ).mp hInit
      have hcompl_eq : ∀ y : (Dᶜ : Set U),
          spectrum ℂ (((G.subdigraph Dᶜ).subdigraph
            ((G.subdigraph Dᶜ).accessClass y)).adjMatrix.map Complex.ofReal) =
          spectrum ℂ ((G.subdigraph (G.accessClass y.1)).adjMatrix.map Complex.ofReal) := fun y ↦ by
        have hmem_iff : ∀ z : (Dᶜ : Set U),
            z ∈ (G.subdigraph Dᶜ).accessClass y ↔ z.1 ∈ G.accessClass y.1 := fun z ↦ by
          simp only [mem_accessClass_iff, communicates_def,
            hasAccess_subdigraph_of_isInitialSet hInit]
        have hsub : G.accessClass y.1 ⊆ Dᶜ := fun z hz ↦
          hInit' y.1 y.2 z ((communicates_def G y.1 z).mp ((mem_accessClass_iff G y.1 z).mp hz)).2
        let e : ((G.subdigraph Dᶜ).accessClass y) ≃ (G.accessClass y.1) :=
          ⟨fun z ↦ ⟨z.1.1, (hmem_iff z.1).mp z.2⟩,
           fun z ↦ ⟨⟨z.1, hsub z.2⟩, (hmem_iff ⟨z.1, hsub z.2⟩).mpr z.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact spectrum_subdigraph_congr_equiv e fun _ _ ↦ by simp [e, subdigraph_weight]
      have hset_eq : ∀ {S T : Set U} [Fintype S] [Fintype T], S = T →
          spectrum ℂ ((G.subdigraph S).adjMatrix.map Complex.ofReal) =
            spectrum ℂ ((G.subdigraph T).adjMatrix.map Complex.ofReal) := fun hST ↦
        spectrum_subdigraph_congr_equiv
          ⟨fun z ↦ ⟨z.1, hST ▸ z.2⟩, fun z ↦ ⟨z.1, hST.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          fun _ _ ↦ by simp [subdigraph_weight]
      rw [spectrum_eq_union_of_isFinalSet hDset,
        ih (Fintype.card (Dᶜ : Set U)) hcard_lt (G.subdigraph Dᶜ) rfl]
      ext μ; simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨y, hy⟩ | hDμ)
        · exact ⟨y.1, by rwa [← hcompl_eq y]⟩
        · exact ⟨x₀, by rwa [← hset_eq (hDacc.eq_accessClass hx₀)]⟩
      · rintro ⟨x, hx⟩
        by_cases hxD : x ∈ D
        · right; rwa [← hset_eq (hDacc.eq_accessClass hxD).symm]
        · left; exact ⟨⟨x, hxD⟩, by rwa [hcompl_eq ⟨x, hxD⟩]⟩

/-- The spectral radius of any induced sub-digraph is bounded above by `ρ(W)`. -/
theorem spectralRadius_subdigraph_le [Fintype V] (W : WeightedDigraph V) (S : Set V) [Fintype S] :
    (W.subdigraph S).spectralRadius ≤ W.spectralRadius := by
  rw [spectralRadius_def, spectralRadius_def, subdigraph_adjMatrix]
  exact Matrix.perronRoot_submatrixClass_le W.adjMatrix_nonneg S

/-- The spectral radius of a nonempty finite weighted digraph is the maximum of the spectral radii
of its access classes (eq. `(5)` and line 265 of `arXiv:2410.01863`). -/
theorem spectralRadius_eq_sup_accessClass [Fintype V] [Nonempty V] (W : WeightedDigraph V)
    [∀ x : V, Fintype (W.accessClass x)] :
    W.spectralRadius =
      Finset.univ.sup' Finset.univ_nonempty
        fun x : V ↦ (W.subdigraph (W.accessClass x)).spectralRadius := by
  classical
  apply le_antisymm
  · by_cases hρ0 : W.spectralRadius = 0
    · rw [hρ0]; obtain ⟨x₀⟩ := ‹Nonempty V›
      exact ((W.subdigraph (W.accessClass x₀)).spectralRadius_nonneg).trans
        (Finset.le_sup' (f := fun x : V ↦ (W.subdigraph (W.accessClass x)).spectralRadius)
          (Finset.mem_univ x₀))
    · have hρpos : 0 < W.spectralRadius := lt_of_le_of_ne W.spectralRadius_nonneg (Ne.symm hρ0)
      obtain ⟨v, _, hvne, hAv⟩ := exists_nonneg_perron_eigenvector hρpos
      have hmem : (W.spectralRadius : ℂ) ∈ spectrum ℂ (W.adjMatrix.map Complex.ofReal) := by
        have hvℂ : (fun i ↦ (v i : ℂ)) ≠ 0 := fun h0 ↦ hvne <| funext fun i ↦
          Complex.ofReal_injective (congrFun h0 i)
        have hmul : W.adjMatrix.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) =
            (W.spectralRadius : ℂ) • (fun i ↦ (v i : ℂ)) := by
          ext i; have hi := congrFun hAv i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
            smul_eq_mul] at hi ⊢; exact_mod_cast hi
        rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := V)),
          ← Module.End.hasEigenvalue_iff_mem_spectrum]
        exact Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hmul, hvℂ⟩
      rw [W.spectrum_eq_iUnion_accessClass, Set.mem_iUnion] at hmem
      obtain ⟨x, hx⟩ := hmem
      have hle := norm_le_spectralRadius_of_mem_spectrum (W.subdigraph (W.accessClass x)) hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos] at hle
      exact hle.trans (Finset.le_sup'
        (f := fun x : V ↦ (W.subdigraph (W.accessClass x)).spectralRadius) (Finset.mem_univ x))
  · exact Finset.sup'_le _ _ fun x _ ↦ W.spectralRadius_subdigraph_le (W.accessClass x)

/-- Every finite nonempty weighted digraph has at least one basic access class. -/
theorem exists_isBasicClass [Fintype V] [Nonempty V] (W : WeightedDigraph V) :
    ∃ D : Set V, W.IsBasicClass D := by
  classical
  have hsup := W.spectralRadius_eq_sup_accessClass
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : V ↦ (W.subdigraph (W.accessClass x)).spectralRadius)
  exact ⟨W.accessClass x, (W.isBasicClass_iff_of_fintype (W.accessClass x)).mpr
    ⟨W.isAccessClass_accessClass x, by rw [hsup, hx]⟩⟩

/-- Every access class with positive spectral radius has an irreducible induced adjacency matrix. -/
theorem isIrreducible_subdigraph_of_pos_spectralRadius {W : WeightedDigraph V}
    {D : Set V} [Fintype D] (hD : W.IsAccessClass D)
    (hpos : 0 < (W.subdigraph D).spectralRadius) :
    (W.subdigraph D).adjMatrix.IsIrreducible := by
  classical
  let A := (W.subdigraph D).adjMatrix
  have hAnn : ∀ a b : D, 0 ≤ A a b := (W.subdigraph D).adjMatrix_nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hAnn]
  have hpath : ∀ {a b : D}, (W.subdigraph D).HasAccess a b → a ≠ b → Matrix.HasAccess A a b := by
    intro a b hab hne; rw [hasAccess_def] at hab
    induction hab with
    | refl => exact absurd rfl hne
    | @tail c d _ hcd ih =>
      have hcd_acc : Matrix.HasAccess A c d := ⟨1, le_rfl, by
        simpa [pow_one, A, adjMatrix_apply] using (edge_iff (W.subdigraph D) c d).mp hcd⟩
      by_cases heq : a = c
      · subst heq; exact hcd_acc
      · exact Matrix.HasAccess.trans hAnn (ih heq) hcd_acc
  intro a b
  by_cases hab : a = b
  · subst hab
    by_cases hother : ∃ c : D, c ≠ a
    · obtain ⟨c, hca⟩ := hother
      exact Matrix.HasAccess.trans hAnn (hpath (hasAccess_subdigraph_of_isAccessClass hD) hca.symm)
        (hpath (hasAccess_subdigraph_of_isAccessClass hD) hca)
    · push Not at hother; refine ⟨1, le_rfl, ?_⟩; rw [pow_one]; by_contra hle
      have hA0 : A = 0 := by
        ext i j; rw [hother i, hother j]; exact le_antisymm (not_lt.mp hle) (hAnn a a)
      have hsr0 : (W.subdigraph D).spectralRadius = 0 := by
        have : Nonempty D := ⟨a⟩
        rw [spectralRadius_def, Matrix.perronRoot_def]
        have hmap0 : A.map Complex.ofReal = 0 := by rw [hA0]; ext i j; simp
        change (_root_.spectralRadius ℂ (A.map Complex.ofReal)).toReal = 0
        rw [hmap0, spectralRadius_eq_of_unital, spectrum.zero_eq]; simp
      linarith
  · exact hpath (hasAccess_subdigraph_of_isAccessClass hD) hab

/-- If every basic class of `W` is aperiodic, then `ρ(W)` is the unique complex eigenvalue of `W`
of modulus `ρ(W)`. -/
theorem spectrum_eq_rho_of_norm_eq_of_aperiodic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V}
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.adjMatrix.map Complex.ofReal))
    (hnorm : ‖μ‖ = W.spectralRadius) :
    μ = (W.spectralRadius : ℂ) := by
  classical
  rw [W.spectrum_eq_iUnion_accessClass, Set.mem_iUnion] at hμ
  obtain ⟨x, hx⟩ := hμ
  let D := W.accessClass x
  have hρD : (W.subdigraph D).spectralRadius = W.spectralRadius :=
    le_antisymm (W.spectralRadius_subdigraph_le D)
      (hnorm ▸ norm_le_spectralRadius_of_mem_spectrum (W.subdigraph D) hx)
  have hbasic : W.IsBasicClass D :=
    (W.isBasicClass_iff_of_fintype D).mpr ⟨W.isAccessClass_accessClass x, hρD⟩
  have hprim : (W.subdigraph D).adjMatrix.IsPrimitive :=
    ((W.isAperiodicClass_iff_of_fintype D).mp (haper D hbasic)).2
  have : Nonempty D := ⟨⟨x, W.mem_accessClass_self x⟩⟩
  obtain ⟨r, _, hr_eq, v, _, hvpos, _, hAv, _, _⟩ :=
    hprim.isIrreducible.exists_normalized_perron_eigenvectors
  have hrW : r = W.spectralRadius := by rw [hr_eq, ← spectralRadius_def, hρD]
  rw [hrW] at hAv
  by_contra hne
  linarith [hprim.norm_lt_of_mem_spectrum hvpos hAv hx hne]

end Part1

/-! ### Part 2: Generalized eigenspace spectral projector at `ρ` and resolvent Laurent expansion -/

section Part2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex linear endomorphism of `V → ℂ` given by the adjacency matrix of `W`. -/
def complexLin (W : WeightedDigraph V) : Module.End ℂ (V → ℂ) :=
  Matrix.toLin' (W.adjMatrix.map Complex.ofReal)

theorem complexLin_def (W : WeightedDigraph V) :
    W.complexLin = Matrix.toLin' (W.adjMatrix.map Complex.ofReal) := by rfl

@[simp]
theorem complexLin_apply (W : WeightedDigraph V) (v : V → ℂ) :
    W.complexLin v = W.adjMatrix.map Complex.ofReal *ᵥ v := by rfl

/-- The maximal generalized eigenspace of `W.complexLin` at eigenvalue `ρ(W)`. -/
noncomputable def genEigenspaceRho (W : WeightedDigraph V) : Submodule ℂ (V → ℂ) :=
  W.complexLin.maxGenEigenspace (W.spectralRadius : ℂ)

theorem genEigenspaceRho_def (W : WeightedDigraph V) :
    W.genEigenspaceRho = W.complexLin.maxGenEigenspace (W.spectralRadius : ℂ) := by rfl

/-- The index (ascent / maximal Jordan block size) of the generalized eigenspace at `ρ(W)`. -/
noncomputable def genEigenspaceIndexRho (W : WeightedDigraph V) : ℕ :=
  W.complexLin.maxGenEigenspaceIndex (W.spectralRadius : ℂ)

theorem genEigenspaceIndexRho_def (W : WeightedDigraph V) :
    W.genEigenspaceIndexRho = W.complexLin.maxGenEigenspaceIndex (W.spectralRadius : ℂ) := by rfl

/-- The complementary invariant subspace `⨁_{μ ≠ ρ(W)} E_μ` spanned by all other generalized
eigenspaces of `W.complexLin`. -/
noncomputable def genEigenspaceCompl (W : WeightedDigraph V) : Submodule ℂ (V → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | μ ≠ (W.spectralRadius : ℂ)}, W.complexLin.maxGenEigenspace μ

theorem genEigenspaceCompl_def (W : WeightedDigraph V) :
    W.genEigenspaceCompl =
      ⨆ μ ∈ {μ : ℂ | μ ≠ (W.spectralRadius : ℂ)}, W.complexLin.maxGenEigenspace μ := by rfl

/-- The generalized eigenspace at `ρ(W)` and the complementary sum of all other generalized
eigenspaces form a direct sum decomposition of `V → ℂ`. -/
theorem isCompl_genEigenspaceRho (W : WeightedDigraph V) :
    IsCompl W.genEigenspaceRho W.genEigenspaceCompl := by
  rw [genEigenspaceRho_def, genEigenspaceCompl_def]
  refine ⟨?_, ?_⟩
  · exact W.complexLin.independent_maxGenEigenspace.disjoint_biSup (by simp)
  · rw [codisjoint_iff, ← top_le_iff, ← Module.End.iSup_maxGenEigenspace_eq_top W.complexLin]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ = (W.spectralRadius : ℂ)
    · subst hμ; exact le_sup_left
    · exact le_sup_of_le_right (le_biSup (f := W.complexLin.maxGenEigenspace) hμ)

/-- The spectral projection matrix `P_ρ` onto `W.genEigenspaceRho` along `W.genEigenspaceCompl`. -/
noncomputable def spectralProjRho (W : WeightedDigraph V) : Matrix V V ℂ :=
  LinearMap.toMatrix'
    (W.genEigenspaceRho.projection W.genEigenspaceCompl W.isCompl_genEigenspaceRho)

theorem spectralProjRho_def (W : WeightedDigraph V) :
    W.spectralProjRho =
      LinearMap.toMatrix'
        (W.genEigenspaceRho.projection W.genEigenspaceCompl W.isCompl_genEigenspaceRho) := by rfl

/-- The nilpotent part `N = (ρ(W)⁻¹ F - I) P_ρ` of `ρ(W)⁻¹ F` on `W.genEigenspaceRho`. -/
noncomputable def nilpotentRho (W : WeightedDigraph V) : Matrix V V ℂ :=
  ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) * W.spectralProjRho

theorem nilpotentRho_def (W : WeightedDigraph V) :
    W.nilpotentRho =
      ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) * W.spectralProjRho := by rfl

private theorem spectralProjRho_mulVec_eq (W : WeightedDigraph V) (v : V → ℂ) :
    W.spectralProjRho *ᵥ v =
      W.genEigenspaceRho.projection W.genEigenspaceCompl W.isCompl_genEigenspaceRho v := by
  rw [spectralProjRho_def, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

private theorem spectralProjRho_mulVec_mem (W : WeightedDigraph V) (v : V → ℂ) :
    W.spectralProjRho *ᵥ v ∈ W.genEigenspaceRho :=
  spectralProjRho_mulVec_eq W v ▸ Submodule.projection_apply_mem _ _

private theorem spectralProjRho_mulVec_of_mem_rho (W : WeightedDigraph V) {v : V → ℂ}
    (hv : v ∈ W.genEigenspaceRho) : W.spectralProjRho *ᵥ v = v :=
  (spectralProjRho_mulVec_eq W v).trans (Submodule.projection_apply_of_mem_left _ hv)

private theorem spectralProjRho_mulVec_of_mem_compl (W : WeightedDigraph V) {v : V → ℂ}
    (hv : v ∈ W.genEigenspaceCompl) : W.spectralProjRho *ᵥ v = 0 :=
  (spectralProjRho_mulVec_eq W v).trans (Submodule.projection_apply_of_mem_right _ hv)

private theorem sub_spectralProjRho_mulVec_mem_compl (W : WeightedDigraph V) (v : V → ℂ) :
    (1 - W.spectralProjRho) *ᵥ v ∈ W.genEigenspaceCompl := by
  have heq : (1 - W.spectralProjRho) *ᵥ v =
      W.genEigenspaceCompl.projection W.genEigenspaceRho W.isCompl_genEigenspaceRho.symm v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, spectralProjRho_mulVec_eq]
    exact (eq_sub_of_add_eq'
      (Submodule.projection_add_projection_eq_self W.isCompl_genEigenspaceRho v)).symm
  exact heq ▸ Submodule.projection_apply_mem _ _

private theorem complexLin_mapsTo_genEigenspaceRho (W : WeightedDigraph V) {v : V → ℂ}
    (hv : v ∈ W.genEigenspaceRho) : W.complexLin v ∈ W.genEigenspaceRho := by
  rw [genEigenspaceRho_def] at hv ⊢
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl W.complexLin) _ hv

private theorem complexLin_mapsTo_genEigenspaceCompl (W : WeightedDigraph V) {v : V → ℂ}
    (hv : v ∈ W.genEigenspaceCompl) : W.complexLin v ∈ W.genEigenspaceCompl := by
  rw [genEigenspaceCompl_def] at hv ⊢
  have hle : Submodule.map W.complexLin
      (⨆ μ ∈ {μ : ℂ | μ ≠ (W.spectralRadius : ℂ)}, W.complexLin.maxGenEigenspace μ) ≤
      ⨆ μ ∈ {μ : ℂ | μ ≠ (W.spectralRadius : ℂ)}, W.complexLin.maxGenEigenspace μ := by
    rw [Submodule.map_iSup]; refine iSup_le fun μ ↦ ?_; rw [Submodule.map_iSup]
    refine iSup_le fun hμ ↦ le_trans ?_ (le_biSup (f := W.complexLin.maxGenEigenspace) hμ)
    rintro _ ⟨w, hw, rfl⟩
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl W.complexLin) μ hw
  exact hle (Submodule.mem_map_of_mem hv)

private theorem spectralProjRho_mul_self (W : WeightedDigraph V) :
    W.spectralProjRho * W.spectralProjRho = W.spectralProjRho := by
  apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact spectralProjRho_mulVec_of_mem_rho W (spectralProjRho_mulVec_mem W v)

private theorem adjMatrix_map_mul_spectralProjRho (W : WeightedDigraph V) :
    W.adjMatrix.map Complex.ofReal * W.spectralProjRho =
      W.spectralProjRho * W.adjMatrix.map Complex.ofReal := by
  apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
  have h1 := complexLin_mapsTo_genEigenspaceRho W (spectralProjRho_mulVec_mem W v)
  have h2 := complexLin_mapsTo_genEigenspaceCompl W (sub_spectralProjRho_mulVec_mem_compl W v)
  rw [complexLin_apply] at h1 h2
  conv_rhs => rw [show v = W.spectralProjRho *ᵥ v + (1 - W.spectralProjRho) *ᵥ v by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, spectralProjRho_mulVec_of_mem_rho W h1,
    spectralProjRho_mulVec_of_mem_compl W h2, add_zero]

private theorem spectralProjRho_mul_nilpotentRho (W : WeightedDigraph V) :
    W.spectralProjRho * W.nilpotentRho = W.nilpotentRho := by
  rw [nilpotentRho_def]
  have hcomm : W.spectralProjRho * ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) =
      ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) * W.spectralProjRho := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, adjMatrix_map_mul_spectralProjRho]
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, spectralProjRho_mul_self]

private theorem nilpotentRho_mul_spectralProjRho (W : WeightedDigraph V) :
    W.nilpotentRho * W.spectralProjRho = W.nilpotentRho := by
  rw [nilpotentRho_def, Matrix.mul_assoc, spectralProjRho_mul_self]

private theorem commute_spectralProjRho_nilpotentRho (W : WeightedDigraph V) :
    Commute W.spectralProjRho W.nilpotentRho := by
  rw [Commute, SemiconjBy, spectralProjRho_mul_nilpotentRho, nilpotentRho_mul_spectralProjRho]

private theorem complProj_mul_self (W : WeightedDigraph V) :
    (1 - W.spectralProjRho) * (1 - W.spectralProjRho) = 1 - W.spectralProjRho := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, spectralProjRho_mul_self,
    sub_self, sub_zero]

private theorem spectralProjRho_mul_complProj (W : WeightedDigraph V) :
    W.spectralProjRho * (1 - W.spectralProjRho) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, spectralProjRho_mul_self, sub_self]

private theorem complProj_mul_spectralProjRho (W : WeightedDigraph V) :
    (1 - W.spectralProjRho) * W.spectralProjRho = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, spectralProjRho_mul_self, sub_self]

private theorem adjMatrix_map_mul_complProj (W : WeightedDigraph V) :
    W.adjMatrix.map Complex.ofReal * (1 - W.spectralProjRho) =
      (1 - W.spectralProjRho) * W.adjMatrix.map Complex.ofReal := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    adjMatrix_map_mul_spectralProjRho]

private theorem adjMatrix_map_mul_spectralProjRho_eq {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    W.adjMatrix.map Complex.ofReal * W.spectralProjRho =
      (W.spectralRadius : ℂ) • (W.spectralProjRho + W.nilpotentRho) := by
  have hN : W.nilpotentRho =
      (W.spectralRadius : ℂ)⁻¹ • (W.adjMatrix.map Complex.ofReal * W.spectralProjRho) -
        W.spectralProjRho := by
    rw [nilpotentRho_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [hN, add_sub_cancel, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_smul]

private theorem nilpotentRho_pow_eq_sub_pow_mul_spectralProjRho (W : WeightedDigraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    W.nilpotentRho ^ k =
      ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) ^ k * W.spectralProjRho := by
  have hcomm : Commute ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1)
      W.spectralProjRho := by
    rw [Commute, SemiconjBy, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, adjMatrix_map_mul_spectralProjRho]
  rw [nilpotentRho_def, hcomm.mul_pow, idem_pow_eq (spectralProjRho_mul_self W) hk]

private theorem toLin'_sub_smul_pow (W : WeightedDigraph V) (k : ℕ) :
    Matrix.toLin' ((W.adjMatrix.map Complex.ofReal - (W.spectralRadius : ℂ) • 1) ^ k) =
      (W.complexLin - (W.spectralRadius : ℂ) • (1 : Module.End ℂ (V → ℂ))) ^ k := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := V)
  change e ((W.adjMatrix.map Complex.ofReal - (W.spectralRadius : ℂ) • 1) ^ k) = _
  rw [map_pow, map_sub, map_smul, map_one]; rfl

/-- When `ρ(W) > 0`, `ρ(W)` is an eigenvalue of `W.complexLin`, so the generalized eigenspace index
at `ρ(W)` is at least `1`. -/
theorem one_le_genEigenspaceIndexRho {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    1 ≤ W.genEigenspaceIndexRho := by
  obtain ⟨v, _, hvne, hAv⟩ := exists_nonneg_perron_eigenvector hρ
  have hvℂ : (fun i ↦ (v i : ℂ)) ≠ 0 := fun h0 ↦ hvne <| funext fun i ↦
    Complex.ofReal_injective (congrFun h0 i)
  have heig : W.complexLin (fun i ↦ (v i : ℂ)) = (W.spectralRadius : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i; have hi := congrFun hAv i
    simp only [complexLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢; exact_mod_cast hi
  have hmem : (fun i ↦ (v i : ℂ)) ∈ W.genEigenspaceRho := by
    rw [genEigenspaceRho_def]
    exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr heig)
  by_contra hlt
  have h0 : W.genEigenspaceIndexRho = 0 := Nat.eq_zero_of_not_pos (by omega)
  rw [genEigenspaceRho_def, Module.End.maxGenEigenspace_eq, ← genEigenspaceIndexRho_def, h0] at hmem
  simp only [Nat.cast_zero, Module.End.genEigenspace_zero, Submodule.mem_bot] at hmem
  exact hvℂ hmem

/-- The nilpotent part `W.nilpotentRho` vanishes at power `W.genEigenspaceIndexRho`. -/
theorem nilpotentRho_pow_eq_zero {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.nilpotentRho ^ W.genEigenspaceIndexRho = 0 := by
  rw [nilpotentRho_pow_eq_sub_pow_mul_spectralProjRho W (one_le_genEigenspaceIndexRho hρ)]
  apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
  rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_mul, LinearMap.comp_apply,
    Matrix.toLin'_apply, Matrix.toLin'_apply]
  have hP := spectralProjRho_mulVec_mem W v
  rw [genEigenspaceRho_def, Module.End.maxGenEigenspace_eq, ← genEigenspaceIndexRho_def,
    Module.End.mem_genEigenspace_nat] at hP
  have hsub : ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) =
      (W.spectralRadius : ℂ)⁻¹ • (W.adjMatrix.map Complex.ofReal - (W.spectralRadius : ℂ) • 1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_smul]
  rw [hsub, smul_pow, Matrix.smul_mulVec, ← Matrix.toLin'_apply, toLin'_sub_smul_pow, hP, smul_zero]

/-- The top nilpotent term `N^{m - 1} P_ρ` is nonzero when `ρ(W) > 0`. -/
theorem nilpotentRho_pow_pred_mul_spectralProjRho_ne_zero {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho ≠ 0 := by
  have hm : 1 ≤ W.genEigenspaceIndexRho := one_le_genEigenspaceIndexRho hρ
  set d : ℕ := W.genEigenspaceIndexRho - 1
  have hne_sub : W.complexLin.genEigenspace (W.spectralRadius : ℂ) d ≠ W.genEigenspaceRho := by
    rw [genEigenspaceRho_def]
    change (W.complexLin.genEigenspace (W.spectralRadius : ℂ) (d : ℕ) =
      W.complexLin.maxGenEigenspace (W.spectralRadius : ℂ)) → False
    rw [Module.End.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le,
      ← Module.End.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly, ← genEigenspaceIndexRho_def]
    omega
  obtain ⟨v, hv_in, hv_out⟩ : ∃ v ∈ W.genEigenspaceRho,
      v ∉ W.complexLin.genEigenspace (W.spectralRadius : ℂ) d := by
    by_contra h; push Not at h
    exact hne_sub (le_antisymm (Module.End.genEigenspace_le_maximal _ _ _) h)
  rw [Module.End.mem_genEigenspace_nat] at hv_out; intro hzero
  have hv0 : (W.nilpotentRho ^ d * W.spectralProjRho) *ᵥ v = 0 := by rw [hzero, Matrix.zero_mulVec]
  have hpow_eq : W.nilpotentRho ^ d * W.spectralProjRho =
      ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) ^ d * W.spectralProjRho := by
    by_cases hk : d = 0
    · simp [hk]
    · rw [nilpotentRho_pow_eq_sub_pow_mul_spectralProjRho W (Nat.pos_of_ne_zero hk),
        Matrix.mul_assoc, spectralProjRho_mul_self]
  rw [hpow_eq, ← Matrix.mulVec_mulVec, spectralProjRho_mulVec_of_mem_rho W hv_in] at hv0
  have hsub : ((W.spectralRadius : ℂ)⁻¹ • W.adjMatrix.map Complex.ofReal - 1) =
      (W.spectralRadius : ℂ)⁻¹ • (W.adjMatrix.map Complex.ofReal - (W.spectralRadius : ℂ) • 1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_smul]
  rw [hsub, smul_pow, Matrix.smul_mulVec] at hv0
  have hker := (smul_eq_zero.mp hv0).resolve_left
    (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')))
  rw [← Matrix.toLin'_apply, toLin'_sub_smul_pow] at hker; exact hv_out hker

private theorem growthMatrix_map_mul_spectralProjRho {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    (W.growthMatrix s).map Complex.ofReal * W.spectralProjRho =
      ∑ j ∈ Finset.range W.genEigenspaceIndexRho,
        (((W.spectralRadius * s : ℝ) : ℂ) ^ j / (1 - ((W.spectralRadius * s : ℝ) : ℂ)) ^ (j + 1)) •
          (W.nilpotentRho ^ j * W.spectralProjRho) := by
  set m := W.genEigenspaceIndexRho; set P := W.spectralProjRho; set N := W.nilpotentRho
  set Aℂ := W.adjMatrix.map Complex.ofReal; set Hℂ := (W.growthMatrix s).map Complex.ofReal
  set z : ℂ := ((W.spectralRadius * s : ℝ) : ℂ)
  have hz1 : 1 - z ≠ 0 := by
    simpa [z] using Complex.ofReal_ne_zero.mpr (by linarith : (1 - W.spectralRadius * s : ℝ) ≠ 0)
  have hresR : Hℂ * (1 - (s : ℂ) • Aℂ) = 1 := by
    simpa [map_ofReal_mul, map_ofReal_sub, map_ofReal_smul, map_ofReal_one, Aℂ, Hℂ] using
      congr_arg (Matrix.map · Complex.ofReal) (W.growthMatrix_mul_one_sub_smul hs0 hs)
  have h1sP : (1 - (s : ℂ) • Aℂ) * P = (1 - z) • P - z • N := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, adjMatrix_map_mul_spectralProjRho_eq hρ,
      smul_smul, show (s : ℂ) * (W.spectralRadius : ℂ) = z by simp [z, mul_comm],
      smul_add, sub_add_eq_sub_sub, sub_smul, one_smul]
  set R : Matrix V V ℂ := ∑ j ∈ Finset.range m, (z ^ j / (1 - z) ^ (j + 1)) • (N ^ j * P)
  have hPR : P * R = R := by
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc,
      (commute_spectralProjRho_nilpotentRho W).pow_right j, Matrix.mul_assoc,
      spectralProjRho_mul_self]
  have hNR : (1 - (s : ℂ) • Aℂ) * R = P := by
    rw [← hPR, ← Matrix.mul_assoc, h1sP, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      hPR, Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum]
    have hterm1 : ∀ j ∈ Finset.range m,
        (1 - z) • ((z ^ j / (1 - z) ^ (j + 1)) • (N ^ j * P)) =
          (z / (1 - z)) ^ j • (N ^ j * P) := fun j _ ↦ by
      rw [smul_smul]; congr 1
      rw [pow_succ', ← mul_div_assoc, div_mul_eq_div_div, mul_div_cancel_left₀ _ hz1, div_pow]
    have hterm2 : ∀ j ∈ Finset.range m,
        z • (N * ((z ^ j / (1 - z) ^ (j + 1)) • (N ^ j * P))) =
          (z / (1 - z)) ^ (j + 1) • (N ^ (j + 1) * P) := fun j _ ↦ by
      rw [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ']
      congr 1; rw [div_pow, pow_succ', pow_succ', mul_div_assoc]
    rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun j ↦ (z / (1 - z)) ^ j • (N ^ j * P)) m, pow_zero, one_smul,
      pow_zero, Matrix.one_mul, nilpotentRho_pow_eq_zero hρ, Matrix.zero_mul, smul_zero, sub_zero]
  calc Hℂ * P = Hℂ * ((1 - (s : ℂ) • Aℂ) * R) := by rw [hNR]
    _ = (Hℂ * (1 - (s : ℂ) • Aℂ)) * R := (Matrix.mul_assoc _ _ _).symm
    _ = R := by rw [hresR, Matrix.one_mul]

private theorem det_compl_resolvent_ne_zero {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    (W.spectralProjRho +
      (1 - ((W.spectralRadius⁻¹ : ℝ) : ℂ) • W.adjMatrix.map Complex.ofReal) *
        (1 - W.spectralProjRho)).det ≠ 0 := by
  set B := W.spectralProjRho +
    (1 - ((W.spectralRadius⁻¹ : ℝ) : ℂ) • W.adjMatrix.map Complex.ofReal) * (1 - W.spectralProjRho)
  suffices hker : LinearMap.ker (Matrix.toLin' B) = ⊥ by
    have hinj : Function.Injective (Matrix.toLin' B) := LinearMap.ker_eq_bot.mp hker
    let e : (V → ℂ) ≃ₗ[ℂ] (V → ℂ) :=
      LinearEquiv.ofBijective (Matrix.toLin' B) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hinv : B * LinearMap.toMatrix' (e.symm : Module.End ℂ (V → ℂ)) = 1 := by
      apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact e.apply_symm_apply v
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hinv, Matrix.det_one])
  rw [LinearMap.ker_eq_bot']; intro v hv; rw [Matrix.toLin'_apply] at hv
  set v₁ := W.spectralProjRho *ᵥ v; set v₂ := (1 - W.spectralProjRho) *ᵥ v
  have hv₁_mem := spectralProjRho_mulVec_mem W v
  have hv₂_mem := sub_spectralProjRho_mulVec_mem_compl W v
  have hBv : v₁ + (1 - ((W.spectralRadius⁻¹ : ℝ) : ℂ) • W.adjMatrix.map Complex.ofReal) *ᵥ v₂ =
      0 := by simpa [B, Matrix.add_mulVec, Matrix.mulVec_mulVec, v₁, v₂] using hv
  have h2_mem : (1 - ((W.spectralRadius⁻¹ : ℝ) : ℂ) • W.adjMatrix.map Complex.ofReal) *ᵥ v₂ ∈
      W.genEigenspaceCompl := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact W.genEigenspaceCompl.sub_mem hv₂_mem
      (W.genEigenspaceCompl.smul_mem _ (complexLin_mapsTo_genEigenspaceCompl W hv₂_mem))
  have hv₁_zero : v₁ = 0 := by
    have hboth : v₁ ∈ W.genEigenspaceRho ⊓ W.genEigenspaceCompl :=
      ⟨hv₁_mem, eq_neg_of_add_eq_zero_left hBv ▸ W.genEigenspaceCompl.neg_mem h2_mem⟩
    rwa [W.isCompl_genEigenspaceRho.disjoint.eq_bot, Submodule.mem_bot] at hboth
  rw [hv₁_zero, zero_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    sub_eq_zero] at hBv
  have heig : W.complexLin v₂ = (W.spectralRadius : ℂ) • v₂ := by
    simpa [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne')]
      using congr_arg ((W.spectralRadius : ℂ) • ·) hBv.symm
  have hv₂_zero : v₂ = 0 := by
    have hboth : v₂ ∈ W.genEigenspaceRho ⊓ W.genEigenspaceCompl :=
      ⟨by rw [genEigenspaceRho_def]
          exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr heig),
        hv₂_mem⟩
    rwa [W.isCompl_genEigenspaceRho.disjoint.eq_bot, Submodule.mem_bot] at hboth
  calc v = v₁ + v₂ := by simp [v₁, v₂, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = 0 := by rw [hv₁_zero, hv₂_zero, add_zero]

private theorem compl_resolvent_mul_eq_one {W : WeightedDigraph V} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    (W.spectralProjRho +
      (1 - (s : ℂ) • W.adjMatrix.map Complex.ofReal) * (1 - W.spectralProjRho)) *
      (W.spectralProjRho +
        (W.growthMatrix s).map Complex.ofReal * (1 - W.spectralProjRho)) = 1 := by
  set P := W.spectralProjRho; set Q := 1 - P
  set Aℂ := W.adjMatrix.map Complex.ofReal; set Hℂ := (W.growthMatrix s).map Complex.ofReal
  set M₁ := (1 : Matrix V V ℂ) - (s : ℂ) • Aℂ
  have hres : M₁ * Hℂ = 1 := by
    simpa [map_ofReal_mul, map_ofReal_sub, map_ofReal_smul, map_ofReal_one, M₁, Aℂ, Hℂ] using
      congr_arg (Matrix.map · Complex.ofReal) (W.one_sub_smul_mul_growthMatrix hs0 hs)
  have hresR : Hℂ * M₁ = 1 := by
    simpa [map_ofReal_mul, map_ofReal_sub, map_ofReal_smul, map_ofReal_one, M₁, Aℂ, Hℂ] using
      congr_arg (Matrix.map · Complex.ofReal) (W.growthMatrix_mul_one_sub_smul hs0 hs)
  have hM₁Q : M₁ * Q = Q * M₁ := by
    simp only [M₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [show Aℂ * Q = Q * Aℂ from adjMatrix_map_mul_complProj W]
  have hHQ : Hℂ * Q = Q * Hℂ := calc
    Hℂ * Q = Hℂ * Q * (M₁ * Hℂ) := by rw [hres, Matrix.mul_one]
    _ = (Hℂ * M₁) * (Q * Hℂ) := by
      rw [Matrix.mul_assoc Hℂ Q, ← Matrix.mul_assoc Q M₁ Hℂ, ← hM₁Q, Matrix.mul_assoc,
        ← Matrix.mul_assoc Hℂ M₁]
    _ = Q * Hℂ := by rw [hresR, Matrix.one_mul]
  have h1 : P * (Hℂ * Q) = 0 := by
    rw [hHQ, ← Matrix.mul_assoc, spectralProjRho_mul_complProj, Matrix.zero_mul]
  have h2 : M₁ * Q * P = 0 := by
    rw [Matrix.mul_assoc, complProj_mul_spectralProjRho, Matrix.mul_zero]
  have h3 : M₁ * Q * (Hℂ * Q) = Q := calc
    M₁ * Q * (Hℂ * Q) = M₁ * (Hℂ * (Q * Q)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Hℂ Q, ← hHQ, Matrix.mul_assoc]
    _ = Q := by rw [complProj_mul_self, ← Matrix.mul_assoc, hres, Matrix.one_mul]
  calc (P + M₁ * Q) * (P + Hℂ * Q)
      = P * P + P * (Hℂ * Q) + (M₁ * Q * P + M₁ * Q * (Hℂ * Q)) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, add_assoc]
    _ = P + Q := by rw [spectralProjRho_mul_self, h1, h2, h3, add_zero, zero_add]
    _ = 1 := by simp [Q]

/-- Resolvent pole limit over `ℂ`: as `s → ρ(W)⁻¹⁻`,
`(1 - ρ(W) s)^m • H(s) → N^{m - 1} P_ρ`, where `m = W.genEigenspaceIndexRho`. -/
theorem tendsto_pow_sub_smul_growthMatrix_map_ofReal {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    Tendsto
      (fun s : ℝ ↦
        (((1 - W.spectralRadius * s) ^ W.genEigenspaceIndexRho : ℝ) : ℂ) •
          (W.growthMatrix s).map Complex.ofReal)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho)) := by
  set ρ := W.spectralRadius; set m := W.genEigenspaceIndexRho; set P := W.spectralProjRho
  set Q := 1 - P; set N := W.nilpotentRho; set Aℂ := W.adjMatrix.map Complex.ofReal
  have hm : 1 ≤ m := one_le_genEigenspaceIndexRho hρ
  let fP : ℝ → Matrix V V ℂ := fun s ↦
    ∑ j ∈ Finset.range m,
      (((ρ * s : ℝ) : ℂ) ^ j * ((1 - ρ * s : ℝ) : ℂ) ^ (m - 1 - j)) • (N ^ j * P)
  have hfP_eq : ∀ s ∈ Set.Ioo (0 : ℝ) ρ⁻¹,
      (((1 - ρ * s) ^ m : ℝ) : ℂ) • ((W.growthMatrix s).map Complex.ofReal * P) = fP s := by
    intro s hs
    have hs_lt : s * ρ < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h
    have h1z : (1 - ((ρ * s : ℝ) : ℂ)) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (by linarith : (1 - ρ * s : ℝ) ≠ 0)
    rw [growthMatrix_map_mul_spectralProjRho hρ hs.1.le hs_lt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [smul_smul]; congr 1; push_cast at h1z ⊢
    conv_lhs => rw [show m = (j + 1) + (m - 1 - j) by omega, pow_add]
    set u : ℂ := 1 - (ρ : ℂ) * (s : ℂ)
    rw [mul_assoc, mul_comm (u ^ (m - 1 - j)), ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ h1z), mul_comm]
  have hfP_lim : Tendsto fP (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 (N ^ (m - 1) * P)) := by
    have hsum_lim : Tendsto fP (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹))
        (𝓝 (∑ j ∈ Finset.range m,
          (((ρ * ρ⁻¹ : ℝ) : ℂ) ^ j * ((1 - ρ * ρ⁻¹ : ℝ) : ℂ) ^ (m - 1 - j)) • (N ^ j * P))) :=
      tendsto_finset_sum_aux _ fun j _ ↦
        ((((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).pow j).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).mul
          (((Complex.continuous_ofReal.comp
            (continuous_const.sub (continuous_const.mul continuous_id))).pow
              _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).smul_const _
    have htarget :
        (∑ j ∈ Finset.range m,
          (((ρ * ρ⁻¹ : ℝ) : ℂ) ^ j * ((1 - ρ * ρ⁻¹ : ℝ) : ℂ) ^ (m - 1 - j)) • (N ^ j * P)) =
          N ^ (m - 1) * P := by
      rw [mul_inv_cancel₀ hρ.ne', sub_self, Finset.sum_eq_single (m - 1) (fun j hj _ ↦ by
        simp [zero_pow (by have := Finset.mem_range.mp hj; omega : m - 1 - j ≠ 0)])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
      simp
    rwa [htarget] at hsum_lim
  let B : ℝ → Matrix V V ℂ := fun s ↦ P + (1 - (s : ℂ) • Aℂ) * Q
  have hB_cont : Continuous B :=
    continuous_const.add ((continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)).mul continuous_const)
  have hB_inv_cont : ContinuousAt (fun s ↦ (B s)⁻¹) ρ⁻¹ :=
    continuousAt_matrix_inv_field hB_cont.continuousAt (det_compl_resolvent_ne_zero hρ)
  have hQ_eq : ∀ s ∈ Set.Ioo (0 : ℝ) ρ⁻¹,
      (W.growthMatrix s).map Complex.ofReal * Q = (B s)⁻¹ - P := fun s hs ↦ by
    have hs_lt : s * ρ < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h
    exact eq_sub_of_add_eq' (matrix_eq_inv_of_mul_eq_one (compl_resolvent_mul_eq_one hs.1.le hs_lt))
  have hQ_lim : Tendsto (fun s : ℝ ↦ (((1 - ρ * s) ^ m : ℝ) : ℂ) • ((B s)⁻¹ - P))
      (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 0) := by
    simpa [Function.comp_def, inv_inv] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_sub_mul_pow_zero (inv_ne_zero hρ.ne') (by omega : m ≠ 0))).smul
        ((hB_inv_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)
  refine (by simpa using hfP_lim.add hQ_lim : Tendsto
      (fun s : ℝ ↦ fP s + (((1 - ρ * s) ^ m : ℝ) : ℂ) • ((B s)⁻¹ - P))
      (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 (N ^ (m - 1) * P))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← hfP_eq s hs, ← hQ_eq s hs, ← smul_add, ← Matrix.mul_add, show P + Q = 1 by simp [Q],
    Matrix.mul_one]

end Part2

/-! ### Part 3: Proposition 2.2 (`prop:1`) and residual-matrix identities -/

section Part3

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem nilpotentRho_pow_pred_map_im_eq_zero {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    (W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho).map Complex.im = 0 := by
  have : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    nhdsWithin_Ioo_neBot (inv_pos.mpr hρ)
  have hcont : Continuous (Matrix.map · Complex.im : Matrix V V ℂ → Matrix V V ℝ) :=
    continuous_id.matrix_map Complex.continuous_im
  exact tendsto_nhds_unique ((hcont.continuousAt.tendsto.comp
    (tendsto_pow_sub_smul_growthMatrix_map_ofReal hρ)).congr fun s ↦ by
      ext x y; simp only [Function.comp_def, Matrix.map_apply, Matrix.zero_apply]
      change (((_ : ℝ) : ℂ) * ((W.growthMatrix s).map Complex.ofReal x y)).im = 0
      simp only [Matrix.map_apply, ← Complex.ofReal_mul, Complex.ofReal_im]) tendsto_const_nhds

private theorem isResidualTriple_canonical {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.IsResidualTriple W.spectralRadius⁻¹ W.genEigenspaceIndexRho
      ((W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho).map Complex.re) := by
  set ρ := W.spectralRadius; set m := W.genEigenspaceIndexRho
  set Θℂ := W.nilpotentRho ^ (m - 1) * W.spectralProjRho; set Θ : Matrix V V ℝ := Θℂ.map Complex.re
  have : (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)).NeBot := nhdsWithin_Ioo_neBot (inv_pos.mpr hρ)
  have hcont : Continuous (Matrix.map · Complex.re : Matrix V V ℂ → Matrix V V ℝ) :=
    continuous_id.matrix_map Complex.continuous_re
  have hlim : Tendsto (fun s : ℝ ↦ (1 - (ρ⁻¹)⁻¹ * s) ^ m • W.growthMatrix s)
      (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 Θ) :=
    (hcont.continuousAt.tendsto.comp (tendsto_pow_sub_smul_growthMatrix_map_ofReal hρ)).congr
      fun s ↦ by
        ext x y; simp only [Function.comp_def, Matrix.map_apply, inv_inv]
        change (((_ : ℝ) : ℂ) * ((W.growthMatrix s).map Complex.ofReal x y)).re =
          (1 - W.spectralRadius * s) ^ W.genEigenspaceIndexRho * W.growthMatrix s x y
        simp only [Matrix.map_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  have him0 := nilpotentRho_pow_pred_map_im_eq_zero hρ
  have hmap_Θ : Θ.map Complex.ofReal = Θℂ := by
    ext x y
    exact Complex.ext (by simp [Θ]) (by simpa [Θ] using (congrFun (congrFun him0 x) y).symm)
  have hΘ_ne : Θ ≠ 0 := fun h0 ↦ nilpotentRho_pow_pred_mul_spectralProjRho_ne_zero hρ <| by
    change Θℂ = 0; rw [← hmap_Θ, h0]; ext x y; simp
  have hΘ_nonneg : ∀ x y : V, 0 ≤ Θ x y := fun x y ↦ by
    refine ge_of_tendsto ((continuous_id.matrix_elem x y).continuousAt.tendsto.comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * ρ < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h
    simp only [Function.comp_def, inv_inv]
    exact mul_nonneg (pow_nonneg (by linarith) m) (W.growthMatrix_nonneg hs.1.le hs_lt x y)
  exact (isResidualTriple_def _ _ _ _).mpr
    ⟨inv_pos.mpr hρ, one_le_genEigenspaceIndexRho hρ, hΘ_nonneg, hΘ_ne, hlim⟩

/-- **Proposition 2.2**: For every finite weighted digraph `W` of positive
spectral radius `ρ > 0`, there exists a unique residual triple `(λ, h, Θ)`. -/
theorem existsUnique_isResidualTriple {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    ∃! p : ℝ × ℕ × Matrix V V ℝ, W.IsResidualTriple p.1 p.2.1 p.2.2 := by
  set ρ := W.spectralRadius; set m := W.genEigenspaceIndexRho
  set Θ := (W.nilpotentRho ^ (m - 1) * W.spectralProjRho).map Complex.re
  have hcan := isResidualTriple_canonical hρ; have hcan' := (isResidualTriple_def _ _ _ _).mp hcan
  refine ⟨(ρ⁻¹, m, Θ), hcan, ?_⟩
  rintro ⟨lam, h, Θ'⟩ htrip
  obtain ⟨hlam_pos, hh_pos, _, hΘ'_ne, hlim'⟩ := (isResidualTriple_def _ _ _ _).mp htrip
  have : (nhdsWithin lam (Set.Ioo 0 lam)).NeBot := nhdsWithin_Ioo_neBot hlam_pos
  have : (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)).NeBot := nhdsWithin_Ioo_neBot (inv_pos.mpr hρ)
  have hlam_eq : lam = ρ⁻¹ := by
    rcases lt_trichotomy lam ρ⁻¹ with hlt | heq | hgt
    · exfalso
      have hlam_ρ : lam * ρ < 1 := by
        have h1 := mul_lt_mul_of_pos_right hlt hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h1
      have hdet_ne : (1 - lam • W.adjMatrix).det ≠ 0 := left_ne_zero_of_mul_eq_one <| by
        rw [← Matrix.det_mul, W.one_sub_smul_mul_growthMatrix hlam_pos.le hlam_ρ, Matrix.det_one]
      have hcont_inv : ContinuousAt (fun s : ℝ ↦ (1 - s • W.adjMatrix)⁻¹) lam :=
        continuousAt_matrix_inv_field (continuous_const.sub
          ((continuous_id : Continuous fun s : ℝ ↦ s).smul continuous_const)).continuousAt hdet_ne
      have hH_tendsto : Tendsto W.growthMatrix (nhdsWithin lam (Set.Ioo 0 lam))
          (𝓝 ((1 - lam • W.adjMatrix)⁻¹)) := by
        refine (hcont_inv.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_lt : s * ρ < 1 := by
          have h1 := mul_lt_mul_of_pos_right (hs.2.trans hlt) hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h1
        exact (matrix_eq_inv_of_mul_eq_one (W.one_sub_smul_mul_growthMatrix hs.1.le hs_lt)).symm
      exact hΘ'_ne (tendsto_nhds_unique hlim'
        (by simpa using (tendsto_one_sub_mul_pow_zero hlam_pos.ne' hh_pos.ne').smul hH_tendsto))
    · exact heq
    · exfalso
      obtain ⟨v, hv0, hvne, hAv⟩ := exists_nonneg_perron_eigenvector hρ
      have hpow_v : ∀ k : ℕ, W.adjMatrix ^ k *ᵥ v = ρ ^ k • v := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul,
            mul_comm (W.spectralRadius ^ k), ← pow_succ']
      obtain ⟨x, hvx⟩ : ∃ x : V, 0 < v x := by
        by_contra hall; push Not at hall; exact hvne (funext fun x ↦ le_antisymm (hall x) (hv0 x))
      have hnot_sum : ∀ s ∈ Set.Ioo ρ⁻¹ lam,
          ¬ Summable fun k : ℕ ↦ s ^ k • (W.adjMatrix ^ k) := fun s hs hsum ↦ by
        have hsρ : 1 < s * ρ := by
          have h1 := mul_lt_mul_of_pos_right hs.1 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h1
        have hlin : Continuous (fun M : Matrix V V ℝ ↦ ∑ y : V, M x y * v y) :=
          continuous_finsetSum _ fun y _ ↦ (continuous_id.matrix_elem x y).mul continuous_const
        have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ y : V, (s ^ k • (W.adjMatrix ^ k)) x y * v y)
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using hlin.continuousAt.tendsto.comp hsum.tendsto_atTop_zero
        have heval : ∀ k : ℕ, ∑ y : V, (s ^ k • (W.adjMatrix ^ k)) x y * v y =
            (s * ρ) ^ k * v x := fun k ↦ by
          have hk := congrFun (hpow_v k) x
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
          rw [mul_pow, mul_assoc, ← hk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by simp [mul_assoc]
        simp_rw [heval] at hsum_lim
        linarith [ge_of_tendsto' hsum_lim fun k ↦ le_mul_of_one_le_left hvx.le (one_le_pow₀ hsρ.le)]
      have hmem_nhds : Set.Ioo ρ⁻¹ lam ∈ nhdsWithin lam (Set.Ioo 0 lam) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)) self_mem_nhdsWithin)
          fun _ ⟨hs1, _, hs2⟩ ↦ ⟨hs1, hs2⟩
      exact hΘ'_ne (tendsto_nhds_unique hlim' (tendsto_const_nhds.congr' (by
        filter_upwards [hmem_nhds] with s hs
        rw [growthMatrix_def, tsum_eq_zero_of_not_summable (hnot_sum s hs), smul_zero])))
  subst hlam_eq
  have hle_exp : ∀ {a b : ℕ} {A B : Matrix V V ℝ}, A ≠ 0 →
      Tendsto (fun s : ℝ ↦ (1 - (ρ⁻¹)⁻¹ * s) ^ a • W.growthMatrix s)
        (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 A) →
      Tendsto (fun s : ℝ ↦ (1 - (ρ⁻¹)⁻¹ * s) ^ b • W.growthMatrix s)
        (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 B) → a ≤ b := fun {a b A B} hA hta htb ↦ by
    by_contra hlt; push Not at hlt
    have hmul : Tendsto (fun s : ℝ ↦ (1 - (ρ⁻¹)⁻¹ * s) ^ a • W.growthMatrix s)
        (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 0) :=
      ((by simpa using (tendsto_one_sub_mul_pow_zero (inv_ne_zero hρ.ne')
        (by omega : a - b ≠ 0)).smul htb :
        Tendsto (fun s : ℝ ↦ (1 - (ρ⁻¹)⁻¹ * s) ^ (a - b) •
          ((1 - (ρ⁻¹)⁻¹ * s) ^ b • W.growthMatrix s))
          (nhdsWithin ρ⁻¹ (Set.Ioo 0 ρ⁻¹)) (𝓝 0))).congr fun s ↦ by
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact hA (tendsto_nhds_unique hta hmul)
  have hh_eq : h = m := le_antisymm
    (hle_exp hΘ'_ne hlim' hcan'.2.2.2.2) (hle_exp hcan'.2.2.2.1 hcan'.2.2.2.2 hlim')
  subst hh_eq; rw [show Θ' = Θ from tendsto_nhds_unique hlim' hcan'.2.2.2.2]

private theorem residualTriple_eq_canonical {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    (W.residualOrder = W.genEigenspaceIndexRho ∧
      W.residualMatrix =
        (W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho).map Complex.re) ∧
      W.IsResidualTriple W.spectralRadius⁻¹ W.residualOrder W.residualMatrix := by
  obtain ⟨p, hp, hpu⟩ := existsUnique_isResidualTriple hρ
  obtain ⟨lam, hlam⟩ := exists_lam_isResidualTriple_of_exists ⟨p.1, p.2.1, p.2.2, hp⟩
  have h12 := (hpu (lam, W.residualOrder, W.residualMatrix) hlam).trans
    (hpu (W.spectralRadius⁻¹, W.genEigenspaceIndexRho,
      (W.nilpotentRho ^ (W.genEigenspaceIndexRho - 1) * W.spectralProjRho).map Complex.re)
      (isResidualTriple_canonical hρ)).symm
  exact ⟨⟨congr_arg (fun q ↦ q.2.1) h12, congr_arg (fun q ↦ q.2.2) h12⟩,
    (show lam = W.spectralRadius⁻¹ from congr_arg Prod.fst h12) ▸ hlam⟩

/-- For `ρ(W) > 0`, `(ρ(W)⁻¹, W.residualOrder, W.residualMatrix)` is the unique residual triple of
`W`. -/
theorem isResidualTriple_residualMatrix {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.IsResidualTriple W.spectralRadius⁻¹ W.residualOrder W.residualMatrix :=
  (residualTriple_eq_canonical hρ).2

/-- The residual order `h` of `W` equals the generalized eigenspace index at `ρ(W)`. -/
theorem residualOrder_eq_genEigenspaceIndexRho {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : W.residualOrder = W.genEigenspaceIndexRho :=
  (residualTriple_eq_canonical hρ).1.1

/-- The residual order `h` of `W` equals the multiplicity of `ρ(W)` as a root of the minimal
polynomial of `W.complexLin` (linking Proposition 2.2 to Rothblum's index theorem). -/
theorem residualOrder_eq_minpoly_rootMultiplicity {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) :
    W.residualOrder = (minpoly ℂ W.complexLin).rootMultiplicity (W.spectralRadius : ℂ) := by
  rw [residualOrder_eq_genEigenspaceIndexRho hρ, genEigenspaceIndexRho_def,
    Module.End.maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly]

/-- Complexification of the residual matrix: `Θ = N^{h - 1} P_ρ`. -/
theorem residualMatrix_map_ofReal {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.residualMatrix.map Complex.ofReal =
      W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho := by
  rw [(residualTriple_eq_canonical hρ).1.1, (residualTriple_eq_canonical hρ).1.2]
  have him0 := nilpotentRho_pow_pred_map_im_eq_zero hρ
  ext x y; exact Complex.ext (by simp) (by simpa using (congrFun (congrFun him0 x) y).symm)

private theorem adjMatrix_map_comm_nilpotentRho (W : WeightedDigraph V) :
    Commute W.nilpotentRho (W.adjMatrix.map Complex.ofReal) := by
  rw [Commute, SemiconjBy, nilpotentRho_def, Matrix.mul_assoc,
    ← adjMatrix_map_mul_spectralProjRho, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]

/-- Left eigen-equation `F Θ = ρ(W) Θ` for the residual matrix. -/
theorem adjMatrix_mul_residualMatrix {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.adjMatrix * W.residualMatrix = W.spectralRadius • W.residualMatrix := by
  apply map_ofReal_injective; dsimp only
  rw [map_ofReal_mul, map_ofReal_smul, residualMatrix_map_ofReal hρ]
  have hm_eq := residualOrder_eq_genEigenspaceIndexRho hρ
  have hm_pos : 1 ≤ W.residualOrder := hm_eq ▸ one_le_genEigenspaceIndexRho hρ
  have hP_absorb : W.spectralProjRho * (W.nilpotentRho ^ (W.residualOrder - 1) *
      W.spectralProjRho) = W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho := by
    rw [← Matrix.mul_assoc, ((commute_spectralProjRho_nilpotentRho W).pow_right _).eq,
      Matrix.mul_assoc, spectralProjRho_mul_self]
  calc W.adjMatrix.map Complex.ofReal *
        (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho)
      = (W.adjMatrix.map Complex.ofReal * W.spectralProjRho) *
          (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho) := by
        conv_lhs => rw [← hP_absorb, ← Matrix.mul_assoc]
    _ = (W.spectralRadius : ℂ) •
          (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho +
            W.nilpotentRho ^ W.residualOrder * W.spectralProjRho) := by
        rw [adjMatrix_map_mul_spectralProjRho_eq hρ, Matrix.smul_mul, Matrix.add_mul,
          hP_absorb, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hm_pos]
    _ = (W.spectralRadius : ℂ) •
          (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho) := by
        rw [hm_eq, nilpotentRho_pow_eq_zero hρ, Matrix.zero_mul, add_zero]

/-- Right eigen-equation `Θ F = ρ(W) Θ` for the residual matrix. -/
theorem residualMatrix_mul_adjMatrix {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.residualMatrix * W.adjMatrix = W.spectralRadius • W.residualMatrix := by
  apply map_ofReal_injective; dsimp only
  rw [map_ofReal_mul, map_ofReal_smul, residualMatrix_map_ofReal hρ]
  have hcomm_Θ : (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho) *
      W.adjMatrix.map Complex.ofReal = W.adjMatrix.map Complex.ofReal *
        (W.nilpotentRho ^ (W.residualOrder - 1) * W.spectralProjRho) := by
    rw [Matrix.mul_assoc, ← adjMatrix_map_mul_spectralProjRho, ← Matrix.mul_assoc,
      ((adjMatrix_map_comm_nilpotentRho W).pow_left _).eq, Matrix.mul_assoc]
  rw [hcomm_Θ, ← residualMatrix_map_ofReal hρ, ← map_ofReal_mul,
    adjMatrix_mul_residualMatrix hρ, map_ofReal_smul]

/-- The residual matrix is entrywise nonnegative. -/
theorem residualMatrix_nonneg {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) (x y : V) :
    0 ≤ W.residualMatrix x y :=
  ((isResidualTriple_def _ _ _ _).mp (isResidualTriple_residualMatrix hρ)).2.2.1 x y

/-- The residual matrix is nonzero. -/
theorem residualMatrix_ne_zero {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.residualMatrix ≠ 0 :=
  ((isResidualTriple_def _ _ _ _).mp (isResidualTriple_residualMatrix hρ)).2.2.2.1

/-- The residual order `h` is positive whenever `ρ(W) > 0`. -/
theorem residualOrder_pos {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    0 < W.residualOrder :=
  ((isResidualTriple_def _ _ _ _).mp (isResidualTriple_residualMatrix hρ)).2.1

/-- The defining limit `(1 - ρ(W) s)^h • H(s) → Θ` as `s → ρ(W)⁻¹⁻`. -/
theorem tendsto_residualMatrix {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 W.residualMatrix) := by
  simpa [inv_inv] using
    ((isResidualTriple_def _ _ _ _).mp (isResidualTriple_residualMatrix hρ)).2.2.2.2

/-- Entrywise limit `(1 - ρ(W) s)^h H(s)_{x,y} → Θ_{x,y}` as `s → ρ(W)⁻¹⁻`
(Proposition 2.2, second part). -/
theorem tendsto_pow_sub_mul_growthMatrix_entry {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius)
    (x y : V) :
    Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder * W.growthMatrix s x y)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.residualMatrix x y)) := by
  simpa [Function.comp_def, Matrix.smul_apply, smul_eq_mul] using
    (continuous_id.matrix_elem x y).continuousAt.tendsto.comp (tendsto_residualMatrix hρ)

/-- For every exponent `k > W.residualOrder`, `(1 - ρ(W) s)^k H(s)_{x,y} → 0` as `s → ρ(W)⁻¹⁻`
(Proposition 2.2, subexponential degree bound `≤ h - 1`). -/
theorem tendsto_pow_sub_mul_growthMatrix_entry_eq_zero_of_lt {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {k : ℕ} (hk : W.residualOrder < k) (x y : V) :
    Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ k * W.growthMatrix s x y)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
  have hzero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ (k - W.residualOrder))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
    simpa [inv_inv] using
      tendsto_one_sub_mul_pow_zero (inv_ne_zero hρ.ne') (Nat.sub_ne_zero_of_lt hk)
  refine (by simpa using hzero.mul (tendsto_pow_sub_mul_growthMatrix_entry hρ x y) :
      Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ (k - W.residualOrder) *
        ((1 - W.spectralRadius * s) ^ W.residualOrder * W.growthMatrix s x y))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0)).congr fun s ↦ ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]

/-- Characterization of the positive entries of `Θ` via the pole order of `H(s)_{x,y}`
(Proposition 2.2, second part). -/
theorem residualMatrix_pos_iff_exists_pos_limit {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (x y : V) :
    0 < W.residualMatrix x y ↔
      ∃ t : ℝ, 0 < t ∧
        Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ W.residualOrder * W.growthMatrix s x y)
          (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 t) := by
  have : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    nhdsWithin_Ioo_neBot (inv_pos.mpr hρ)
  exact ⟨fun hpos ↦ ⟨W.residualMatrix x y, hpos, tendsto_pow_sub_mul_growthMatrix_entry hρ x y⟩,
    fun ⟨t, _, hlim⟩ ↦
      by rwa [tendsto_nhds_unique (tendsto_pow_sub_mul_growthMatrix_entry hρ x y) hlim]⟩

end Part3

/-! ### Part 4: Aperiodic matrix-power asymptotic (for Theorem 5.5) -/

section Part4

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem tendsto_choose_div_choose_succ (j : ℕ) :
    Tendsto (fun k : ℕ ↦ (Nat.choose k j : ℝ) / (Nat.choose k (j + 1) : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ ((j + 1 : ℝ) / ((k : ℝ) - (j : ℝ)))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using (tendsto_const_nhds (x := (j + 1 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (j + 1)] with k hk
  have hrel : (k.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (k.choose j : ℝ) * ((k : ℝ) - (j : ℝ)) := by
    have hcast := congr_arg (Nat.cast (R := ℝ)) (by linarith [Nat.choose_succ_right_eq k j] :
      k.choose (j + 1) * (j + 1) = k.choose j * (k - j))
    push_cast [Nat.cast_sub (by omega : j ≤ k)] at hcast; exact hcast
  field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hk)).ne',
    (sub_pos.mpr (Nat.cast_lt.mpr (by omega : j < k))).ne']; linarith

private theorem tendsto_choose_div_choose_of_lt {j d : ℕ} (hjd : j < d) :
    Tendsto (fun k : ℕ ↦ (Nat.choose k j : ℝ) / (Nat.choose k d : ℝ)) atTop (𝓝 0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjd) with hlt | rfl
    · refine (by simpa using (ih hlt).mul (tendsto_choose_div_choose_succ d) :
          Tendsto (fun k : ℕ ↦ ((Nat.choose k j : ℝ) / (Nat.choose k d : ℝ)) *
            ((Nat.choose k d : ℝ) / (Nat.choose k (d + 1) : ℝ))) atTop (𝓝 0)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop d] with k hk
      field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hk)).ne']
    · exact tendsto_choose_div_choose_succ j

private theorem exists_exp_bound_of_spectrum_lt_one (B : Matrix V V ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ B, ‖μ‖ < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x y : V), ‖(B ^ k) x y‖ ≤ C * r ^ k := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  have hsr_lt : _root_.spectralRadius ℂ B < 1 := by
    have hfin : (spectrum ℂ B).Finite := Matrix.finite_spectrum B
    by_cases hempty : (spectrum ℂ B).Nonempty
    · obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image hfin.toFinset
        (fun μ ↦ (‖μ‖₊ : ENNReal)) (hfin.toFinset_nonempty.mpr hempty)
      have hsr_le : _root_.spectralRadius ℂ B ≤ (‖μ₀‖₊ : ENNReal) := by
        rw [spectralRadius_eq_of_unital]
        exact iSup₂_le fun μ hμ ↦ hmax μ (hfin.mem_toFinset.mpr hμ)
      have hμ₀_lt : ‖μ₀‖₊ < 1 := by exact_mod_cast hspec μ₀ (hfin.mem_toFinset.mp hμ₀)
      exact lt_of_le_of_lt hsr_le (by exact_mod_cast hμ₀_lt)
    · rw [Set.not_nonempty_iff_eq_empty] at hempty; rw [spectralRadius_eq_of_unital, hempty]; simp
  have hg_lt : gelfandRadius B < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hsr_lt)
  set r : ℝ := (gelfandRadius B + 1) / 2 with hr_def
  obtain ⟨C, hC, hbound⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt B (by linarith [hr_def] : gelfandRadius B < r)
  exact ⟨C, hC, r, ⟨by linarith [gelfandRadius_nonneg B, hr_def], by linarith [hr_def]⟩,
    fun k x y ↦ (Matrix.norm_apply_le_linfty_opNorm _ x y).trans (hbound k)⟩

/-- **Aperiodic matrix-power asymptotic** (supporting Theorem 5.5 `\label{thr:8}`): if `ρ(W) > 0`
and every basic access class of `W` is aperiodic, then
`((C(k, h - 1) * ρ(W)^k)⁻¹ • F^k) → Θ` as `k → ∞`. -/
theorem tendsto_div_choose_pow_adjMatrix_of_aperiodic {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    Tendsto
      (fun k : ℕ ↦
        ((Nat.choose k (W.residualOrder - 1) : ℝ) * W.spectralRadius ^ k)⁻¹ • (W.adjMatrix ^ k))
      atTop (𝓝 W.residualMatrix) := by
  set ρ := W.spectralRadius; set m := W.residualOrder; set P := W.spectralProjRho
  set Q := 1 - P; set N := W.nilpotentRho
  set Aℂ := W.adjMatrix.map Complex.ofReal; set M := (ρ : ℂ)⁻¹ • Aℂ
  have hm_eq : m = W.genEigenspaceIndexRho := residualOrder_eq_genEigenspaceIndexRho hρ
  have hm_pos : 1 ≤ m := hm_eq ▸ one_le_genEigenspaceIndexRho hρ
  have hMP_comm : Commute M P := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, adjMatrix_map_mul_spectralProjRho]
  have hMQ_comm : Commute M Q := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, adjMatrix_map_mul_complProj]
  have hMP_eq : M * P = P + N := by
    change (ρ : ℂ)⁻¹ • Aℂ * P = P + W.nilpotentRho
    rw [nilpotentRho_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, add_sub_cancel]
  have hMk_split : ∀ k : ℕ, 1 ≤ k → M ^ k = (P + N) ^ k + (M * Q) ^ k := fun k hk ↦ by
    rw [← hMP_eq, hMP_comm.mul_pow, hMQ_comm.mul_pow,
      idem_pow_eq (spectralProjRho_mul_self W) hk, idem_pow_eq (complProj_mul_self W) hk,
      ← Matrix.mul_add, show P + Q = 1 by simp [Q], Matrix.mul_one]
  have hPN_expand : ∀ k : ℕ, m ≤ k →
      (P + N) ^ k = ∑ j ∈ Finset.range m, (Nat.choose k j : ℂ) • (N ^ j * P) := fun k hk ↦ by
    rw [add_comm P N, (commute_spectralProjRho_nilpotentRho W).symm.add_pow]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        N ^ j * P ^ (k - j) * (k.choose j : Matrix V V ℂ) =
          (k.choose j : ℂ) • (N ^ j * P) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : (k.choose j : Matrix V V ℂ) = (k.choose j : ℂ) • (1 : Matrix V V ℂ) := by
        ext x y; by_cases h : x = y <;> simp [Matrix.natCast_apply, h]
      rw [hcast, Matrix.mul_smul, Matrix.mul_one]; congr 1
      by_cases hkj : k - j = 0
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
        rw [hkj, pow_zero, Matrix.mul_one, pow_succ, Matrix.mul_assoc,
          nilpotentRho_mul_spectralProjRho, ← pow_succ]
      · rw [idem_pow_eq (spectralProjRho_mul_self W) (Nat.pos_of_ne_zero hkj)]
    rw [Finset.sum_congr rfl hterm]
    refine (Finset.sum_subset (Finset.range_mono (by omega : m ≤ k + 1)) fun j _ hjm ↦ ?_).symm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (by simpa [Finset.mem_range] using hjm))
    rw [pow_add, hm_eq, nilpotentRho_pow_eq_zero hρ, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  have hP_lim : Tendsto
      (fun k : ℕ ↦ ((Nat.choose k (m - 1) : ℝ) : ℂ)⁻¹ • (P + N) ^ k)
      atTop (𝓝 (N ^ (m - 1) * P)) := by
    have hlim_each : Tendsto
        (fun k : ℕ ↦ ∑ j ∈ Finset.range m,
          (((Nat.choose k j : ℝ) / (Nat.choose k (m - 1) : ℝ) : ℝ) : ℂ) • (N ^ j * P))
        atTop (𝓝 (∑ j ∈ Finset.range m, (if j = m - 1 then (1 : ℂ) else 0) • (N ^ j * P))) :=
      tendsto_finset_sum_aux _ fun j hj ↦ by
        have hj_lt : j < m := Finset.mem_range.mp hj
        by_cases hjeq : j = m - 1
        · subst hjeq; simp only [↓reduceIte]
          refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.congr' ?_)).smul_const _
          filter_upwards [Filter.eventually_ge_atTop (m - 1)] with k hk
          exact (div_self (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne').symm
        · simp only [hjeq, ↓reduceIte]
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_choose_div_choose_of_lt (by omega : j < m - 1))).smul_const (N ^ j * P)
    rw [Finset.sum_eq_single (m - 1) (fun j _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)] at hlim_each
    simp only [↓reduceIte, one_smul] at hlim_each
    refine hlim_each.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    rw [hPN_expand k hk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; push_cast; ring
  have hspec_lt : ∀ μ ∈ spectrum ℂ (M * Q), ‖μ‖ < 1 := fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have heig : Module.End.HasEigenvalue (Matrix.toLin' (M * Q)) μ := by
        rw [Module.End.hasEigenvalue_iff_mem_spectrum]
        change μ ∈ spectrum ℂ ((Matrix.toLinAlgEquiv' (R := ℂ) (n := V)) (M * Q))
        rwa [AlgEquiv.spectrum_eq]
      obtain ⟨v, hv_eig, hv_ne⟩ := heig.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
      have hQv : Q *ᵥ v = v := by
        have h1 := congr_arg (Q *ᵥ ·) hv_eig
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hMQ_comm.eq, Matrix.mul_assoc,
          complProj_mul_self W, hv_eig, Matrix.mulVec_smul] at h1
        exact smul_right_injective _ hμ0 h1.symm
      have hAv : Aℂ *ᵥ v = ((ρ : ℂ) * μ) • v := by
        have h1 : M *ᵥ v = μ • v := by conv_lhs => rw [← hQv]; rw [Matrix.mulVec_mulVec, hv_eig]
        simpa [M, Matrix.smul_mulVec, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne')] using congr_arg ((ρ : ℂ) • ·) h1
      have hρμ_mem : (ρ : ℂ) * μ ∈ spectrum ℂ Aℂ := by
        rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := V)),
          ← Module.End.hasEigenvalue_iff_mem_spectrum]
        exact Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv_ne⟩
      have hρμ_ne : (ρ : ℂ) * μ ≠ (ρ : ℂ) := fun heq ↦ by
        rw [heq] at hAv
        have hbot : v ∈ W.genEigenspaceRho ⊓ W.genEigenspaceCompl :=
          ⟨genEigenspaceRho_def W ▸ Module.End.eigenspace_le_maxGenEigenspace
            (Module.End.mem_eigenspace_iff.mpr hAv),
            hQv ▸ sub_spectralProjRho_mulVec_mem_compl W v⟩
        rw [W.isCompl_genEigenspaceRho.disjoint.eq_bot, Submodule.mem_bot] at hbot; exact hv_ne hbot
      have hlt : ‖(ρ : ℂ) * μ‖ < ρ :=
        lt_of_le_of_ne (norm_le_spectralRadius_of_mem_spectrum W hρμ_mem)
          fun heq ↦ hρμ_ne (spectrum_eq_rho_of_norm_eq_of_aperiodic haper hρμ_mem heq)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hlt
      exact (mul_lt_iff_lt_one_right hρ).mp hlt
  have hQ_lim : Tendsto
      (fun k : ℕ ↦ ((Nat.choose k (m - 1) : ℝ) : ℂ)⁻¹ • (M * Q) ^ k) atTop (𝓝 0) := by
    obtain ⟨C, _, r, hr, hbound⟩ := exists_exp_bound_of_spectrum_lt_one (M * Q) hspec_lt
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ C * r ^ k) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C)
    filter_upwards [Filter.eventually_ge_atTop (m - 1)] with k hk
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hk))]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.choose_pos hk)))
      (hbound k x y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hℂ_lim : Tendsto
      (fun k : ℕ ↦ (((Nat.choose k (m - 1) : ℝ) * ρ ^ k)⁻¹ : ℂ) • (Aℂ ^ k))
      atTop (𝓝 (W.residualMatrix.map Complex.ofReal)) := by
    rw [residualMatrix_map_ofReal hρ]
    refine (by simpa using hP_lim.add hQ_lim : Tendsto
        (fun k : ℕ ↦ ((Nat.choose k (m - 1) : ℝ) : ℂ)⁻¹ • (P + N) ^ k +
          ((Nat.choose k (m - 1) : ℝ) : ℂ)⁻¹ • (M * Q) ^ k)
        atTop (𝓝 (N ^ (m - 1) * P))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [← smul_add, ← hMk_split k hk]
    simp only [M, smul_pow, smul_smul, inv_pow, _root_.mul_inv_rev, mul_comm]
  have hre_lim :=
    (continuous_id.matrix_map Complex.continuous_re).continuousAt.tendsto.comp hℂ_lim
  rw [show (id (W.residualMatrix.map Complex.ofReal)).map Complex.re = W.residualMatrix from by
    ext x y; simp] at hre_lim
  refine hre_lim.congr fun k ↦ ?_; ext x y
  have hcast : (((Nat.choose k (m - 1) : ℝ) * ρ ^ k)⁻¹ : ℂ) =
      ((((Nat.choose k (m - 1) : ℝ) * ρ ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  dsimp only [Function.comp_def, id]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Aℂ, map_ofReal_pow, hcast]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

end Part4

end WeightedDigraph

end Papers.arxiv_2410_01863
