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

public import Papers.arxiv_2410_01863.UmbrellaDecomposition

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Biorthogonal Basic-Class Eigenvectors for Augmented Umbrella Digraphs

Constructs the canonical nonnegative right and left `ρ(W)`-eigenvectors
`WeightedDigraph.rightBasicEigenvector` and `WeightedDigraph.leftBasicEigenvector` associated with
each basic access class of an augmented umbrella digraph, and establishes their eigen-equations,
biorthogonality, and positivity characterizations (`thr:2` item 2 and `thr:3` item 2 of
`2024-FCT-arxiv.tex`).

## Main declarations

* Complement spectral bound: `WeightedDigraph.basicUnion`, `WeightedDigraph.nonBasicComplement`,
  `WeightedDigraph.spectralRadius_subdigraph_nonBasicComplement_lt`,
  `WeightedDigraph.spectralRadius_subdigraph_lt_of_subset_nonBasicComplement`,
  `WeightedDigraph.basicClassFinset`.
* Biorthogonal basis vectors: `WeightedDigraph.rightBasicEigenvector`,
  `WeightedDigraph.leftBasicEigenvector`, `WeightedDigraph.adjMatrix_mulVec_rightBasicEigenvector`,
  `WeightedDigraph.leftBasicEigenvector_vecMul_adjMatrix`,
  `WeightedDigraph.leftBasicEigenvector_dotProduct_rightBasicEigenvector`,
  `WeightedDigraph.rightBasicEigenvector_pos_iff`,
  `WeightedDigraph.leftBasicEigenvector_pos_iff`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Basic-class complement and augmented-umbrella biorthogonal eigenvectors -/

section AugmentedEigenvectors

variable {V : Type*}

/-- Union `T₂` of all basic access classes of `W`. -/
def basicUnion [Fintype V] (W : WeightedDigraph V) : Set V :=
  {x : V | ∃ D : Set V, W.IsBasicClass D ∧ x ∈ D}

theorem basicUnion_def [Fintype V] (W : WeightedDigraph V) :
    W.basicUnion = {x : V | ∃ D : Set V, W.IsBasicClass D ∧ x ∈ D} := by rfl

@[simp]
theorem mem_basicUnion_iff [Fintype V] (W : WeightedDigraph V) (x : V) :
    x ∈ W.basicUnion ↔ ∃ D : Set V, W.IsBasicClass D ∧ x ∈ D := by rfl

/-- Complement `T₁ = T₂ᶜ` of the union of all basic access classes of `W`. -/
def nonBasicComplement [Fintype V] (W : WeightedDigraph V) : Set V :=
  W.basicUnionᶜ

theorem nonBasicComplement_def [Fintype V] (W : WeightedDigraph V) :
    W.nonBasicComplement = W.basicUnionᶜ := by rfl

@[simp]
theorem mem_nonBasicComplement_iff [Fintype V] (W : WeightedDigraph V) (x : V) :
    x ∈ W.nonBasicComplement ↔ ¬ ∃ D : Set V, W.IsBasicClass D ∧ x ∈ D := by rfl

private theorem hasAccess_of_subdigraph {W : WeightedDigraph V} {S : Set V} {x y : S}
    (h : (W.subdigraph S).HasAccess x y) : W.HasAccess x.1 y.1 := by
  rw [hasAccess_def] at h
  induction h with
  | refl => exact W.hasAccess_refl x.1
  | @tail b c _ hbc ih =>
    have hbc' : W.Edge b.1 c.1 := by
      rw [edge_iff] at hbc ⊢
      simpa [subdigraph_weight] using hbc
    exact ih.trans (W.hasAccess_of_edge hbc')

private theorem hasAccess_subdigraph_nonBasicComplement_of_hasAccess [Fintype V]
    {W : WeightedDigraph V} {x y : W.nonBasicComplement} (h : W.HasAccess x.1 y.1)
    (hyx : W.HasAccess y.1 x.1) : (W.subdigraph W.nonBasicComplement).HasAccess x y := by
  rw [hasAccess_def] at h ⊢
  suffices ∀ a b : V, Relation.ReflTransGen W.Edge a b →
      ∀ (ha : a ∈ W.nonBasicComplement) (hb : b ∈ W.nonBasicComplement),
      W.HasAccess b a →
      Relation.ReflTransGen (W.subdigraph W.nonBasicComplement).Edge ⟨a, ha⟩ ⟨b, hb⟩ from
    this x.1 y.1 h x.2 y.2 hyx
  intro a b hab
  induction hab with
  | refl => intro _ _ _; exact Relation.ReflTransGen.refl
  | @tail c d hac hcd ih =>
    intro ha hd hda
    have hcd' : W.Edge c d := hcd
    have hc : c ∈ W.nonBasicComplement := by
      rw [mem_nonBasicComplement_iff]
      rintro ⟨D, hD, hcD⟩
      have hDacc := (W.isBasicClass_def D).mp hD |>.1
      have ha_comm : W.Communicates c a :=
        (W.communicates_def c a).mpr
          ⟨(W.hasAccess_of_edge hcd').trans hda, (W.hasAccess_def a c).mpr hac⟩
      have haD : a ∈ D := by
        rw [hDacc.eq_accessClass hcD, mem_accessClass_iff]
        exact ha_comm
      exact ha ⟨D, hD, haD⟩
    have hca : W.HasAccess c a := (W.hasAccess_of_edge hcd').trans hda
    exact Relation.ReflTransGen.tail (ih ha hc hca) ((edge_iff _ _ _).mpr
      (by simpa [subdigraph_weight] using (edge_iff W c d).mp hcd'))

private theorem spectrum_reindex_eq' {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (e : n ≃ m)
    (he : ∀ i j : n, A i j = B (e i) (e j)) :
    spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
  have hmat : A.map Complex.ofReal =
      (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (B.map Complex.ofReal) := by
    ext i j; simp [he i j]
  rw [hmat, AlgEquiv.spectrum_eq]

/-- On the complement `T₁` of all basic access classes, `ρ(W|_{T₁}) < ρ(W)` whenever
`ρ(W) > 0`. -/
theorem spectralRadius_subdigraph_nonBasicComplement_lt [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) [Fintype W.nonBasicComplement] :
    (W.subdigraph W.nonBasicComplement).spectralRadius < W.spectralRadius := by
  classical
  by_cases hemp : IsEmpty W.nonBasicComplement
  · have h0 : (W.subdigraph W.nonBasicComplement).spectralRadius = 0 := by
      rw [spectralRadius_def, Matrix.perronRoot_def]
      have hspec : spectrum ℂ ((W.subdigraph W.nonBasicComplement).adjMatrix.map Complex.ofReal) =
          ∅ := by
        ext μ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hμ
        exact hμ ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, funext fun i ↦ isEmptyElim i⟩
      rw [spectralRadius_eq_of_unital, hspec]; simp
    linarith
  · rw [not_isEmpty_iff] at hemp
    have hsup := (W.subdigraph W.nonBasicComplement).spectralRadius_eq_sup_accessClass
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : W.nonBasicComplement ↦
        ((W.subdigraph W.nonBasicComplement).subdigraph
          ((W.subdigraph W.nonBasicComplement).accessClass v)).spectralRadius)
    rw [hsup, hx]
    let C : Set W.nonBasicComplement := (W.subdigraph W.nonBasicComplement).accessClass x
    let D : Set V := W.accessClass x.1
    have hC_sub : ∀ u : C, u.1.1 ∈ D := fun u ↦ by
      have hu := (mem_accessClass_iff (W.subdigraph W.nonBasicComplement) x u.1).mp u.2
      rw [communicates_def] at hu
      rw [mem_accessClass_iff, communicates_def]
      exact ⟨hasAccess_of_subdigraph hu.1, hasAccess_of_subdigraph hu.2⟩
    let S : Set D := {d : D | ∃ u : C, u.1.1 = d.1}
    let e : C ≃ S :=
      ⟨fun u ↦ ⟨⟨u.1.1, hC_sub u⟩, ⟨u, rfl⟩⟩,
       fun d ↦ d.2.choose,
       fun u ↦ Subtype.ext (Subtype.ext (Exists.choose_spec (⟨u, rfl⟩ : ∃ v : C, v.1.1 = u.1.1))),
       fun d ↦ Subtype.ext (Subtype.ext d.2.choose_spec)⟩
    have hspec :
        spectrum ℂ
          (((W.subdigraph W.nonBasicComplement).subdigraph C).adjMatrix.map Complex.ofReal) =
          spectrum ℂ ((Matrix.submatrixClass (W.subdigraph D).adjMatrix S).map Complex.ofReal) := by
      refine spectrum_reindex_eq' _ _ e fun a b ↦ ?_
      have ha : (e a).1.1 = a.1.1 := rfl
      have hb : (e b).1.1 = b.1.1 := rfl
      simp [subdigraph_adjMatrix, Matrix.submatrixClass_apply, subdigraph_weight, ha, hb]
    have hC_le_D : ((W.subdigraph W.nonBasicComplement).subdigraph C).spectralRadius ≤
        (W.subdigraph D).spectralRadius := by
      have h1 : ((W.subdigraph W.nonBasicComplement).subdigraph C).spectralRadius =
          Matrix.perronRoot (Matrix.submatrixClass (W.subdigraph D).adjMatrix S) := by
        rw [spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
          spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
      rw [h1, spectralRadius_def]
      exact Matrix.perronRoot_submatrixClass_le (W.subdigraph D).adjMatrix_nonneg S
    have hD_not_basic : ¬ W.IsBasicClass D := fun hDb ↦
      x.2 ⟨D, hDb, W.mem_accessClass_self x.1⟩
    have hD_lt : (W.subdigraph D).spectralRadius < W.spectralRadius := by
      refine lt_of_le_of_ne (W.spectralRadius_subdigraph_le D) fun heq ↦ ?_
      exact hD_not_basic ((W.isBasicClass_iff_of_fintype D).mpr
        ⟨W.isAccessClass_accessClass x.1, heq⟩)
    exact lt_of_le_of_lt hC_le_D hD_lt

private theorem pow_adjMatrix_pos_of_hasAccess' [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {x y : V} (hxy : W.HasAccess x y) :
    ∃ k : ℕ, 0 < (W.adjMatrix ^ k) x y := by
  rw [hasAccess_def] at hxy
  induction hxy with
  | refl => exact ⟨0, by simp [pow_zero]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    have hbc_pos : 0 < W.adjMatrix b c := by
      simpa [adjMatrix_apply] using (edge_iff W b c).mp hbc
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun z _ ↦
      mul_nonneg (pow_apply_nonneg W.adjMatrix_nonneg k x z) (W.adjMatrix_nonneg z c))
      ⟨b, Finset.mem_univ b, mul_pos hk hbc_pos⟩

private theorem hasAccess_of_pow_adjMatrix_pos' [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {k : ℕ} {x y : V} (hk : 0 < (W.adjMatrix ^ k) x y) :
    W.HasAccess x y := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hk
    by_cases h : x = y
    · subst h; exact W.hasAccess_refl x
    · rw [Matrix.one_apply_ne h] at hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at hk
    obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (W.adjMatrix_nonneg x z) (pow_apply_nonneg W.adjMatrix_nonneg k z y)).mp hk
    have hxz : 0 < W.adjMatrix x z := lt_of_le_of_ne (W.adjMatrix_nonneg x z) fun h0 ↦ by
      rw [← h0, zero_mul] at hz; exact lt_irrefl _ hz
    have hzy : 0 < (W.adjMatrix ^ k) z y := lt_of_le_of_ne
      (pow_apply_nonneg W.adjMatrix_nonneg k z y) fun h0 ↦ by
        rw [← h0, mul_zero] at hz; exact lt_irrefl _ hz
    exact (W.hasAccess_of_edge ((edge_iff W x z).mpr (by simpa [adjMatrix_apply] using hxz))).trans
      (ih hzy)

private theorem nonBasicComplement_growth_props [Fintype V]
    {W : WeightedDigraph V} [Fintype W.nonBasicComplement] [DecidableEq W.nonBasicComplement]
    (hρ : 0 < W.spectralRadius) :
    let T := W.nonBasicComplement
    let WT := W.subdigraph T
    let s := W.spectralRadius⁻¹
    0 ≤ s ∧ s * WT.spectralRadius < 1 ∧
      (∀ x y : T, 0 ≤ WT.growthMatrix s x y) ∧
      (1 - s • WT.adjMatrix) * WT.growthMatrix s = 1 ∧
      WT.growthMatrix s * (1 - s • WT.adjMatrix) = 1 ∧
      (∀ x y : T, 0 < WT.growthMatrix s x y ↔ WT.HasAccess x y) := by
  classical
  intro T WT s
  have hs0 : 0 ≤ s := (inv_pos.mpr hρ).le
  have hs_lt : s * WT.spectralRadius < 1 := by
    have h := mul_lt_mul_of_pos_left (spectralRadius_subdigraph_nonBasicComplement_lt hρ)
      (inv_pos.mpr hρ)
    rwa [inv_mul_cancel₀ hρ.ne'] at h
  have hsum := WT.summable_growthMatrix hs0 hs_lt
  refine ⟨hs0, hs_lt, fun x y ↦ WT.growthMatrix_nonneg hs0 hs_lt x y,
    WT.one_sub_smul_mul_growthMatrix hs0 hs_lt,
    WT.growthMatrix_mul_one_sub_smul hs0 hs_lt, fun x y ↦ ?_⟩
  rw [WT.growthMatrix_apply_eq_tsum s hsum x y]
  have heval : Continuous (fun M : Matrix T T ℝ ↦ M x y) :=
    (continuous_apply y).comp (continuous_apply x)
  let φ : Matrix T T ℝ →+ ℝ := AddMonoidHom.mk' (fun M : Matrix T T ℝ ↦ M x y) (fun _ _ ↦ rfl)
  have hsum_xy : Summable fun k : ℕ ↦ (WT.adjMatrix ^ k) x y * s ^ k := by
    refine (hsum.hasSum.map φ heval).summable.congr fun k ↦ ?_
    change (s ^ k • (WT.adjMatrix ^ k)) x y = (WT.adjMatrix ^ k) x y * s ^ k
    simp [mul_comm]
  constructor
  · intro hpos
    by_contra hno
    have hzero : (fun k : ℕ ↦ (WT.adjMatrix ^ k) x y * s ^ k) = fun _ ↦ 0 := by
      ext k
      have hk0 : (WT.adjMatrix ^ k) x y = 0 := le_antisymm
        (not_lt.mp fun hk_pos ↦ hno (hasAccess_of_pow_adjMatrix_pos' hk_pos))
        (pow_apply_nonneg WT.adjMatrix_nonneg k x y)
      simp [hk0]
    rw [hzero, tsum_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hacc
    obtain ⟨k, hk⟩ := pow_adjMatrix_pos_of_hasAccess' hacc
    have hs_pos : 0 < s := inv_pos.mpr hρ
    refine lt_of_lt_of_le (mul_pos hk (pow_pos hs_pos k)) ?_
    exact le_hasSum hsum_xy.hasSum k fun j _ ↦
      mul_nonneg (pow_apply_nonneg WT.adjMatrix_nonneg j x y) (pow_nonneg hs0 j)

private theorem dite_true' {p : Prop} [Decidable p] {α : Type*} (hp : p) (f : p → α)
    (g : ¬ p → α) : (if h : p then f h else g h) = f hp := by
  split_ifs
  rfl

private theorem dite_false' {p : Prop} [Decidable p] {α : Type*} (hp : ¬ p) (f : p → α)
    (g : ¬ p → α) : (if h : p then f h else g h) = g hp := by
  split_ifs
  rfl

private theorem sum_split_compl [Fintype V] (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x : S, f x.1) + ∑ x : (Sᶜ : Set V), f x.1 := by
  classical
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S) _ f (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

private theorem mem_basicUnion_of_not_mem_nonBasicComplement [Fintype V] {W : WeightedDigraph V}
    {x : V} (hx : x ∉ W.nonBasicComplement) : x ∈ W.basicUnion := by
  rwa [nonBasicComplement_def, Set.mem_compl_iff, not_not] at hx

/-- The finite set of all basic access classes of `W`. -/
noncomputable def basicClassFinset [Fintype V] (W : WeightedDigraph V) : Finset (Set V) := by
  classical exact (Finset.univ.image W.accessClass).filter W.IsBasicClass

theorem basicClassFinset_def [Fintype V] (W : WeightedDigraph V) :
    W.basicClassFinset =
      by classical exact (Finset.univ.image W.accessClass).filter W.IsBasicClass := by rfl

@[simp]
theorem mem_basicClassFinset_iff [Fintype V] (W : WeightedDigraph V) (D : Set V) :
    D ∈ W.basicClassFinset ↔ W.IsBasicClass D := by
  classical
  rw [basicClassFinset_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun hD ↦ ⟨?_, hD⟩⟩
  obtain ⟨x, rfl⟩ := (W.isAccessClass_def D).mp ((W.isBasicClass_def D).mp hD).1
  exact ⟨x, Finset.mem_univ x, rfl⟩

theorem basicClassFinset_nonempty [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : W.basicClassFinset.Nonempty := by
  obtain ⟨_, _⟩ := adjMatrix_ne_zero_of_pos_spectralRadius hρ
  obtain ⟨D, hD⟩ := W.exists_isBasicClass
  exact ⟨D, (W.mem_basicClassFinset_iff D).mpr hD⟩

private noncomputable def basicClassPair [Fintype V] (W : WeightedDigraph V) (D : Set V) :
    (V → ℝ) × (V → ℝ) := by
  classical
  exact if h : 0 < W.spectralRadius ∧ W.IsBasicClass D then
    let hDacc := ((W.isBasicClass_def D).mp h.2).1
    let _ : Nonempty D := hDacc.nonempty.to_subtype
    let hirr := isIrreducible_subdigraph_of_pos_spectralRadius hDacc
      (((W.isBasicClass_iff_of_fintype D).mp h.2).2.symm ▸ h.1)
    let hex := hirr.exists_normalized_perron_eigenvectors.choose_spec.2.2
    let v : D → ℝ := hex.choose
    let w : D → ℝ := hex.choose_spec.choose
    (fun x ↦ if hx : x ∈ D then v ⟨x, hx⟩ else 0,
     fun x ↦ if hx : x ∈ D then w ⟨x, hx⟩ else 0)
  else (0, 0)

private noncomputable def basicClassRightVec [Fintype V] (W : WeightedDigraph V) (D : Set V) :
    V → ℝ :=
  (basicClassPair W D).1

private noncomputable def basicClassLeftVec [Fintype V] (W : WeightedDigraph V) (D : Set V) :
    V → ℝ :=
  (basicClassPair W D).2

private theorem basicClassPair_spec [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D) :
    let v := basicClassRightVec W D
    let w := basicClassLeftVec W D
    (∀ x : V, 0 ≤ v x) ∧ (∀ x : V, 0 ≤ w x) ∧
      (∀ x ∈ D, 0 < v x) ∧ (∀ x ∈ D, 0 < w x) ∧
      (∀ x : V, x ∉ D → v x = 0) ∧ (∀ x : V, x ∉ D → w x = 0) ∧
      (∀ x ∈ D, ∑ y : V, W.weight x y * v y = W.spectralRadius * v x) ∧
      (∀ y ∈ D, ∑ x : V, w x * W.weight x y = W.spectralRadius * w y) ∧
      w ⬝ᵥ v = 1 := by
  classical
  have hcond : 0 < W.spectralRadius ∧ W.IsBasicClass D := ⟨hρ, hD⟩
  have hDacc := ((W.isBasicClass_def D).mp hD).1
  let _ : Nonempty D := hDacc.nonempty.to_subtype
  have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius :=
    ((W.isBasicClass_iff_of_fintype D).mp hD).2
  have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hDacc (hDρ.symm ▸ hρ)
  have hr_spec := hirr.exists_normalized_perron_eigenvectors.choose_spec
  have hr_eq : hirr.exists_normalized_perron_eigenvectors.choose = W.spectralRadius := by
    rw [hr_spec.2.1, ← spectralRadius_def, hDρ]
  obtain ⟨hv_pos, hw_pos, hAv, hAw, hwv⟩ := hr_spec.2.2.choose_spec.choose_spec
  let v₀ := hirr.exists_normalized_perron_eigenvectors.choose_spec.2.2.choose
  let w₀ := hirr.exists_normalized_perron_eigenvectors.choose_spec.2.2.choose_spec.choose
  have hv_eq : basicClassRightVec W D = fun x ↦ if hx : x ∈ D then v₀ ⟨x, hx⟩ else 0 := by
    rw [basicClassRightVec, basicClassPair, dite_true' hcond]
  have hw_eq : basicClassLeftVec W D = fun x ↦ if hx : x ∈ D then w₀ ⟨x, hx⟩ else 0 := by
    rw [basicClassLeftVec, basicClassPair, dite_true' hcond]
  rw [hv_eq, hw_eq]
  refine ⟨fun x ↦ by dsimp only; split_ifs with hx; exacts [(hv_pos ⟨x, hx⟩).le, le_rfl],
    fun x ↦ by dsimp only; split_ifs with hx; exacts [(hw_pos ⟨x, hx⟩).le, le_rfl],
    fun x hx ↦ by dsimp only; rw [dite_true' hx]; exact hv_pos ⟨x, hx⟩,
    fun x hx ↦ by dsimp only; rw [dite_true' hx]; exact hw_pos ⟨x, hx⟩,
    fun x hx ↦ by dsimp only; rw [dite_false' hx],
    fun x hx ↦ by dsimp only; rw [dite_false' hx], ?_, ?_, ?_⟩
  · intro x hx
    have hsplit : (∑ y : V, W.weight x y * (if hy : y ∈ D then v₀ ⟨y, hy⟩ else 0)) =
        ∑ y : D, (W.subdigraph D).adjMatrix ⟨x, hx⟩ y * v₀ y := by
      rw [sum_split_compl D]
      have hcompl : (∑ y : (Dᶜ : Set V),
          W.weight x y.1 * (if hy : y.1 ∈ D then v₀ ⟨y.1, hy⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by rw [dite_false' (show y.1 ∉ D from y.2), mul_zero]
      rw [hcompl, add_zero]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dite_true' y.2, subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply]
    have hx_eq : ∑ y : D, (W.subdigraph D).adjMatrix ⟨x, hx⟩ y * v₀ y =
        W.spectralRadius * v₀ ⟨x, hx⟩ := by
      have h1 := congrFun hAv ⟨x, hx⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      rw [← hr_eq]
      exact h1
    rw [hsplit, hx_eq]
    dsimp only
    rw [dite_true' hx]
  · intro y hy
    have hsplit : (∑ x : V, (if hx : x ∈ D then w₀ ⟨x, hx⟩ else 0) * W.weight x y) =
        ∑ x : D, (W.subdigraph D).adjMatrixᵀ ⟨y, hy⟩ x * w₀ x := by
      rw [sum_split_compl D]
      have hcompl : (∑ x : (Dᶜ : Set V),
          (if hx : x.1 ∈ D then w₀ ⟨x.1, hx⟩ else 0) * W.weight x.1 y) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [dite_false' (show x.1 ∉ D from x.2), zero_mul]
      rw [hcompl, add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dite_true' x.2, Matrix.transpose_apply, subdigraph_adjMatrix,
        Matrix.submatrixClass_apply, adjMatrix_apply, mul_comm]
    have hy_eq : ∑ x : D, (W.subdigraph D).adjMatrixᵀ ⟨y, hy⟩ x * w₀ x =
        W.spectralRadius * w₀ ⟨y, hy⟩ := by
      have h1 := congrFun hAw ⟨y, hy⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      rw [← hr_eq]
      exact h1
    rw [hsplit, hy_eq]
    dsimp only
    rw [dite_true' hy]
  · rw [dotProduct, sum_split_compl D]
    have hcompl : (∑ x : (Dᶜ : Set V),
        (if hx : x.1 ∈ D then w₀ ⟨x.1, hx⟩ else 0) *
          (if hx : x.1 ∈ D then v₀ ⟨x.1, hx⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [dite_false' (show x.1 ∉ D from x.2), zero_mul]
    rw [hcompl, add_zero]
    calc (∑ x : D, (if hx : x.1 ∈ D then w₀ ⟨x.1, hx⟩ else 0) *
            (if hx : x.1 ∈ D then v₀ ⟨x.1, hx⟩ else 0))
        = ∑ x : D, w₀ x * v₀ x := Finset.sum_congr rfl fun x _ ↦ by
            rw [dite_true' x.2, dite_true' x.2]
      _ = w₀ ⬝ᵥ v₀ := rfl
      _ = 1 := hwv

/-- Canonical nonnegative right `ρ`-eigenvector `r_D : V → ℝ` associated to a basic access class
`D` in an augmented umbrella digraph. -/
noncomputable def rightBasicEigenvector [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (D : Set V) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ W.nonBasicComplement then
    W.spectralRadius⁻¹ *
      ∑ y : W.nonBasicComplement,
        (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ ⟨x, hx⟩ y *
          ∑ b : V, W.weight y.1 b * basicClassRightVec W D b
  else basicClassRightVec W D x

private theorem rightBasicEigenvector_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (D : Set V) (x : V) :
    W.rightBasicEigenvector D x = by
      classical
      exact if hx : x ∈ W.nonBasicComplement then
        W.spectralRadius⁻¹ *
          ∑ y : W.nonBasicComplement,
            (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ ⟨x, hx⟩ y *
              ∑ b : V, W.weight y.1 b * basicClassRightVec W D b
      else basicClassRightVec W D x := by rfl

/-- Canonical nonnegative left `ρ`-eigenvector `ℓ_D : V → ℝ` associated to a basic access class
`D` in an augmented umbrella digraph. -/
noncomputable def leftBasicEigenvector [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (D : Set V) (y : V) : ℝ := by
  classical
  exact if hy : y ∈ W.nonBasicComplement then
    W.spectralRadius⁻¹ *
      ∑ x : W.nonBasicComplement,
        (∑ b : V, basicClassLeftVec W D b * W.weight b x.1) *
          (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ x ⟨y, hy⟩
  else basicClassLeftVec W D y

private theorem leftBasicEigenvector_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (D : Set V) (y : V) :
    W.leftBasicEigenvector D y = by
      classical
      exact if hy : y ∈ W.nonBasicComplement then
        W.spectralRadius⁻¹ *
          ∑ x : W.nonBasicComplement,
            (∑ b : V, basicClassLeftVec W D b * W.weight b x.1) *
              (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ x ⟨y, hy⟩
      else basicClassLeftVec W D y := by rfl

theorem rightBasicEigenvector_nonneg [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D) (x : V) :
    0 ≤ W.rightBasicEigenvector D x := by
  classical
  obtain ⟨hv_nn, _, _, _, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
  have ⟨hs0, _, hH_nn, _, _, _⟩ := nonBasicComplement_growth_props hρ (W := W)
  rw [rightBasicEigenvector_def]
  split_ifs with hx
  · refine mul_nonneg hs0 (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hH_nn ⟨x, hx⟩ y) ?_)
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (W.weight_nonneg y.1 b) (hv_nn b)
  · exact hv_nn x

theorem leftBasicEigenvector_nonneg [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D) (y : V) :
    0 ≤ W.leftBasicEigenvector D y := by
  classical
  obtain ⟨_, hw_nn, _, _, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
  have ⟨hs0, _, hH_nn, _, _, _⟩ := nonBasicComplement_growth_props hρ (W := W)
  rw [leftBasicEigenvector_def]
  split_ifs with hy
  · refine mul_nonneg hs0 (Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ (hH_nn x ⟨y, hy⟩))
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nn b) (W.weight_nonneg b x.1)
  · exact hw_nn y

private theorem not_mem_nonBasicComplement_of_mem_basic [Fintype V] {W : WeightedDigraph V}
    {D : Set V} (hD : W.IsBasicClass D) {x : V} (hx : x ∈ D) :
    x ∉ W.nonBasicComplement := by
  rw [mem_nonBasicComplement_iff]
  exact fun h ↦ h ⟨D, hD, hx⟩

theorem rightBasicEigenvector_pos_of_mem [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D) {x : V} (hx : x ∈ D) :
    0 < W.rightBasicEigenvector D x := by
  classical
  obtain ⟨_, _, hv_pos, _, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
  rw [rightBasicEigenvector_def, dite_false' (not_mem_nonBasicComplement_of_mem_basic hD hx)]
  exact hv_pos x hx

theorem leftBasicEigenvector_pos_of_mem [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D) {x : V} (hx : x ∈ D) :
    0 < W.leftBasicEigenvector D x := by
  classical
  obtain ⟨_, _, _, hw_pos, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
  rw [leftBasicEigenvector_def, dite_false' (not_mem_nonBasicComplement_of_mem_basic hD hx)]
  exact hw_pos x hx

theorem rightBasicEigenvector_eq_zero_of_mem_basic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D D' : Set V} (hD : W.IsBasicClass D)
    (hD' : W.IsBasicClass D') (hne : D' ≠ D) {x : V} (hx : x ∈ D') :
    W.rightBasicEigenvector D x = 0 := by
  classical
  obtain ⟨_, _, _, _, hv0, _, _, _, _⟩ := basicClassPair_spec hρ hD
  rw [rightBasicEigenvector_def, dite_false' (not_mem_nonBasicComplement_of_mem_basic hD' hx)]
  have haccD := ((W.isBasicClass_def D).mp hD).1
  have haccD' := ((W.isBasicClass_def D').mp hD').1
  exact hv0 x fun hxD ↦ hne (haccD'.eq_of_mem_of_mem haccD hx hxD)

theorem leftBasicEigenvector_eq_zero_of_mem_basic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D D' : Set V} (hD : W.IsBasicClass D)
    (hD' : W.IsBasicClass D') (hne : D' ≠ D) {x : V} (hx : x ∈ D') :
    W.leftBasicEigenvector D x = 0 := by
  classical
  obtain ⟨_, _, _, _, _, hw0, _, _, _⟩ := basicClassPair_spec hρ hD
  rw [leftBasicEigenvector_def, dite_false' (not_mem_nonBasicComplement_of_mem_basic hD' hx)]
  have haccD := ((W.isBasicClass_def D).mp hD).1
  have haccD' := ((W.isBasicClass_def D').mp hD').1
  exact hw0 x fun hxD ↦ hne (haccD'.eq_of_mem_of_mem haccD hx hxD)

private theorem not_hasAccess_basic_nonBasic_basic [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D₁ D₂ : Set V} (hD₁ : W.IsBasicClass D₁)
    (hD₂ : W.IsBasicClass D₂) {a t b : V} (ha : a ∈ D₁) (ht : t ∈ W.nonBasicComplement)
    (hb : b ∈ D₂) (hat : W.HasAccess a t) (htb : W.HasAccess t b) : False := by
  have hDeq : D₁ = D₂ := ((W.isAugmentedUmbrella_def).mp haug).2 D₁ D₂ hD₁ hD₂
    ((W.classAccess_def D₁ D₂).mpr ⟨a, ha, b, hb, hat.trans htb⟩)
  subst hDeq
  have hacc1 := ((W.isBasicClass_def D₁).mp hD₁).1
  have hba : W.HasAccess b a :=
    ((W.communicates_def a b).mp ((W.mem_accessClass_iff a b).mp
      (hacc1.eq_accessClass ha ▸ hb))).2
  have htD : t ∈ D₁ := by
    rw [hacc1.eq_accessClass ha, mem_accessClass_iff, communicates_def]
    exact ⟨hat, htb.trans hba⟩
  exact (mem_nonBasicComplement_iff W t).mp ht ⟨D₁, hD₁, htD⟩

private theorem weight_eq_zero_of_basic_ne [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D₁ D₂ : Set V} (hD₁ : W.IsBasicClass D₁)
    (hD₂ : W.IsBasicClass D₂) (hne : D₁ ≠ D₂) {a b : V} (ha : a ∈ D₁) (hb : b ∈ D₂) :
    W.weight a b = 0 := by
  refine le_antisymm (not_lt.mp fun hpos ↦ hne ?_) (W.weight_nonneg a b)
  exact ((W.isAugmentedUmbrella_def).mp haug).2 D₁ D₂ hD₁ hD₂
    ((W.classAccess_def D₁ D₂).mpr ⟨a, ha, b, hb,
      W.hasAccess_of_edge ((W.edge_iff a b).mpr hpos)⟩)

private theorem rightBasicEigenvector_pos_on_nonBasic_imp [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D)
    {t : V} (ht : t ∈ W.nonBasicComplement) (hpos : 0 < W.rightBasicEigenvector D t) :
    ∃ b ∈ D, W.HasAccess t b := by
  classical
  rw [rightBasicEigenvector_def, dite_true' ht] at hpos
  obtain ⟨hv_nn, _, _, _, hv0, _, _, _, _⟩ := basicClassPair_spec hρ hD
  obtain ⟨_, _, hH_nn, _, _, hH_iff⟩ := nonBasicComplement_growth_props hρ (W := W)
  have hsum_pos : 0 < ∑ y : W.nonBasicComplement,
      (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ ⟨t, ht⟩ y *
        ∑ b : V, W.weight y.1 b * basicClassRightVec W D b :=
    pos_of_mul_pos_right hpos (inv_pos.mpr hρ).le
  obtain ⟨y, _, hy⟩ := (Finset.sum_pos_iff_of_nonneg fun y _ ↦ mul_nonneg (hH_nn ⟨t, ht⟩ y)
    (Finset.sum_nonneg fun b _ ↦ mul_nonneg (W.weight_nonneg y.1 b) (hv_nn b))).mp hsum_pos
  have hHy : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ ⟨t, ht⟩ y :=
    lt_of_le_of_ne (hH_nn ⟨t, ht⟩ y) fun h0 ↦ by rw [← h0, zero_mul] at hy; exact lt_irrefl _ hy
  have hty : W.HasAccess t y.1 := hasAccess_of_subdigraph ((hH_iff ⟨t, ht⟩ y).mp hHy)
  have hsum_b : 0 < ∑ b : V, W.weight y.1 b * basicClassRightVec W D b :=
    lt_of_le_of_ne (Finset.sum_nonneg fun b _ ↦
      mul_nonneg (W.weight_nonneg y.1 b) (hv_nn b)) fun h0 ↦ by
        rw [← h0, mul_zero] at hy; exact lt_irrefl _ hy
  obtain ⟨b, _, hb⟩ := (Finset.sum_pos_iff_of_nonneg fun b _ ↦
    mul_nonneg (W.weight_nonneg y.1 b) (hv_nn b)).mp hsum_b
  have hbD : b ∈ D := by by_contra hb'; rw [hv0 b hb', mul_zero] at hb; exact lt_irrefl _ hb
  have hyb_w : 0 < W.weight y.1 b := lt_of_le_of_ne (W.weight_nonneg y.1 b) fun h0 ↦ by
    rw [← h0, zero_mul] at hb; exact lt_irrefl _ hb
  exact ⟨b, hbD, hty.trans (W.hasAccess_of_edge ((W.edge_iff y.1 b).mpr hyb_w))⟩

private theorem leftBasicEigenvector_pos_on_nonBasic_imp [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V} (hD : W.IsBasicClass D)
    {t : V} (ht : t ∈ W.nonBasicComplement) (hpos : 0 < W.leftBasicEigenvector D t) :
    ∃ b ∈ D, W.HasAccess b t := by
  classical
  rw [leftBasicEigenvector_def, dite_true' ht] at hpos
  obtain ⟨_, hw_nn, _, _, _, hw0, _, _, _⟩ := basicClassPair_spec hρ hD
  obtain ⟨_, _, hH_nn, _, _, hH_iff⟩ := nonBasicComplement_growth_props hρ (W := W)
  have hsum_pos : 0 < ∑ x : W.nonBasicComplement,
      (∑ b : V, basicClassLeftVec W D b * W.weight b x.1) *
        (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ x ⟨t, ht⟩ :=
    pos_of_mul_pos_right hpos (inv_pos.mpr hρ).le
  obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦ mul_nonneg
    (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nn b) (W.weight_nonneg b x.1))
    (hH_nn x ⟨t, ht⟩)).mp hsum_pos
  have hHx : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ x ⟨t, ht⟩ :=
    lt_of_le_of_ne (hH_nn x ⟨t, ht⟩) fun h0 ↦ by rw [← h0, mul_zero] at hx; exact lt_irrefl _ hx
  have hxt : W.HasAccess x.1 t := hasAccess_of_subdigraph ((hH_iff x ⟨t, ht⟩).mp hHx)
  have hsum_b : 0 < ∑ b : V, basicClassLeftVec W D b * W.weight b x.1 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hw_nn b) (W.weight_nonneg b x.1)) fun h0 ↦ by
        rw [← h0, zero_mul] at hx; exact lt_irrefl _ hx
  obtain ⟨b, _, hb⟩ := (Finset.sum_pos_iff_of_nonneg fun b _ ↦
    mul_nonneg (hw_nn b) (W.weight_nonneg b x.1)).mp hsum_b
  have hbD : b ∈ D := by by_contra hb'; rw [hw0 b hb', zero_mul] at hb; exact lt_irrefl _ hb
  have hbx_w : 0 < W.weight b x.1 := lt_of_le_of_ne (W.weight_nonneg b x.1) fun h0 ↦ by
    rw [← h0, mul_zero] at hb; exact lt_irrefl _ hb
  exact ⟨b, hbD, (W.hasAccess_of_edge ((W.edge_iff b x.1).mpr hbx_w)).trans hxt⟩

theorem adjMatrix_mulVec_rightBasicEigenvector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D) :
    W.adjMatrix *ᵥ W.rightBasicEigenvector D = W.spectralRadius • W.rightBasicEigenvector D := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨_, _, _, _, hv0, _, hv_mul, _, _⟩ := basicClassPair_spec hρ hD
  obtain ⟨_, _, _, hLH, _, _⟩ := nonBasicComplement_growth_props hρ (W := W)
  set T := W.nonBasicComplement
  set WT := W.subdigraph T
  set s := W.spectralRadius⁻¹
  set H := WT.growthMatrix s
  ext x
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_split_compl T]
  have hcompl_eq : (∑ y : (Tᶜ : Set V), W.weight x y.1 * W.rightBasicEigenvector D y.1) =
      ∑ b : V, W.weight x b * basicClassRightVec W D b := by
    rw [sum_split_compl T (fun b ↦ W.weight x b * basicClassRightVec W D b)]
    have hT0 : (∑ y : T, W.weight x y.1 * basicClassRightVec W D y.1) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have hyD : y.1 ∉ D := fun hyD ↦ not_mem_nonBasicComplement_of_mem_basic hD hyD y.2
        rw [hv0 y.1 hyD, mul_zero]
    rw [hT0, zero_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hyT : y.1 ∉ T := y.2
    rw [rightBasicEigenvector_def, dite_false' hyT]
  by_cases hxT : x ∈ T
  · let g : T → ℝ := fun y ↦ ∑ b : V, W.weight y.1 b * basicClassRightVec W D b
    have hT_sum : (∑ y : T, W.weight x y.1 * W.rightBasicEigenvector D y.1) =
        s * (WT.adjMatrix *ᵥ (H *ᵥ g)) ⟨x, hxT⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy_r : W.rightBasicEigenvector D y.1 = s * (H *ᵥ g) y := by
        rw [rightBasicEigenvector_def, dite_true' y.2]; rfl
      rw [hy_r, ← mul_assoc, mul_comm (W.weight x y.1) s, mul_assoc,
        subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply]
    have hHg : g ⟨x, hxT⟩ = (H *ᵥ g) ⟨x, hxT⟩ - s * (WT.adjMatrix *ᵥ (H *ᵥ g)) ⟨x, hxT⟩ := by
      have h1 : (((1 - s • WT.adjMatrix) * H) *ᵥ g) ⟨x, hxT⟩ = g ⟨x, hxT⟩ := by
        rw [hLH, Matrix.one_mulVec]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h1
      exact h1.symm
    have hr_x : W.rightBasicEigenvector D x = s * (H *ᵥ g) ⟨x, hxT⟩ := by
      rw [rightBasicEigenvector_def, dite_true' hxT]; rfl
    rw [hT_sum, hcompl_eq, hr_x, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    change s * (WT.adjMatrix *ᵥ (H *ᵥ g)) ⟨x, hxT⟩ + g ⟨x, hxT⟩ = (H *ᵥ g) ⟨x, hxT⟩
    linarith
  · have hx_mem : x ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hxT
    obtain ⟨D', hD', hxD'⟩ := (W.mem_basicUnion_iff x).mp hx_mem
    have hT_zero : (∑ y : T, W.weight x y.1 * W.rightBasicEigenvector D y.1) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hw0 : W.weight x y.1 = 0
      · rw [hw0, zero_mul]
      · have hxy_w : 0 < W.weight x y.1 := lt_of_le_of_ne (W.weight_nonneg x y.1) (Ne.symm hw0)
        have hy_r0 : W.rightBasicEigenvector D y.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hy_pos ↦ ?_) (rightBasicEigenvector_nonneg hρ hD y.1)
          obtain ⟨b, hbD, hyb⟩ := rightBasicEigenvector_pos_on_nonBasic_imp hρ hD y.2 hy_pos
          exact not_hasAccess_basic_nonBasic_basic haug hD' hD hxD' y.2 hbD
            (W.hasAccess_of_edge ((W.edge_iff x y.1).mpr hxy_w)) hyb
        rw [hy_r0, mul_zero]
    rw [hT_zero, zero_add, hcompl_eq, rightBasicEigenvector_def, dite_false' hxT]
    by_cases hDeq : D' = D
    · subst hDeq; exact hv_mul x hxD'
    · have h0 : (∑ b : V, W.weight x b * basicClassRightVec W D b) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          by_cases hbD : b ∈ D
          · rw [weight_eq_zero_of_basic_ne haug hD' hD hDeq hxD' hbD, zero_mul]
          · rw [hv0 b hbD, mul_zero]
      have hxD : x ∉ D := fun hxD ↦ hDeq
        (((W.isBasicClass_def D').mp hD').1.eq_of_mem_of_mem ((W.isBasicClass_def D).mp hD).1
          hxD' hxD)
      rw [h0, hv0 x hxD, mul_zero]

theorem leftBasicEigenvector_vecMul_adjMatrix [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D) :
    W.leftBasicEigenvector D ᵥ* W.adjMatrix = W.spectralRadius • W.leftBasicEigenvector D := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨_, _, _, _, _, hw0, _, hw_mul, _⟩ := basicClassPair_spec hρ hD
  obtain ⟨_, _, _, _, hRH, _⟩ := nonBasicComplement_growth_props hρ (W := W)
  set T := W.nonBasicComplement
  set WT := W.subdigraph T
  set s := W.spectralRadius⁻¹
  set H := WT.growthMatrix s
  ext y
  simp only [Matrix.vecMul, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_split_compl T]
  have hcompl_eq : (∑ x : (Tᶜ : Set V), W.leftBasicEigenvector D x.1 * W.weight x.1 y) =
      ∑ b : V, basicClassLeftVec W D b * W.weight b y := by
    rw [sum_split_compl T (fun b ↦ basicClassLeftVec W D b * W.weight b y)]
    have hT0 : (∑ x : T, basicClassLeftVec W D x.1 * W.weight x.1 y) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hxD : x.1 ∉ D := fun hxD ↦ not_mem_nonBasicComplement_of_mem_basic hD hxD x.2
        rw [hw0 x.1 hxD, zero_mul]
    rw [hT0, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxT : x.1 ∉ T := x.2
    rw [leftBasicEigenvector_def, dite_false' hxT]
  by_cases hyT : y ∈ T
  · let g : T → ℝ := fun x ↦ ∑ b : V, basicClassLeftVec W D b * W.weight b x.1
    have hT_sum : (∑ x : T, W.leftBasicEigenvector D x.1 * W.weight x.1 y) =
        s * ((g ᵥ* H) ᵥ* WT.adjMatrix) ⟨y, hyT⟩ := by
      rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_l : W.leftBasicEigenvector D x.1 = s * (g ᵥ* H) x := by
        rw [leftBasicEigenvector_def, dite_true' x.2]; rfl
      rw [hx_l, mul_assoc, subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply]
    have hgH : g ⟨y, hyT⟩ = (g ᵥ* H) ⟨y, hyT⟩ - s * ((g ᵥ* H) ᵥ* WT.adjMatrix) ⟨y, hyT⟩ := by
      have h1 : (g ᵥ* (H * (1 - s • WT.adjMatrix))) ⟨y, hyT⟩ = g ⟨y, hyT⟩ := by
        rw [hRH, Matrix.vecMul_one]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.vecMul_sub,
        Matrix.vecMul_smul, ← Matrix.vecMul_vecMul] at h1
      exact h1.symm
    have hl_y : W.leftBasicEigenvector D y = s * (g ᵥ* H) ⟨y, hyT⟩ := by
      rw [leftBasicEigenvector_def, dite_true' hyT]; rfl
    rw [hT_sum, hcompl_eq, hl_y, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    change s * ((g ᵥ* H) ᵥ* WT.adjMatrix) ⟨y, hyT⟩ + g ⟨y, hyT⟩ = (g ᵥ* H) ⟨y, hyT⟩
    linarith
  · have hy_mem : y ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hyT
    obtain ⟨D', hD', hyD'⟩ := (W.mem_basicUnion_iff y).mp hy_mem
    have hT_zero : (∑ x : T, W.leftBasicEigenvector D x.1 * W.weight x.1 y) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hw0' : W.weight x.1 y = 0
      · rw [hw0', mul_zero]
      · have hxy_w : 0 < W.weight x.1 y := lt_of_le_of_ne (W.weight_nonneg x.1 y) (Ne.symm hw0')
        have hx_l0 : W.leftBasicEigenvector D x.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hx_pos ↦ ?_) (leftBasicEigenvector_nonneg hρ hD x.1)
          obtain ⟨b, hbD, hbx⟩ := leftBasicEigenvector_pos_on_nonBasic_imp hρ hD x.2 hx_pos
          exact not_hasAccess_basic_nonBasic_basic haug hD hD' hbD x.2 hyD'
            hbx (W.hasAccess_of_edge ((W.edge_iff x.1 y).mpr hxy_w))
        rw [hx_l0, zero_mul]
    rw [hT_zero, zero_add, hcompl_eq, leftBasicEigenvector_def, dite_false' hyT]
    by_cases hDeq : D' = D
    · subst hDeq; exact hw_mul y hyD'
    · have h0 : (∑ b : V, basicClassLeftVec W D b * W.weight b y) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          by_cases hbD : b ∈ D
          · rw [weight_eq_zero_of_basic_ne haug hD hD' (Ne.symm hDeq) hbD hyD', mul_zero]
          · rw [hw0 b hbD, zero_mul]
      have hyD : y ∉ D := fun hyD ↦ hDeq
        (((W.isBasicClass_def D').mp hD').1.eq_of_mem_of_mem ((W.isBasicClass_def D).mp hD).1
          hyD' hyD)
      rw [h0, hw0 y hyD, mul_zero]

theorem leftBasicEigenvector_dotProduct_rightBasicEigenvector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D₁ D₂ : Set V}
    (hD₁ : W.IsBasicClass D₁) (hD₂ : W.IsBasicClass D₂) :
    W.leftBasicEigenvector D₁ ⬝ᵥ W.rightBasicEigenvector D₂ = if D₁ = D₂ then 1 else 0 := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨_, _, _, _, _, hw0_1, _, _, hwv⟩ := basicClassPair_spec hρ hD₁
  obtain ⟨_, _, _, _, hv0_2, _, _, _, _⟩ := basicClassPair_spec hρ hD₂
  rw [dotProduct, sum_split_compl W.nonBasicComplement]
  have hT_zero : (∑ t : W.nonBasicComplement,
      W.leftBasicEigenvector D₁ t.1 * W.rightBasicEigenvector D₂ t.1) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hl0 : W.leftBasicEigenvector D₁ t.1 = 0
    · rw [hl0, zero_mul]
    · have hl_pos : 0 < W.leftBasicEigenvector D₁ t.1 :=
        lt_of_le_of_ne (leftBasicEigenvector_nonneg hρ hD₁ t.1) (Ne.symm hl0)
      have hr0 : W.rightBasicEigenvector D₂ t.1 = 0 := by
        refine le_antisymm (not_lt.mp fun hr_pos ↦ ?_) (rightBasicEigenvector_nonneg hρ hD₂ t.1)
        obtain ⟨a, haD₁, hat⟩ := leftBasicEigenvector_pos_on_nonBasic_imp hρ hD₁ t.2 hl_pos
        obtain ⟨b, hbD₂, htb⟩ := rightBasicEigenvector_pos_on_nonBasic_imp hρ hD₂ t.2 hr_pos
        exact not_hasAccess_basic_nonBasic_basic haug hD₁ hD₂ haD₁ t.2 hbD₂ hat htb
      rw [hr0, mul_zero]
  rw [hT_zero, zero_add]
  have hcompl_eq : (∑ x : (W.nonBasicComplementᶜ : Set V),
      W.leftBasicEigenvector D₁ x.1 * W.rightBasicEigenvector D₂ x.1) =
      basicClassLeftVec W D₁ ⬝ᵥ basicClassRightVec W D₂ := by
    rw [dotProduct, sum_split_compl W.nonBasicComplement
      (fun x ↦ basicClassLeftVec W D₁ x * basicClassRightVec W D₂ x)]
    have hT0 : (∑ t : W.nonBasicComplement,
        basicClassLeftVec W D₁ t.1 * basicClassRightVec W D₂ t.1) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have htD : t.1 ∉ D₁ := fun ht ↦ not_mem_nonBasicComplement_of_mem_basic hD₁ ht t.2
        rw [hw0_1 t.1 htD, zero_mul]
    rw [hT0, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxT : x.1 ∉ W.nonBasicComplement := x.2
    rw [leftBasicEigenvector_def, rightBasicEigenvector_def, dite_false' hxT, dite_false' hxT]
  rw [hcompl_eq]
  split_ifs with heq
  · subst heq; exact hwv
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx1 : x ∈ D₁
    · have hx2 : x ∉ D₂ := fun hx2 ↦ heq
        (((W.isBasicClass_def D₁).mp hD₁).1.eq_of_mem_of_mem ((W.isBasicClass_def D₂).mp hD₂).1
          hx1 hx2)
      rw [hv0_2 x hx2, mul_zero]
    · rw [hw0_1 x hx1, zero_mul]

private theorem hasAccess_nonBasic_to_basic_split [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D)
    {x b : V} (hx : x ∈ W.nonBasicComplement) (hb : b ∈ D) (hxb : W.HasAccess x b) :
    ∃ y : W.nonBasicComplement, ∃ b' ∈ D,
      (W.subdigraph W.nonBasicComplement).HasAccess ⟨x, hx⟩ y ∧ W.Edge y.1 b' := by
  rw [hasAccess_def] at hxb
  induction hxb using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hb (fun hbD ↦ not_mem_nonBasicComplement_of_mem_basic hD hbD hx)
  | @head a c hac hcb ih =>
    by_cases hcT : c ∈ W.nonBasicComplement
    · obtain ⟨y, b', hb'D, hcy, hyb'⟩ := ih hcT
      have hac' : (W.subdigraph W.nonBasicComplement).Edge ⟨a, hx⟩ ⟨c, hcT⟩ := by
        rw [edge_iff] at hac ⊢; simpa [subdigraph_weight] using hac
      exact ⟨y, b', hb'D, (hasAccess_of_edge hac').trans hcy, hyb'⟩
    · have hc_mem : c ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hcT
      obtain ⟨D', hD', hcD'⟩ := (W.mem_basicUnion_iff c).mp hc_mem
      have hDeq : D' = D := ((W.isAugmentedUmbrella_def).mp haug).2 D' D hD' hD
        ((W.classAccess_def D' D).mpr ⟨c, hcD', b, hb, (W.hasAccess_def c b).mpr hcb⟩)
      subst hDeq
      exact ⟨⟨a, hx⟩, c, hcD', hasAccess_refl _ _, hac⟩

private theorem hasAccess_basic_to_nonBasic_split [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D)
    {b y : V} (hb : b ∈ D) (hy : y ∈ W.nonBasicComplement) (hby : W.HasAccess b y) :
    ∃ b' ∈ D, ∃ z : W.nonBasicComplement,
      W.Edge b' z.1 ∧ (W.subdigraph W.nonBasicComplement).HasAccess z ⟨y, hy⟩ := by
  rw [hasAccess_def] at hby
  induction hby with
  | refl => exact absurd hb (fun hbD ↦ not_mem_nonBasicComplement_of_mem_basic hD hbD hy)
  | @tail c d hbc hcd ih =>
    by_cases hcT : c ∈ W.nonBasicComplement
    · obtain ⟨b', hb'D, z, hb'z, hzc⟩ := ih hcT
      have hcd' : (W.subdigraph W.nonBasicComplement).Edge ⟨c, hcT⟩ ⟨d, hy⟩ := by
        rw [edge_iff] at hcd ⊢; simpa [subdigraph_weight] using hcd
      exact ⟨b', hb'D, z, hb'z, hzc.trans (hasAccess_of_edge hcd')⟩
    · have hc_mem : c ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hcT
      obtain ⟨D', hD', hcD'⟩ := (W.mem_basicUnion_iff c).mp hc_mem
      have hDeq : D = D' := ((W.isAugmentedUmbrella_def).mp haug).2 D D' hD hD'
        ((W.classAccess_def D D').mpr ⟨b, hb, c, hcD', (W.hasAccess_def b c).mpr hbc⟩)
      subst hDeq
      exact ⟨c, hcD', ⟨d, hy⟩, hcd, hasAccess_refl _ _⟩

theorem rightBasicEigenvector_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D) (x : V) :
    0 < W.rightBasicEigenvector D x ↔ ∃ b ∈ D, W.HasAccess x b := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  constructor
  · intro hpos
    by_cases hxT : x ∈ W.nonBasicComplement
    · exact rightBasicEigenvector_pos_on_nonBasic_imp hρ hD hxT hpos
    · have hx_mem : x ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hxT
      obtain ⟨D', hD', hxD'⟩ := (W.mem_basicUnion_iff x).mp hx_mem
      by_cases hDeq : D' = D
      · subst hDeq; exact ⟨x, hxD', W.hasAccess_refl x⟩
      · rw [rightBasicEigenvector_eq_zero_of_mem_basic hρ hD hD' hDeq hxD'] at hpos
        exact absurd hpos (lt_irrefl 0)
  · rintro ⟨b, hbD, hxb⟩
    by_cases hxT : x ∈ W.nonBasicComplement
    · obtain ⟨y, b', hb'D, hxy, hyb'⟩ :=
        hasAccess_nonBasic_to_basic_split haug hD hxT hbD hxb
      obtain ⟨hv_nn, _, hv_pos, _, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
      obtain ⟨_, _, hH_nn, _, _, hH_iff⟩ := nonBasicComplement_growth_props hρ (W := W)
      have hHxy : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹
          ⟨x, hxT⟩ y := (hH_iff ⟨x, hxT⟩ y).mpr hxy
      have hyb'_w : 0 < W.weight y.1 b' := (W.edge_iff y.1 b').mp hyb'
      have hterm : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹
          ⟨x, hxT⟩ y * (W.weight y.1 b' * basicClassRightVec W D b') :=
        mul_pos hHxy (mul_pos hyb'_w (hv_pos b' hb'D))
      have hterm2 : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹
          ⟨x, hxT⟩ y * ∑ c : V, W.weight y.1 c * basicClassRightVec W D c := by
        refine lt_of_lt_of_le hterm (mul_le_mul_of_nonneg_left ?_ (hH_nn ⟨x, hxT⟩ y))
        exact Finset.single_le_sum (fun c _ ↦ mul_nonneg (W.weight_nonneg y.1 c) (hv_nn c))
          (Finset.mem_univ b')
      rw [rightBasicEigenvector_def, dite_true' hxT]
      refine mul_pos (inv_pos.mpr hρ) ?_
      exact lt_of_lt_of_le hterm2 (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hH_nn ⟨x, hxT⟩ z)
        (Finset.sum_nonneg fun c _ ↦ mul_nonneg (W.weight_nonneg z.1 c) (hv_nn c)))
        (Finset.mem_univ y))
    · have hx_mem : x ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hxT
      obtain ⟨D', hD', hxD'⟩ := (W.mem_basicUnion_iff x).mp hx_mem
      have hDeq : D' = D := ((W.isAugmentedUmbrella_def).mp haug).2 D' D hD' hD
        ((W.classAccess_def D' D).mpr ⟨x, hxD', b, hbD, hxb⟩)
      subst hDeq
      exact rightBasicEigenvector_pos_of_mem hρ hD hxD'

theorem leftBasicEigenvector_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D) (y : V) :
    0 < W.leftBasicEigenvector D y ↔ ∃ b ∈ D, W.HasAccess b y := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  constructor
  · intro hpos
    by_cases hyT : y ∈ W.nonBasicComplement
    · exact leftBasicEigenvector_pos_on_nonBasic_imp hρ hD hyT hpos
    · have hy_mem : y ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hyT
      obtain ⟨D', hD', hyD'⟩ := (W.mem_basicUnion_iff y).mp hy_mem
      by_cases hDeq : D' = D
      · subst hDeq; exact ⟨y, hyD', W.hasAccess_refl y⟩
      · rw [leftBasicEigenvector_eq_zero_of_mem_basic hρ hD hD' hDeq hyD'] at hpos
        exact absurd hpos (lt_irrefl 0)
  · rintro ⟨b, hbD, hby⟩
    by_cases hyT : y ∈ W.nonBasicComplement
    · obtain ⟨b', hb'D, z, hb'z, hzy⟩ :=
        hasAccess_basic_to_nonBasic_split haug hD hbD hyT hby
      obtain ⟨_, hw_nn, _, hw_pos, _, _, _, _, _⟩ := basicClassPair_spec hρ hD
      obtain ⟨_, _, hH_nn, _, _, hH_iff⟩ := nonBasicComplement_growth_props hρ (W := W)
      have hHzy : 0 < (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹
          z ⟨y, hyT⟩ := (hH_iff z ⟨y, hyT⟩).mpr hzy
      have hb'z_w : 0 < W.weight b' z.1 := (W.edge_iff b' z.1).mp hb'z
      have hterm : 0 < (basicClassLeftVec W D b' * W.weight b' z.1) *
          (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ z ⟨y, hyT⟩ :=
        mul_pos (mul_pos (hw_pos b' hb'D) hb'z_w) hHzy
      have hterm2 : 0 < (∑ c : V, basicClassLeftVec W D c * W.weight c z.1) *
          (W.subdigraph W.nonBasicComplement).growthMatrix W.spectralRadius⁻¹ z ⟨y, hyT⟩ := by
        refine lt_of_lt_of_le hterm (mul_le_mul_of_nonneg_right ?_ (hH_nn z ⟨y, hyT⟩))
        exact Finset.single_le_sum (fun c _ ↦ mul_nonneg (hw_nn c) (W.weight_nonneg c z.1))
          (Finset.mem_univ b')
      rw [leftBasicEigenvector_def, dite_true' hyT]
      refine mul_pos (inv_pos.mpr hρ) ?_
      exact lt_of_lt_of_le hterm2 (Finset.single_le_sum (fun x _ ↦ mul_nonneg
        (Finset.sum_nonneg fun c _ ↦ mul_nonneg (hw_nn c) (W.weight_nonneg c x.1))
        (hH_nn x ⟨y, hyT⟩)) (Finset.mem_univ z))
    · have hy_mem : y ∈ W.basicUnion := mem_basicUnion_of_not_mem_nonBasicComplement hyT
      obtain ⟨D', hD', hyD'⟩ := (W.mem_basicUnion_iff y).mp hy_mem
      have hDeq : D = D' := ((W.isAugmentedUmbrella_def).mp haug).2 D D' hD hD'
        ((W.classAccess_def D D').mpr ⟨b, hbD, y, hyD', hby⟩)
      subst hDeq
      exact leftBasicEigenvector_pos_of_mem hρ hD hyD'

theorem spectralRadius_subdigraph_lt_of_subset_nonBasicComplement [Fintype V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {S : Set V} [Fintype S]
    (hS : S ⊆ W.nonBasicComplement) :
    (W.subdigraph S).spectralRadius < W.spectralRadius := by
  classical
  let S' : Set W.nonBasicComplement := {t : W.nonBasicComplement | t.1 ∈ S}
  let e : S ≃ S' :=
    ⟨fun x ↦ ⟨⟨x.1, hS x.2⟩, x.2⟩, fun y ↦ ⟨y.1.1, y.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  have hspec : spectrum ℂ ((W.subdigraph S).adjMatrix.map Complex.ofReal) =
      spectrum ℂ ((Matrix.submatrixClass (W.subdigraph W.nonBasicComplement).adjMatrix S').map
        Complex.ofReal) := by
    refine spectrum_reindex_eq' _ _ e fun a b ↦ ?_
    simp [subdigraph_adjMatrix, Matrix.submatrixClass_apply, subdigraph_weight, e]
  have hle :
      (W.subdigraph S).spectralRadius ≤ (W.subdigraph W.nonBasicComplement).spectralRadius := by
    rw [spectralRadius_def, spectralRadius_def (W.subdigraph W.nonBasicComplement),
      Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec,
      ← spectralRadius_eq_of_unital, ← Matrix.perronRoot_def]
    exact Matrix.perronRoot_submatrixClass_le
      (W.subdigraph W.nonBasicComplement).adjMatrix_nonneg S'
  exact lt_of_le_of_lt hle (spectralRadius_subdigraph_nonBasicComplement_lt hρ)

end AugmentedEigenvectors

end WeightedDigraph

end Papers.arxiv_2410_01863
