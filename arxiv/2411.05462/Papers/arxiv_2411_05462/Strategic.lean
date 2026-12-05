module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_05462.Model

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Strategic Observation Sets for Transmission Networks

This module formalizes Section 3.1 (Definition of a strategic observation vertex set and
multiplicity `M = 1`, `M ≤ 2` examples) of Jean-Guy Caputo and Adel Hamdi, *"Tracking
disturbances in transmission networks"* (`arXiv:2411.05462v1`), under standard Lean axioms:

* `IsStrategic`, `isStrategic_def`, `IsStrategic.mono`: definition of strategic vertex sets via
  invertible `m_k × m_k` eigenvector coordinate submatrices and monotonicity under supersets.
* `isStrategic_iff_exists_basis`, `isStrategic_iff_of_basis`: independence of the orthonormal
  eigenvector basis choice.
* `isStrategic_iff_eigenvector_vanish`, `isStrategic_iff_laplacianMatrix_eigenvector_vanish`:
  equivalence with non-vanishing of every nonzero Laplacian eigenvector on `S`.
* `finrank_laplacianEigenspace_le_card_of_isStrategic`: cardinality lower bound `M ≤ N_S`.
* `isStrategic_iff_mult_one`, `isStrategic_iff_mult_one_eigenvector`,
  `isStrategic_iff_mult_le_two`, `isStrategic_iff_mult_le_two_exists`: simplified criteria
  when all Laplacian eigenvalues have multiplicity `1` or at most `2`.

## Main declarations

* `IsStrategic`, `isStrategic_def`, `IsStrategic.mono`.
* `isStrategic_iff_exists_basis`, `isStrategic_iff_of_basis`.
* `isStrategic_iff_eigenvector_vanish`, `isStrategic_iff_laplacianMatrix_eigenvector_vanish`.
* `finrank_laplacianEigenspace_le_card_of_isStrategic`.
* `isStrategic_iff_mult_one`, `isStrategic_iff_mult_one_eigenvector`,
  `isStrategic_iff_mult_le_two`, `isStrategic_iff_mult_le_two_exists`.

## Source correspondence

* `ch.tex`:
  * Section 3.1 (`\label{strategic_set}`, and Examples 1–2 at lines 351–391).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_05462

/-! ### 1. Strategic Observation Sets -/

section StrategicSet

variable {V : Type*}

/-- An observation vertex set `S` is **strategic** if for every eigenvalue `-μ` of the graph
Laplacian (`μ ∈ laplacianEigSpectrum G`) and every orthonormal basis `b` of
`laplacianEigenspace G μ`, there exists a subset `I ⊆ S` of size
`finrank ℝ (laplacianEigenspace G μ)` on which the matrix of eigenvector coordinates is
invertible. -/
def IsStrategic (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Set V) : Prop :=
  ∀ μ ∈ laplacianEigSpectrum G,
    ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (laplacianEigenspace G μ))) ℝ
      (laplacianEigenspace G μ),
      ∃ (I : Finset V) (e : I ≃ Fin (Module.finrank ℝ (laplacianEigenspace G μ))),
        (I : Set V) ⊆ S ∧
        IsUnit (Matrix.of fun i ℓ ↦ (b ℓ : EuclideanSpace ℝ V) (e.symm i).1)

theorem isStrategic_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Set V) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (laplacianEigenspace G μ))) ℝ
          (laplacianEigenspace G μ),
          ∃ (I : Finset V) (e : I ≃ Fin (Module.finrank ℝ (laplacianEigenspace G μ))),
            (I : Set V) ⊆ S ∧
            IsUnit (Matrix.of fun i ℓ ↦ (b ℓ : EuclideanSpace ℝ V) (e.symm i).1) :=
  Iff.rfl

/-- Every superset of a strategic observation set is strategic. -/
theorem IsStrategic.mono {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S T : Set V} (hST : S ⊆ T) (hS : IsStrategic G S) : IsStrategic G T := by
  intro μ hμ b; obtain ⟨I, e, hIS, hunit⟩ := hS μ hμ b; exact ⟨I, e, hIS.trans hST, hunit⟩

private lemma laplacianEigenspace_eq_bot_of_not_mem (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ∉ laplacianEigSpectrum G) :
    laplacianEigenspace G μ = ⊥ := by
  by_contra hne; exact hμ ((mem_laplacianEigSpectrum_iff G μ).mpr hne)

private lemma laplacianEigenspace_finrank_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ∈ laplacianEigSpectrum G) :
    0 < Module.finrank ℝ (laplacianEigenspace G μ) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((mem_laplacianEigSpectrum_iff G μ).mp hμ)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, by simpa using hx0⟩

private lemma coord_finset_sum_coe {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (w : ι → EuclideanSpace ℝ V) (i : V) :
    (∑ ℓ ∈ s, c ℓ • w ℓ) i = ∑ ℓ ∈ s, c ℓ * w ℓ i := by
  let p : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) i
  change p (∑ ℓ ∈ s, c ℓ • w ℓ) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_smul, smul_eq_mul]; rfl

private lemma isUnit_basis_matrix_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ : ℝ} {I : Finset V}
    (e : I ≃ Fin (Module.finrank ℝ (laplacianEigenspace G μ)))
    (b₁ b₂ : OrthonormalBasis (Fin (Module.finrank ℝ (laplacianEigenspace G μ))) ℝ
      (laplacianEigenspace G μ)) :
    IsUnit (Matrix.of fun i ℓ ↦ (b₁ ℓ : EuclideanSpace ℝ V) (e.symm i).1) ↔
      IsUnit (Matrix.of fun i ℓ ↦ (b₂ ℓ : EuclideanSpace ℝ V) (e.symm i).1) := by
  let m := Module.finrank ℝ (laplacianEigenspace G μ)
  let A₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i ℓ ↦ (b₁ ℓ : EuclideanSpace ℝ V) (e.symm i).1
  let A₂ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i ℓ ↦ (b₂ ℓ : EuclideanSpace ℝ V) (e.symm i).1
  let C : Matrix (Fin m) (Fin m) ℝ := b₂.toBasis.toMatrix b₁.toBasis
  have hmul : A₁ = A₂ * C := by
    ext i ℓ
    have hrepr : b₁.toBasis ℓ = ∑ j : Fin m, (C j ℓ) • b₂.toBasis j := by
      simpa only [C, Module.Basis.toMatrix_apply] using (b₂.toBasis.sum_repr (b₁.toBasis ℓ)).symm
    have hcoe : (b₁ ℓ : EuclideanSpace ℝ V) =
        ∑ j : Fin m, (C j ℓ) • (b₂ j : EuclideanSpace ℝ V) := by
      have h1 : (b₁ ℓ : laplacianEigenspace G μ) = b₁.toBasis ℓ := rfl
      rw [h1, hrepr]; simp [OrthonormalBasis.coe_toBasis]
    simp only [A₁, A₂, Matrix.mul_apply, Matrix.of_apply, hcoe, coord_finset_sum_coe]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hC : IsUnit C :=
    @isUnit_of_invertible _ _ C (Module.Basis.invertibleToMatrix b₂.toBasis b₁.toBasis)
  change IsUnit A₁ ↔ IsUnit A₂
  rw [hmul, Matrix.isUnit_iff_isUnit_det (A₂ * C), Matrix.det_mul,
    Matrix.isUnit_iff_isUnit_det A₂]
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  exact isUnit_iff_ne_zero.trans <| (mul_ne_zero_iff_right (isUnit_iff_ne_zero.mp hCdet)).trans
    isUnit_iff_ne_zero.symm

/-- Being strategic is independent of the choice of orthonormal basis of each eigenspace. -/
theorem isStrategic_iff_exists_basis (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (laplacianEigenspace G μ))) ℝ
          (laplacianEigenspace G μ),
          ∃ (I : Finset V) (e : I ≃ Fin (Module.finrank ℝ (laplacianEigenspace G μ))),
            (I : Set V) ⊆ S ∧
            IsUnit (Matrix.of fun i ℓ ↦ (b ℓ : EuclideanSpace ℝ V) (e.symm i).1) := by
  refine ⟨fun hS μ hμ ↦ ⟨_, hS μ hμ (stdOrthonormalBasis ℝ (laplacianEigenspace G μ))⟩, ?_⟩
  intro hex μ hμ b₁
  obtain ⟨b₂, I, e, hIS, hunit⟩ := hex μ hμ
  exact ⟨I, e, hIS, (isUnit_basis_matrix_iff e b₁ b₂).mpr hunit⟩

/-- Checking `IsStrategic` against any single fixed family of orthonormal bases suffices. -/
theorem isStrategic_iff_of_basis (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V)
    (b : ∀ μ ∈ laplacianEigSpectrum G,
      OrthonormalBasis (Fin (Module.finrank ℝ (laplacianEigenspace G μ))) ℝ
        (laplacianEigenspace G μ)) :
    IsStrategic G S ↔
      ∀ (μ : ℝ) (hμ : μ ∈ laplacianEigSpectrum G),
        ∃ (I : Finset V) (e : I ≃ Fin (Module.finrank ℝ (laplacianEigenspace G μ))),
          (I : Set V) ⊆ S ∧
          IsUnit (Matrix.of fun i ℓ ↦ (b μ hμ ℓ : EuclideanSpace ℝ V) (e.symm i).1) :=
  ⟨fun hS μ hμ ↦ hS μ hμ (b μ hμ),
   fun h ↦ (isStrategic_iff_exists_basis G S).mpr fun ν hν ↦ ⟨b ν hν, h ν hν⟩⟩

/-- A set `S` is strategic if and only if no nonzero eigenvector of `Δ` vanishes identically on
`S`. -/
theorem isStrategic_iff_eigenvector_vanish (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V) :
    IsStrategic G S ↔
      ∀ μ : ℝ, ∀ v ∈ laplacianEigenspace G μ, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  constructor
  · intro hS μ v hv hvan
    by_cases hμ : μ ∈ laplacianEigSpectrum G
    · let m := Module.finrank ℝ (laplacianEigenspace G μ)
      let b := stdOrthonormalBasis ℝ (laplacianEigenspace G μ)
      obtain ⟨I, e, hIS, hunit⟩ := hS μ hμ b
      let c : Fin m → ℝ := fun ℓ ↦ ⟪b ℓ, ⟨v, hv⟩⟫_ℝ
      have hv_coe : v = ∑ ℓ : Fin m, c ℓ • (b ℓ : EuclideanSpace ℝ V) := by
        have hs : (⟨v, hv⟩ : laplacianEigenspace G μ) = ∑ ℓ : Fin m, c ℓ • b ℓ :=
          (b.sum_repr' ⟨v, hv⟩).symm
        change ((⟨v, hv⟩ : laplacianEigenspace G μ) : EuclideanSpace ℝ V) = _
        rw [hs]; simp [c]
      let A : Matrix (Fin m) (Fin m) ℝ :=
        Matrix.of fun i ℓ ↦ (b ℓ : EuclideanSpace ℝ V) (e.symm i).1
      have hmul : A *ᵥ c = A *ᵥ 0 := by
        rw [Matrix.mulVec_zero]; ext i
        have hvi : v (e.symm i).1 = 0 := hvan (e.symm i).1 (hIS (e.symm i).2)
        simpa [A, Matrix.mulVec, dotProduct, hv_coe, coord_finset_sum_coe, mul_comm] using hvi
      dsimp only [A] at hmul
      have hc0 : c = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit) hmul
      simp [hv_coe, hc0]
    · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, Submodule.mem_bot] at hv; exact hv
  · intro hvan μ _ b
    let m := Module.finrank ℝ (laplacianEigenspace G μ)
    let S₀ : Finset V := Finset.univ.filter (· ∈ S)
    have hS₀ : (S₀ : Set V) = S := by ext x; simp [S₀]
    let row : S₀ → (Fin m → ℝ) := fun x ℓ ↦ (b ℓ : EuclideanSpace ℝ V) x.1
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range row) := by
      by_contra hlt
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
        Submodule.span ℝ (Set.range fun x : S₀ ↦ WithLp.toLp 2 (row x))
      have hmem : ∀ w ∈ W, (WithLp.ofLp w : Fin m → ℝ) ∈ Submodule.span ℝ (Set.range row) :=
        fun w hw ↦ by
          induction hw using Submodule.span_induction with
          | mem _ h => rcases h with ⟨x, hx⟩; rw [← hx]; exact Submodule.subset_span ⟨x, rfl⟩
          | zero => exact Submodule.zero_mem _
          | add u v _ _ hu hv => simpa using Submodule.add_mem _ hu hv
          | smul a u _ hu => simpa using Submodule.smul_mem _ a hu
      have hWtop : W ≠ ⊤ := fun htop ↦
        hlt fun z _ ↦ hmem (WithLp.toLp 2 z) (htop ▸ Submodule.mem_top)
      obtain ⟨c, hcW, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ hWtop (Submodule.orthogonal_eq_bot_iff.mp hbot))
      let v : EuclideanSpace ℝ V := ∑ ℓ : Fin m, (c ℓ) • (b ℓ : EuclideanSpace ℝ V)
      have hv_van : ∀ i ∈ S, v i = 0 := fun i hi ↦ by
        have hi0 : i ∈ S₀ := by simpa [S₀] using hi
        have hortho : ⟪WithLp.toLp 2 (row ⟨i, hi0⟩), c⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' W c).mp hcW _ (Submodule.subset_span ⟨⟨i, hi0⟩, rfl⟩)
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hortho
        rw [coord_finset_sum_coe]; simpa [dotProduct, row, mul_comm] using hortho
      have hv0 : v = 0 :=
        hvan μ v (Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (b ℓ).2) hv_van
      have hlin := b.orthonormal.linearIndependent.map' (laplacianEigenspace G μ).subtype
        (Submodule.ker_subtype _)
      exact hc0 (PiLp.ext fun i ↦ linearIndependent_iff'.mp hlin Finset.univ c hv0 i
        (Finset.mem_univ i))
    let B := Module.Basis.ofSpan hspan
    let t := ((linearIndepOn_empty ℝ id).extend (Set.empty_subset (Set.range row)))
    have ht_fin : Finite t :=
      B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ (Fin m → ℝ))
    let _ : Fintype t := Fintype.ofFinite t
    have hcard : Fintype.card t = m := by simpa using (Module.finrank_eq_card_basis B).symm
    choose g hg using fun x : t ↦
      Module.Basis.ofSpan_subset hspan ⟨x, Module.Basis.ofSpan_apply_self hspan x⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
    let I : Finset V := Finset.univ.image (fun x : t ↦ (g x).1)
    have hI_sub : (I : Set V) ⊆ S := fun y hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, _, rfl⟩
      exact hS₀ ▸ (g x).2
    have hI_card : I.card = m := by
      rw [show I = Finset.univ.image (Subtype.val ∘ g) from rfl,
        Finset.card_image_of_injective _ (Subtype.val_injective.comp hg_inj),
        Finset.card_univ, hcard]
    let e₁ : I ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hI_card])
    let e_t : t ≃ I :=
      { toFun := fun x ↦ ⟨(g x).1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
        left_inv := fun x ↦ Subtype.val_injective.comp hg_inj
          (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem (fun x : t ↦ (g x).1) (Finset.mem_univ x)))).2
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    let e : Fin m ≃ t := e₁.symm.trans e_t.symm
    refine ⟨I, e₁, hI_sub, ?_⟩
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have hrow_eq : (Matrix.of fun i ℓ ↦ (b ℓ : EuclideanSpace ℝ V) (e₁.symm i).1).row =
        fun i : Fin m ↦ B (e i) := by
      ext i ℓ
      simp only [Matrix.row_apply, Matrix.of_apply]
      have he_eq : (e₁.symm i).1 = (g (e i)).1 :=
        congrArg Subtype.val (e_t.apply_symm_apply (e₁.symm i)).symm
      rw [he_eq, show (b ℓ : EuclideanSpace ℝ V) (g (e i)).1 = row (g (e i)) ℓ from rfl,
        hg (e i), Module.Basis.ofSpan_apply_self hspan (e i)]
    rw [hrow_eq]; exact B.linearIndependent.comp e e.injective

/-- Matrix-eigenvector characterization of strategic observation sets. -/
theorem isStrategic_iff_laplacianMatrix_eigenvector_vanish (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (S : Set V) :
    IsStrategic G S ↔
      ∀ μ : ℝ, ∀ v : V → ℝ,
        laplacianMatrix G *ᵥ v = (-μ) • v → (∀ i ∈ S, v i = 0) → v = 0 := by
  rw [isStrategic_iff_eigenvector_vanish]
  refine ⟨fun h μ v hv hvan ↦ ?_, fun h μ v hv hvan ↦ ?_⟩
  · exact funext fun i ↦ congrFun (congrArg WithLp.ofLp
      (h μ (WithLp.toLp 2 v) ((mem_laplacianEigenspace_iff_mulVec G μ _).mpr hv) hvan)) i
  · exact PiLp.ext fun i ↦ congrFun
      (h μ (⇑v) ((mem_laplacianEigenspace_iff_mulVec G μ v).mp hv) hvan) i

/-- A finite strategic observation set has cardinality at least the maximum multiplicity of the
Laplacian eigenvalues (`M ≤ N_S`). -/
theorem finrank_laplacianEigenspace_le_card_of_isStrategic (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} (hS : IsStrategic G (S : Set V))
    (μ : ℝ) :
    Module.finrank ℝ (laplacianEigenspace G μ) ≤ S.card := by
  by_cases hμ : μ ∈ laplacianEigSpectrum G
  · obtain ⟨I, e, hIS, _⟩ := hS μ hμ (stdOrthonormalBasis ℝ (laplacianEigenspace G μ))
    have hcard : I.card = Module.finrank ℝ (laplacianEigenspace G μ) := by
      simpa using Fintype.card_congr e
    exact hcard ▸ Finset.card_le_card (Finset.coe_subset.mp hIS)
  · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, finrank_bot]
    exact Nat.zero_le _

private lemma eq_zero_of_vanish_basis_one {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Set V} {μ : ℝ}
    (b : OrthonormalBasis (Fin 1) ℝ (laplacianEigenspace G μ))
    {i : V} (hiS : i ∈ S) (hbi : (b 0 : EuclideanSpace ℝ V) i ≠ 0)
    {v : EuclideanSpace ℝ V} (hv : v ∈ laplacianEigenspace G μ)
    (hvan : ∀ x ∈ S, v x = 0) : v = 0 := by
  let c : ℝ := ⟪b 0, ⟨v, hv⟩⟫_ℝ
  have hv_coe : v = c • (b 0 : EuclideanSpace ℝ V) := by
    have hs : (⟨v, hv⟩ : laplacianEigenspace G μ) = c • b 0 := by
      simpa [c] using (b.sum_repr' ⟨v, hv⟩).symm
    change ((⟨v, hv⟩ : laplacianEigenspace G μ) : EuclideanSpace ℝ V) = _
    rw [hs]; rfl
  have hc0 : c = 0 := (mul_eq_zero.mp (by simpa [hv_coe] using hvan i hiS)).resolve_right hbi
  simp [hv_coe, hc0]

private lemma eq_zero_of_vanish_basis_two {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Set V} {μ : ℝ}
    (b : OrthonormalBasis (Fin 2) ℝ (laplacianEigenspace G μ))
    {i j : V} (hiS : i ∈ S) (hjS : j ∈ S)
    (hdet : (b 0 : EuclideanSpace ℝ V) i * (b 1 : EuclideanSpace ℝ V) j -
      (b 1 : EuclideanSpace ℝ V) i * (b 0 : EuclideanSpace ℝ V) j ≠ 0)
    {v : EuclideanSpace ℝ V} (hv : v ∈ laplacianEigenspace G μ)
    (hvan : ∀ x ∈ S, v x = 0) : v = 0 := by
  let c : Fin 2 → ℝ := fun ℓ ↦ ⟪b ℓ, ⟨v, hv⟩⟫_ℝ
  have hv_coe : v = c 0 • (b 0 : EuclideanSpace ℝ V) + c 1 • (b 1 : EuclideanSpace ℝ V) := by
    have hs : (⟨v, hv⟩ : laplacianEigenspace G μ) = c 0 • b 0 + c 1 • b 1 := by
      simpa [c, Fin.sum_univ_two] using (b.sum_repr' ⟨v, hv⟩).symm
    change ((⟨v, hv⟩ : laplacianEigenspace G μ) : EuclideanSpace ℝ V) = _
    rw [hs]; rfl
  have hvi : c 0 * (b 0 : EuclideanSpace ℝ V) i + c 1 * (b 1 : EuclideanSpace ℝ V) i = 0 := by
    simpa [hv_coe] using hvan i hiS
  have hvj : c 0 * (b 0 : EuclideanSpace ℝ V) j + c 1 * (b 1 : EuclideanSpace ℝ V) j = 0 := by
    simpa [hv_coe] using hvan j hjS
  have hc0 : ((b 0 : EuclideanSpace ℝ V) i * (b 1 : EuclideanSpace ℝ V) j -
      (b 1 : EuclideanSpace ℝ V) i * (b 0 : EuclideanSpace ℝ V) j) * c 0 = 0 := by
    linear_combination (b 1 : EuclideanSpace ℝ V) j * hvi - (b 1 : EuclideanSpace ℝ V) i * hvj
  have hc1 : ((b 0 : EuclideanSpace ℝ V) i * (b 1 : EuclideanSpace ℝ V) j -
      (b 1 : EuclideanSpace ℝ V) i * (b 0 : EuclideanSpace ℝ V) j) * c 1 = 0 := by
    linear_combination (b 0 : EuclideanSpace ℝ V) i * hvj - (b 0 : EuclideanSpace ℝ V) j * hvi
  simp [hv_coe, (mul_eq_zero.mp hc0).resolve_left hdet, (mul_eq_zero.mp hc1).resolve_left hdet]

private lemma basis_one_ne_zero {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ : ℝ} (b : OrthonormalBasis (Fin 1) ℝ (laplacianEigenspace G μ)) :
    (b 0 : EuclideanSpace ℝ V) ≠ 0 := fun h0 ↦ by
  have hnorm : ‖(b 0 : EuclideanSpace ℝ V)‖ = 1 :=
    (Submodule.norm_coe (b 0)).trans (b.orthonormal.1 0)
  rw [h0, norm_zero] at hnorm; linarith

/-- Simple-spectrum (`M = 1`) characterization of strategic sets via orthonormal bases. -/
theorem isStrategic_iff_mult_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V)
    (hmult : ∀ μ ∈ laplacianEigSpectrum G, Module.finrank ℝ (laplacianEigenspace G μ) = 1) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        ∀ b : OrthonormalBasis (Fin 1) ℝ (laplacianEigenspace G μ),
          ∃ i ∈ S, (b 0 : EuclideanSpace ℝ V) i ≠ 0 := by
  rw [isStrategic_iff_eigenvector_vanish]
  refine ⟨fun hvan μ _ b ↦ by_contra fun h ↦ basis_one_ne_zero b
    (hvan μ _ (b 0).2 fun i hi ↦ by_contra fun hne ↦ h ⟨i, hi, hne⟩), fun h μ v hv hvan ↦ ?_⟩
  by_cases hμ : μ ∈ laplacianEigSpectrum G
  · let b := (stdOrthonormalBasis ℝ (laplacianEigenspace G μ)).reindex (finCongr (hmult μ hμ))
    obtain ⟨i, hiS, hbi⟩ := h μ hμ b
    exact eq_zero_of_vanish_basis_one b hiS hbi hv hvan
  · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, Submodule.mem_bot] at hv; exact hv

/-- Simple-spectrum (`M = 1`) characterization of strategic sets directly on nonzero
eigenvectors. -/
theorem isStrategic_iff_mult_one_eigenvector (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        ∀ v ∈ laplacianEigenspace G μ, v ≠ 0 → ∃ i ∈ S, v i ≠ 0 := by
  rw [isStrategic_iff_eigenvector_vanish]
  refine ⟨fun hvan μ _ v hv hv0 ↦ by_contra fun h ↦ hv0
    (hvan μ v hv fun i hi ↦ by_contra fun hne ↦ h ⟨i, hi, hne⟩), fun h μ v hv hvan ↦ ?_⟩
  by_cases hμ : μ ∈ laplacianEigSpectrum G
  · exact by_contra fun hv0 ↦ by
      obtain ⟨i, hiS, hvi⟩ := h μ hμ v hv hv0; exact hvi (hvan i hiS)
  · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, Submodule.mem_bot] at hv; exact hv

/-- Characterization of strategic observation sets when every Laplacian eigenvalue has
multiplicity at most `2` (`M ≤ 2`), separating the `1 × 1` non-vanishing condition and the
`2 × 2` nonzero determinant condition. -/
theorem isStrategic_iff_mult_le_two (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V)
    (hmult : ∀ μ ∈ laplacianEigSpectrum G, Module.finrank ℝ (laplacianEigenspace G μ) ≤ 2) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        (Module.finrank ℝ (laplacianEigenspace G μ) = 1 →
          ∀ b : OrthonormalBasis (Fin 1) ℝ (laplacianEigenspace G μ),
            ∃ i ∈ S, (b 0 : EuclideanSpace ℝ V) i ≠ 0) ∧
        (Module.finrank ℝ (laplacianEigenspace G μ) = 2 →
          ∀ b : OrthonormalBasis (Fin 2) ℝ (laplacianEigenspace G μ),
            ∃ i ∈ S, ∃ j ∈ S,
              (b 0 : EuclideanSpace ℝ V) i * (b 1 : EuclideanSpace ℝ V) j -
                (b 1 : EuclideanSpace ℝ V) i * (b 0 : EuclideanSpace ℝ V) j ≠ 0) := by
  constructor
  · intro hS μ hμ
    refine ⟨fun _ b ↦ by_contra fun h ↦ basis_one_ne_zero b
      ((isStrategic_iff_eigenvector_vanish G S).mp hS μ _ (b 0).2
        fun i hi ↦ by_contra fun hne ↦ h ⟨i, hi, hne⟩), fun hm b ↦ ?_⟩
    obtain ⟨I, e, hIS, hunit⟩ := hS μ hμ (b.reindex (finCongr hm.symm))
    let i0 : Fin (Module.finrank ℝ (laplacianEigenspace G μ)) := (finCongr hm).symm 0
    let i1 : Fin (Module.finrank ℝ (laplacianEigenspace G μ)) := (finCongr hm).symm 1
    let A := Matrix.of fun r c ↦
      ((b.reindex (finCongr hm.symm)) c : EuclideanSpace ℝ V) (e.symm r).1
    let B : Matrix (Fin 2) (Fin 2) ℝ := A.reindex (finCongr hm) (finCongr hm)
    have hB_det : B.det = A.det := Matrix.det_reindex_self (finCongr hm) A
    have hB_eq : (b 0 : EuclideanSpace ℝ V) (e.symm i0).1 *
          (b 1 : EuclideanSpace ℝ V) (e.symm i1).1 -
        (b 1 : EuclideanSpace ℝ V) (e.symm i0).1 *
          (b 0 : EuclideanSpace ℝ V) (e.symm i1).1 = B.det := by
      rw [Matrix.det_fin_two]; simp [B, A, i0, i1]
    refine ⟨(e.symm i0).1, hIS (e.symm i0).2, (e.symm i1).1, hIS (e.symm i1).2, ?_⟩
    rw [hB_eq, hB_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  · intro h; rw [isStrategic_iff_eigenvector_vanish]; intro μ v hv hvan
    by_cases hμ : μ ∈ laplacianEigSpectrum G
    · have hpos := laplacianEigenspace_finrank_pos G hμ; have hle := hmult μ hμ
      rcases Nat.lt_trichotomy (Module.finrank ℝ (laplacianEigenspace G μ)) 2 with hlt | heq | hgt
      · have hm : Module.finrank ℝ (laplacianEigenspace G μ) = 1 := by omega
        let b := (stdOrthonormalBasis ℝ (laplacianEigenspace G μ)).reindex (finCongr hm)
        obtain ⟨i, hiS, hbi⟩ := (h μ hμ).1 hm b
        exact eq_zero_of_vanish_basis_one b hiS hbi hv hvan
      · let b := (stdOrthonormalBasis ℝ (laplacianEigenspace G μ)).reindex (finCongr heq)
        obtain ⟨i, hiS, j, hjS, hdet⟩ := (h μ hμ).2 heq b
        exact eq_zero_of_vanish_basis_two b hiS hjS hdet hv hvan
      · omega
    · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, Submodule.mem_bot] at hv; exact hv

/-- Existential-basis form of `isStrategic_iff_mult_le_two`, convenient when verifying concrete
eigenvector bases. -/
theorem isStrategic_iff_mult_le_two_exists (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V)
    (hmult : ∀ μ ∈ laplacianEigSpectrum G, Module.finrank ℝ (laplacianEigenspace G μ) ≤ 2) :
    IsStrategic G S ↔
      ∀ μ ∈ laplacianEigSpectrum G,
        (Module.finrank ℝ (laplacianEigenspace G μ) = 1 →
          ∃ b : OrthonormalBasis (Fin 1) ℝ (laplacianEigenspace G μ),
            ∃ i ∈ S, (b 0 : EuclideanSpace ℝ V) i ≠ 0) ∧
        (Module.finrank ℝ (laplacianEigenspace G μ) = 2 →
          ∃ b : OrthonormalBasis (Fin 2) ℝ (laplacianEigenspace G μ),
            ∃ i ∈ S, ∃ j ∈ S,
              (b 0 : EuclideanSpace ℝ V) i * (b 1 : EuclideanSpace ℝ V) j -
                (b 1 : EuclideanSpace ℝ V) i * (b 0 : EuclideanSpace ℝ V) j ≠ 0) := by
  constructor
  · intro hS μ hμ
    have hall := ((isStrategic_iff_mult_le_two G S hmult).mp hS) μ hμ
    exact ⟨fun hm ↦ ⟨(stdOrthonormalBasis ℝ (laplacianEigenspace G μ)).reindex (finCongr hm),
        hall.1 hm _⟩,
      fun hm ↦ ⟨(stdOrthonormalBasis ℝ (laplacianEigenspace G μ)).reindex (finCongr hm),
        hall.2 hm _⟩⟩
  · intro h; rw [isStrategic_iff_eigenvector_vanish]; intro μ v hv hvan
    by_cases hμ : μ ∈ laplacianEigSpectrum G
    · have hpos := laplacianEigenspace_finrank_pos G hμ; have hle := hmult μ hμ
      rcases Nat.lt_trichotomy (Module.finrank ℝ (laplacianEigenspace G μ)) 2 with hlt | heq | hgt
      · obtain ⟨b, i, hiS, hbi⟩ := (h μ hμ).1 (by omega)
        exact eq_zero_of_vanish_basis_one b hiS hbi hv hvan
      · obtain ⟨b, i, hiS, j, hjS, hdet⟩ := (h μ hμ).2 heq
        exact eq_zero_of_vanish_basis_two b hiS hjS hdet hv hvan
      · omega
    · rw [laplacianEigenspace_eq_bot_of_not_mem G hμ, Submodule.mem_bot] at hv; exact hv

end StrategicSet

end Papers.arxiv_2411_05462
