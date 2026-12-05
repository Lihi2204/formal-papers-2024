module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.FlowAndDuality
public import Papers.arxiv_2405_07056.SmoothSaddle

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Edge Generalized Spectrum, Kato Differentiability, and Edge Spectral Energy

Formalizes the edge spectral pencil (`Main.tex:1794-1815`, `\eqref{edge_energy_functions}`)
of Deidda–Segala–Putti (`arXiv:2405.07056`): the generalized edge Laplacian pencil
`∇ diag(ν) ∇ᵀ F = η μ F` on `OrientedEdge D → ℝ`, degeneracy kernel `ker(∇ᵀ) ⊆ ker(∇ diag(ν) ∇ᵀ)`
and orthogonal well-defined subspace, Courant–Fischer eigenvalues `edgeWeightedEigenvalue` and
extended-real `edgeWeightedEigenvalueEReal`, spectral continuity, and `edgeSpectralEnergy` /
`edgeSpectralEnergyEReal` (see `EdgeKatoSaddle.lean` for Kato differentiability and smooth
saddle-point correspondence).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Edge Degenerate Pencil, Bilinear Forms, and Generalized Spectrum -/

section EdgePencil
variable {V : Type*}

/-- Symmetric `ν`-weighted edge gradient bilinear form `⟨ν ⊙ ∇ᵀ H, ∇ᵀ F⟩` on oriented edges. -/
noncomputable def edgeGradBilin [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) : LinearMap.BilinForm ℝ (OrientedEdge D → ℝ) :=
  LinearMap.mk₂ ℝ (fun H F ↦ weightedNodeBilin B ν (edgeDiv G B ω D H) (edgeDiv G B ω D F))
    (fun H₁ H₂ F ↦ by rw [edgeDiv_add, map_add, LinearMap.add_apply])
    (fun c H F ↦ by rw [edgeDiv_smul, map_smul, LinearMap.smul_apply])
    (fun H F₁ F₂ ↦ by rw [edgeDiv_add, map_add])
    (fun c H F ↦ by rw [edgeDiv_smul, map_smul])

lemma edgeGradBilin_def [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ)
    (H F : OrientedEdge D → ℝ) :
    edgeGradBilin G B ω D ν H F =
      weightedNodeBilin B ν (edgeDiv G B ω D H) (edgeDiv G B ω D F) := by rfl

lemma edgeGradBilin_isSymm [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ) :
    (edgeGradBilin G B ω D ν).IsSymm :=
  ⟨fun H F ↦ (weightedNodeBilin_isSymm B ν).eq (edgeDiv G B ω D H) (edgeDiv G B ω D F)⟩

lemma edgeGradBilin_self [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ)
    (F : OrientedEdge D → ℝ) :
    edgeGradBilin G B ω D ν F F = weightedNodeNormSq B ν (edgeDiv G B ω D F) := by
  rw [edgeGradBilin_def, weightedNodeBilin_self]

lemma edgeGradBilin_nonneg [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (F : OrientedEdge D → ℝ) :
    0 ≤ edgeGradBilin G B ω D ν F F := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  rw [edgeGradBilin_self]; exact weightedNodeNormSq_nonneg hν _

lemma edgeGradBilin_eq_dotProduct_edgeWeightedOperator [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (H F : OrientedEdge D → ℝ) :
    edgeGradBilin G B ω D ν H F = H ⬝ᵥ edgeWeightedOperator G B ω D ν F :=
  (dotProduct_edgeWeightedOperator_eq G B ω D ν H F).symm

/-- Symmetric `μ`-weighted arc bilinear form `∑ e, μ(e) * H(e) * F(e)` on oriented edges. -/
noncomputable def weightedArcBilin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) :
    LinearMap.BilinForm ℝ (OrientedEdge D → ℝ) := by
  classical
  exact LinearMap.mk₂ ℝ
    (fun H F ↦ ∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
      μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * H e * F e else 0)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

lemma weightedArcBilin_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ)
    (H F : OrientedEdge D → ℝ) :
    weightedArcBilin G D μ H F = by
      classical
      exact ∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
        μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * H e * F e else 0 := by rfl

lemma weightedArcBilin_eq_sum [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G) (μ : G.edgeSet → ℝ)
    (H F : OrientedEdge D → ℝ) :
    weightedArcBilin G D μ H F =
      ∑ e : OrientedEdge D, μ (arcEquivEdgeSet hD e) * H e * F e := by
  classical
  change (∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
    μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * H e * F e else 0) = _
  exact Finset.sum_congr rfl fun e _ ↦ by simp [arcEquivEdgeSet_apply, hD.adj_of_adj e.2]

lemma weightedArcBilin_isSymm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) :
    (weightedArcBilin G D μ).IsSymm := ⟨fun H F ↦ by
  classical
  change (∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
    μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * H e * F e else 0) =
    ∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
      μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e * H e else 0
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring⟩

lemma weightedArcBilin_self [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    weightedArcBilin G D μ F F = weightedArcNormSq G D μ F := by
  classical
  change (∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
    μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e * F e else 0) = weightedArcNormSq G D μ F
  rw [weightedArcNormSq_def]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

lemma weightedArcNormSq_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (F : OrientedEdge D → ℝ) : 0 ≤ weightedArcNormSq G D μ F := by
  rw [weightedArcNormSq_def]
  exact Finset.sum_nonneg fun e _ ↦ by
    split_ifs
    · exact mul_nonneg ((isNonnegEdgeMeasure_iff G μ).mp hμ _) (sq_nonneg _)
    · exact le_rfl

lemma weightedArcNormSq_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) (c : ℝ)
    (F : OrientedEdge D → ℝ) :
    weightedArcNormSq G D μ (c • F) = c ^ 2 * weightedArcNormSq G D μ F := by
  rw [weightedArcNormSq_def, weightedArcNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]; ring

lemma weightedArcBilin_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Digraph V) [DecidableRel D.Adj] {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (F : OrientedEdge D → ℝ) : 0 ≤ weightedArcBilin G D μ F F := by
  rw [weightedArcBilin_self]; exact weightedArcNormSq_nonneg D hμ F

/-- Edge degeneracy kernel `ker(∇ diag(ν) ∇ᵀ) ∩ ker(diag(μ))`. -/
noncomputable def edgeDegenerateKer [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    Submodule ℝ (OrientedEdge D → ℝ) where
  carrier := {F | (∀ e, edgeWeightedOperator G B ω D ν F e = 0) ∧
    (∀ e : OrientedEdge D, ∀ h : G.Adj e.1.1 e.1.2,
      μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e = 0)}
  add_mem' {F₁ F₂} h₁ h₂ := ⟨fun e ↦ by
    rw [edgeWeightedOperator_add, Pi.add_apply, h₁.1 e, h₂.1 e, add_zero],
    fun e h ↦ by rw [Pi.add_apply, mul_add, h₁.2 e h, h₂.2 e h, add_zero]⟩
  zero_mem' := ⟨fun e ↦ by simp, fun e _ ↦ by simp⟩
  smul_mem' c {F} hF := ⟨fun e ↦ by
    rw [edgeWeightedOperator_smul, Pi.smul_apply, smul_eq_mul, hF.1 e, mul_zero],
    fun e h ↦ by rw [Pi.smul_apply, smul_eq_mul]; linear_combination c * hF.2 e h⟩

@[simp, grind =] lemma mem_edgeDegenerateKer_iff [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    F ∈ edgeDegenerateKer G B ω D ν μ ↔ (∀ e, edgeWeightedOperator G B ω D ν F e = 0) ∧
      (∀ e : OrientedEdge D, ∀ h : G.Adj e.1.1 e.1.2,
        μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e = 0) := by rfl

/-- Well-defined edge pencil subspace `(edgeDegenerateKer)^⊥`. -/
noncomputable def edgeWellDefinedSubspace [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    Submodule ℝ (OrientedEdge D → ℝ) where
  carrier := {H | ∀ Z ∈ edgeDegenerateKer G B ω D ν μ, H ⬝ᵥ Z = 0}
  add_mem' {H₁ H₂} h₁ h₂ Z hZ := by rw [add_dotProduct, h₁ Z hZ, h₂ Z hZ, add_zero]
  zero_mem' _ _ := zero_dotProduct _
  smul_mem' c {H} hH Z hZ := by rw [smul_dotProduct, smul_eq_mul, hH Z hZ, mul_zero]

@[simp, grind =] lemma mem_edgeWellDefinedSubspace_iff [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (H : OrientedEdge D → ℝ) :
    H ∈ edgeWellDefinedSubspace G B ω D ν μ ↔
      ∀ Z ∈ edgeDegenerateKer G B ω D ν μ, H ⬝ᵥ Z = 0 := by rfl

private noncomputable def edgeToEucl {V : Type*} (D : Digraph V) :
    (OrientedEdge D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (OrientedEdge D) :=
  (WithLp.linearEquiv 2 ℝ (OrientedEdge D → ℝ)).symm

private noncomputable def euclEdgeDegenerateKer [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (OrientedEdge D)) :=
  (edgeDegenerateKer G B ω D ν μ).map (edgeToEucl D).toLinearMap

private lemma mem_euclEdgeDegenerateKer_orthogonal_iff [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (H : OrientedEdge D → ℝ) :
    edgeToEucl D H ∈ (euclEdgeDegenerateKer G B ω D ν μ)ᗮ ↔
      H ∈ edgeWellDefinedSubspace G B ω D ν μ := by
  rw [Submodule.mem_orthogonal]; refine ⟨fun h Z hZ ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (edgeToEucl D Z) ⟨Z, hZ, rfl⟩; rw [PiLp.inner_apply] at h0
    simpa [edgeToEucl, dotProduct, mul_comm] using h0
  · rcases hx with ⟨Z, hZ, rfl⟩
    have h0 := h Z hZ; rw [PiLp.inner_apply]; simpa [edgeToEucl, dotProduct, mul_comm] using h0

/-- Dimension identity `dim((ker_E)^⊥) + dim(ker_E) = |E|`. -/
theorem finrank_edgeWellDefinedSubspace_add_edgeDegenerateKer [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) +
      Module.finrank ℝ (edgeDegenerateKer G B ω D ν μ) = Fintype.card (OrientedEdge D) := by
  have hmap : edgeWellDefinedSubspace G B ω D ν μ =
      (euclEdgeDegenerateKer G B ω D ν μ)ᗮ.map (edgeToEucl D).symm.toLinearMap := by
    ext H; simp [← mem_euclEdgeDegenerateKer_orthogonal_iff G B ω D ν μ H, edgeToEucl]
  have h3 := Submodule.finrank_add_finrank_orthogonal (euclEdgeDegenerateKer G B ω D ν μ)
  rw [finrank_euclideanSpace, euclEdgeDegenerateKer,
    LinearEquiv.finrank_map_eq (edgeToEucl D)] at h3
  rwa [hmap, LinearEquiv.finrank_map_eq (edgeToEucl D).symm, add_comm]

/-- Euclidean orthogonal projection onto `edgeWellDefinedSubspace G B ω D ν μ`. -/
noncomputable def edgeProjWellDefined [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    (OrientedEdge D → ℝ) →ₗ[ℝ] (OrientedEdge D → ℝ) :=
  (edgeToEucl D).symm.toLinearMap.comp
    ((euclEdgeDegenerateKer G B ω D ν μ)ᗮ.starProjection.toLinearMap.comp
      (edgeToEucl D).toLinearMap)

lemma edgeProjWellDefined_mem [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    edgeProjWellDefined G B ω D ν μ F ∈ edgeWellDefinedSubspace G B ω D ν μ :=
  (mem_euclEdgeDegenerateKer_orthogonal_iff G B ω D ν μ _).mp
    (Submodule.starProjection_apply_mem (U := (euclEdgeDegenerateKer G B ω D ν μ)ᗮ)
      (edgeToEucl D F))

lemma sub_edgeProjWellDefined_mem_edgeDegenerateKer [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    F - edgeProjWellDefined G B ω D ν μ F ∈ edgeDegenerateKer G B ω D ν μ := by
  have hsub := Submodule.sub_starProjection_mem_orthogonal
    (K := (euclEdgeDegenerateKer G B ω D ν μ)ᗮ) (edgeToEucl D F)
  rw [Submodule.orthogonal_orthogonal] at hsub; rcases hsub with ⟨Z, hZ, hZeq⟩
  rwa [show F - edgeProjWellDefined G B ω D ν μ F = Z from
    funext fun e ↦ congrArg (fun w : EuclideanSpace ℝ (OrientedEdge D) ↦ w.ofLp e) hZeq.symm]

lemma edgeProjWellDefined_eq_self_of_mem [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) {F : OrientedEdge D → ℝ} (hF : F ∈ edgeWellDefinedSubspace G B ω D ν μ) :
    edgeProjWellDefined G B ω D ν μ F = F := by
  have hproj := Submodule.starProjection_eq_self_iff.mpr
    ((mem_euclEdgeDegenerateKer_orthogonal_iff G B ω D ν μ F).mpr hF)
  ext e; exact congrArg (fun w : EuclideanSpace ℝ (OrientedEdge D) ↦ w.ofLp e) hproj

lemma edgeGradBilin_edgeProjWellDefined [Fintype V] (G : SimpleGraph V)
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (H F : OrientedEdge D → ℝ) :
    edgeGradBilin G B ω D ν (edgeProjWellDefined G B ω D ν μ H)
        (edgeProjWellDefined G B ω D ν μ F) =
      edgeGradBilin G B ω D ν H F := by
  let p := edgeProjWellDefined G B ω D ν μ
  have hz : ∀ X, edgeWeightedOperator G B ω D ν (X - p X) = 0 := fun X ↦ funext fun e ↦
    ((mem_edgeDegenerateKer_iff G B ω D ν μ _).mp
      (sub_edgeProjWellDefined_mem_edgeDegenerateKer G B ω D ν μ X)).1 e
  have h1 : edgeGradBilin G B ω D ν H (F - p F) = 0 := by
    rw [edgeGradBilin_eq_dotProduct_edgeWeightedOperator, hz F, dotProduct_zero]
  have h2 : edgeGradBilin G B ω D ν (H - p H) (p F) = 0 := by
    rw [(edgeGradBilin_isSymm G B ω D ν).eq, edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
      hz H, dotProduct_zero]
  have ha := LinearMap.congr_fun (map_add (edgeGradBilin G B ω D ν) (p H) (H - p H)) (p F)
  have hb := map_add (edgeGradBilin G B ω D ν H) (p F) (F - p F)
  rw [add_sub_cancel, LinearMap.add_apply] at ha; rw [add_sub_cancel] at hb; linarith

lemma weightedArcBilin_edgeProjWellDefined [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ)
    (H F : OrientedEdge D → ℝ) :
    weightedArcBilin G D μ (edgeProjWellDefined G B ω D ν μ H)
        (edgeProjWellDefined G B ω D ν μ F) =
      weightedArcBilin G D μ H F := by
  let p := edgeProjWellDefined G B ω D ν μ
  have hz : ∀ X (e : OrientedEdge D), μ (arcEquivEdgeSet hD e) * (X - p X) e = 0 := fun X e ↦ by
    have hmem := ((mem_edgeDegenerateKer_iff G B ω D ν μ _).mp
      (sub_edgeProjWellDefined_mem_edgeDegenerateKer G B ω D ν μ X)).2 e (hD.adj_of_adj e.2)
    simpa [arcEquivEdgeSet_apply] using hmem
  simp only [weightedArcBilin_eq_sum hD]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hHu : μ (arcEquivEdgeSet hD e) * H e = μ (arcEquivEdgeSet hD e) * p H e :=
    sub_eq_zero.mp (by have := hz H e; rw [Pi.sub_apply] at this; linarith)
  have hFu : μ (arcEquivEdgeSet hD e) * F e = μ (arcEquivEdgeSet hD e) * p F e :=
    sub_eq_zero.mp (by have := hz F e; rw [Pi.sub_apply] at this; linarith)
  linear_combination p F e * hHu.symm + H e * hFu.symm

/-- Positive-definite edge pencil total form `⟨ν ⊙ ∇ᵀ H, ∇ᵀ F⟩ + ⟨μ ⊙ H, F⟩`. -/
noncomputable def edgePencilTotalBilin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) : LinearMap.BilinForm ℝ (OrientedEdge D → ℝ) :=
  edgeGradBilin G B ω D ν + weightedArcBilin G D μ

lemma edgePencilTotalBilin_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (H F : OrientedEdge D → ℝ) :
    edgePencilTotalBilin G B ω D ν μ H F =
      edgeGradBilin G B ω D ν H F + weightedArcBilin G D μ H F := by rfl

lemma edgePencilTotalBilin_isSymm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    (edgePencilTotalBilin G B ω D ν μ).IsSymm := ⟨fun H F ↦ by
  simp only [edgePencilTotalBilin_def]
  rw [(edgeGradBilin_isSymm G B ω D ν).eq H F, (weightedArcBilin_isSymm G D μ).eq H F]⟩

private lemma symm_bilin_cs {X : Type*} [AddCommGroup X] [Module ℝ X] (B : LinearMap.BilinForm ℝ X)
    (hB : B.IsSymm) (hnn : ∀ x, 0 ≤ B x x) (f g : X) : (B f g) ^ 2 ≤ B f f * B g g := by
  have hquad : ∀ t : ℝ, 0 ≤ B f f + 2 * t * B f g + t ^ 2 * B g g := fun t ↦ by
    have h := hnn (f + t • g)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB.eq g f] at h; linarith
  by_cases hg : B g g = 0
  · rw [hg, mul_zero]; by_contra! hne
    have h1 := hquad (-(B f f + 1) / (2 * B f g)); rw [hg, mul_zero, add_zero] at h1
    have h2 : 2 * (-(B f f + 1) / (2 * B f g)) * B f g = -(B f f + 1) := by
      field_simp [show B f g ≠ 0 by intro h0; rw [h0] at hne; norm_num at hne]
    linarith
  · have h2 : (B f f + 2 * (-B f g / B g g) * B f g + (-B f g / B g g) ^ 2 * B g g) * B g g =
        B f f * B g g - (B f g) ^ 2 := by field_simp [hg]; ring
    nlinarith [mul_nonneg (hquad (-B f g / B g g)) (lt_of_le_of_ne (hnn g) (Ne.symm hg)).le]

lemma mul_eq_zero_of_weightedArcNormSq_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {F : OrientedEdge D → ℝ}
    (h0 : weightedArcNormSq G D μ F = 0) (e : OrientedEdge D) :
    μ (arcEquivEdgeSet hD e) * F e = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
    mul_nonneg ((isNonnegEdgeMeasure_iff G μ).mp hμ _) (sq_nonneg (F e'))).mp
    ((weightedArcNormSq_eq_sum hD μ F).symm.trans h0) e (Finset.mem_univ e)
  rcases mul_eq_zero.mp he with hμ0 | hF2
  · rw [hμ0, zero_mul]
  · rw [sq_eq_zero_iff.mp hF2, mul_zero]

theorem edgePencilTotalBilin_isPosDefOn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) :
    (edgePencilTotalBilin G B ω D ν μ).IsPosDefOn (edgeWellDefinedSubspace G B ω D ν μ) := by
  classical
  intro F hF hFne
  refine lt_of_le_of_ne (add_nonneg (edgeGradBilin_nonneg G B ω D hν F)
    (weightedArcBilin_nonneg D hμ F)) fun h0 ↦ hFne ?_
  rw [edgePencilTotalBilin_def] at h0
  have hg0 : edgeGradBilin G B ω D ν F F = 0 := by
    linarith [edgeGradBilin_nonneg G B ω D hν F, weightedArcBilin_nonneg D hμ F]
  have ha0 : weightedArcBilin G D μ F F = 0 := by linarith
  have hker : F ∈ edgeDegenerateKer G B ω D ν μ := by
    refine ⟨fun e ↦ ?_, fun e h ↦ ?_⟩
    · have hbil : ∀ H : OrientedEdge D → ℝ, H ⬝ᵥ edgeWeightedOperator G B ω D ν F = 0 := fun H ↦ by
        rw [← edgeGradBilin_eq_dotProduct_edgeWeightedOperator]
        have hcs := symm_bilin_cs (edgeGradBilin G B ω D ν) (edgeGradBilin_isSymm G B ω D ν)
          (edgeGradBilin_nonneg G B ω D hν) F H
        rw [hg0, zero_mul, (edgeGradBilin_isSymm G B ω D ν).eq F H] at hcs
        nlinarith [sq_nonneg (edgeGradBilin G B ω D ν H F)]
      simpa using hbil (Pi.single e 1)
    · have hz := mul_eq_zero_of_weightedArcNormSq_eq_zero hD hμ
        ((weightedArcBilin_self G D μ F).symm.trans ha0) e
      simpa [arcEquivEdgeSet_apply] using hz
  have horth := hF F hker; rw [dotProduct] at horth
  ext e; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
    mul_self_nonneg (F e')).mp horth e (Finset.mem_univ e))

/-- `k`-th Courant–Fischer eigenvalue `σ_k ∈ [0, 1]` of the edge resolvent pencil. -/
noncomputable def edgeResolventEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) : ℝ :=
  (edgeGradBilin G B ω D ν).courantFischer (edgePencilTotalBilin G B ω D ν μ)
    (edgeWellDefinedSubspace G B ω D ν μ) k

lemma edgeResolventEigenvalue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) :
    edgeResolventEigenvalue G B ω D ν μ k =
      (edgeGradBilin G B ω D ν).courantFischer (edgePencilTotalBilin G B ω D ν μ)
        (edgeWellDefinedSubspace G B ω D ν μ) k := by rfl

/-- `k`-th finite generalized edge eigenvalue `η_k = σ_k / (1 - σ_k)` (`Main.tex:1804-1809`). -/
noncomputable def edgeWeightedEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) : ℝ :=
  edgeResolventEigenvalue G B ω D ν μ k / (1 - edgeResolventEigenvalue G B ω D ν μ k)

lemma edgeWeightedEigenvalue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) :
    edgeWeightedEigenvalue G B ω D ν μ k =
      edgeResolventEigenvalue G B ω D ν μ k / (1 - edgeResolventEigenvalue G B ω D ν μ k) := by rfl

/-- `k`-th extended-real generalized edge eigenvalue in `[0, ∞]`. -/
noncomputable def edgeWeightedEigenvalueEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) : EReal :=
  if k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) then
    if edgeResolventEigenvalue G B ω D ν μ k < 1 then
      (edgeWeightedEigenvalue G B ω D ν μ k : EReal)
    else ⊤
  else ⊤

lemma edgeWeightedEigenvalueEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (k : ℕ) :
    edgeWeightedEigenvalueEReal G B ω D ν μ k =
      if k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) then
        if edgeResolventEigenvalue G B ω D ν μ k < 1 then
          (edgeWeightedEigenvalue G B ω D ν μ k : EReal)
        else ⊤
      else ⊤ := by rfl

/-- Generalized `(ν, μ)` edge eigenspace `{F | ∇ diag(ν) ∇ᵀ F = η diag(μ) F}`. -/
noncomputable def edgeWeightedEigenspace [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (eta : ℝ) :
    Submodule ℝ (OrientedEdge D → ℝ) where
  carrier := {F | ∀ e : OrientedEdge D, edgeWeightedOperator G B ω D ν F e =
    if h : G.Adj e.1.1 e.1.2 then eta * μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e else 0}
  add_mem' {F₁ F₂} h₁ h₂ e := by
    rw [edgeWeightedOperator_add, Pi.add_apply, h₁ e, h₂ e]; split_ifs <;> simp; ring
  zero_mem' e := by
    simp only [edgeWeightedOperator_zero, Pi.zero_apply, mul_zero]; split_ifs <;> rfl
  smul_mem' c {F} hF e := by
    rw [edgeWeightedOperator_smul, Pi.smul_apply, smul_eq_mul, hF e]
    split_ifs <;> simp; ring

@[simp, grind =] lemma mem_edgeWeightedEigenspace_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (eta : ℝ) (F : OrientedEdge D → ℝ) :
    F ∈ edgeWeightedEigenspace G B ω D ν μ eta ↔
      ∀ e : OrientedEdge D, edgeWeightedOperator G B ω D ν F e =
        if h : G.Adj e.1.1 e.1.2 then
          eta * μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e else 0 := by rfl

/-- Expanded edge eigenvalue multiplicity `dim {F | ∇ diag(ν) ∇ᵀ F = η diag(μ) F}`. -/
noncomputable def edgeWeightedMultiplicity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (eta : ℝ) : ℕ :=
  Module.finrank ℝ (edgeWeightedEigenspace G B ω D ν μ eta)

lemma edgeWeightedMultiplicity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (eta : ℝ) :
    edgeWeightedMultiplicity G B ω D ν μ eta =
      Module.finrank ℝ (edgeWeightedEigenspace G B ω D ν μ eta) := by rfl

lemma dotProduct_mul_arcWeight_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G) (μ : G.edgeSet → ℝ)
    (H F : OrientedEdge D → ℝ) (c : ℝ) :
    H ⬝ᵥ (fun e ↦ c * μ (arcEquivEdgeSet hD e) * F e) = c * weightedArcBilin G D μ H F := by
  simp only [dotProduct, weightedArcBilin_eq_sum hD, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Extended-real edge Rayleigh quotient `‖∇ᵀ F‖_{2,ν}^2 / ‖F‖_{2,μ}^2` taking `⊤` when `‖F‖ = 0`
and `‖∇ᵀ F‖ > 0`. -/
noncomputable def edgeWeightedRayleigh [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) : ℝ :=
  weightedNodeNormSq B ν (edgeDiv G B ω D F) / weightedArcNormSq G D μ F

lemma edgeWeightedRayleigh_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    edgeWeightedRayleigh G B ω D ν μ F =
      weightedNodeNormSq B ν (edgeDiv G B ω D F) / weightedArcNormSq G D μ F := by rfl

/-- Extended-real edge Rayleigh quotient in `[0, ∞]`. -/
noncomputable def edgeWeightedRayleighEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) : EReal :=
  if weightedArcNormSq G D μ F = 0 then
    if weightedNodeNormSq B ν (edgeDiv G B ω D F) = 0 then 0 else ⊤
  else (edgeWeightedRayleigh G B ω D ν μ F : EReal)

lemma edgeWeightedRayleighEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    edgeWeightedRayleighEReal G B ω D ν μ F =
      if weightedArcNormSq G D μ F = 0 then
        if weightedNodeNormSq B ν (edgeDiv G B ω D F) = 0 then 0 else ⊤
      else (edgeWeightedRayleigh G B ω D ν μ F : EReal) := by rfl

/-- Simultaneous spectral decomposition of the degenerate `(ν, μ)` edge pencil on
`edgeWellDefinedSubspace G B ω D ν μ`. -/
theorem exists_edge_simultaneous_spectral_basis [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {μ : G.edgeSet → ℝ}
    (hμ : IsNonnegEdgeMeasure G μ) :
    ∃ (r : ℕ) (_ : r ≤ Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ))
      (F : Fin r → (OrientedEdge D → ℝ))
      (E_inf : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r) →
        (OrientedEdge D → ℝ)),
      (∀ i : Fin r, F i ∈ edgeWellDefinedSubspace G B ω D ν μ ∧
        edgeResolventEigenvalue G B ω D ν μ i.1 < 1 ∧
        IsEdgeWeightedEigenpair G B ω D ν μ (edgeWeightedEigenvalue G B ω D ν μ i.1) (F i) ∧
        0 ≤ edgeWeightedEigenvalue G B ω D ν μ i.1) ∧
      Monotone (fun i : Fin r ↦ edgeWeightedEigenvalue G B ω D ν μ i.1) ∧
      (∀ i j : Fin r, weightedArcBilin G D μ (F i) (F j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin r, edgeGradBilin G B ω D ν (F i) (F j) =
        if i = j then edgeWeightedEigenvalue G B ω D ν μ i.1 else 0) ∧
      (∀ j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
        E_inf j ∈ edgeWellDefinedSubspace G B ω D ν μ ∧
        edgeResolventEigenvalue G B ω D ν μ (r + j.1) = 1 ∧
        edgeWeightedEigenvalueEReal G B ω D ν μ (r + j.1) = ⊤ ∧
        (∀ H : OrientedEdge D → ℝ, weightedArcBilin G D μ (E_inf j) H = 0)) ∧
      (∀ j₁ j₂ : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
        edgeGradBilin G B ω D ν (E_inf j₁) (E_inf j₂) = if j₁ = j₂ then 1 else 0) ∧
      (∀ (i : Fin r) (j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r)),
        edgeGradBilin G B ω D ν (F i) (E_inf j) = 0) ∧
      (∀ X ∈ edgeWellDefinedSubspace G B ω D ν μ,
        X = ∑ i : Fin r, (weightedArcBilin G D μ (F i) X) • F i +
          ∑ j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
            (edgeGradBilin G B ω D ν (E_inf j) X) • E_inf j) ∧
      (∀ eta : ℝ, edgeWeightedMultiplicity G B ω D ν μ eta =
        (Finset.univ.filter fun i : Fin r ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 = eta).card +
          Module.finrank ℝ (edgeDegenerateKer G B ω D ν μ)) := by
  classical
  set W := edgeWellDefinedSubspace G B ω D ν μ; set N := Module.finrank ℝ W
  obtain ⟨v, σ, hv_mem, hσ_mono, hσ_b, hv_tot, hv_grad, hspan, hres⟩ :=
    exists_abstract_pencil_spectral_decomp W (edgeGradBilin G B ω D ν)
      (edgePencilTotalBilin G B ω D ν μ) (edgeGradBilin_isSymm G B ω D ν)
      (edgePencilTotalBilin_isSymm G B ω D ν μ) (edgePencilTotalBilin_isPosDefOn G B ω hD hν hμ)
      (edgeGradBilin_nonneg G B ω D hν) fun X ↦ by
        simp only [edgePencilTotalBilin_def]; linarith [weightedArcBilin_nonneg D hμ X]
  have hv_arc : ∀ i j, weightedArcBilin G D μ (v i) (v j) = if i = j then 1 - σ i else 0 :=
    fun i j ↦ by
      have ht := hv_tot i j; simp only [edgePencilTotalBilin_def] at ht
      rw [hv_grad i j] at ht; split_ifs at ht ⊢ <;> linarith
  let S := Finset.univ.filter fun i : Fin N ↦ σ i < 1; let r := S.card
  have hr : r ≤ N := (Finset.card_filter_le _ _).trans (by simp)
  have hcard_lt : ∀ m ≤ N, (Finset.univ.filter fun i : Fin N ↦ i.1 < m).card = m := fun m hm ↦ by
    have hbij : ((Finset.univ.filter fun i : Fin N ↦ i.1 < m).image Fin.val) = Finset.range m := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, ha⟩ ↦ ha ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  have hS_iff : ∀ i : Fin N, σ i < 1 ↔ i.1 < r := fun i ↦
    ⟨fun hi ↦ by
      have hle := Finset.card_le_card (s := Finset.univ.filter fun m : Fin N ↦ m.1 < i.1 + 1)
        (t := S) fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hσ_mono (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hm).2; omega))).trans_lt hi⟩
      rw [hcard_lt (i.1 + 1) (by omega)] at hle; omega,
    fun hi ↦ by
      by_contra hge; push Not at hge
      have hle := Finset.card_le_card (s := S) (t := Finset.univ.filter fun m : Fin N ↦ m.1 < i.1)
        fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hmi; push Not at hmi; linarith [hσ_mono hmi, (Finset.mem_filter.mp hm).2]⟩
      rw [hcard_lt i.1 i.2.le] at hle; omega⟩
  let idxF (i : Fin r) : Fin N := ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  let idxI (j : Fin (N - r)) : Fin N := ⟨r + j.1, by omega⟩
  have hσ_lt : ∀ i : Fin r, σ (idxF i) < 1 := fun i ↦ (hS_iff (idxF i)).mpr i.2
  have hσ_eq1 : ∀ j : Fin (N - r), σ (idxI j) = 1 := fun j ↦ le_antisymm (hσ_b _).2
    (not_lt.mp fun h ↦ by have := (hS_iff (idxI j)).mp h; simp [idxI] at this)
  let F : Fin r → (OrientedEdge D → ℝ) := fun i ↦ (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) • v (idxF i)
  let E_inf : Fin (N - r) → (OrientedEdge D → ℝ) := fun j ↦ v (idxI j)
  have hpow_half : ∀ i : Fin r,
      (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) * (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) =
        (1 - σ (idxF i))⁻¹ := fun i ↦ by
    rw [← Real.rpow_add (sub_pos.mpr (hσ_lt i))]; norm_num; exact Real.rpow_neg_one _
  have hF_arc : ∀ i j : Fin r, weightedArcBilin G D μ (F i) (F j) = if i = j then 1 else 0 :=
    fun i j ↦ by
      simp only [F, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_arc, Fin.ext_iff, idxF]
      split_ifs with hij
      · obtain rfl : i = j := Fin.ext hij
        linear_combination (1 - σ (idxF i)) * hpow_half i +
          mul_inv_cancel₀ (sub_pos.mpr (hσ_lt i)).ne'
      · simp
  have hF_grad : ∀ i j : Fin r, edgeGradBilin G B ω D ν (F i) (F j) =
      if i = j then edgeWeightedEigenvalue G B ω D ν μ i.1 else 0 := fun i j ↦ by
    simp only [F, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_grad, Fin.ext_iff, idxF]
    split_ifs with hij
    · obtain rfl : i = j := Fin.ext hij
      rw [edgeWeightedEigenvalue_def, edgeResolventEigenvalue_def,
        hres i.1 (lt_of_lt_of_le i.2 hr), div_eq_mul_inv (σ (idxF i))]
      linear_combination σ (idxF i) * hpow_half i
    · simp
  have hE_arc : ∀ (j : Fin (N - r)) (Y : OrientedEdge D → ℝ),
      weightedArcBilin G D μ (E_inf j) Y = 0 := fun j Y ↦
    (weightedArcBilin_eq_sum hD μ (E_inf j) Y).trans (Finset.sum_eq_zero fun e _ ↦ by
      rw [mul_eq_zero_of_weightedArcNormSq_eq_zero hD hμ
        ((weightedArcBilin_self G D μ (E_inf j)).symm.trans (by simp [E_inf, hv_arc, hσ_eq1 j])) e,
        zero_mul])
  have hFE_grad : ∀ (i : Fin r) (j : Fin (N - r)),
      edgeGradBilin G B ω D ν (F i) (E_inf j) = 0 := fun i j ↦ by
    have ht : edgePencilTotalBilin G B ω D ν μ (F i) (E_inf j) = 0 := by
      simp only [F, E_inf, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_tot, Fin.ext_iff,
        idxF, idxI]; simp [show i.1 ≠ r + j.1 by omega]
    have hn := (weightedArcBilin_isSymm G D μ).eq (F i) (E_inf j); rw [hE_arc] at hn
    simp only [edgePencilTotalBilin_def, hn, add_zero] at ht; exact ht
  have hF_mem : ∀ i : Fin r, F i ∈ W := fun i ↦ W.smul_mem _ (hv_mem _)
  have hF_eig : ∀ i : Fin r,
      IsEdgeWeightedEigenpair G B ω D ν μ (edgeWeightedEigenvalue G B ω D ν μ i.1) (F i) := by
    intro i; rw [isEdgeWeightedEigenpair_iff_of_isOrientationOf hD]
    refine ⟨fun h0 ↦ by have := hF_arc i i; simp [h0] at this, fun e ↦ ?_⟩
    have hdiff : ∀ H : OrientedEdge D → ℝ, H ⬝ᵥ (edgeWeightedOperator G B ω D ν (F i) -
        fun e' ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 * μ (arcEquivEdgeSet hD e') * F i e') =
        0 := fun H ↦ by
      let pH := edgeProjWellDefined G B ω D ν μ H
      have h1 : H ⬝ᵥ edgeWeightedOperator G B ω D ν (F i) =
          pH ⬝ᵥ edgeWeightedOperator G B ω D ν (F i) := by
        rw [← edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
          ← edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
          (edgeGradBilin_isSymm G B ω D ν).eq H (F i),
          (edgeGradBilin_isSymm G B ω D ν).eq pH (F i),
          ← edgeGradBilin_edgeProjWellDefined G B ω D ν μ (F i) H,
          edgeProjWellDefined_eq_self_of_mem G B ω D ν μ (hF_mem i)]
      have h2 : H ⬝ᵥ (fun e' ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 *
            μ (arcEquivEdgeSet hD e') * F i e') =
          pH ⬝ᵥ (fun e' ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 *
            μ (arcEquivEdgeSet hD e') * F i e') := by
        rw [dotProduct_mul_arcWeight_eq hD, dotProduct_mul_arcWeight_eq hD,
          (weightedArcBilin_isSymm G D μ).eq, (weightedArcBilin_isSymm G D μ).eq pH,
          ← weightedArcBilin_edgeProjWellDefined B ω hD ν μ (F i) H,
          edgeProjWellDefined_eq_self_of_mem G B ω D ν μ (hF_mem i)]
      rw [dotProduct_sub, h1, h2, ← edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
        (edgeGradBilin_isSymm G B ω D ν).eq pH (F i)]
      nth_rw 1 [hspan pH (edgeProjWellDefined_mem G B ω D ν μ H)]
      nth_rw 2 [hspan pH (edgeProjWellDefined_mem G B ω D ν μ H)]
      simp only [map_sum, map_smul, smul_eq_mul, sum_dotProduct, smul_dotProduct]
      have hpair : ∀ m : Fin N, edgeGradBilin G B ω D ν (F i) (v m) =
          edgeWeightedEigenvalue G B ω D ν μ i.1 * weightedArcBilin G D μ (F i) (v m) := fun m ↦ by
        by_cases hmr : m.1 < r
        · have hvm : v m = (1 - σ (idxF ⟨m.1, hmr⟩)) ^ (1 / 2 : ℝ) • F ⟨m.1, hmr⟩ := by
            simp only [F, idxF, smul_smul, ← Real.rpow_add (sub_pos.mpr (hσ_lt ⟨m.1, hmr⟩))]
            norm_num
          rw [hvm, map_smul (edgeGradBilin G B ω D ν (F i)),
            map_smul (weightedArcBilin G D μ (F i)), smul_eq_mul, smul_eq_mul,
            hF_grad, hF_arc]; split_ifs <;> ring
        · have hvm : v m = E_inf ⟨m.1 - r, by omega⟩ := by
            simp [E_inf, idxI, Nat.add_sub_of_le (not_lt.mp hmr)]
          rw [hvm, hFE_grad, (weightedArcBilin_isSymm G D μ).eq, hE_arc, mul_zero]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [hpair m, dotProduct_mul_arcWeight_eq hD, (weightedArcBilin_isSymm G D μ).eq]
    have h0 := hdiff (Pi.single e 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0; exact sub_eq_zero.mp h0
  have hexp_W : ∀ X ∈ W, X = ∑ i : Fin r, (weightedArcBilin G D μ (F i) X) • F i +
      ∑ j : Fin (N - r), (edgeGradBilin G B ω D ν (E_inf j) X) • E_inf j := by
    intro X hX
    let eSum : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    nth_rw 1 [hspan X hX]
    rw [← Equiv.sum_comp eSum (fun k ↦ (edgePencilTotalBilin G B ω D ν μ (v k) X) • v k),
      Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show eSum (Sum.inl i) = idxF i by ext; simp [eSum, idxF]]
      simp only [F, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
      have htot_v : edgePencilTotalBilin G B ω D ν μ (v (idxF i)) X =
          (1 / (1 - σ (idxF i))) * weightedArcBilin G D μ (v (idxF i)) X := by
        rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_iff (sub_pos.mpr (hσ_lt i)).ne']
        nth_rw 1 [hspan X hX]; rw [map_sum]
        simp only [map_smul, smul_eq_mul, hv_arc, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [htot_v, mul_comm ((1 - σ (idxF i)) ^ _), mul_assoc (weightedArcBilin G D μ _ X),
        ← Real.rpow_add (sub_pos.mpr (hσ_lt i))]; norm_num; rw [Real.rpow_neg_one, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show eSum (Sum.inr j) = idxI j by ext; simp [eSum, idxI]]
      change (edgeGradBilin G B ω D ν (v (idxI j)) X +
        weightedArcBilin G D μ (E_inf j) X) • v (idxI j) = _
      rw [hE_arc j X, add_zero]
  have hres_i : ∀ i : Fin r, edgeResolventEigenvalue G B ω D ν μ i.1 = σ (idxF i) :=
    fun i ↦ hres i.1 (lt_of_lt_of_le i.2 hr)
  refine ⟨r, hr, F, E_inf, fun i ↦ ⟨hF_mem i, (hres_i i).trans_lt (hσ_lt i), hF_eig i, by
      rw [edgeWeightedEigenvalue_def, hres_i i]
      exact div_nonneg (hσ_b _).1 (sub_nonneg.mpr (hσ_lt i).le)⟩, fun i j hij ↦ by
      dsimp only
      rw [edgeWeightedEigenvalue_def, edgeWeightedEigenvalue_def, hres_i i, hres_i j,
        div_le_div_iff₀ (sub_pos.mpr (hσ_lt i)) (sub_pos.mpr (hσ_lt j))]
      nlinarith [hσ_mono (show idxF i ≤ idxF j from hij), (hσ_b (idxF i)).1],
    hF_arc, hF_grad, fun j ↦ by
      have hrj : r + j.1 < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) := by
        dsimp [N, W] at *; omega
      have hres1 : edgeResolventEigenvalue G B ω D ν μ (r + j.1) = 1 :=
        (hres _ hrj).trans (hσ_eq1 j)
      refine ⟨hv_mem _, hres1, ?_, hE_arc j⟩
      simp [edgeWeightedEigenvalueEReal_def, hrj, hres1],
    fun j₁ j₂ ↦ by simp [E_inf, hv_grad, hσ_eq1 j₁, idxI, Fin.ext_iff],
    hFE_grad, hexp_W, fun eta ↦ ?_⟩
  let E_eta := edgeWeightedEigenspace G B ω D ν μ eta; let W_eta := E_eta ⊓ W
  let K := edgeDegenerateKer G B ω D ν μ
  have hK_le : K ≤ E_eta := fun Z hZ e ↦ by
    rw [((mem_edgeDegenerateKer_iff G B ω D ν μ Z).mp hZ).1 e]; split_ifs with h
    · rw [mul_assoc, ((mem_edgeDegenerateKer_iff G B ω D ν μ Z).mp hZ).2 e h, mul_zero]
    · rfl
  have hdisj : Disjoint W_eta K := Submodule.disjoint_def.mpr fun Z hzw hzk ↦ by
    ext e; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      mul_self_nonneg (Z e')).mp (hzw.2 Z hzk) e (Finset.mem_univ e))
  have hsup : W_eta ⊔ K = E_eta := le_antisymm (sup_le inf_le_left hK_le) fun H hH ↦ by
    have hsub := sub_edgeProjWellDefined_mem_edgeDegenerateKer G B ω D ν μ H
    exact add_sub_cancel (edgeProjWellDefined G B ω D ν μ H) H ▸ Submodule.add_mem_sup
      ⟨sub_sub_cancel H (edgeProjWellDefined G B ω D ν μ H) ▸ E_eta.sub_mem hH (hK_le hsub),
        edgeProjWellDefined_mem G B ω D ν μ H⟩ hsub
  have hfin_eq : Module.finrank ℝ E_eta = Module.finrank ℝ W_eta + Module.finrank ℝ K := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W_eta K
    rwa [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hmod
  let I_eta := Finset.univ.filter fun i : Fin r ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 = eta
  have hspan_eta : W_eta = Submodule.span ℝ (F '' (I_eta : Set (Fin r))) := by
    refine le_antisymm (fun X hX ↦ ?_) (Submodule.span_le.mpr ?_)
    · rcases hX with ⟨hX_eig, hX_W⟩; rw [hexp_W X hX_W]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
        (Submodule.sum_mem _ fun j _ ↦ ?_)
      · by_cases hi : i ∈ I_eta
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
        · have hX_eig' : ∀ e, edgeWeightedOperator G B ω D ν X e =
              eta * μ (arcEquivEdgeSet hD e) * X e := fun e ↦ by
            simpa [arcEquivEdgeSet_apply, hD.adj_of_adj e.2] using hX_eig e
          have h1 : edgeGradBilin G B ω D ν (F i) X = eta * weightedArcBilin G D μ (F i) X := by
            rw [edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
              show edgeWeightedOperator G B ω D ν X =
                fun e ↦ eta * μ (arcEquivEdgeSet hD e) * X e from funext hX_eig',
              dotProduct_mul_arcWeight_eq hD]
          have h2 : edgeGradBilin G B ω D ν (F i) X =
              edgeWeightedEigenvalue G B ω D ν μ i.1 * weightedArcBilin G D μ (F i) X := by
            rw [(edgeGradBilin_isSymm G B ω D ν).eq,
              edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
              show edgeWeightedOperator G B ω D ν (F i) =
                fun e ↦ edgeWeightedEigenvalue G B ω D ν μ i.1 * μ (arcEquivEdgeSet hD e) * F i e
                from funext ((isEdgeWeightedEigenpair_iff_of_isOrientationOf hD _ _ _ _).mp
                  (hF_eig i)).2,
              dotProduct_mul_arcWeight_eq hD, (weightedArcBilin_isSymm G D μ).eq]
          have hfb0 : weightedArcBilin G D μ (F i) X = 0 :=
            (mul_eq_zero.mp (by linarith)).resolve_left
              (sub_ne_zero.mpr fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
          rw [hfb0, zero_smul]; exact Submodule.zero_mem _
      · have hX_eig' : ∀ e, edgeWeightedOperator G B ω D ν X e =
            eta * μ (arcEquivEdgeSet hD e) * X e := fun e ↦ by
          simpa [arcEquivEdgeSet_apply, hD.adj_of_adj e.2] using hX_eig e
        have h1 : edgeGradBilin G B ω D ν (E_inf j) X = 0 := by
          rw [edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
            show edgeWeightedOperator G B ω D ν X =
              fun e ↦ eta * μ (arcEquivEdgeSet hD e) * X e from funext hX_eig',
            dotProduct_mul_arcWeight_eq hD, hE_arc j X, mul_zero]
        rw [h1, zero_smul]; exact Submodule.zero_mem _
    · intro Y hY; rcases hY with ⟨i, hi, rfl⟩
      exact ⟨((hF_eig i).eq · |>.trans (by rw [(Finset.mem_filter.mp hi).2])), hF_mem i⟩
  have hli : LinearIndependent ℝ (fun i : I_eta ↦ F i.1) :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedArcBilin G D μ)
      fun a b ↦ by rw [hF_arc a.1 b.1]; congr 1; exact propext Subtype.ext_iff.symm
  rw [edgeWeightedMultiplicity_def, hfin_eq, hspan_eta,
    show F '' (I_eta : Set (Fin r)) = Set.range (fun i : I_eta ↦ F i.1) by ext; simp,
    finrank_span_eq_card hli, Fintype.card_coe]

/-- Any `F ∈ ker(∇ᵀ)` lies in `edgeWeightedEigenspace ... 0` (`Main.tex:1804`). -/
lemma edgeDiv_ker_le_edgeWeightedEigenspace_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    {F : OrientedEdge D → ℝ | edgeDiv G B ω D F = 0} ⊆
      (edgeWeightedEigenspace G B ω D ν μ 0 : Set (OrientedEdge D → ℝ)) := by
  intro F hF e; rw [edgeWeightedOperator_def, hF]
  simp only [Pi.zero_apply, mul_zero, zero_mul]
  rw [orientedIncidence_def]
  split_ifs
  · simp [show (fun u : InternalNode B ↦ (0 : ℝ)) = 0 from rfl]
  · simp

/-- When `ν ≥ 0` and `μ > 0`, `edgeDegenerateKer = ⊥`, and every positive generalized edge
eigenvalue has index `k ≥ dim ker(∇ᵀ)` (`Main.tex:1804`). -/
theorem edgeWeightedEigenvalue_eq_zero_of_lt_finrank_ker_edgeDiv [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    {μ : G.edgeSet → ℝ} (hμ : IsPosEdgeMeasure G μ) :
    let K_div : Submodule ℝ (OrientedEdge D → ℝ) :=
      { carrier := {F | edgeDiv G B ω D F = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change edgeDiv G B ω D (a + b) = 0; rw [edgeDiv_add, ha, hb, add_zero]
        zero_mem' := by change edgeDiv G B ω D 0 = 0; exact edgeDiv_zero G B ω D
        smul_mem' := fun c {a} ha ↦ by
          change edgeDiv G B ω D (c • a) = 0; rw [edgeDiv_smul, ha, smul_zero] }
    edgeDegenerateKer G B ω D ν μ = ⊥ ∧
    ∀ {k : ℕ}, k < Module.finrank ℝ K_div →
      edgeResolventEigenvalue G B ω D ν μ k < 1 ∧
      edgeWeightedEigenvalue G B ω D ν μ k = 0 := by
  classical
  intro K_div
  have hker : edgeDegenerateKer G B ω D ν μ = ⊥ := (Submodule.eq_bot_iff _).mpr fun F hF ↦ by
    ext e
    have hμe := ((isPosEdgeMeasure_iff G μ).mp hμ ⟨s(e.1.1, e.1.2),
      G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩).ne'
    exact (mul_eq_zero.mp (((mem_edgeDegenerateKer_iff G B ω D ν μ F).mp hF).2 e
      (hD.adj_of_adj e.2))).resolve_left hμe
  have hW : edgeWellDefinedSubspace G B ω D ν μ = ⊤ :=
    Submodule.eq_top_iff'.mpr fun _ ↦ (mem_edgeWellDefinedSubspace_iff ..).mpr fun Z hZ ↦ by
      rw [show Z = 0 from (Submodule.mem_bot ℝ).mp (hker ▸ hZ), dotProduct_zero]
  refine ⟨hker, fun {k} hk ↦ ?_⟩
  obtain ⟨W, hWK, hFinW, hDimW⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq hk
  have hpos := edgePencilTotalBilin_isPosDefOn G B ω hD hν hμ.isNonnegEdgeMeasure
  rw [hW] at hpos
  have hsup0 : (edgeGradBilin G B ω D ν).subspaceRayleighSup
      (edgePencilTotalBilin G B ω D ν μ) W = 0 := by
    have hset : (edgeGradBilin G B ω D ν).subspaceRayleighSet
        (edgePencilTotalBilin G B ω D ν μ) W = {0} := by
      ext r; simp only [LinearMap.BilinForm.mem_subspaceRayleighSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨F, hFW, _, rfl⟩
        have hd : edgeDiv G B ω D F = 0 := hWK hFW
        simp [LinearMap.BilinForm.rayleighQuotient_def, edgeGradBilin_def, hd]
      · obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
          (by omega : 0 < Module.finrank ℝ W)
        have hd : edgeDiv G B ω D u = 0 := hWK huW
        refine ⟨u, huW, hune, ?_⟩
        rw [hr, LinearMap.BilinForm.rayleighQuotient_def, edgeGradBilin_def, hd]
        simp
    rw [LinearMap.BilinForm.subspaceRayleighSup_def, hset, csSup_singleton]
  have hbdd : BddBelow ((edgeGradBilin G B ω D ν).courantFischerSet
      (edgePencilTotalBilin G B ω D ν μ) ⊤ k) := by
    refine ⟨0, ?_⟩; rintro _ ⟨W', ⟨_, hFinW', hDimW'⟩, rfl⟩
    obtain ⟨u, huW', hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ W')
    have hbd := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _
      (edgeGradBilin G B ω D ν) (edgePencilTotalBilin G B ω D ν μ) W' hFinW'
      (hpos.mono le_top)
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    refine le_trans ?_ (le_csSup hbd ⟨u, ⟨huW', hune⟩, rfl⟩)
    exact div_nonneg (edgeGradBilin_nonneg G B ω D hν u) (hpos u Submodule.mem_top hune).le
  have hres_le : edgeResolventEigenvalue G B ω D ν μ k ≤ 0 := by
    rw [edgeResolventEigenvalue_def, hW]
    exact (csInf_le hbdd ⟨W, ⟨le_top, hFinW, hDimW⟩, rfl⟩).trans_eq hsup0
  have hres_0 : edgeResolventEigenvalue G B ω D ν μ k = 0 := by
    refine le_antisymm hres_le ?_
    rw [edgeResolventEigenvalue_def, hW]; refine le_csInf ⟨_, ⟨W, ⟨le_top, hFinW, hDimW⟩, rfl⟩⟩ ?_
    rintro _ ⟨W', ⟨_, hFinW', hDimW'⟩, rfl⟩
    obtain ⟨u, huW', hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ W')
    have hbd := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _
      (edgeGradBilin G B ω D ν) (edgePencilTotalBilin G B ω D ν μ) W' hFinW' (hpos.mono le_top)
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    exact le_trans (div_nonneg (edgeGradBilin_nonneg G B ω D hν u)
      (hpos u Submodule.mem_top hune).le) (le_csSup hbd ⟨u, ⟨huW', hune⟩, rfl⟩)
  exact ⟨hres_0.symm ▸ zero_lt_one, by simp [edgeWeightedEigenvalue_def, hres_0]⟩

lemma finrank_arcs [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Module.finrank ℝ (OrientedEdge D → ℝ) = Fintype.card (OrientedEdge D) := by
  rw [Module.finrank_pi_fintype]; simp

lemma edgeWellDefinedSubspace_eq_top [Fintype V] {G : SimpleGraph V}
    (B : Set V) (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ}
    (hker : edgeDegenerateKer G B ω D ν μ = ⊥) :
    edgeWellDefinedSubspace G B ω D ν μ = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ ↦ (mem_edgeWellDefinedSubspace_iff ..).mpr fun Z hZ ↦ by
    rw [show Z = 0 from (Submodule.mem_bot ℝ).mp (hker ▸ hZ), dotProduct_zero]

lemma edge_ker_bot_of_posDef [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ}
    (hpos : (edgePencilTotalBilin G B ω D ν μ).IsPosDefOn ⊤) :
    edgeDegenerateKer G B ω D ν μ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro Z hZ; by_contra hne
  have hlt := hpos Z Submodule.mem_top hne
  have hZd := (mem_edgeDegenerateKer_iff G B ω D ν μ Z).mp hZ
  have h1 : edgeGradBilin G B ω D ν Z Z = 0 := by
    rw [edgeGradBilin_eq_dotProduct_edgeWeightedOperator, dotProduct]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [hZd.1 e, mul_zero]
  have h2 : weightedArcBilin G D μ Z Z = 0 := by
    rw [weightedArcBilin_self, weightedArcNormSq_def]
    exact Finset.sum_eq_zero fun e _ ↦ by
      split_ifs with h
      · linear_combination Z e * hZd.2 e h
      · rfl
  rw [edgePencilTotalBilin_def, h1, h2, add_zero] at hlt; exact hlt.false

lemma edge_lt_r_of_res_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
    {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} (hker : edgeDegenerateKer G B ω D ν μ = ⊥)
    {k r : ℕ} (hk : k < Fintype.card (OrientedEdge D))
    (he : ∀ j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
      edgeResolventEigenvalue G B ω D ν μ (r + j.1) = 1)
    (hres : edgeResolventEigenvalue G B ω D ν μ k < 1) : k < r := by
  by_contra hge; push Not at hge
  have hfin : Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) =
      Fintype.card (OrientedEdge D) := by
    rw [edgeWellDefinedSubspace_eq_top B ω hker, finrank_top, finrank_arcs]
  have heq := he ⟨k - r, by omega⟩; rw [Nat.add_sub_of_le hge] at heq; linarith

lemma edge_eig_eq_of_ereal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
    {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} (hker : edgeDegenerateKer G B ω D ν μ = ⊥)
    {k : ℕ} (hk : k < Fintype.card (OrientedEdge D)) {eta : ℝ}
    (heq : edgeWeightedEigenvalueEReal G B ω D ν μ k = (eta : EReal)) :
    edgeWeightedEigenvalue G B ω D ν μ k = eta := by
  have hk' : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) := by
    rwa [edgeWellDefinedSubspace_eq_top B ω hker, finrank_top, finrank_arcs]
  rw [edgeWeightedEigenvalueEReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hk' h] at heq
  split_ifs at heq
  · exact EReal.coe_injective heq
  · exact absurd heq (EReal.top_ne_coe eta)

end EdgePencil

/-! ### 2. Edge Spectral Energy Functional, Courant–Fischer, and Continuity -/

section EdgeEnergyAndContinuity
variable {V : Type*}

/-- Edge spectral energy functional `\mathcal{E}^E_k(ν, μ) = η_k⁻¹ + M_{V,q}(ν) - M_{E,q}(μ)`
(`Main.tex:1798-1809`, `\eqref{edge_energy_functions}`) using the Courant–Fischer generalized
edge eigenvalue `edgeWeightedEigenvalue G B ω D ν μ k`. -/
noncomputable def edgeSpectralEnergy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (q : ℝ) (k : ℕ) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) : ℝ :=
  (edgeWeightedEigenvalue G B ω D ν μ k)⁻¹ + nodeMass B q ν - edgeMass G q μ

lemma edgeSpectralEnergy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (q : ℝ) (k : ℕ) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    edgeSpectralEnergy G B ω D q k ν μ =
      (edgeWeightedEigenvalue G B ω D ν μ k)⁻¹ + nodeMass B q ν - edgeMass G q μ := by rfl

/-- Extended-real edge spectral energy functional taking `⊤` when `η_k = 0` and
`nodeMass B q ν - edgeMass G q μ` when `η_k = ⊤`. -/
noncomputable def edgeSpectralEnergyEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (q : ℝ) (k : ℕ) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) : EReal := by
  classical exact if edgeWeightedEigenvalueEReal G B ω D ν μ k = 0 then ⊤
    else if edgeWeightedEigenvalueEReal G B ω D ν μ k = ⊤ then
      ((nodeMass B q ν - edgeMass G q μ : ℝ) : EReal)
    else (edgeSpectralEnergy G B ω D q k ν μ : EReal)

lemma edgeSpectralEnergyEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
    (q : ℝ) (k : ℕ) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) :
    edgeSpectralEnergyEReal G B ω D q k ν μ = by
      classical exact if edgeWeightedEigenvalueEReal G B ω D ν μ k = 0 then ⊤
        else if edgeWeightedEigenvalueEReal G B ω D ν μ k = ⊤ then
          ((nodeMass B q ν - edgeMass G q μ : ℝ) : EReal)
        else (edgeSpectralEnergy G B ω D q k ν μ : EReal) := by rfl

private lemma edge_bilin_sum {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : LinearMap.BilinForm ℝ X) (hL : L.IsSymm) {n : ℕ} (v : Fin n → X) (a b : Fin n → ℝ) :
    L (∑ i : Fin n, a i • v i) (∑ j : Fin n, b j • v j) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j * L (v i) (v j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hL.eq (v j) (v i)]; ring

private lemma edge_basis_quad_forms [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} {r : ℕ}
    {F : Fin r → (OrientedEdge D → ℝ)}
    {E_inf : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r) →
      (OrientedEdge D → ℝ)}
    (hF_arc : ∀ i j : Fin r, weightedArcBilin G D μ (F i) (F j) = if i = j then 1 else 0)
    (hF_grad : ∀ i j : Fin r, edgeGradBilin G B ω D ν (F i) (F j) =
      if i = j then edgeWeightedEigenvalue G B ω D ν μ i.1 else 0)
    (hE_arc : ∀ j Y, weightedArcBilin G D μ (E_inf j) Y = 0)
    (hE_grad : ∀ j₁ j₂, edgeGradBilin G B ω D ν (E_inf j₁) (E_inf j₂) = if j₁ = j₂ then 1 else 0)
    (hFE_grad : ∀ i j, edgeGradBilin G B ω D ν (F i) (E_inf j) = 0)
    {X : OrientedEdge D → ℝ}
    (hX : X = ∑ i : Fin r, (weightedArcBilin G D μ (F i) X) • F i +
      ∑ j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
        (edgeGradBilin G B ω D ν (E_inf j) X) • E_inf j) :
    weightedArcNormSq G D μ X = ∑ i : Fin r, (weightedArcBilin G D μ (F i) X) ^ 2 ∧
    weightedNodeNormSq B ν (edgeDiv G B ω D X) =
      ∑ i : Fin r, (weightedArcBilin G D μ (F i) X) ^ 2 *
        edgeWeightedEigenvalue G B ω D ν μ i.1 +
      ∑ j : Fin (Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r),
        (edgeGradBilin G B ω D ν (E_inf j) X) ^ 2 := by
  have hE_arc' : ∀ j Y, weightedArcBilin G D μ Y (E_inf j) = 0 :=
    fun j Y ↦ (weightedArcBilin_isSymm G D μ).eq Y (E_inf j) ▸ hE_arc j Y
  have hFE_grad' : ∀ j i, edgeGradBilin G B ω D ν (E_inf j) (F i) = 0 :=
    fun j i ↦ (edgeGradBilin_isSymm G B ω D ν).eq (E_inf j) (F i) ▸ hFE_grad i j
  refine ⟨?_, ?_⟩
  · rw [← weightedArcBilin_self]; conv_lhs => rw [hX]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hF_arc, hE_arc, hE_arc']; simp [mul_ite, sq]
  · rw [← edgeGradBilin_self]; conv_lhs => rw [hX]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hF_grad, hE_grad, hFE_grad, hFE_grad']
    simp [mul_ite, sq, mul_assoc]

/-- Extended-real Courant–Fischer min-max formula for `edgeWeightedEigenvalueEReal`. -/
theorem edgeWeightedEigenvalueEReal_eq_courantFischer [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {μ : G.edgeSet → ℝ}
    (hμ : IsNonnegEdgeMeasure G μ) {k : ℕ}
    (hk : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ)) :
    edgeWeightedEigenvalueEReal G B ω D ν μ k =
      sInf ((fun W : Submodule ℝ (OrientedEdge D → ℝ) ↦ sSup
        (edgeWeightedRayleighEReal G B ω D ν μ '' {F : OrientedEdge D → ℝ | F ∈ W ∧ F ≠ 0})) ''
        {W : Submodule ℝ (OrientedEdge D → ℝ) |
          W ≤ edgeWellDefinedSubspace G B ω D ν μ ∧ Module.Finite ℝ W ∧
          Module.finrank ℝ W = k + 1}) := by
  classical
  set W₀ := edgeWellDefinedSubspace G B ω D ν μ; set N := Module.finrank ℝ W₀
  obtain ⟨r, hr, F, E_inf, hF_spec, hF_mono, hF_arc, hF_grad, hE_spec, hE_grad, hFE_grad,
    hdecomp, _⟩ := exists_edge_simultaneous_spectral_basis G B ω hD hν hμ
  have hray_ereal : ∀ X ∈ W₀, X ≠ 0 →
      (weightedArcNormSq G D μ X = 0 ∧ edgeWeightedRayleighEReal G B ω D ν μ X = ⊤) ∨
      (0 < weightedArcNormSq G D μ X ∧
        edgeWeightedRayleighEReal G B ω D ν μ X = (edgeWeightedRayleigh G B ω D ν μ X : EReal)) :=
    fun X hX hXne ↦ by
      by_cases hna : weightedArcNormSq G D μ X = 0
      · have htot := edgePencilTotalBilin_isPosDefOn G B ω hD hν hμ X hX hXne
        simp only [edgePencilTotalBilin_def, edgeGradBilin_self, weightedArcBilin_self, hna,
          add_zero] at htot
        exact Or.inl ⟨hna, by simp [edgeWeightedRayleighEReal_def, hna, htot.ne']⟩
      · exact Or.inr ⟨lt_of_le_of_ne (weightedArcNormSq_nonneg D hμ X) (Ne.symm hna),
          by simp [edgeWeightedRayleighEReal_def, hna]⟩
  have hquad_exp := fun X hX ↦ edge_basis_quad_forms G B hF_arc hF_grad
    (fun j Y ↦ (hE_spec j).2.2.2 Y) hE_grad hFE_grad (hdecomp X hX)
  by_cases hkr : k < r
  · rw [edgeWeightedEigenvalueEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hF_spec ⟨k, hkr⟩).2.1 h)]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_; rintro _ ⟨W, ⟨hWW₀, _, hDimW⟩, rfl⟩
      obtain ⟨v, hvW, hvne, hv_orth⟩ :=
        LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank (weightedArcBilin G D μ)
          (by omega : k < Module.finrank ℝ W) (fun i : Fin k ↦ F ⟨i.1, by omega⟩)
      refine le_trans ?_ (le_sSup ⟨v, ⟨hvW, hvne⟩, rfl⟩)
      rcases hray_ereal v (hWW₀ hvW) hvne with ⟨_, htop⟩ | ⟨hpos_n, heq_r⟩
      · rw [htop]; exact le_top
      · rw [heq_r]; norm_cast; rw [edgeWeightedRayleigh_def, le_div_iff₀ hpos_n]
        obtain ⟨hn_exp, hg_exp⟩ := hquad_exp v (hWW₀ hvW); rw [hn_exp, hg_exp, Finset.mul_sum]
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hik : i.1 < k
        · simp [hv_orth ⟨i.1, hik⟩]
        · nlinarith [hF_mono (show (⟨k, hkr⟩ : Fin r) ≤ i by simp [Fin.le_def]; omega),
            sq_nonneg (weightedArcBilin G D μ (F i) v)]
    · let FSub : Fin (k + 1) → (OrientedEdge D → ℝ) := fun i ↦ F ⟨i.1, by omega⟩
      have hli : LinearIndependent ℝ FSub :=
        LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedArcBilin G D μ)
          fun a b ↦ by simpa [FSub, Fin.ext_iff] using hF_arc ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
      refine sInf_le_of_le ⟨Submodule.span ℝ (Set.range FSub),
        ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hF_spec _).1),
          Module.Finite.span_of_finite ℝ (Set.finite_range FSub),
          by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩ (sSup_le ?_)
      rintro _ ⟨X, ⟨hXWk, hXne⟩, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hXWk
      have hgn : weightedArcNormSq G D μ (∑ i, c i • FSub i) = ∑ i : Fin (k + 1), (c i) ^ 2 := by
        rw [← weightedArcBilin_self]; simp only [FSub, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hF_arc]; simp [Fin.val_inj, mul_ite, sq]
      have hgg : weightedNodeNormSq B ν (edgeDiv G B ω D (∑ i, c i • FSub i)) =
          ∑ i : Fin (k + 1), (c i) ^ 2 * edgeWeightedEigenvalue G B ω D ν μ i.1 := by
        rw [← edgeGradBilin_self]; simp only [FSub, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hF_grad]; simp [Fin.val_inj, mul_ite, sq, mul_assoc]
      have hpos_n : 0 < weightedArcNormSq G D μ (∑ i, c i • FSub i) := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by by_contra! hall; apply hXne; simp [hall]
        rw [hgn]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
      rw [((hray_ereal _ (Submodule.span_le.mpr
          (by rintro _ ⟨i, rfl⟩; exact (hF_spec _).1) hXWk) hXne).resolve_left
          fun h ↦ hpos_n.ne' h.1).2,
        EReal.coe_le_coe_iff, edgeWeightedRayleigh_def, div_le_iff₀ hpos_n, hgg, hgn,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := hF_mono (show (⟨i.1, by omega⟩ : Fin r) ≤ ⟨k, hkr⟩ by simp [Fin.le_def]; omega)
      nlinarith [sq_nonneg (c i)]
  · have hkr_lt : k - r < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) - r := by
      dsimp [N, W₀] at hk; omega
    rw [show k = r + (k - r) from (Nat.add_sub_of_le (not_lt.mp hkr)).symm,
      (hE_spec ⟨k - r, hkr_lt⟩).2.2.1, eq_comm]
    refine eq_top_iff.mpr (le_sInf ?_); rintro _ ⟨W, ⟨hWW₀, _, hDimW⟩, rfl⟩
    obtain ⟨v, hvW, hvne, hv_orth⟩ :=
      LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank (weightedArcBilin G D μ)
        (by omega : r < Module.finrank ℝ W) F
    refine le_sSup ⟨v, ⟨hvW, hvne⟩, ?_⟩
    have hn0 : weightedArcNormSq G D μ v = 0 :=
      (hquad_exp v (hWW₀ hvW)).1.trans (Finset.sum_eq_zero fun i _ ↦ by simp [hv_orth i])
    exact ((hray_ereal v (hWW₀ hvW) hvne).resolve_right fun h ↦ h.1.ne' hn0).2

private lemma edge_inner_symmMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * y.ofLp j * M i j := by
  rw [PiLp.inner_apply, Finset.sum_comm]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply i j]; ring

private lemma edge_toEucl_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [edge_inner_symmMat hM, real_inner_comm, edge_inner_symmMat hM, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply i j]; ring

lemma edge_spectral_decomp_top [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (A B_tot : LinearMap.BilinForm ℝ (OrientedEdge D → ℝ))
    (hA : A.IsSymm) (hB : B_tot.IsSymm) (hB_pos : B_tot.IsPosDefOn ⊤) :
    let N := Fintype.card (OrientedEdge D)
    ∃ (v : Fin N → (OrientedEdge D → ℝ)) (σ : Fin N → ℝ),
      Monotone σ ∧ (∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j, A (v i) (v j) = if i = j then σ i else 0) ∧
      (∀ Y, Y = ∑ i : Fin N, (B_tot (v i) Y) • v i) ∧
      (∀ k : ℕ, (hk : k < N) → A.courantFischer B_tot ⊤ k = σ ⟨k, hk⟩) := by
  classical
  set N := Fintype.card (OrientedEdge D)
  let b₀ := (Pi.basisFun ℝ (OrientedEdge D)).reindex (Fintype.equivFin (OrientedEdge D))
  let M_tot : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ B_tot (b₀ i) (b₀ j)
  have hM_tot : M_tot.IsSymm := Matrix.ext fun i j ↦ by simpa [M_tot] using hB.eq (b₀ j) (b₀ i)
  have hT_tot := edge_toEucl_symm hM_tot
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let u_tot := hT_tot.eigenvectorBasis hn
  have hd_pos : ∀ k : Fin N, 0 < hT_tot.eigenvalues hn k := fun k ↦ by
    have hne : (∑ m : Fin N, (u_tot k).ofLp m • b₀ m) ≠ 0 := fun h0 ↦
      u_tot.orthonormal.ne_zero k (PiLp.ext fun m ↦
        Fintype.linearIndependent_iff.mp b₀.linearIndependent _ h0 m)
    have hpos := hB_pos _ Submodule.mem_top hne; rw [edge_bilin_sum B_tot hB] at hpos
    have hin := edge_inner_symmMat hM_tot (u_tot k) (u_tot k)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left,
      orthonormal_iff_ite.mp u_tot.orthonormal k k] at hin
    simp only [M_tot, Matrix.of_apply, ↓reduceIte, mul_one, RCLike.conj_to_real] at hin
    have h1 : hT_tot.eigenvalues hn k =
        ∑ i, ∑ j, (u_tot k).ofLp i * (u_tot k).ofLp j * B_tot (b₀ i) (b₀ j) := hin
    linarith
  let b_wd : Fin N → (OrientedEdge D → ℝ) :=
    fun k ↦ (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) • ∑ m, (u_tot k).ofLp m • b₀ m
  have hb_orth : ∀ k l, B_tot (b_wd k) (b_wd l) = if k = l then 1 else 0 := fun k l ↦ by
    simp only [b_wd, map_smul, LinearMap.smul_apply, smul_eq_mul, edge_bilin_sum B_tot hB]
    have h1 := edge_inner_symmMat hM_tot (u_tot k) (u_tot l)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left,
      orthonormal_iff_ite.mp u_tot.orthonormal k l] at h1
    simp only [M_tot, Matrix.of_apply, RCLike.conj_to_real] at h1; rw [← h1]; split_ifs with hkl
    · subst hkl
      have hp : (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) *
          (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) = (hT_tot.eigenvalues hn k)⁻¹ := by
        rw [← Real.rpow_add (hd_pos k)]; norm_num; exact Real.rpow_neg_one _
      linear_combination (hT_tot.eigenvalues hn k) * hp + mul_inv_cancel₀ (hd_pos k).ne'
    · simp
  let M_A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ A (b_wd i) (b_wd j)
  have hM_A : M_A.IsSymm := Matrix.ext fun i j ↦ by simpa [M_A] using hA.eq (b_wd j) (b_wd i)
  have hT_A := edge_toEucl_symm hM_A; let u_A := hT_A.eigenvectorBasis hn
  let σ : Fin N → ℝ := fun i ↦ hT_A.eigenvalues hn i.rev
  let v : Fin N → (OrientedEdge D → ℝ) := fun i ↦ ∑ m : Fin N, (u_A i.rev).ofLp m • b_wd m
  have hv_tot : ∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [v, edge_bilin_sum B_tot hB, hb_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have h1 : ⟪u_A i.rev, u_A j.rev⟫_ℝ = ∑ m, (u_A i.rev).ofLp m * (u_A j.rev).ofLp m := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [← h1, orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev]; simp [Fin.rev_inj]
  have hv_A : ∀ i j, A (v i) (v j) = if i = j then σ i else 0 := fun i j ↦ by
    simp only [v, edge_bilin_sum A hA]; have h1 := edge_inner_symmMat hM_A (u_A i.rev) (u_A j.rev)
    rw [hT_A.apply_eigenvectorBasis hn i.rev, inner_smul_left,
      orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev] at h1
    simp only [M_A, Matrix.of_apply, RCLike.conj_to_real, Fin.rev_inj] at h1
    simpa [σ] using h1.symm
  have hspan : ∀ Y, Y = ∑ i : Fin N, (B_tot (v i) Y) • v i := fun Y ↦ by
    have hli := LinearMap.BilinForm.linearIndependent_of_b_orthonormal B_tot hv_tot
    have htop : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_arcs])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (htop ▸ Submodule.mem_top :
      Y ∈ Submodule.span ℝ (Set.range v))
    refine hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_)
    conv_rhs => rw [← hc, map_sum]
    simp only [map_smul, smul_eq_mul, hv_tot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hσ_mono : Monotone σ := fun _ _ hij ↦ hT_A.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)
  refine ⟨v, σ, hσ_mono, hv_tot, hv_A, hspan, fun k hk ↦ ?_⟩
  refine A.courantFischer_eq_eigenvalue_of_b_orthonormal hB_pos
    (e := fun i : Fin (k + 1) ↦ v ⟨i.1, by omega⟩) (μ := fun i : Fin (k + 1) ↦ σ ⟨i.1, by omega⟩)
    (fun _ _ hij ↦ hσ_mono (show (⟨_, _⟩ : Fin N) ≤ ⟨_, _⟩ from hij))
    (fun i ↦ ⟨Submodule.mem_top, fun Y _ ↦ by
      nth_rw 1 [hspan Y]; rw [map_sum]; simp only [map_smul, smul_eq_mul, hv_A, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hv_tot ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) fun W _ hWo ↦ ?_
  rw [hspan W]; simp only [edge_bilin_sum A hA, edge_bilin_sum B_tot hB, hv_A, hv_tot, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hmk : m.1 < k
  · have h0 := hWo ⟨m.1, hmk⟩; simp only [Fin.val_castSucc] at h0; simp [h0]
  · simp only [Fin.val_last] at *; nlinarith [hσ_mono (show ⟨k, hk⟩ ≤ m from
      Fin.le_def.mpr (by change k ≤ m.1; omega)), sq_nonneg (B_tot (v m) W)]

lemma edge_resolvent_ball_unif [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) [Nonempty (OrientedEdge D)] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : (InternalNode B → ℝ) × (G.edgeSet → ℝ), dist q (ν₀, μ₀) < δ →
      (edgePencilTotalBilin G B ω D q.1 q.2).IsPosDefOn ⊤ ∧
      edgeDegenerateKer G B ω D q.1 q.2 = ⊥ ∧
      edgeWellDefinedSubspace G B ω D q.1 q.2 = ⊤ ∧
      ∀ F : OrientedEdge D → ℝ, F ≠ 0 →
        |(edgeGradBilin G B ω D q.1).rayleighQuotient (edgePencilTotalBilin G B ω D q.1 q.2) F -
          (edgeGradBilin G B ω D ν₀).rayleighQuotient (edgePencilTotalBilin G B ω D ν₀ μ₀) F| <
          ε := by
  classical
  let p₀ := (ν₀, μ₀); let S : Set (OrientedEdge D → ℝ) := Metric.sphere 0 1
  have hcont_div : ∀ u : InternalNode B,
      Continuous (fun F : OrientedEdge D → ℝ ↦ edgeDiv G B ω D F u) := fun u ↦ by
    simp_rw [edgeDiv_def, Matrix.mulVec, dotProduct]; fun_prop
  have hcont_A : Continuous (fun p : ((InternalNode B → ℝ) × (G.edgeSet → ℝ)) ×
      (OrientedEdge D → ℝ) ↦ edgeGradBilin G B ω D p.1.1 p.2 p.2) := by
    simp_rw [edgeGradBilin_self, weightedNodeNormSq_eq_sum]
    exact continuous_finsetSum _ fun u _ ↦
      ((continuous_apply u).comp (continuous_fst.comp continuous_fst)).mul
        (((hcont_div u).comp continuous_snd).pow 2)
  have hcont_B : Continuous (fun p : ((InternalNode B → ℝ) × (G.edgeSet → ℝ)) ×
      (OrientedEdge D → ℝ) ↦ edgePencilTotalBilin G B ω D p.1.1 p.1.2 p.2 p.2) := by
    simp_rw [edgePencilTotalBilin_def, weightedArcBilin_self, weightedArcNormSq_eq_sum hD]
    exact hcont_A.add (continuous_finsetSum _ fun e _ ↦ by fun_prop)
  obtain ⟨e₀⟩ := ‹Nonempty (OrientedEdge D)›
  obtain ⟨F₀, hF₀, hmin⟩ := (isCompact_sphere (0 : OrientedEdge D → ℝ) 1).exists_isMinOn
    ⟨Pi.single e₀ 1, by simp [Pi.norm_single]⟩
    (hcont_B.comp ((continuous_const (y := p₀)).prodMk continuous_id)).continuousOn
  have hpos₀ : (edgePencilTotalBilin G B ω D ν₀ μ₀).IsPosDefOn ⊤ :=
    (edgeWellDefinedSubspace_eq_top B ω hker₀) ▸
      edgePencilTotalBilin_isPosDefOn G B ω hD hν₀ hμ₀
  let c₀ := edgePencilTotalBilin G B ω D ν₀ μ₀ F₀ F₀
  have hc₀ : 0 < c₀ := hpos₀ F₀ Submodule.mem_top fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hF₀; simp [h0] at h1
  obtain ⟨δ₁, hδ₁, hB_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall p₀ 1).prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      hcont_B.continuousOn) (c₀ / 2) (half_pos hc₀)
  let δ₀ := min (1 / 2) (δ₁ / 2); have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ₁)
  have hB_lb : ∀ q ∈ Metric.closedBall p₀ δ₀, ∀ F ∈ S,
      c₀ / 2 ≤ edgePencilTotalBilin G B ω D q.1 q.2 F F := fun q hq F hF ↦ by
    have hbd := hB_unif (q, F) ⟨Metric.closedBall_subset_closedBall
        ((min_le_left _ _).trans (by norm_num)) hq, hF⟩
      (p₀, F) ⟨Metric.mem_closedBall_self zero_le_one, hF⟩ (by
        rw [Prod.dist_eq, _root_.dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_closedBall.mp hq).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hδ₁)))
    rw [Real.dist_eq] at hbd
    have hminF : c₀ ≤ edgePencilTotalBilin G B ω D ν₀ μ₀ F F := hmin hF
    linarith [(abs_lt.mp hbd).1]
  obtain ⟨δ₂, hδ₂, hR_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall p₀ δ₀).prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      (hcont_A.continuousOn.div hcont_B.continuousOn <| by
        rintro ⟨q, F⟩ ⟨hq, hF⟩
        exact (lt_of_lt_of_le (half_pos hc₀) (hB_lb q hq F hF)).ne')) ε hε
  refine ⟨min δ₀ δ₂, lt_min hδ₀ hδ₂, fun q hq ↦ ?_⟩
  have hq_mem : q ∈ Metric.closedBall p₀ δ₀ := (hq.trans_le (min_le_left _ _)).le
  have hpos_q : (edgePencilTotalBilin G B ω D q.1 q.2).IsPosDefOn ⊤ := fun F _ hFne ↦ by
    have hFn := norm_ne_zero_iff.mpr hFne
    have hsb := hB_lb q hq_mem (‖F‖⁻¹ • F) (by simp [S, norm_smul, inv_mul_cancel₀ hFn])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hsb
    rw [show edgePencilTotalBilin G B ω D q.1 q.2 F F =
        ‖F‖ ^ 2 * (‖F‖⁻¹ * (‖F‖⁻¹ * edgePencilTotalBilin G B ω D q.1 q.2 F F)) by
      field_simp [hFn]]
    exact mul_pos (sq_pos_of_ne_zero hFn) (lt_of_lt_of_le (half_pos hc₀) hsb)
  refine ⟨hpos_q, edge_ker_bot_of_posDef G B ω hpos_q,
    edgeWellDefinedSubspace_eq_top B ω (edge_ker_bot_of_posDef G B ω hpos_q), fun F hFne ↦ ?_⟩
  have hFn := norm_ne_zero_iff.mpr hFne; have hs : ‖F‖⁻¹ • F ∈ S := by simp [S, norm_smul, hFn]
  have hbd := hR_unif (q, ‖F‖⁻¹ • F) ⟨hq_mem, hs⟩ (p₀, ‖F‖⁻¹ • F)
    ⟨Metric.mem_closedBall_self hδ₀.le, hs⟩ (by
      rw [Prod.dist_eq, _root_.dist_self, max_eq_left dist_nonneg]
      exact hq.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hbd
  rw [← (edgeGradBilin G B ω D q.1).rayleighQuotient_smul (edgePencilTotalBilin G B ω D q.1 q.2)
      (inv_ne_zero hFn) F,
    ← (edgeGradBilin G B ω D ν₀).rayleighQuotient_smul (edgePencilTotalBilin G B ω D ν₀ μ₀)
      (inv_ne_zero hFn) F]
  simpa only [LinearMap.BilinForm.rayleighQuotient_def, Pi.div_apply] using hbd

/-- Continuity of `edgeResolventEigenvalue` at any nondegenerate `(ν₀, μ₀)`. -/
theorem continuousAt_edgeResolventEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) :
    ContinuousAt (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
      edgeResolventEigenvalue G B ω D q.1 q.2 k) (ν₀, μ₀) := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have : Nonempty (OrientedEdge D) := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    edge_resolvent_ball_unif G B ω hD hν₀ hμ₀ hker₀ (ε := ε / 2) (half_pos hε)
  have hW₀ := edgeWellDefinedSubspace_eq_top B ω hker₀
  have hpos₀ : (edgePencilTotalBilin G B ω D ν₀ μ₀).IsPosDefOn ⊤ :=
    hW₀ ▸ edgePencilTotalBilin_isPosDefOn G B ω hD hν₀ hμ₀
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩; obtain ⟨hpos_q, _, hW_q, hray⟩ := hball q hq
  let A₀ := edgeGradBilin G B ω D ν₀; let B₀ := edgePencilTotalBilin G B ω D ν₀ μ₀
  let A₁ := edgeGradBilin G B ω D q.1; let B₁ := edgePencilTotalBilin G B ω D q.1 q.2
  have hsup : ∀ W ∈ {W : Submodule ℝ (OrientedEdge D → ℝ) |
      W ≤ ⊤ ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1},
      |A₁.subspaceRayleighSup B₁ W - A₀.subspaceRayleighSup B₀ W| ≤ ε / 2 :=
    fun W ⟨_, hFinW, hDimW⟩ ↦ by
      obtain ⟨u, huW, hune⟩ :=
        LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
      simp only [LinearMap.BilinForm.subspaceRayleighSup_def,
        LinearMap.BilinForm.subspaceRayleighSet_def]
      exact abs_sSup_sub_le ⟨u, huW, hune⟩
        (@LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A₁ B₁ W hFinW
          (hpos_q.mono le_top))
        (@LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A₀ B₀ W hFinW
          (hpos₀.mono le_top)) fun v ⟨_, hvne⟩ ↦ (hray v hvne).le
  obtain ⟨W_k, hWk⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
    (show k + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (OrientedEdge D → ℝ)) by
      rw [finrank_top, finrank_arcs]; exact hk)
  have bdd_cf : ∀ {A B_tot : LinearMap.BilinForm ℝ (OrientedEdge D → ℝ)}, B_tot.IsPosDefOn ⊤ →
      ∀ c : ℝ, (∀ F, F ≠ 0 → c ≤ A.rayleighQuotient B_tot F) →
      BddBelow (A.courantFischerSet B_tot ⊤ k) := fun {A B_tot} hBt c hge ↦ ⟨c, by
    rintro _ ⟨W, ⟨_, hFinW, _⟩, rfl⟩
    obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ W)
    have hbd := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ A B_tot W hFinW
      (hBt.mono le_top)
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    exact (hge u hune).trans (le_csSup hbd (by
      rw [LinearMap.BilinForm.subspaceRayleighSet_def]; exact ⟨u, ⟨huW, hune⟩, rfl⟩))⟩
  have hnn₀ : ∀ F, F ≠ 0 → 0 ≤ A₀.rayleighQuotient B₀ F := fun F hF ↦
    div_nonneg (edgeGradBilin_nonneg G B ω D hν₀ F) (hpos₀ F Submodule.mem_top hF).le
  have hbdd₀ := bdd_cf hpos₀ 0 hnn₀
  have hbdd₁ := bdd_cf hpos_q (-(ε / 2)) fun F hF ↦ by
    have h1 := (abs_lt.mp (hray F hF)).1; have h2 := hnn₀ F hF
    change -(ε / 2) ≤ A₁.rayleighQuotient B₁ F; linarith
  dsimp only; rw [Real.dist_eq, edgeResolventEigenvalue_def, edgeResolventEigenvalue_def, hW_q,
    hW₀, LinearMap.BilinForm.courantFischer_def, LinearMap.BilinForm.courantFischer_def,
    LinearMap.BilinForm.courantFischerSet_def, LinearMap.BilinForm.courantFischerSet_def]
  exact (abs_sInf_sub_le ⟨W_k, hWk⟩ hbdd₁ hbdd₀ hsup).trans_lt (half_lt_self hε)

/-- Continuity of `edgeWeightedEigenvalue` at any nondegenerate `(ν₀, μ₀)` with finite `k`-th
eigenvalue (`edgeResolventEigenvalue < 1`). -/
theorem continuousAt_edgeWeightedEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1) :
    ContinuousAt (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
      edgeWeightedEigenvalue G B ω D q.1 q.2 k) (ν₀, μ₀) := by
  have hc := continuousAt_edgeResolventEigenvalue G B ω hD hν₀ hμ₀ hker₀ hk
  simp_rw [edgeWeightedEigenvalue_def]
  exact hc.div (continuousAt_const.sub hc) (sub_ne_zero.mpr hres.ne')

lemma edge_ereal_mono_node [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₁ ν₂ : InternalNode B → ℝ}
    (hν₁ : IsNonnegNodeWeight B ν₁) (hν₂ : IsNonnegNodeWeight B ν₂) (hle : ∀ u, ν₁ u ≤ ν₂ u)
    {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (hker₁ : edgeDegenerateKer G B ω D ν₁ μ = ⊥)
    (hker₂ : edgeDegenerateKer G B ω D ν₂ μ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) :
    edgeWeightedEigenvalueEReal G B ω D ν₁ μ k ≤ edgeWeightedEigenvalueEReal G B ω D ν₂ μ k := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hW₁ := edgeWellDefinedSubspace_eq_top B ω hker₁
  have hW₂ := edgeWellDefinedSubspace_eq_top B ω hker₂
  rw [edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν₁ hμ
      (by rwa [hW₁, finrank_top, finrank_arcs]),
    edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν₂ hμ
      (by rwa [hW₂, finrank_top, finrank_arcs]), hW₁, hW₂]
  refine le_sInf ?_; rintro _ ⟨W, hW, rfl⟩
  refine sInf_le_of_le ⟨W, hW, rfl⟩ (sSup_le ?_); rintro _ ⟨F, hF, rfl⟩
  refine le_trans ?_ (le_sSup ⟨F, hF, rfl⟩)
  have hg_le : weightedNodeNormSq B ν₁ (edgeDiv G B ω D F) ≤
      weightedNodeNormSq B ν₂ (edgeDiv G B ω D F) := by
    rw [weightedNodeNormSq_eq_sum, weightedNodeNormSq_eq_sum]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hle u) (sq_nonneg _)
  rw [edgeWeightedRayleighEReal_def, edgeWeightedRayleighEReal_def]
  by_cases ha : weightedArcNormSq G D μ F = 0
  · simp only [ha, ↓reduceIte]; by_cases hn1 : weightedNodeNormSq B ν₁ (edgeDiv G B ω D F) = 0
    · simp only [hn1, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact le_top]
    · have hn2 : weightedNodeNormSq B ν₂ (edgeDiv G B ω D F) ≠ 0 := fun h0 ↦ hn1 <|
        le_antisymm (hg_le.trans_eq h0) (weightedNodeNormSq_nonneg hν₁ _)
      simp [hn1, hn2]
  · simp only [ha, ↓reduceIte, EReal.coe_le_coe_iff, edgeWeightedRayleigh_def]
    exact div_le_div_of_nonneg_right hg_le (weightedArcNormSq_nonneg D hμ F)

lemma edge_ker_bot_of_node_ge [Fintype V] (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {ν₀ ν : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ν₀ u ≤ ν u) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (hker : edgeDegenerateKer G B ω D ν₀ μ = ⊥) : edgeDegenerateKer G B ω D ν μ = ⊥ := by
  classical
  have _ : DecidableRel G.Adj := Classical.decRel _
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hpos₀ : (edgePencilTotalBilin G B ω D ν₀ μ).IsPosDefOn ⊤ :=
    (edgeWellDefinedSubspace_eq_top B ω hker) ▸
      edgePencilTotalBilin_isPosDefOn G B ω hD hν₀ hμ
  rw [Submodule.eq_bot_iff]; intro Z hZ; by_contra hZne
  have hZd := (mem_edgeDegenerateKer_iff G B ω D ν μ Z).mp hZ
  have htot₀ : edgePencilTotalBilin G B ω D ν μ Z Z = 0 := by
    rw [edgePencilTotalBilin_def, edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
      weightedArcBilin_self, weightedArcNormSq_def, dotProduct,
      Finset.sum_eq_zero fun e _ ↦ by rw [hZd.1 e, mul_zero],
      Finset.sum_eq_zero fun e _ ↦ by
        split_ifs with h <;> [linear_combination Z e * hZd.2 e h; rfl],
      add_zero]
  have hge : min c 1 * edgePencilTotalBilin G B ω D ν₀ μ Z Z ≤
      edgePencilTotalBilin G B ω D ν μ Z Z := by
    simp only [edgePencilTotalBilin_def, edgeGradBilin_self, weightedArcBilin_self]
    have h1 : min c 1 * weightedNodeNormSq B ν₀ (edgeDiv G B ω D Z) ≤
        weightedNodeNormSq B ν (edgeDiv G B ω D Z) := by
      rw [weightedNodeNormSq_eq_sum, weightedNodeNormSq_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (min_le_left c 1) ((isNonnegNodeWeight_iff B ν₀).mp hν₀ u)).trans (hle u)) (sq_nonneg _)
    linarith [mul_le_of_le_one_left (weightedArcNormSq_nonneg D hμ Z) (min_le_right c 1)]
  linarith [mul_pos (lt_min hc zero_lt_one) (hpos₀ Z Submodule.mem_top hZne)]

lemma edge_eig_smul_node [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (hker : edgeDegenerateKer G B ω D ν μ = ⊥) {k : ℕ} (hk : k < Fintype.card (OrientedEdge D))
    (hres : edgeResolventEigenvalue G B ω D ν μ k < 1) {c : ℝ} (hc : 0 < c) :
    edgeWeightedEigenvalue G B ω D (c • ν) μ k = c * edgeWeightedEigenvalue G B ω D ν μ k := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hcn : (c • ν : InternalNode B → ℝ) = fun u ↦ c * ν u := rfl
  have hker_c := edge_ker_bot_of_node_ge G B ω hD hν hc (fun u ↦ le_rfl) hμ hker
  have hνc : IsNonnegNodeWeight B (c • ν) := (isNonnegNodeWeight_iff B _).mpr fun u ↦
    mul_nonneg hc.le ((isNonnegNodeWeight_iff B ν).mp hν u)
  have hW := edgeWellDefinedSubspace_eq_top B ω hker
  have hWc : edgeWellDefinedSubspace G B ω D (c • ν) μ = ⊤ :=
    edgeWellDefinedSubspace_eq_top B ω (by simpa [hcn] using hker_c)
  let eMul : EReal ≃o EReal :=
    { toFun := fun x ↦ (c : EReal) * x
      invFun := fun x ↦ ((c⁻¹ : ℝ) : EReal) * x
      left_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one,
          one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one,
          one_mul]
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
        change ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * a) ≤
          ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * b) at hm
        rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne',
          EReal.coe_one, one_mul, one_mul] at hm,
        fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩ }
  have hray_sm : ∀ F, edgeWeightedRayleighEReal G B ω D (c • ν) μ F =
      eMul (edgeWeightedRayleighEReal G B ω D ν μ F) := fun F ↦ by
    have hn_sm : weightedNodeNormSq B (c • ν) (edgeDiv G B ω D F) =
        c * weightedNodeNormSq B ν (edgeDiv G B ω D F) := by
      rw [weightedNodeNormSq_eq_sum, weightedNodeNormSq_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_assoc]
    rw [edgeWeightedRayleighEReal_def, edgeWeightedRayleighEReal_def, hn_sm]; dsimp [eMul]
    by_cases ha : weightedArcNormSq G D μ F = 0
    · simp only [ha, ↓reduceIte]; by_cases hn0 : weightedNodeNormSq B ν (edgeDiv G B ω D F) = 0
      · simp [hn0]
      · simp [hn0, mul_ne_zero hc.ne' hn0, EReal.coe_mul_top_of_pos hc]
    · simp only [ha, ↓reduceIte, edgeWeightedRayleigh_def, ← EReal.coe_mul, mul_div_assoc', hn_sm]
  have hE_eq : edgeWeightedEigenvalueEReal G B ω D (c • ν) μ k =
      eMul (edgeWeightedEigenvalueEReal G B ω D ν μ k) := by
    rw [edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hνc hμ
        (by rw [hWc, finrank_top, finrank_arcs]; exact hk),
      edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν hμ
        (by rw [hW, finrank_top, finrank_arcs]; exact hk), hWc, hW, map_sInf, Set.image_image]
    congr 1; ext _; simp [map_sSup, Set.image_image, hray_sm]
  have hE_val : edgeWeightedEigenvalueEReal G B ω D ν μ k =
      (edgeWeightedEigenvalue G B ω D ν μ k : EReal) := by
    have hkW : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν μ) := by
      rwa [hW, finrank_top, finrank_arcs]
    simp [edgeWeightedEigenvalueEReal_def, hkW, hres]
  rw [hE_val] at hE_eq
  exact edge_eig_eq_of_ereal (by simpa [hcn] using hker_c) hk
    (by simpa [eMul, ← EReal.coe_mul] using hE_eq)

end EdgeEnergyAndContinuity

end Papers.arxiv_2405_07056

