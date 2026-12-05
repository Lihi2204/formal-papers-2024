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


public import Papers.arxiv_2405_07056.WeightedLaplacian
public import PaperLib.Analysis.Spectral.VariationalInertia

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Degenerate Weighted Pencil Spectral Theory and Courant–Fischer Min-Max

Formalizes the degeneracy kernel $\ker(\Delta_\mu)\cap\ker(\mathrm{diag}(\nu))$, well-defined
orthogonal subspace, simultaneous $(\mu,\nu)$ spectral basis, expanded eigenvalue multiplicity, and
extended-real Courant–Fischer min-max variational characterization (`Main.tex:378-421, 920-922`) of
Deidda–Segala–Putti (`arXiv:2405.07056`).
-/

public section

open SimpleGraph
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2405_07056

/-! ### 3. Degenerate Pencil Spectral Theory and Courant–Fischer Min-Max -/
section DegeneratePencil
variable {V : Type*}
/-- Degeneracy kernel `ker(Δ_μ) ∩ ker(diag(ν))` (`Main.tex:378`). -/
noncomputable def degenerateKer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    Submodule ℝ (InternalNode B → ℝ) where
  carrier := {f | (∀ u, weightedLaplacian G B ω μ f u = 0) ∧ (∀ u, ν u * f u = 0)}
  add_mem' {f g} hf hg := ⟨fun u ↦ by
    rw [weightedLaplacian_add, Pi.add_apply, hf.1 u, hg.1 u, add_zero],
    fun u ↦ by rw [Pi.add_apply, mul_add, hf.2 u, hg.2 u, add_zero]⟩
  zero_mem' := ⟨fun u ↦ by rw [weightedLaplacian_zero, Pi.zero_apply], fun u ↦ mul_zero _⟩
  smul_mem' c {f} hf := ⟨fun u ↦ by
    rw [weightedLaplacian_smul, Pi.smul_apply, smul_eq_mul, hf.1 u, mul_zero],
    fun u ↦ by rw [Pi.smul_apply, smul_eq_mul]; linear_combination c * hf.2 u⟩
@[simp, grind =] lemma mem_degenerateKer_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B
    : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (f : InternalNode B → ℝ) :
    f ∈ degenerateKer G B ω μ ν ↔ (∀ u, weightedLaplacian G B ω μ f u = 0) ∧ (∀ u, ν u * f u = 0) :=
    by rfl
/-- Well-defined pencil subspace `(ker(Δ_μ) ∩ ker(diag(ν)))^⊥` (`Main.tex:380, 397`). -/
noncomputable def wellDefinedSubspace [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ)
    (ν : InternalNode B → ℝ) : Submodule ℝ (InternalNode B → ℝ) where
  carrier := {g | ∀ z ∈ degenerateKer G B ω μ ν, g ⬝ᵥ z = 0}
  add_mem' {g₁ g₂} hg₁ hg₂ z hz := by rw [add_dotProduct, hg₁ z hz, hg₂ z hz, add_zero]
  zero_mem' _ _ := zero_dotProduct _
  smul_mem' c {g} hg z hz := by rw [smul_dotProduct, smul_eq_mul, hg z hz, mul_zero]
@[simp, grind =] lemma mem_wellDefinedSubspace_iff [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν :
    InternalNode B → ℝ) (g : InternalNode B → ℝ) : g ∈ wellDefinedSubspace G B ω μ ν ↔ ∀ z ∈
    degenerateKer G B ω μ ν, g ⬝ᵥ z = 0 := by rfl
/-- Any `f` lies in `(ker(diag(ν_f)))^⊥ ⊂ (ker(Δ_μ) ∩ ker(diag(ν_f)))^⊥` (`Main.tex:444-446`). -/
lemma mem_wellDefinedSubspace_inducedNodeWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (p : ℝ) (f :
    InternalNode B → ℝ) : f ∈ wellDefinedSubspace G B ω μ (inducedNodeWeight B p f) := by
  intro z hz; rw [dotProduct]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hzu := ((mem_degenerateKer_iff G B ω μ _ z).mp hz).2 u; rw [inducedNodeWeight_def] at hzu
  rcases eq_or_ne (f u) 0 with hf0 | hfne
  · rw [hf0, zero_mul]
  · rw [(mul_eq_zero.mp hzu).resolve_left (Real.rpow_pos_of_pos (abs_pos.mpr hfne) _).ne', mul_zero]
private noncomputable def toEucl {V : Type*} (B : Set V) : (InternalNode B → ℝ) ≃ₗ[ℝ] EuclideanSpace
    ℝ (InternalNode B) :=
  (WithLp.linearEquiv 2 ℝ (InternalNode B → ℝ)).symm
private noncomputable def euclDegenerateKer {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (InternalNode B)) :=
  (degenerateKer G B ω μ ν).map (toEucl B).toLinearMap
private lemma mem_euclDegenerateKer_orthogonal_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ)
    (ν : InternalNode B → ℝ) (g : InternalNode B → ℝ) : toEucl B g ∈ (euclDegenerateKer G B ω μ ν)ᗮ
    ↔ g ∈ wellDefinedSubspace G B ω μ ν := by
  rw [Submodule.mem_orthogonal]; refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (toEucl B z) ⟨z, hz, rfl⟩; rw [PiLp.inner_apply] at h0
    simpa [toEucl, dotProduct, mul_comm] using h0
  · rcases hx with ⟨z, hz, rfl⟩
    have h0 := h z hz; rw [PiLp.inner_apply]; simpa [toEucl, dotProduct, mul_comm] using h0
/-- Dimension identity `dim((ker(Δ_μ) ∩ ker(diag(ν)))^⊥) + dim(ker(Δ_μ) ∩ ker(diag(ν))) = N`. -/
theorem finrank_wellDefinedSubspace_add_degenerateKer [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν :
    InternalNode B → ℝ) : Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) + Module.finrank ℝ
    (degenerateKer G B ω μ ν) = Fintype.card (InternalNode B) := by
  have hmap : wellDefinedSubspace G B ω μ ν =
      (euclDegenerateKer G B ω μ ν)ᗮ.map (toEucl B).symm.toLinearMap := by
    ext g; simp [← mem_euclDegenerateKer_orthogonal_iff G B ω μ ν g, toEucl]
  have h3 := Submodule.finrank_add_finrank_orthogonal (euclDegenerateKer G B ω μ ν)
  rw [finrank_euclideanSpace, euclDegenerateKer, LinearEquiv.finrank_map_eq (toEucl B)] at h3
  rwa [hmap, LinearEquiv.finrank_map_eq (toEucl B).symm, add_comm]
/-- Euclidean orthogonal projection onto `wellDefinedSubspace G B ω μ ν`. -/
noncomputable def projWellDefined [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) :
    (InternalNode B → ℝ) →ₗ[ℝ] (InternalNode B → ℝ) :=
  (toEucl B).symm.toLinearMap.comp
    ((euclDegenerateKer G B ω μ ν)ᗮ.starProjection.toLinearMap.comp (toEucl B).toLinearMap)
lemma projWellDefined_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) [Fintype
    (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (f : InternalNode
    B → ℝ) : projWellDefined G B ω μ ν f ∈ wellDefinedSubspace G B ω μ ν :=
  (mem_euclDegenerateKer_orthogonal_iff G B ω μ ν _).mp
    (Submodule.starProjection_apply_mem (U := (euclDegenerateKer G B ω μ ν)ᗮ) (toEucl B f))
lemma sub_projWellDefined_mem_degenerateKer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B
    : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    (f : InternalNode B → ℝ) : f - projWellDefined G B ω μ ν f ∈ degenerateKer G B ω μ ν := by
  have hsub := Submodule.sub_starProjection_mem_orthogonal (K := (euclDegenerateKer G B ω μ ν)ᗮ)
    (toEucl B f)
  rw [Submodule.orthogonal_orthogonal] at hsub; rcases hsub with ⟨z, hz, hzeq⟩
  rwa [show f - projWellDefined G B ω μ ν f = z from
    funext fun u ↦ congrArg (fun w : EuclideanSpace ℝ (InternalNode B) ↦ w.ofLp u) hzeq.symm]
lemma projWellDefined_eq_self_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) {f :
    InternalNode B → ℝ} (hf : f ∈ wellDefinedSubspace G B ω μ ν) : projWellDefined G B ω μ ν f = f
    := by
  have hproj := Submodule.starProjection_eq_self_iff.mpr
    ((mem_euclDegenerateKer_orthogonal_iff G B ω μ ν f).mpr hf)
  ext u; exact congrArg (fun w : EuclideanSpace ℝ (InternalNode B) ↦ w.ofLp u) hproj
lemma weightedGradBilin_projWellDefined [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (μ : G.edgeSet →
    ℝ) (ν : InternalNode B → ℝ) (f g : InternalNode B → ℝ) : weightedGradBilin G B ω μ
    (projWellDefined G B ω μ ν f) (projWellDefined G B ω μ ν g) = weightedGradBilin G B ω μ f g :=
    by
  let p := projWellDefined G B ω μ ν
  have hz : ∀ x, weightedLaplacian G B ω μ (x - p x) = 0 := fun x ↦ funext fun u ↦
    ((mem_degenerateKer_iff G B ω μ ν _).mp (sub_projWellDefined_mem_degenerateKer G B ω μ ν x)).1 u
  have h1 : weightedGradBilin G B ω μ f (g - p g) = 0 := by
    rw [(weightedGradBilin_isSymm G B ω μ).eq,
      weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω, hz g, dotProduct_zero]
  have h2 : weightedGradBilin G B ω μ (f - p f) (p g) = 0 := by
    rw [weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω, hz f, dotProduct_zero]
  have ha := LinearMap.congr_fun (map_add (weightedGradBilin G B ω μ) (p f) (f - p f)) (p g)
  have hb := map_add (weightedGradBilin G B ω μ f) (p g) (g - p g)
  rw [add_sub_cancel, LinearMap.add_apply] at ha; rw [add_sub_cancel] at hb; linarith
lemma weightedNodeBilin_projWellDefined [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    (f g : InternalNode B → ℝ) : weightedNodeBilin B ν (projWellDefined G B ω μ ν f)
    (projWellDefined G B ω μ ν g) = weightedNodeBilin B ν f g := by
  let p := projWellDefined G B ω μ ν
  have hz : ∀ x u, ν u * (x - p x) u = 0 := fun x u ↦
    ((mem_degenerateKer_iff G B ω μ ν _).mp (sub_projWellDefined_mem_degenerateKer G B ω μ ν x)).2 u
  simp only [weightedNodeBilin_eq_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfu : ν u * f u = ν u * p f u := sub_eq_zero.mp (by
    have := hz f u; rw [Pi.sub_apply] at this; linarith)
  have hgu : ν u * g u = ν u * p g u := sub_eq_zero.mp (by
    have := hz g u; rw [Pi.sub_apply] at this; linarith)
  linear_combination p g u * hfu.symm + f u * hgu.symm
private lemma symm_bilin_cauchy_schwarz {X : Type*} [AddCommGroup X] [Module ℝ X] (B :
    LinearMap.BilinForm ℝ X) (hB : B.IsSymm) (hnn : ∀ x, 0 ≤ B x x) (f g : X) : (B f g) ^ 2 ≤ B f f
    * B g g := by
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
/-- Positive-definite pencil sum `⟨Δ_μ f, g⟩ + ⟨ν ⊙ f, g⟩` on `wellDefinedSubspace`. -/
noncomputable def pencilTotalBilin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) : LinearMap.BilinForm ℝ
    (InternalNode B → ℝ) := weightedGradBilin G B ω μ + weightedNodeBilin B ν
lemma pencilTotalBilin_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V →
    V → ℝ) (μ : G.edgeSet → ℝ) (ν f g : InternalNode B → ℝ) : pencilTotalBilin G B ω μ ν f g =
    weightedGradBilin G B ω μ f g + weightedNodeBilin B ν f g := by rfl
lemma pencilTotalBilin_isSymm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω :
    V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) : (pencilTotalBilin G B ω μ ν).IsSymm :=
    ⟨fun f g ↦ by simp only [pencilTotalBilin_def]; rw [(weightedGradBilin_isSymm G B ω μ).eq f g,
    (weightedNodeBilin_isSymm B ν).eq f g]⟩
theorem pencilTotalBilin_isPosDefOn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ} (hμ :
    IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) :
    (pencilTotalBilin G B ω μ ν).IsPosDefOn (wellDefinedSubspace G B ω μ ν) := by
  classical
  intro f hf hfne
  refine lt_of_le_of_ne (add_nonneg (weightedGradBilin_nonneg B ω hμ f)
    (weightedNodeBilin_nonneg hν f)) fun h0 ↦ hfne ?_
  rw [pencilTotalBilin_def] at h0
  have hg0 : weightedGradBilin G B ω μ f f = 0 := by
    linarith [weightedGradBilin_nonneg B ω hμ f, weightedNodeBilin_nonneg hν f]
  have hn0 : weightedNodeBilin B ν f f = 0 := by linarith
  have hker : f ∈ degenerateKer G B ω μ ν := by
    refine ⟨fun u ↦ ?_, mul_eq_zero_of_weightedNodeNormSq_eq_zero hν
      ((weightedNodeBilin_self B ν f).symm.trans hn0)⟩
    have hbil : ∀ g : InternalNode B → ℝ, g ⬝ᵥ weightedLaplacian G B ω μ f = 0 := fun g ↦ by
      rw [← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω]
      have hcs := symm_bilin_cauchy_schwarz (weightedGradBilin G B ω μ)
        (weightedGradBilin_isSymm G B ω μ) (weightedGradBilin_nonneg B ω hμ) f g
      rw [hg0, zero_mul] at hcs; nlinarith [sq_nonneg (weightedGradBilin G B ω μ f g)]
    simpa using hbil (Pi.single u 1)
  have horth := hf f hker; rw [dotProduct] at horth
  ext u; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
    mul_self_nonneg (f v)).mp horth u (Finset.mem_univ u))
/-- `k`-th Courant–Fischer eigenvalue `σ_k ∈ [0, 1]` of the resolvent pencil. -/
noncomputable def resolventEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k :
    ℕ) : ℝ := (weightedGradBilin G B ω μ).courantFischer
    (pencilTotalBilin G B ω μ ν) (wellDefinedSubspace G B ω μ ν) k
lemma resolventEigenvalue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k : ℕ)
    : resolventEigenvalue G B ω μ ν k = (weightedGradBilin G B ω μ).courantFischer (pencilTotalBilin
    G B ω μ ν) (wellDefinedSubspace G B ω μ ν) k := by rfl
/-- `k`-th finite weighted Laplacian eigenvalue `λ_k = σ_k / (1 - σ_k)` (`Main.tex:402`). -/
noncomputable def weightedEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k :
    ℕ) : ℝ := resolventEigenvalue G B ω μ ν k / (1 - resolventEigenvalue G B ω μ ν k)
lemma weightedEigenvalue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k : ℕ)
    : weightedEigenvalue G B ω μ ν k = resolventEigenvalue G B ω μ ν k / (1 - resolventEigenvalue G
    B ω μ ν k) := by rfl
/-- `k`-th extended-real weighted Laplacian eigenvalue in `[0, ∞]` (`Main.tex:380, 402`). -/
noncomputable def weightedEigenvalueEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    (k : ℕ) : EReal :=
  if k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) then
    if resolventEigenvalue G B ω μ ν k < 1 then (weightedEigenvalue G B ω μ ν k : EReal) else ⊤
  else ⊤
lemma weightedEigenvalueEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k : ℕ)
    : weightedEigenvalueEReal G B ω μ ν k = if k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)
    then if resolventEigenvalue G B ω μ ν k < 1 then (weightedEigenvalue G B ω μ ν k : EReal) else ⊤
    else ⊤ := by rfl
/-- Generalized `(μ, ν)`-weighted Laplacian eigenspace `{f | Δ_μ f = λ diag(ν) f}`
(`Main.tex:417`). -/
noncomputable def weightedEigenspace [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) :
    Submodule ℝ (InternalNode B → ℝ) where
  carrier := {f | ∀ u, weightedLaplacian G B ω μ f u = lam * ν u * f u}
  add_mem' {f g} hf hg u := by
    rw [weightedLaplacian_add, Pi.add_apply, Pi.add_apply, hf u, hg u]; ring
  zero_mem' u := by rw [weightedLaplacian_zero, Pi.zero_apply, mul_zero]
  smul_mem' c {f} hf u := by
    rw [weightedLaplacian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf u]; ring
@[simp, grind =] lemma mem_weightedEigenspace_iff [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) (f :
    InternalNode B → ℝ) : f ∈ weightedEigenspace G B ω μ ν lam ↔ ∀ u, weightedLaplacian G B ω μ f u
    = lam * ν u * f u := by rfl
/-- Expanded multiplicity `mult(λ) = dim {f | Δ_μ f = λ diag(ν) f}` (`Main.tex:417`). -/
noncomputable def weightedMultiplicity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) : ℕ :=
  Module.finrank ℝ (weightedEigenspace G B ω μ ν lam)
lemma weightedMultiplicity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω :
    V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) : weightedMultiplicity G B ω μ
    ν lam = Module.finrank ℝ (weightedEigenspace G B ω μ ν lam) := by rfl
private lemma inner_toEuclideanLin_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪M.toEuclideanLin x, y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, x.ofLp
    i * y.ofLp j * M i j := by
  rw [PiLp.inner_apply]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M j i = M i j := hM.apply i j; rw [hij]; ring
private lemma toEuclideanLin_isSymmetric {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [inner_toEuclideanLin_of_isSymm hM, real_inner_comm, inner_toEuclideanLin_of_isSymm hM,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := hM.apply i j; rw [hij]; ring
private lemma bilinear_sum_basis_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (B :
    LinearMap.BilinForm ℝ X) (hB : B.IsSymm) {n : ℕ} (v : Fin n → X) (a b : Fin n → ℝ) : B (∑ i :
    Fin n, a i • v i) (∑ j : Fin n, b j • v j) = ∑ i : Fin n, ∑ j : Fin n, a i * b j * B (v i) (v j)
    := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hB.eq (v j) (v i)]; ring
/-- Abstract simultaneous diagonalization of a symmetric nonnegative form `A ≤ B_tot` against a
`B_tot` positive definite on `W`. -/
lemma exists_abstract_pencil_spectral_decomp {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] (A B_tot : LinearMap.BilinForm ℝ X)
    (hA_symm : A.IsSymm) (hB_symm : B_tot.IsSymm) (hB_pos : B_tot.IsPosDefOn W)
    (hA_nn : ∀ x, 0 ≤ A x x) (hA_le : ∀ x, A x x ≤ B_tot x x) :
    let N := Module.finrank ℝ W
    ∃ (v : Fin N → X) (σ : Fin N → ℝ),
      (∀ i, v i ∈ W) ∧ Monotone σ ∧ (∀ i, 0 ≤ σ i ∧ σ i ≤ 1) ∧
      (∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j, A (v i) (v j) = if i = j then σ i else 0) ∧
      (∀ y ∈ W, y = ∑ i : Fin N, (B_tot (v i) y) • v i) ∧
      (∀ k : ℕ, (hk : k < N) → A.courantFischer B_tot W k = σ ⟨k, hk⟩) := by
  classical
  set N := Module.finrank ℝ W
  let b₀ : Module.Basis (Fin N) ℝ W := Module.finBasisOfFinrankEq ℝ W rfl
  let M_tot : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ B_tot (b₀ i).1 (b₀ j).1
  have hM_tot : M_tot.IsSymm := Matrix.ext fun i j ↦ by
    simpa [M_tot] using hB_symm.eq (b₀ j).1 (b₀ i).1
  have hT_tot := toEuclideanLin_isSymmetric hM_tot
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let u_tot := hT_tot.eigenvectorBasis hn
  have hd_pos : ∀ k : Fin N, 0 < hT_tot.eigenvalues hn k := fun k ↦ by
    have hne_w : (∑ m : Fin N, (u_tot k).ofLp m • (b₀ m).1) ≠ 0 := fun h0 ↦
      u_tot.orthonormal.ne_zero k (PiLp.ext fun m ↦ Fintype.linearIndependent_iff.mp
        b₀.linearIndependent _ (Subtype.ext (by simpa using h0) :
          (∑ m, (u_tot k).ofLp m • b₀ m) = 0) m)
    have hpos := hB_pos _ (W.sum_mem fun m _ ↦ W.smul_mem _ (b₀ m).2) hne_w
    rw [bilinear_sum_basis_eq B_tot hB_symm] at hpos
    have hinner := inner_toEuclideanLin_of_isSymm hM_tot (u_tot k) (u_tot k)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left, real_inner_self_eq_norm_sq,
      u_tot.orthonormal.1 k] at hinner
    simp only [M_tot, Matrix.of_apply, one_pow, mul_one, RCLike.conj_to_real] at hinner
    have hinner' : hT_tot.eigenvalues hn k =
        ∑ i, ∑ j, (u_tot k).ofLp i * (u_tot k).ofLp j * B_tot (b₀ i).1 (b₀ j).1 := hinner
    linarith
  let b_wd : Fin N → X :=
    fun k ↦ (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) • ∑ m, (u_tot k).ofLp m • (b₀ m).1
  have hb_mem : ∀ k, b_wd k ∈ W := fun k ↦ W.smul_mem _ (W.sum_mem fun m _ ↦ W.smul_mem _ (b₀ m).2)
  have hb_orth : ∀ k l, B_tot (b_wd k) (b_wd l) = if k = l then 1 else 0 := fun k l ↦ by
    simp only [b_wd, map_smul, LinearMap.smul_apply, smul_eq_mul,
      bilinear_sum_basis_eq B_tot hB_symm]
    have h1 := inner_toEuclideanLin_of_isSymm hM_tot (u_tot k) (u_tot l)
    rw [hT_tot.apply_eigenvectorBasis hn k, inner_smul_left,
      orthonormal_iff_ite.mp u_tot.orthonormal k l] at h1
    simp only [M_tot, Matrix.of_apply, RCLike.conj_to_real] at h1; rw [← h1]; split_ifs with hkl
    · subst hkl
      have hpow : (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) *
          (hT_tot.eigenvalues hn k) ^ (-(1 / 2 : ℝ)) = (hT_tot.eigenvalues hn k)⁻¹ := by
        rw [← Real.rpow_add (hd_pos k)]; norm_num; exact Real.rpow_neg_one _
      linear_combination (hT_tot.eigenvalues hn k) * hpow + mul_inv_cancel₀ (hd_pos k).ne'
    · simp
  let M_A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ A (b_wd i) (b_wd j)
  have hM_A : M_A.IsSymm := Matrix.ext fun i j ↦ by simpa [M_A] using hA_symm.eq (b_wd j) (b_wd i)
  have hT_A := toEuclideanLin_isSymmetric hM_A; let u_A := hT_A.eigenvectorBasis hn
  let σ : Fin N → ℝ := fun i ↦ hT_A.eigenvalues hn i.rev
  let v : Fin N → X := fun i ↦ ∑ m : Fin N, (u_A i.rev).ofLp m • b_wd m
  have hv_mem : ∀ i, v i ∈ W := fun i ↦ W.sum_mem fun m _ ↦ W.smul_mem _ (hb_mem m)
  have hv_tot : ∀ i j, B_tot (v i) (v j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [v, bilinear_sum_basis_eq B_tot hB_symm, hb_orth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h1 : ⟪u_A i.rev, u_A j.rev⟫_ℝ = ∑ m, (u_A i.rev).ofLp m * (u_A j.rev).ofLp m := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [← h1, orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev]; simp [Fin.rev_inj]
  have hv_A : ∀ i j, A (v i) (v j) = if i = j then σ i else 0 := fun i j ↦ by
    simp only [v, bilinear_sum_basis_eq A hA_symm]
    have h1 := inner_toEuclideanLin_of_isSymm hM_A (u_A i.rev) (u_A j.rev)
    rw [hT_A.apply_eigenvectorBasis hn i.rev, inner_smul_left,
      orthonormal_iff_ite.mp u_A.orthonormal i.rev j.rev] at h1
    simp only [M_A, Matrix.of_apply, RCLike.conj_to_real, Fin.rev_inj] at h1
    simpa [σ] using h1.symm
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by
    have h1 := hA_nn (v i); have h2 := hA_le (v i)
    rw [hv_A i i] at h1 h2; rw [hv_tot i i] at h2; simp_all
  have hspan : ∀ y ∈ W, y = ∑ i : Fin N, (B_tot (v i) y) • v i := fun y hy ↦ by
    let vSub : Fin N → W := fun i ↦ ⟨v i, hv_mem i⟩
    have hli : LinearIndependent ℝ vSub :=
      (LinearMap.BilinForm.linearIndependent_of_b_orthonormal B_tot hv_tot).of_comp W.subtype
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      ((Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin])) ▸
        Submodule.mem_top : (⟨y, hy⟩ : W) ∈ Submodule.span ℝ (Set.range vSub))
    have hy_eq : y = ∑ i : Fin N, c i • v i := by simpa [vSub] using congrArg Subtype.val hc.symm
    refine hy_eq.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) ?_)
    rw [hy_eq, map_sum]; simp only [map_smul, smul_eq_mul, hv_tot, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hσ_mono : Monotone σ := fun _ _ hij ↦ hT_A.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)
  refine ⟨v, σ, hv_mem, hσ_mono, hσ_b, hv_tot, hv_A, hspan, fun k hk ↦ ?_⟩
  refine A.courantFischer_eq_eigenvalue_of_b_orthonormal hB_pos
    (fun _ _ hij ↦ hσ_mono (show (⟨_, _⟩ : Fin N) ≤ ⟨_, _⟩ from hij))
    (fun i : Fin (k + 1) ↦ ⟨hv_mem ⟨i.1, by omega⟩, fun y hy ↦ by
      nth_rw 1 [hspan y hy]; rw [map_sum]; simp only [map_smul, smul_eq_mul, hv_A, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hv_tot ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    fun w hw hwo ↦ ?_
  rw [hspan w hw]; simp only [bilinear_sum_basis_eq A hA_symm, bilinear_sum_basis_eq B_tot hB_symm,
    hv_A, hv_tot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hmk : m.1 < k
  · have h0 := hwo ⟨m.1, hmk⟩; simp only [Fin.val_castSucc] at h0; simp [h0]
  · have hle : σ ⟨k, hk⟩ ≤ σ m := hσ_mono (Fin.le_def.mpr (by change k ≤ m.1; omega))
    simp only [Fin.val_last] at *; nlinarith [hle, sq_nonneg (B_tot (v m) w)]
/-- Simultaneous spectral decomposition of the degenerate `(μ, ν)`-weighted Laplacian pencil on
`wellDefinedSubspace G B ω μ ν` (`Main.tex:378-421`). -/
theorem exists_simultaneous_spectral_basis [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet →
    ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) : ∃ (r
    : ℕ) (_ : r ≤ Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)) (f : Fin r → (InternalNode B →
    ℝ)) (e_inf : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r) → (InternalNode B → ℝ)),
    (∀ i : Fin r, f i ∈ wellDefinedSubspace G B ω μ ν ∧ resolventEigenvalue G B ω μ ν i.1 < 1 ∧
    IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue G B ω μ ν i.1) (f i) ∧ 0 ≤
    weightedEigenvalue G B ω μ ν i.1) ∧ Monotone (fun i : Fin r ↦ weightedEigenvalue G B ω μ ν i.1)
    ∧ (∀ i j : Fin r, weightedNodeBilin B ν (f i) (f j) = if i = j then 1 else 0) ∧ (∀ i j : Fin r,
    weightedGradBilin G B ω μ (f i) (f j) = if i = j then weightedEigenvalue G B ω μ ν i.1 else 0) ∧
    (∀ j : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r), e_inf j ∈ wellDefinedSubspace
    G B ω μ ν ∧ resolventEigenvalue G B ω μ ν (r + j.1) = 1 ∧ weightedEigenvalueEReal G B ω μ ν (r +
    j.1) = ⊤ ∧ (∀ y : InternalNode B → ℝ, weightedNodeBilin B ν (e_inf j) y = 0)) ∧ (∀ j₁ j₂ : Fin
    (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r), weightedGradBilin G B ω μ (e_inf j₁)
    (e_inf j₂) = if j₁ = j₂ then 1 else 0) ∧ (∀ (i : Fin r) (j : Fin (Module.finrank ℝ
    (wellDefinedSubspace G B ω μ ν) - r)), weightedGradBilin G B ω μ (f i) (e_inf j) = 0) ∧ (∀ x ∈
    wellDefinedSubspace G B ω μ ν, x = ∑ i : Fin r, (weightedNodeBilin B ν (f i) x) • f i + ∑ j :
    Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r), (weightedGradBilin G B ω μ (e_inf j)
    x) • e_inf j) ∧ (∀ lam : ℝ, weightedMultiplicity G B ω μ ν lam = (Finset.univ.filter fun i : Fin
    r ↦ weightedEigenvalue G B ω μ ν i.1 = lam).card + Module.finrank ℝ (degenerateKer G B ω μ ν))
    := by
  classical
  set W := wellDefinedSubspace G B ω μ ν; set N := Module.finrank ℝ W
  obtain ⟨v, σ, hv_mem, hσ_mono, hσ_b, hv_tot, hv_grad, hspan, hres⟩ :=
    exists_abstract_pencil_spectral_decomp W (weightedGradBilin G B ω μ)
      (pencilTotalBilin G B ω μ ν) (weightedGradBilin_isSymm G B ω μ)
      (pencilTotalBilin_isSymm G B ω μ ν) (pencilTotalBilin_isPosDefOn G B hω hμ hν)
      (weightedGradBilin_nonneg B ω hμ) fun x ↦ by
        simp only [pencilTotalBilin_def]; linarith [weightedNodeBilin_nonneg hν x]
  have hv_node : ∀ i j, weightedNodeBilin B ν (v i) (v j) = if i = j then 1 - σ i else 0 :=
    fun i j ↦ by
      have ht := hv_tot i j; simp only [pencilTotalBilin_def] at ht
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
  let f : Fin r → (InternalNode B → ℝ) := fun i ↦ (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) • v (idxF i)
  let e_inf : Fin (N - r) → (InternalNode B → ℝ) := fun j ↦ v (idxI j)
  have hpow_half : ∀ i : Fin r,
      (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) * (1 - σ (idxF i)) ^ (-(1 / 2 : ℝ)) =
        (1 - σ (idxF i))⁻¹ := fun i ↦ by
    rw [← Real.rpow_add (sub_pos.mpr (hσ_lt i))]; norm_num; exact Real.rpow_neg_one _
  have hf_node : ∀ i j : Fin r, weightedNodeBilin B ν (f i) (f j) = if i = j then 1 else 0 :=
    fun i j ↦ by
      simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_node, Fin.ext_iff, idxF]
      split_ifs with hij
      · obtain rfl : i = j := Fin.ext hij
        linear_combination (1 - σ (idxF i)) * hpow_half i +
          mul_inv_cancel₀ (sub_pos.mpr (hσ_lt i)).ne'
      · simp
  have hf_grad : ∀ i j : Fin r, weightedGradBilin G B ω μ (f i) (f j) =
      if i = j then weightedEigenvalue G B ω μ ν i.1 else 0 := fun i j ↦ by
    simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_grad, Fin.ext_iff, idxF]
    split_ifs with hij
    · obtain rfl : i = j := Fin.ext hij
      rw [weightedEigenvalue_def, resolventEigenvalue_def, hres i.1 (lt_of_lt_of_le i.2 hr),
        div_eq_mul_inv (σ (idxF i))]
      linear_combination σ (idxF i) * hpow_half i
    · simp
  have he_node : ∀ (j : Fin (N - r)) (y : InternalNode B → ℝ),
      weightedNodeBilin B ν (e_inf j) y = 0 := fun j y ↦
    (weightedNodeBilin_eq_sum B ν (e_inf j) y).trans (Finset.sum_eq_zero fun u _ ↦ by
      rw [mul_eq_zero_of_weightedNodeNormSq_eq_zero hν
        ((weightedNodeBilin_self B ν (e_inf j)).symm.trans (by simp [e_inf, hv_node, hσ_eq1 j])) u,
        zero_mul])
  have hfe_grad : ∀ (i : Fin r) (j : Fin (N - r)),
      weightedGradBilin G B ω μ (f i) (e_inf j) = 0 := fun i j ↦ by
    have ht : pencilTotalBilin G B ω μ ν (f i) (e_inf j) = 0 := by
      simp only [f, e_inf, map_smul, LinearMap.smul_apply, smul_eq_mul, hv_tot, Fin.ext_iff,
        idxF, idxI]; simp [show i.1 ≠ r + j.1 by omega]
    have hn := (weightedNodeBilin_isSymm B ν).eq (f i) (e_inf j); rw [he_node] at hn
    simp only [pencilTotalBilin_def, hn, add_zero] at ht; exact ht
  have hf_mem : ∀ i : Fin r, f i ∈ W := fun i ↦ W.smul_mem _ (hv_mem _)
  have hf_eig : ∀ i : Fin r,
      IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue G B ω μ ν i.1) (f i) := by
    intro i; rw [isWeightedLaplacianEigenpair_iff]
    refine ⟨fun h0 ↦ by have := hf_node i i; simp [h0] at this, fun u ↦ ?_⟩
    have hdiff : ∀ w : InternalNode B → ℝ, w ⬝ᵥ (weightedLaplacian G B ω μ (f i) -
        fun u ↦ weightedEigenvalue G B ω μ ν i.1 * ν u * f i u) = 0 := fun w ↦ by
      let pw := projWellDefined G B ω μ ν w
      have h1 : w ⬝ᵥ weightedLaplacian G B ω μ (f i) = pw ⬝ᵥ weightedLaplacian G B ω μ (f i) := by
        rw [← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
          ← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
          ← weightedGradBilin_projWellDefined G B hω μ ν (f i) w,
          projWellDefined_eq_self_of_mem G B ω μ ν (hf_mem i)]
      have h2 : w ⬝ᵥ (fun u ↦ weightedEigenvalue G B ω μ ν i.1 * ν u * f i u) =
          pw ⬝ᵥ (fun u ↦ weightedEigenvalue G B ω μ ν i.1 * ν u * f i u) := by
        rw [dotProduct_mul_weight_eq, dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν).eq,
          (weightedNodeBilin_isSymm B ν).eq pw,
          ← weightedNodeBilin_projWellDefined G B ω μ ν (f i) w,
          projWellDefined_eq_self_of_mem G B ω μ ν (hf_mem i)]
      rw [dotProduct_sub, h1, h2, ← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
        hspan pw (projWellDefined_mem G B ω μ ν w)]
      simp only [map_sum, map_smul, smul_eq_mul]
      have hpair : ∀ m : Fin N, weightedGradBilin G B ω μ (f i) (v m) =
          weightedEigenvalue G B ω μ ν i.1 * weightedNodeBilin B ν (f i) (v m) := fun m ↦ by
        by_cases hmr : m.1 < r
        · have hvm : v m = (1 - σ (idxF ⟨m.1, hmr⟩)) ^ (1 / 2 : ℝ) • f ⟨m.1, hmr⟩ := by
            simp only [f, idxF, smul_smul, ← Real.rpow_add (sub_pos.mpr (hσ_lt ⟨m.1, hmr⟩))]
            norm_num
          rw [hvm, map_smul (weightedGradBilin G B ω μ (f i)),
            map_smul (weightedNodeBilin B ν (f i)), smul_eq_mul, smul_eq_mul,
            hf_grad, hf_node]; split_ifs <;> ring
        · have hvm : v m = e_inf ⟨m.1 - r, by omega⟩ := by
            simp [e_inf, idxI, Nat.add_sub_of_le (not_lt.mp hmr)]
          rw [hvm, hfe_grad, (weightedNodeBilin_isSymm B ν).eq, he_node, mul_zero]
      rw [sum_dotProduct, sub_eq_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [smul_dotProduct, smul_eq_mul, hpair m, dotProduct_mul_weight_eq,
          (weightedNodeBilin_isSymm B ν).eq]
    have h0 := hdiff (Pi.single u 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0; exact sub_eq_zero.mp h0
  have hexp_W : ∀ x ∈ W, x = ∑ i : Fin r, (weightedNodeBilin B ν (f i) x) • f i +
      ∑ j : Fin (N - r), (weightedGradBilin G B ω μ (e_inf j) x) • e_inf j := by
    intro x hx
    let eSum : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    nth_rw 1 [hspan x hx]
    rw [← Equiv.sum_comp eSum (fun k ↦ (pencilTotalBilin G B ω μ ν (v k) x) • v k),
      Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show eSum (Sum.inl i) = idxF i by ext; simp [eSum, idxF]]
      simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
      have htot_v : pencilTotalBilin G B ω μ ν (v (idxF i)) x =
          (1 / (1 - σ (idxF i))) * weightedNodeBilin B ν (v (idxF i)) x := by
        rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_iff (sub_pos.mpr (hσ_lt i)).ne']
        nth_rw 1 [hspan x hx]; rw [map_sum]
        simp only [map_smul, smul_eq_mul, hv_node, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [htot_v, mul_comm ((1 - σ (idxF i)) ^ _), mul_assoc (weightedNodeBilin B ν _ x),
        ← Real.rpow_add (sub_pos.mpr (hσ_lt i))]; norm_num; rw [Real.rpow_neg_one, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show eSum (Sum.inr j) = idxI j by ext; simp [eSum, idxI]]
      change (weightedGradBilin G B ω μ (v (idxI j)) x +
        weightedNodeBilin B ν (e_inf j) x) • v (idxI j) = _
      rw [he_node j x, add_zero]
  have hres_i : ∀ i : Fin r, resolventEigenvalue G B ω μ ν i.1 = σ (idxF i) :=
    fun i ↦ hres i.1 (lt_of_lt_of_le i.2 hr)
  refine ⟨r, hr, f, e_inf, fun i ↦ ⟨hf_mem i, (hres_i i).trans_lt (hσ_lt i), hf_eig i, by
      rw [weightedEigenvalue_def, hres_i i]
      exact div_nonneg (hσ_b _).1 (sub_nonneg.mpr (hσ_lt i).le)⟩, fun i j hij ↦ by
      dsimp only; rw [weightedEigenvalue_def, weightedEigenvalue_def, hres_i i, hres_i j,
        div_le_div_iff₀ (sub_pos.mpr (hσ_lt i)) (sub_pos.mpr (hσ_lt j))]
      nlinarith [hσ_mono (show idxF i ≤ idxF j from hij), (hσ_b (idxF i)).1],
    hf_node, hf_grad, fun j ↦ by
      have hrj : r + j.1 < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) := by
        dsimp [N, W] at *; omega
      have hres1 : resolventEigenvalue G B ω μ ν (r + j.1) = 1 := (hres _ hrj).trans (hσ_eq1 j)
      refine ⟨hv_mem _, hres1, ?_, he_node j⟩; simp [weightedEigenvalueEReal_def, hrj, hres1],
    fun j₁ j₂ ↦ by simp [e_inf, hv_grad, hσ_eq1 j₁, idxI, Fin.ext_iff],
    hfe_grad, hexp_W, fun lam ↦ ?_⟩
  let E_lam := weightedEigenspace G B ω μ ν lam; let W_lam := E_lam ⊓ W
  let K := degenerateKer G B ω μ ν
  have hK_le : K ≤ E_lam := fun z hz u ↦ by
    rw [((mem_degenerateKer_iff G B ω μ ν z).mp hz).1 u, mul_assoc,
      ((mem_degenerateKer_iff G B ω μ ν z).mp hz).2 u, mul_zero]
  have hdisj : Disjoint W_lam K := Submodule.disjoint_def.mpr fun z hzw hzk ↦ by
    ext u; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_self_nonneg (z w)).mp (hzw.2 z hzk) u (Finset.mem_univ u))
  have hsup : W_lam ⊔ K = E_lam := le_antisymm (sup_le inf_le_left hK_le) fun g hg ↦ by
    have hsub := sub_projWellDefined_mem_degenerateKer G B ω μ ν g
    exact add_sub_cancel (projWellDefined G B ω μ ν g) g ▸ Submodule.add_mem_sup
      ⟨sub_sub_cancel g (projWellDefined G B ω μ ν g) ▸ E_lam.sub_mem hg (hK_le hsub),
        projWellDefined_mem G B ω μ ν g⟩ hsub
  have hfin_eq : Module.finrank ℝ E_lam = Module.finrank ℝ W_lam + Module.finrank ℝ K := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W_lam K
    rwa [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hmod
  let I_lam := Finset.univ.filter fun i : Fin r ↦ weightedEigenvalue G B ω μ ν i.1 = lam
  have hspan_lam : W_lam = Submodule.span ℝ (f '' (I_lam : Set (Fin r))) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · rcases hx with ⟨hx_eig, hx_W⟩; rw [hexp_W x hx_W]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
        (Submodule.sum_mem _ fun j _ ↦ ?_)
      · by_cases hi : i ∈ I_lam
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
        · have h1 : weightedGradBilin G B ω μ (f i) x = lam * weightedNodeBilin B ν (f i) x := by
            rw [(weightedGradBilin_isSymm G B ω μ).eq,
              weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
              show weightedLaplacian G B ω μ x = fun u ↦ lam * ν u * x u from funext hx_eig,
              dotProduct_mul_weight_eq]
          have h2 : weightedGradBilin G B ω μ (f i) x =
              weightedEigenvalue G B ω μ ν i.1 * weightedNodeBilin B ν (f i) x := by
            rw [weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
              show weightedLaplacian G B ω μ (f i) =
                fun u ↦ weightedEigenvalue G B ω μ ν i.1 * ν u * f i u from funext (hf_eig i).eq,
              dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν).eq]
          have hfb0 : weightedNodeBilin B ν (f i) x = 0 :=
            (mul_eq_zero.mp (by linarith)).resolve_left
              (sub_ne_zero.mpr fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
          rw [hfb0, zero_smul]; exact Submodule.zero_mem _
      · have h1 : weightedGradBilin G B ω μ (e_inf j) x = 0 := by
          rw [(weightedGradBilin_isSymm G B ω μ).eq,
            weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
            show weightedLaplacian G B ω μ x = fun u ↦ lam * ν u * x u from funext hx_eig,
            dotProduct_mul_weight_eq, he_node j x, mul_zero]
        rw [h1, zero_smul]; exact Submodule.zero_mem _
    · intro y hy; rcases hy with ⟨i, hi, rfl⟩
      exact ⟨fun u ↦ by rw [(hf_eig i).eq u, (Finset.mem_filter.mp hi).2], hf_mem i⟩
  have hli : LinearIndependent ℝ (fun i : I_lam ↦ f i.1) :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedNodeBilin B ν)
      fun a b ↦ by rw [hf_node a.1 b.1]; congr 1; exact propext Subtype.ext_iff.symm
  rw [weightedMultiplicity_def, hfin_eq, hspan_lam,
    show f '' (I_lam : Set (Fin r)) = Set.range (fun i : I_lam ↦ f i.1) by ext; simp,
    finrank_span_eq_card hli, Fintype.card_coe]
private lemma spectral_basis_quad_forms [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
    {r : ℕ} {f : Fin r → (InternalNode B → ℝ)} {e_inf : Fin (Module.finrank ℝ (wellDefinedSubspace G
    B ω μ ν) - r) → (InternalNode B → ℝ)} (hf_node : ∀ i j : Fin r, weightedNodeBilin B ν (f i) (f
    j) = if i = j then 1 else 0) (hf_grad : ∀ i j : Fin r, weightedGradBilin G B ω μ (f i) (f j) =
    if i = j then weightedEigenvalue G B ω μ ν i.1 else 0) (he_node : ∀ j y, weightedNodeBilin B ν
    (e_inf j) y = 0) (he_grad : ∀ j₁ j₂, weightedGradBilin G B ω μ (e_inf j₁) (e_inf j₂) = if j₁ =
    j₂ then 1 else 0) (hfe_grad : ∀ i j, weightedGradBilin G B ω μ (f i) (e_inf j) = 0) {x :
    InternalNode B → ℝ} (hx : x = ∑ i : Fin r, (weightedNodeBilin B ν (f i) x) • f i + ∑ j : Fin
    (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r), (weightedGradBilin G B ω μ (e_inf j) x)
    • e_inf j) : weightedNodeNormSq B ν x = ∑ i : Fin r, (weightedNodeBilin B ν (f i) x) ^ 2 ∧
    weightedGradNormSq G B ω μ x = ∑ i : Fin r, (weightedNodeBilin B ν (f i) x) ^ 2 *
    weightedEigenvalue G B ω μ ν i.1 + ∑ j : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) -
    r), (weightedGradBilin G B ω μ (e_inf j) x) ^ 2 := by
  have he_node' : ∀ j y, weightedNodeBilin B ν y (e_inf j) = 0 :=
    fun j y ↦ (weightedNodeBilin_isSymm B ν).eq y (e_inf j) ▸ he_node j y
  have hfe_grad' : ∀ j i, weightedGradBilin G B ω μ (e_inf j) (f i) = 0 :=
    fun j i ↦ (weightedGradBilin_isSymm G B ω μ).eq (e_inf j) (f i) ▸ hfe_grad i j
  refine ⟨?_, ?_⟩
  · rw [← weightedNodeBilin_self]; conv_lhs => rw [hx]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hf_node, he_node, he_node']; simp [mul_ite, sq]
  · rw [← weightedGradBilin_self]; conv_lhs => rw [hx]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hf_grad, he_grad, hfe_grad, hfe_grad']
    simp [mul_ite, sq, mul_assoc]
/-- Extended-real Courant–Fischer min-max characterization (`Main.tex:401-406`). -/
theorem weightedEigenvalueEReal_eq_courantFischer [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ :
    G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight
    B ν) {k : ℕ} (hk : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)) :
    weightedEigenvalueEReal G B ω μ ν k = sInf ((fun W : Submodule ℝ (InternalNode B → ℝ) ↦ sSup
    (weightedRayleighEReal G B ω μ ν '' {g : InternalNode B → ℝ | g ∈ W ∧ g ≠ 0})) '' {W : Submodule
    ℝ (InternalNode B → ℝ) | W ≤ wellDefinedSubspace G B ω μ ν ∧ Module.Finite ℝ W ∧ Module.finrank
    ℝ W = k + 1}) := by
  classical
  set W₀ := wellDefinedSubspace G B ω μ ν; set N := Module.finrank ℝ W₀
  obtain ⟨r, hr, f, e_inf, hf_spec, hf_mono, hf_node, hf_grad, he_spec, he_grad, hfe_grad,
    hdecomp, _⟩ := exists_simultaneous_spectral_basis G B hω hμ hν
  let 𝒜 := {W : Submodule ℝ (InternalNode B → ℝ) |
    W ≤ W₀ ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1}
  have hray_ereal : ∀ g ∈ W₀, g ≠ 0 →
      (weightedNodeNormSq B ν g = 0 ∧ weightedRayleighEReal G B ω μ ν g = ⊤) ∨
      (0 < weightedNodeNormSq B ν g ∧
        weightedRayleighEReal G B ω μ ν g = (weightedRayleigh G B ω μ ν g : EReal)) :=
    fun g hg hgne ↦ by
      by_cases hng : weightedNodeNormSq B ν g = 0
      · have htot := pencilTotalBilin_isPosDefOn G B hω hμ hν g hg hgne
        simp only [pencilTotalBilin_def, weightedGradBilin_self, weightedNodeBilin_self, hng,
          add_zero] at htot
        exact Or.inl ⟨hng, by simp [weightedRayleighEReal_def, hng, htot.ne']⟩
      · exact Or.inr ⟨lt_of_le_of_ne (weightedNodeNormSq_nonneg hν g) (Ne.symm hng),
          by simp [weightedRayleighEReal_def, hng]⟩
  have hquad_exp := fun g hg ↦ spectral_basis_quad_forms G B hf_node hf_grad
    (fun j y ↦ (he_spec j).2.2.2 y) he_grad hfe_grad (hdecomp g hg)
  by_cases hkr : k < r
  · rw [weightedEigenvalueEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hf_spec ⟨k, hkr⟩).2.1 h)]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_; rintro _ ⟨W, ⟨hWW₀, _, hDimW⟩, rfl⟩
      obtain ⟨v, hvW, hvne, hv_orth⟩ :=
        LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank (weightedNodeBilin B ν)
          (by omega : k < Module.finrank ℝ W) (fun i : Fin k ↦ f ⟨i.1, by omega⟩)
      refine le_trans ?_ (le_sSup ⟨v, ⟨hvW, hvne⟩, rfl⟩)
      rcases hray_ereal v (hWW₀ hvW) hvne with ⟨_, htop⟩ | ⟨hpos_n, heq_r⟩
      · rw [htop]; exact le_top
      · rw [heq_r]; norm_cast; rw [weightedRayleigh_def, le_div_iff₀ hpos_n]
        obtain ⟨hn_exp, hg_exp⟩ := hquad_exp v (hWW₀ hvW); rw [hn_exp, hg_exp, Finset.mul_sum]
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hik : i.1 < k
        · simp [hv_orth ⟨i.1, hik⟩]
        · nlinarith [hf_mono (show (⟨k, hkr⟩ : Fin r) ≤ i by simp [Fin.le_def]; omega),
            sq_nonneg (weightedNodeBilin B ν (f i) v)]
    · let fSub : Fin (k + 1) → (InternalNode B → ℝ) := fun i ↦ f ⟨i.1, by omega⟩
      have hli : LinearIndependent ℝ fSub :=
        LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedNodeBilin B ν)
          fun a b ↦ by simpa [fSub, Fin.ext_iff] using hf_node ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
      refine sInf_le_of_le ⟨Submodule.span ℝ (Set.range fSub),
        ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hf_spec _).1),
          Module.Finite.span_of_finite ℝ (Set.finite_range fSub),
          by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩ (sSup_le ?_)
      rintro _ ⟨g, ⟨hgWk, hgne⟩, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hgWk
      have hgn : weightedNodeNormSq B ν (∑ i, c i • fSub i) = ∑ i : Fin (k + 1), (c i) ^ 2 := by
        rw [← weightedNodeBilin_self]; simp only [fSub, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hf_node]; simp [Fin.val_inj, mul_ite, sq]
      have hgg : weightedGradNormSq G B ω μ (∑ i, c i • fSub i) =
          ∑ i : Fin (k + 1), (c i) ^ 2 * weightedEigenvalue G B ω μ ν i.1 := by
        rw [← weightedGradBilin_self]; simp only [fSub, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hf_grad]; simp [Fin.val_inj, mul_ite, sq, mul_assoc]
      have hpos_n : 0 < weightedNodeNormSq B ν (∑ i, c i • fSub i) := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by by_contra! hall; apply hgne; simp [hall]
        rw [hgn]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
      rw [((hray_ereal _ (Submodule.span_le.mpr
          (by rintro _ ⟨i, rfl⟩; exact (hf_spec _).1) hgWk) hgne).resolve_left
          fun h ↦ hpos_n.ne' h.1).2,
        EReal.coe_le_coe_iff, weightedRayleigh_def, div_le_iff₀ hpos_n, hgg, hgn, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := hf_mono (show (⟨i.1, by omega⟩ : Fin r) ≤ ⟨k, hkr⟩ by simp [Fin.le_def]; omega)
      nlinarith [sq_nonneg (c i)]
  · have hkr_lt : k - r < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r := by
      dsimp [N, W₀] at hk; omega
    rw [show k = r + (k - r) from (Nat.add_sub_of_le (not_lt.mp hkr)).symm,
      (he_spec ⟨k - r, hkr_lt⟩).2.2.1, eq_comm]
    refine eq_top_iff.mpr (le_sInf ?_); rintro _ ⟨W, ⟨hWW₀, _, hDimW⟩, rfl⟩
    obtain ⟨v, hvW, hvne, hv_orth⟩ :=
      LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank (weightedNodeBilin B ν)
        (by omega : r < Module.finrank ℝ W) f
    refine le_sSup ⟨v, ⟨hvW, hvne⟩, ?_⟩
    have hn0 : weightedNodeNormSq B ν v = 0 :=
      (hquad_exp v (hWW₀ hvW)).1.trans (Finset.sum_eq_zero fun i _ ↦ by simp [hv_orth i])
    exact ((hray_ereal v (hWW₀ hvW) hvne).resolve_right fun h ↦ h.1.ne' hn0).2
private lemma weightedNodeNormSq_projWellDefined {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] (ω : V → V → ℝ) (μ : G.edgeSet → ℝ)
    (ν : InternalNode B → ℝ) (f : InternalNode B → ℝ) :
    weightedNodeNormSq B ν (projWellDefined G B ω μ ν f) = weightedNodeNormSq B ν f :=
  (weightedNodeBilin_self B ν _).symm.trans
    ((weightedNodeBilin_projWellDefined G B ω μ ν f f).trans (weightedNodeBilin_self B ν f))
/-- Variational lower bound `λ_{(μ,ν),0} ≤ ℛ_{2,μ,ν}(g)` (`Main.tex:920-922`). -/
theorem weightedEigenvalue_zero_le_weightedRayleigh [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ :
    G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight
    B ν) {g : InternalNode B → ℝ} (hg : 0 < weightedNodeNormSq B ν g) :
    weightedEigenvalue G B ω μ ν 0 ≤ weightedRayleigh G B ω μ ν g := by
  classical
  obtain ⟨r, _, f, e_inf, _, hf_mono, hf_node, hf_grad, he_spec, he_grad, hfe_grad, hdecomp, _⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ hν
  let pg := projWellDefined G B ω μ ν g
  obtain ⟨hn_exp, hg_exp⟩ := spectral_basis_quad_forms G B hf_node hf_grad
    (fun j y ↦ (he_spec j).2.2.2 y) he_grad hfe_grad (hdecomp pg (projWellDefined_mem G B ω μ ν g))
  have hpg_node := weightedNodeNormSq_projWellDefined G B ω μ ν g
  have hpg_grad := (weightedGradBilin_self G B ω μ pg).symm.trans
    ((weightedGradBilin_projWellDefined G B hω μ ν g g).trans (weightedGradBilin_self G B ω μ g))
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; rw [← hpg_node, hn_exp] at hg; simp at hg
  rw [weightedRayleigh_def, ← hpg_node, ← hpg_grad, le_div_iff₀ (hpg_node ▸ hg),
    hn_exp, hg_exp, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  nlinarith [hf_mono (show (⟨0, hr_pos⟩ : Fin r) ≤ i from Nat.zero_le _),
    sq_nonneg (weightedNodeBilin B ν (f i) pg)]
/-- Attainment of `weightedEigenvalue G B ω μ ν 0` when `ν ≠ 0`. -/
theorem exists_minimizer_weightedEigenvalue_zero [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ :
    G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight
    B ν) (hν_ne : ν ≠ 0) : ∃ f₀ : InternalNode B → ℝ, f₀ ∈ wellDefinedSubspace G B ω μ ν ∧
    IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue G B ω μ ν 0) f₀ ∧ weightedNodeNormSq
    B ν f₀ = 1 ∧ weightedRayleigh G B ω μ ν f₀ = weightedEigenvalue G B ω μ ν 0 := by
  classical
  obtain ⟨r, _, f, e_inf, hf_spec, _, hf_node, hf_grad, he_spec, he_grad, hfe_grad, hdecomp, _⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ hν
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; apply hν_ne; ext u; rw [Pi.zero_apply]
    let d : InternalNode B → ℝ := Pi.single u (1 : ℝ)
    obtain ⟨h0, _⟩ := spectral_basis_quad_forms G B hf_node hf_grad
      (fun j y ↦ (he_spec j).2.2.2 y) he_grad hfe_grad (hdecomp _ (projWellDefined_mem G B ω μ ν d))
    rw [weightedNodeNormSq_projWellDefined, weightedNodeNormSq_eq_sum] at h0
    simpa [d, Pi.single_apply, mul_ite, sq] using h0
  let i₀ : Fin r := ⟨0, hr_pos⟩
  have hnorm := (weightedNodeBilin_self B ν (f i₀)).symm.trans (hf_node i₀ i₀)
  exact ⟨f i₀, (hf_spec i₀).1, (hf_spec i₀).2.2.1, hnorm,
    (hf_spec i₀).2.2.1.weightedRayleigh_eq hω (by rw [hnorm]; norm_num)⟩
end DegeneratePencil

end Papers.arxiv_2405_07056
