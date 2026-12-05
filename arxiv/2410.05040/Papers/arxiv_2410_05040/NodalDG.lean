module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGStrang

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Section 5: Nodally Bound-Preserving DG Scheme and A Priori Analysis

Formalizes Section 5 (`sec:nodally-bound-preserving-dg`) of Barrenechea, Pryer, and Trenam
(`arXiv:2410.05040`):

* Nodal constraint sets `nodalBoundSet` (`𝕍_p^+`) and `nodalNonnegCone`, with nonemptiness,
  closedness, completeness, and convexity on `dgL2Submodule T p`.
* General coercive finite-dimensional Stampacchia variational inequality well-posedness
  `existsUnique_bilinVI_of_coercive`.
* Full-discrete nodal bound-preserving scheme `\eqref{eq:drift-diffusion-full-disc}` (`nodalDGStep`,
  `nodalDGSeq`), energy stability (`lem:drift-diffusion-full-disc-energy`), Galerkin inequality
  (`lem:nodal-Galerkin-orthog`), and repaired nodal Strang bound (`cor:nodal-Strang-type-lemma`).
* Global bound preservation for `p = 1` on any `d`-simplex and 1D interval, plus the Figure 1
  (`nodal_linear.tex` and `nodal_quadratic.tex`) piecewise-linear vs piecewise-quadratic witnesses.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 1. Nodal Evaluation, Constraint Sets `𝕍_p^+`, and General Coercive VI Solver -/

section NodalSetsAndVI

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Linear nodal evaluation of `DGSpace T p` via the unique cell polynomial on cell `K`. -/
def nodalEvalLM (p : ℕ) (K : Cell) (x : EuclideanSpace ℝ (Fin d)) : DGSpace T p →ₗ[ℝ] ℝ where
  toFun w := (DGSpace.cellPoly T p w K).1 x
  map_add' u v := by
    rw [map_add, Pi.add_apply, Submodule.coe_add, Pi.add_apply]
  map_smul' c u := by
    rw [map_smul, Pi.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

theorem nodalEvalLM_apply (p : ℕ) (K : Cell) (x : EuclideanSpace ℝ (Fin d)) (w : DGSpace T p) :
    nodalEvalLM T p K x w = (DGSpace.cellPoly T p w K).1 x := by rfl

/-- Linear nodal evaluation viewed on `dgL2Submodule T p`. -/
def nodalEvalL2LM (p : ℕ) (K : Cell) (x : EuclideanSpace ℝ (Fin d)) :
    dgL2Submodule T p →ₗ[ℝ] ℝ :=
  (nodalEvalLM T p K x).comp (DGSpace.l2Equiv T p).symm.toLinearMap

theorem nodalEvalL2LM_apply (p : ℕ) (K : Cell) (x : EuclideanSpace ℝ (Fin d))
    (u : dgL2Submodule T p) :
    nodalEvalL2LM T p K x u =
      (DGSpace.cellPoly T p ((DGSpace.l2Equiv T p).symm u) K).1 x := by rfl

/-- Nodally constrained convex subset `𝕍_p^+ = {w ∈ 𝕍_p : ∀ K i, lo ≤ w|_K(node K i) ≤ hi}`. -/
def nodalBoundSet (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ) : Set (DGSpace T p) :=
  {w | ∀ K i, lo ≤ nodalEvalLM T p K (node K i) w ∧ nodalEvalLM T p K (node K i) w ≤ hi}

theorem mem_nodalBoundSet_iff {p : ℕ} {ι : Cell → Type*}
    {node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)} {lo hi : ℝ} {w : DGSpace T p} :
    w ∈ nodalBoundSet T p node lo hi ↔
      ∀ K i, lo ≤ (DGSpace.cellPoly T p w K).1 (node K i) ∧
        (DGSpace.cellPoly T p w K).1 (node K i) ≤ hi := by
  simp only [nodalBoundSet, Set.mem_ofPred_eq, nodalEvalLM_apply]

theorem zero_mem_nodalBoundSet {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    (0 : DGSpace T p) ∈ nodalBoundSet T p node lo hi := fun K _ ↦ by
  rw [nodalEvalLM_apply, map_zero, Pi.zero_apply, Submodule.coe_zero, Pi.zero_apply]
  exact ⟨hlo, hhi⟩

/-- `L²(Ω)`-subspace image of `nodalBoundSet`. -/
def nodalBoundL2Set (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ) :
    Set (dgL2Submodule T p) :=
  {u | (DGSpace.l2Equiv T p).symm u ∈ nodalBoundSet T p node lo hi}

theorem nodalBoundL2Set_nonempty (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    (nodalBoundL2Set T p node lo hi).Nonempty :=
  ⟨0, by simpa [nodalBoundL2Set] using zero_mem_nodalBoundSet T node hlo hhi⟩

theorem isClosed_nodalBoundL2Set (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ) :
    IsClosed (nodalBoundL2Set T p node lo hi) := by
  have hrepr : nodalBoundL2Set T p node lo hi = ⋂ K : Cell, ⋂ i : ι K,
      {u : dgL2Submodule T p |
        lo ≤ nodalEvalL2LM T p K (node K i) u ∧ nodalEvalL2LM T p K (node K i) u ≤ hi} := by
    ext u
    simp [nodalBoundL2Set, mem_nodalBoundSet_iff, nodalEvalL2LM_apply]
  rw [hrepr]
  refine isClosed_iInter fun K ↦ isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (nodalEvalL2LM T p K (node K i)) :=
    (nodalEvalL2LM T p K (node K i)).continuous_of_finiteDimensional
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

theorem convex_nodalBoundL2Set (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ) :
    Convex ℝ (nodalBoundL2Set T p node lo hi) := by
  intro u hu v hv s t hs ht hst K i
  have hu' := hu K i
  have hv' := hv K i
  have hlin : nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm (s • u + t • v)) =
      s * nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm u) +
        t * nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm v) := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  refine ⟨?_, ?_⟩
  · calc lo = s * lo + t * lo := by rw [← add_mul, hst, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu'.1 hs) (mul_le_mul_of_nonneg_left hv'.1 ht)
  · calc _ ≤ s * hi + t * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hu'.2 hs) (mul_le_mul_of_nonneg_left hv'.2 ht)
      _ = hi := by rw [← add_mul, hst, one_mul]

/-- Nodal nonnegativity cone `{w ∈ 𝕍_p : ∀ K i, 0 ≤ w|_K(node K i)}` used in Section 6.4. -/
def nodalNonnegCone (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) : Set (DGSpace T p) :=
  {w | ∀ K i, 0 ≤ nodalEvalLM T p K (node K i) w}

theorem mem_nodalNonnegCone_iff {p : ℕ} {ι : Cell → Type*}
    {node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)} {w : DGSpace T p} :
    w ∈ nodalNonnegCone T p node ↔ ∀ K i, 0 ≤ (DGSpace.cellPoly T p w K).1 (node K i) := by
  simp only [nodalNonnegCone, Set.mem_ofPred_eq, nodalEvalLM_apply]

theorem zero_mem_nodalNonnegCone {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) :
    (0 : DGSpace T p) ∈ nodalNonnegCone T p node := fun K _ ↦ by
  rw [nodalEvalLM_apply, map_zero, Pi.zero_apply, Submodule.coe_zero, Pi.zero_apply]

/-- `L²(Ω)`-subspace image of `nodalNonnegCone`. -/
def nodalNonnegL2Cone (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) : Set (dgL2Submodule T p) :=
  {u | (DGSpace.l2Equiv T p).symm u ∈ nodalNonnegCone T p node}

theorem nodalNonnegL2Cone_nonempty (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) :
    (nodalNonnegL2Cone T p node).Nonempty :=
  ⟨0, by simpa [nodalNonnegL2Cone] using zero_mem_nodalNonnegCone T node⟩

theorem isClosed_nodalNonnegL2Cone (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) :
    IsClosed (nodalNonnegL2Cone T p node) := by
  have hrepr : nodalNonnegL2Cone T p node = ⋂ K : Cell, ⋂ i : ι K,
      {u : dgL2Submodule T p | 0 ≤ nodalEvalL2LM T p K (node K i) u} := by
    ext u
    simp [nodalNonnegL2Cone, mem_nodalNonnegCone_iff, nodalEvalL2LM_apply]
  rw [hrepr]
  exact isClosed_iInter fun K ↦ isClosed_iInter fun i ↦
    isClosed_le continuous_const (nodalEvalL2LM T p K (node K i)).continuous_of_finiteDimensional

theorem convex_nodalNonnegL2Cone (p : ℕ) {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (nodalNonnegL2Cone T p node) := by
  intro u hu v hv s t hs ht _ K i
  have hlin : nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm (s • u + t • v)) =
      s * nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm u) +
        t * nodalEvalLM T p K (node K i) ((DGSpace.l2Equiv T p).symm v) := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  exact add_nonneg (mul_nonneg hs (hu K i)) (mul_nonneg ht (hv K i))

private def bilinL2BilLM {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
    (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) :
    dgL2Submodule T p →ₗ[ℝ] dgL2Submodule T p →ₗ[ℝ] ℝ where
  toFun u := (B ((DGSpace.l2Equiv T p).symm u)).comp (DGSpace.l2Equiv T p).symm.toLinearMap
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_add,
      LinearMap.add_apply]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

private def bilinL2Op {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
    (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) :
    dgL2Submodule T p →L[ℝ] dgL2Submodule T p :=
  bilinearFormInnerOp (bilinL2BilLM T B)

private lemma inner_bilinL2Op {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (u v : dgL2Submodule T p) :
    ⟪bilinL2Op T B u, v⟫_ℝ =
      B ((DGSpace.l2Equiv T p).symm u) ((DGSpace.l2Equiv T p).symm v) :=
  bilinearFormInnerOp_inner (bilinL2BilLM T B) u v

private def linearL2Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
    (T : PolyhedralMesh Ω Cell Face) {p : ℕ} (L : DGSpace T p →ₗ[ℝ] ℝ) :
    dgL2Submodule T p :=
  (InnerProductSpace.toDual ℝ (dgL2Submodule T p)).symm
    (L.comp (DGSpace.l2Equiv T p).symm.toLinearMap).toContinuousLinearMap

private lemma inner_linearL2Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ} (L : DGSpace T p →ₗ[ℝ] ℝ)
    (v : dgL2Submodule T p) :
    ⟪linearL2Vec T L, v⟫_ℝ = L ((DGSpace.l2Equiv T p).symm v) := by
  dsimp only [linearL2Vec]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

private lemma l2VI_stronglyMonotone {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (KL2 : Set (dgL2Submodule T p))
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    {α : ℝ} (hcoerc : ∀ w : DGSpace T p, α * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ B w w) :
    GameTheory.IsStronglyMonotoneOperatorOn KL2 α
      (fun x ↦ bilinL2Op T B x - linearL2Vec T L) := by
  intro u _ v _
  have hsub : (bilinL2Op T B u - linearL2Vec T L) - (bilinL2Op T B v - linearL2Vec T L) =
      bilinL2Op T B (u - v) := by
    rw [map_sub]; abel
  have hA : ⟪bilinL2Op T B (u - v), u - v⟫_ℝ =
      B ((DGSpace.l2Equiv T p).symm (u - v)) ((DGSpace.l2Equiv T p).symm (u - v)) :=
    inner_bilinL2Op T B (u - v) (u - v)
  have hnorm : ‖u - v‖ = ‖BrokenH1.globalL2 T ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1‖ :=
    by rw [DGSpace.globalL2_l2Equiv_symm, Submodule.norm_coe]
  calc α * ‖u - v‖ ^ 2
      = α * ‖BrokenH1.globalL2 T ((DGSpace.l2Equiv T p).symm (u - v)).toBrokenH1‖ ^ 2 :=
        by rw [hnorm]
    _ ≤ B ((DGSpace.l2Equiv T p).symm (u - v)) ((DGSpace.l2Equiv T p).symm (u - v)) :=
        hcoerc ((DGSpace.l2Equiv T p).symm (u - v))
    _ = ⟪bilinL2Op T B (u - v), u - v⟫_ℝ := hA.symm
    _ = ⟪(bilinL2Op T B u - linearL2Vec T L) - (bilinL2Op T B v - linearL2Vec T L),
          u - v⟫_ℝ :=
        congrArg (⟪·, u - v⟫_ℝ) hsub.symm

private lemma l2VI_lipschitz {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (KL2 : Set (dgL2Submodule T p))
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ) (α : ℝ) :
    ∀ x ∈ KL2, ∀ y ∈ KL2,
      ‖(bilinL2Op T B x - linearL2Vec T L) - (bilinL2Op T B y - linearL2Vec T L)‖ ≤
        max α ‖bilinL2Op T B‖ * ‖x - y‖ := by
  intro x _ y _
  have hsub : (bilinL2Op T B x - linearL2Vec T L) - (bilinL2Op T B y - linearL2Vec T L) =
      bilinL2Op T B (x - y) := by
    rw [map_sub]; abel
  rw [hsub]
  exact ((bilinL2Op T B).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma l2VI_inner_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    (uL' vL' : dgL2Submodule T p) :
    ⟪bilinL2Op T B uL' - linearL2Vec T L, vL' - uL'⟫_ℝ =
      B ((DGSpace.l2Equiv T p).symm uL')
          ((DGSpace.l2Equiv T p).symm vL' - (DGSpace.l2Equiv T p).symm uL') -
        L ((DGSpace.l2Equiv T p).symm vL' - (DGSpace.l2Equiv T p).symm uL') := by
  have hA := inner_bilinL2Op T B uL' (vL' - uL')
  have hL := inner_linearL2Vec T L (vL' - uL')
  have hs := inner_sub_left (𝕜 := ℝ) (bilinL2Op T B uL') (linearL2Vec T L) (vL' - uL')
  have hsub := map_sub (DGSpace.l2Equiv T p).symm vL' uL'
  exact (hs.trans (congrArg₂ (· - ·) hA hL)).trans
    (congrArg₂ (· - ·) (congrArg (B ((DGSpace.l2Equiv T p).symm uL')) hsub) (congrArg L hsub))

private lemma mem_image_l2Equiv_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (K : Set (DGSpace T p)) (uL' : dgL2Submodule T p) :
    uL' ∈ (DGSpace.l2Equiv T p) '' K ↔ (DGSpace.l2Equiv T p).symm uL' ∈ K :=
  ⟨fun ⟨w, hw, heq⟩ ↦ by subst heq; simpa only [LinearEquiv.symm_apply_apply] using hw,
    fun hw ↦ ⟨_, hw, (DGSpace.l2Equiv T p).apply_symm_apply uL'⟩⟩

private lemma l2VI_iff_bilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Cell Face : Type*} (T : PolyhedralMesh Ω Cell Face) {p : ℕ}
    (K : Set (DGSpace T p))
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    (uL' : dgL2Submodule T p) :
    GameTheory.IsVariationalInequalitySol ((DGSpace.l2Equiv T p) '' K)
        (fun x ↦ bilinL2Op T B x - linearL2Vec T L) uL' ↔
      (DGSpace.l2Equiv T p).symm uL' ∈ K ∧
        ∀ v ∈ K, L (v - (DGSpace.l2Equiv T p).symm uL') ≤
          B ((DGSpace.l2Equiv T p).symm uL') (v - (DGSpace.l2Equiv T p).symm uL') := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_image_l2Equiv_iff]
  constructor
  · rintro ⟨hu', hineq⟩
    refine ⟨hu', fun v hv ↦ ?_⟩
    have h1 := (hineq (DGSpace.l2Equiv T p v) ⟨v, hv, rfl⟩).trans_eq
      (l2VI_inner_eq T B L uL' (DGSpace.l2Equiv T p v))
    rw [LinearEquiv.symm_apply_apply] at h1
    exact sub_nonneg.mp h1
  · rintro ⟨hu', hineq⟩
    refine ⟨hu', fun vL' hvL' ↦ ?_⟩
    have h2 := hineq ((DGSpace.l2Equiv T p).symm vL') ((mem_image_l2Equiv_iff T K vL').mp hvL')
    exact (sub_nonneg.mpr h2).trans_eq (l2VI_inner_eq T B L uL' vL').symm

/-- General Stampacchia existence and uniqueness for any coercive bilinear form `B` and linear
functional `L` over any nonempty closed convex subset `K` of `DGSpace T p` (via `dgL2Submodule`). -/
theorem existsUnique_bilinVI_of_coercive {p : ℕ} (K : Set (DGSpace T p))
    (hne : ((DGSpace.l2Equiv T p) '' K).Nonempty)
    (hclosed : IsClosed ((DGSpace.l2Equiv T p) '' K))
    (hconv : Convex ℝ ((DGSpace.l2Equiv T p) '' K))
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ w : DGSpace T p, α * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ B w w) :
    ∃! u ∈ K, ∀ v ∈ K, L (v - u) ≤ B u (v - u) := by
  obtain ⟨uL, huL_vi, huL_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hclosed.isComplete hconv hα (le_max_left α ‖bilinL2Op T B‖)
      (l2VI_stronglyMonotone T ((DGSpace.l2Equiv T p) '' K) B L hcoerc)
      (l2VI_lipschitz T ((DGSpace.l2Equiv T p) '' K) B L α)
  obtain ⟨hu_K, hu_ineq⟩ := (l2VI_iff_bilin T K B L uL).mp huL_vi
  refine ⟨(DGSpace.l2Equiv T p).symm uL, ⟨hu_K, hu_ineq⟩, fun u' ⟨hu'_K, hu'_ineq⟩ ↦ ?_⟩
  have hu'_vi := (l2VI_iff_bilin T K B L (DGSpace.l2Equiv T p u')).mpr <| by
    simpa only [LinearEquiv.symm_apply_apply] using And.intro hu'_K hu'_ineq
  have heq : DGSpace.l2Equiv T p u' = uL := huL_uniq (DGSpace.l2Equiv T p u') hu'_vi
  exact ((congrArg (DGSpace.l2Equiv T p).symm heq).symm.trans
    (LinearEquiv.symm_apply_apply _ _)).symm

end NodalSetsAndVI

/-! ### 2. Fully Discrete Nodal DG Scheme `\eqref{eq:drift-diffusion-full-disc}` & Analysis -/

section NodalDGScheme

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Continuous linear functional `v ↦ ⟨f, v⟩_{L²(Ω)}` on `DGSpace T p`. -/
def dgL2InnerLM (p : ℕ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    DGSpace T p →ₗ[ℝ] ℝ where
  toFun v := ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ
  map_add' u v := by rw [DGSpace.toBrokenH1_add, BrokenH1.globalL2_add, inner_add_right]
  map_smul' c u := by
    rw [DGSpace.toBrokenH1_smul, BrokenH1.globalL2_smul, real_inner_smul_right,
      RingHom.id_apply, smul_eq_mul]

@[simp] theorem dgL2InnerLM_apply (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : DGSpace T p) :
    dgL2InnerLM T p f v = ⟪f, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := by rfl

/-- **Well-posedness of `\eqref{eq:drift-diffusion-full-disc}`**: under coercivity of `𝒜_h` and
`lo ≤ 0 ≤ hi`, there exists a unique `u ∈ nodalBoundSet T p node lo hi` solving the VI
`𝒜_h(u, φ - u) ≥ ⟨f, φ - u⟩_{L²(Ω)}` for all `φ ∈ nodalBoundSet T p node lo hi`. -/
theorem existsUnique_nodalDGStep_of_coercive {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u ∈ nodalBoundSet T p node lo hi, ∀ φ ∈ nodalBoundSet T p node lo hi,
      ⟪f, BrokenH1.globalL2 T (φ - u).toBrokenH1⟫_ℝ ≤
        cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p (φ - u)) := by
  have him : (DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi =
      nodalBoundL2Set T p node lo hi := by
    ext u
    simp only [Set.mem_image, nodalBoundL2Set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hu; exact ⟨_, hu, (DGSpace.l2Equiv T p).apply_symm_apply u⟩
  have hcoerc_L2 : ∀ w : DGSpace T p,
      c_A * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤
        cAhBilLM T p ψ τ σ μ w w := fun w ↦ by
    rw [cAhBilLM_apply, norm_globalL2_sq]
    have hbd : brokenL2NormSq T w.toBrokenH1 ≤ dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 := by
      rw [dgEnergyNormSq_def]
      have h1 : 0 ≤ τ * sipNormSq T σ w.toBrokenH1 := mul_nonneg hτ (sipNormSq_nonneg T hσ _)
      have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| *
            (uJump T w.toBrokenH1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      linarith
    exact (mul_le_mul_of_nonneg_left hbd hcA.le).trans (hcoerc w)
  have hvi := existsUnique_bilinVI_of_coercive T (nodalBoundSet T p node lo hi)
    (him ▸ nodalBoundL2Set_nonempty T p node hlo hhi)
    (him ▸ isClosed_nodalBoundL2Set T p node lo hi)
    (him ▸ convex_nodalBoundL2Set T p node lo hi)
    (cAhBilLM T p ψ τ σ μ) (dgL2InnerLM T p f) hcA hcoerc_L2
  simpa only [dgL2InnerLM_apply, cAhBilLM_apply] using hvi

/-- Unique nodal DG step solution in `nodalBoundSet T p node lo hi`. -/
def nodalDGStep {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : DGSpace T p :=
  (existsUnique_nodalDGStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc f).choose

theorem nodalDGStep_mem {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    nodalDGStep T node hlo hhi hτ hσ hμ hcA hcoerc f ∈ nodalBoundSet T p node lo hi :=
  (existsUnique_nodalDGStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc f).choose_spec.1.1

theorem nodalDGStep_spec {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : DGSpace T p} (hφ : φ ∈ nodalBoundSet T p node lo hi) :
    ⟪f, BrokenH1.globalL2 T (φ - nodalDGStep T node hlo hhi hτ hσ hμ hcA hcoerc f).toBrokenH1⟫_ℝ ≤
      cAh T ψ τ σ μ
        (DGSpace.toBrokenH2 T p (nodalDGStep T node hlo hhi hτ hσ hμ hcA hcoerc f))
        (DGSpace.toBrokenH2 T p (φ - nodalDGStep T node hlo hhi hτ hσ hμ hcA hcoerc f)) :=
  (existsUnique_nodalDGStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc f).choose_spec.1.2
    φ hφ

/-- Iterated nodally bound-preserving DG sequence `(u_h^n)_{n ≥ 0}`. -/
def nodalDGSeq {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) : ℕ → DGSpace T p :=
  Nat.rec u₀_h fun _ u_prev ↦
    nodalDGStep T node hlo hhi hτ hσ hμ hcA hcoerc (BrokenH1.globalL2 T u_prev.toBrokenH1)

theorem nodalDGSeq_mem_of_pos {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) (n : ℕ) :
    nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1) ∈
      nodalBoundSet T p node lo hi :=
  nodalDGStep_mem T node hlo hhi hτ hσ hμ hcA hcoerc _

theorem nodalDGSeq_spec {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) (n : ℕ)
    {φ : DGSpace T p} (hφ : φ ∈ nodalBoundSet T p node lo hi) :
    ⟪BrokenH1.globalL2 T (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h n).toBrokenH1,
        BrokenH1.globalL2 T
          (φ - nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)).toBrokenH1⟫_ℝ ≤
      cAh T ψ τ σ μ
        (DGSpace.toBrokenH2 T p (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)))
        (DGSpace.toBrokenH2 T p
          (φ - nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1))) :=
  nodalDGStep_spec T node hlo hhi hτ hσ hμ hcA hcoerc _ hφ

private lemma cAh_self_le_of_vi_zero {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    {u_prev u_next : DGSpace T p}
    (hvi : ∀ φ ∈ nodalBoundSet T p node lo hi,
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1,
          BrokenH1.globalL2 T (φ - u_next).toBrokenH1⟫_ℝ ≤
        cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p (φ - u_next))) :
    cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p u_next) ≤
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ := by
  have h0 := hvi 0 (zero_mem_nodalBoundSet T node hlo hhi)
  have hneg : (-u_next).toBrokenH1 = (-1 : ℝ) • u_next.toBrokenH1 := by
    rw [DGSpace.toBrokenH1_neg, ← neg_one_smul ℝ]
  have hcneg :
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p (-u_next)) =
        -cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_next) (DGSpace.toBrokenH2 T p u_next) := by
    simpa only [cAhBilLM_apply] using (cAhBilLM T p ψ τ σ μ u_next).map_neg u_next
  rw [zero_sub, hneg, BrokenH1.globalL2_smul, inner_smul_right, hcneg] at h0
  linarith

/-- **Lemma `lem:drift-diffusion-full-disc-energy`**: discrete stability for `nodalDGSeq` by
testing the variational inequality at `φ_h = 0 ∈ 𝕍_p^+`. -/
theorem nodalDGSeq_stability {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_a c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) (n : ℕ) :
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T
        (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)).toBrokenH1‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T
          (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h n).toBrokenH1‖ ^ 2 -
        c_a * τ * sipNormSq T σ
          (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)).toBrokenH1 -
        (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| *
            (uJump T (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)).toBrokenH1 e
              x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value ((nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h
              (n + 1)).toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x :=
  dg_discrete_stability_of_ineq T ψ hτ h_ah
    (cAh_self_le_of_vi_zero T node hlo hhi ψ τ σ μ
      (fun _ hφ ↦ nodalDGSeq_spec T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h n hφ))

/-- Monotonic `L²(Ω)` energy decay along `nodalDGSeq` when `Δψ ≤ 0` a.e. -/
theorem nodalDGSeq_monotone_of_laplacian_nonpos {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hca : 0 ≤ c_a) (hcA : 0 < c_A)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) (n : ℕ) :
    ‖BrokenH1.globalL2 T
        (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h (n + 1)).toBrokenH1‖ ^ 2 ≤
      ‖BrokenH1.globalL2 T
        (nodalDGSeq T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h n).toBrokenH1‖ ^ 2 :=
  dg_discrete_monotone_of_laplacian_nonpos T hΔ hτ hσ hμ hca h_ah
    (cAh_self_le_of_vi_zero T node hlo hhi ψ τ σ μ
      (fun _ hφ ↦ nodalDGSeq_spec T node hlo hhi hτ hσ hμ hcA hcoerc u₀_h n hφ))

/-- **Lemma `lem:nodal-Galerkin-orthog`**: variational Galerkin inequality
`𝒜_h(u - u_h, v_h - u_h) ≤ ⟨u_prev - u_h_prev, v_h - u_h⟩_{L²(Ω)}` for all `v_h ∈ 𝕍_p^+`. -/
theorem nodal_dg_galerkin_orthogonality {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol_semi : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    {ι : Cell → Type*} (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (u_h u_h_prev : DGSpace T p)
    (hsol_vi : ∀ φ ∈ nodalBoundSet T p node lo hi,
      ⟪BrokenH1.globalL2 T u_h_prev.toBrokenH1,
          BrokenH1.globalL2 T (φ - u_h).toBrokenH1⟫_ℝ ≤
        cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_h) (DGSpace.toBrokenH2 T p (φ - u_h)))
    {v_h : DGSpace T p} (hv : v_h ∈ nodalBoundSet T p node lo hi) :
    cAh T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h)
        (DGSpace.toBrokenH2 T p (v_h - u_h)) ≤
      ⟪u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1,
        BrokenH1.globalL2 T (v_h - u_h).toBrokenH1⟫_ℝ := by
  rw [cAh_sub_left, cAh_consistent_of_Wkp T ψ τ σ μ u uH10 hu_eq u_prev hsol_semi (v_h - u_h),
    inner_sub_left]
  linarith [hsol_vi v_h hv]

/-- **Repaired Corollary `cor:nodal-Strang-type-lemma`**: a priori energy-norm error bound for
the nodally bound-preserving DG scheme over the constrained space `𝕍_p^+` using `dgStarAugNorm`. -/
theorem nodal_dg_strang_lemma {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ σ μ c_A C_b : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A) (hCb : 0 ≤ C_b)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hbd : ∀ (w : BrokenH2 T) (v : DGSpace T p),
      |cAh T ψ τ σ μ w (DGSpace.toBrokenH2 T p v)| ≤
        C_b * dgStarAugNorm T ψ τ σ μ w * dgEnergyNorm T ψ τ σ μ v.toBrokenH1)
    (u : TauCeti.Wkp volume Ω 2 2) (uH10 : TauCeti.W1p0 volume Ω 2)
    (hu_eq : (uH10 : TauCeti.W1p volume Ω 2) = TauCeti.Wkp.lowerOrder 1 u)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hsol_semi : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ uH10 v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    {ι : Cell → Type*} (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (u_h u_h_prev : DGSpace T p)
    (hsol_vi : u_h ∈ nodalBoundSet T p node lo hi ∧
      ∀ φ ∈ nodalBoundSet T p node lo hi,
        ⟪BrokenH1.globalL2 T u_h_prev.toBrokenH1,
            BrokenH1.globalL2 T (φ - u_h).toBrokenH1⟫_ℝ ≤
          cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p u_h) (DGSpace.toBrokenH2 T p (φ - u_h))) :
    dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) ≤
      (1 + C_b / c_A) * (⨅ w_h : ↥(nodalBoundSet T p node lo hi),
        dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1)) +
      (1 / c_A) * (⨆ v_h : DGSpace T p,
        ⟪u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ /
          dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1) := by
  let _ : Nonempty ↥(nodalBoundSet T p node lo hi) := ⟨⟨0, zero_mem_nodalBoundSet T node hlo hhi⟩⟩
  let errPrev := u_prev - BrokenH1.globalL2 T u_h_prev.toBrokenH1
  let supTerm : ℝ := ⨆ v_h : DGSpace T p,
    ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ / dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1
  have hsup_bdd : BddAbove (Set.range fun v_h : DGSpace T p ↦
      ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ / dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1) := by
    refine ⟨‖errPrev‖, ?_⟩
    rintro _ ⟨v_h, rfl⟩
    have hL2 : ‖BrokenH1.globalL2 T v_h.toBrokenH1‖ ≤ dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), dgEnergyNorm_def, dgEnergyNormSq_def, norm_globalL2_sq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : 0 ≤ τ * sipNormSq T σ v_h.toBrokenH1 := mul_nonneg hτ (sipNormSq_nonneg T hσ _)
      have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v_h.toBrokenH1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      linarith
    by_cases hzero : dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 = 0
    · dsimp only; rw [hzero, div_zero]; exact norm_nonneg _
    · have hpos : 0 < dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 :=
        lt_of_le_of_ne (dgEnergyNorm_nonneg T ψ τ σ μ v_h.toBrokenH1) (Ne.symm hzero)
      rw [div_le_iff₀ hpos]
      calc ⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ
          ≤ |⟪errPrev, BrokenH1.globalL2 T v_h.toBrokenH1⟫_ℝ| := le_abs_self _
        _ ≤ ‖errPrev‖ * ‖BrokenH1.globalL2 T v_h.toBrokenH1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖errPrev‖ * dgEnergyNorm T ψ τ σ μ v_h.toBrokenH1 :=
            mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)
  have hsup_nn : 0 ≤ supTerm := by
    have h0 := le_ciSup hsup_bdd (0 : DGSpace T p)
    simpa only [DGSpace.toBrokenH1_zero, BrokenH1.globalL2_zero, inner_zero_right, zero_div]
      using h0
  have hpt : ∀ w_h : ↥(nodalBoundSet T p node lo hi),
      dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) ≤
        (1 + C_b / c_A) *
            dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) +
          (1 / c_A) * supTerm := by
    intro w_h
    have hsplit : BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1 =
        (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.1.toBrokenH1) +
          (w_h.1 - u_h).toBrokenH1 := by
      rw [DGSpace.toBrokenH1_sub]; abel
    have htri := (congrArg (dgEnergyNorm T ψ τ σ μ) hsplit).trans_le
      (dgEnergyNorm_add_le T ψ hτ hσ hμ _ _)
    have hfirst : dgEnergyNorm T ψ τ σ μ
          (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.1.toBrokenH1) ≤
        dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) := by
      have heq : BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - w_h.1.toBrokenH1 =
          BrokenH2.toBrokenH1 T (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) := by
        rw [BrokenH2.toBrokenH1_sub, BrokenH2.toBrokenH1_ofWkp, DGSpace.toBrokenH1_toBrokenH2]
      rw [heq]
      exact (dgEnergyNorm_le_dgStarNorm T ψ hτ σ μ _).trans
        (dgStarNorm_le_dgStarAugNorm T ψ hτ σ μ _)
    have hsecond : dgEnergyNorm T ψ τ σ μ (w_h.1 - u_h).toBrokenH1 ≤
        (C_b / c_A) * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) +
          (1 / c_A) * supTerm := by
      set e := w_h.1 - u_h
      by_cases he : e = 0
      · rw [he, DGSpace.toBrokenH1_zero, (dgEnergyNorm_zero_iff T ψ hτ hσ hμ 0).mpr rfl]
        exact add_nonneg (mul_nonneg (div_nonneg hCb hcA.le) (dgStarAugNorm_nonneg T ψ τ σ μ _))
          (mul_nonneg (div_nonneg one_pos.le hcA.le) hsup_nn)
      · have he1 : e.toBrokenH1 ≠ 0 := fun h ↦ he (DGSpace.ext T (by simpa using h))
        have hpos : 0 < dgEnergyNorm T ψ τ σ μ e.toBrokenH1 :=
          lt_of_le_of_ne (dgEnergyNorm_nonneg T ψ τ σ μ e.toBrokenH1)
            fun h ↦ he1 ((dgEnergyNorm_zero_iff T ψ hτ hσ hμ e.toBrokenH1).mp h.symm)
        have hco : c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 ≤
            cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p e) (DGSpace.toBrokenH2 T p e) := by
          rw [dgEnergyNorm_def, Real.sq_sqrt (dgEnergyNormSq_nonneg T ψ hτ hσ hμ e.toBrokenH1)]
          exact hcoerc e
        have hsplitA : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p e) (DGSpace.toBrokenH2 T p e) =
            cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w_h.1 - BrokenH2.ofWkp T u)
              (DGSpace.toBrokenH2 T p e) +
            cAh T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h)
              (DGSpace.toBrokenH2 T p e) := by
          have hsub : (DGSpace.toBrokenH2 T p w_h.1 - BrokenH2.ofWkp T u) +
              (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h) = DGSpace.toBrokenH2 T p e := by
            dsimp only [e]; rw [map_sub]; abel
          have h1 := congrArg (fun x ↦ cAh T ψ τ σ μ x (DGSpace.toBrokenH2 T p e)) hsub.symm
          have hm := congrArg (fun L ↦ L (DGSpace.toBrokenH2 T p e))
            ((cAhBrokenBilLM T ψ τ σ μ).map_add
              (DGSpace.toBrokenH2 T p w_h.1 - BrokenH2.ofWkp T u)
              (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p u_h))
          exact h1.trans (by simpa only [cAhBrokenBilLM_apply, LinearMap.add_apply] using hm)
        have horth := nodal_dg_galerkin_orthogonality T ψ τ σ μ u uH10 hu_eq u_prev hsol_semi
          node u_h u_h_prev hsol_vi.2 w_h.2
        have hbd1 : cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w_h.1 - BrokenH2.ofWkp T u)
            (DGSpace.toBrokenH2 T p e) ≤
            C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) *
              dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := by
          have hneg : DGSpace.toBrokenH2 T p w_h.1 - BrokenH2.ofWkp T u =
              -(BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) := by abel
          refine (le_abs_self _).trans ((hbd _ e).trans_eq ?_)
          rw [hneg, dgStarAugNorm_neg]
        have hbd2 : ⟪errPrev, BrokenH1.globalL2 T e.toBrokenH1⟫_ℝ ≤
            supTerm * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 :=
          (div_le_iff₀ hpos).mp (le_ciSup hsup_bdd e)
        have hcomb : c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 ≤
            (C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) +
              supTerm) * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 := by linarith
        have hdiv := (mul_le_mul_iff_of_pos_right hpos).mp (by
          calc c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 * dgEnergyNorm T ψ τ σ μ e.toBrokenH1
              = c_A * dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ^ 2 := by ring
            _ ≤ _ := hcomb)
        have hdiv' : dgEnergyNorm T ψ τ σ μ e.toBrokenH1 ≤
            (C_b * dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) +
              supTerm) / c_A := (le_div_iff₀ hcA).mpr (by linarith)
        exact hdiv'.trans_eq (by ring)
    linarith
  have h1c_pos : 0 < 1 + C_b / c_A := add_pos_of_pos_of_nonneg one_pos (div_nonneg hCb hcA.le)
  have hinf_pt : ∀ w_h : ↥(nodalBoundSet T p node lo hi),
      (dgEnergyNorm T ψ τ σ μ (BrokenH1.ofW1p T (TauCeti.Wkp.lowerOrder 1 u) - u_h.toBrokenH1) -
        (1 / c_A) * supTerm) / (1 + C_b / c_A) ≤
        dgStarAugNorm T ψ τ σ μ (BrokenH2.ofWkp T u - DGSpace.toBrokenH2 T p w_h.1) := by
    intro w_h
    rw [div_le_iff₀ h1c_pos]
    linarith [hpt w_h]
  have hinf := le_ciInf hinf_pt
  have hfin := (div_le_iff₀ h1c_pos).mp hinf
  linarith

end NodalDGScheme

/-! ### 3. `p = 1` Global Bound Preservation and Figure 1 Nodal Witnesses -/

section P1GlobalBoundsAndFigure1

private lemma mvPolynomial_degree_one_eval {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ 1) (z : Fin d → ℝ) :
    MvPolynomial.eval z P = P.coeff 0 + ∑ j : Fin d, P.coeff (Finsupp.single j 1) * z j := by
  have htot : P.totalDegree ≤ 1 := by rwa [MvPolynomial.mem_restrictTotalDegree] at hP
  have hmem : ∀ m ∈ P.support, m = 0 ∨ ∃ j : Fin d, m = Finsupp.single j 1 := by
    intro m hm
    have hm_deg : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans htot
    have hsum_eq : ∑ k : Fin d, m k = m.sum (fun _ e ↦ e) :=
      (Finsupp.sum_fintype m (fun _ e ↦ e) fun _ ↦ rfl).symm
    by_cases h0 : ∑ k : Fin d, m k = 0
    · left
      ext j
      have hj_le := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (m k)) (Finset.mem_univ j)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · right
      have h1 : ∑ k : Fin d, m k = 1 := by omega
      have hex : ∃ j : Fin d, m j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have : ∑ k : Fin d, m k = 0 := Finset.sum_eq_zero fun k _ ↦ hnone k
        omega
      obtain ⟨j, hmj_ne⟩ := hex
      have hmj_le := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (m k)) (Finset.mem_univ j)
      have hmj : m j = 1 := by omega
      refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [hmj]
      · have hsum_split : m j + m k ≤ ∑ i : Fin d, m i := by
          have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
          have hrest := Finset.single_le_sum (s := Finset.univ.erase j)
            (fun i _ ↦ Nat.zero_le (m i)) hk_mem
          have hadd := Finset.add_sum_erase (s := Finset.univ) (f := fun i ↦ m i)
            (Finset.mem_univ j)
          omega
        have hmk : m k = 0 := by omega
        rw [hmk, Finsupp.single_eq_of_ne hkj]
  let S : Finset (Fin d →₀ ℕ) :=
    insert (0 : Fin d →₀ ℕ) (Finset.univ.image fun j : Fin d ↦ Finsupp.single j 1)
  have hsub : P.support ⊆ S := fun m hm ↦ by
    rcases hmem m hm with rfl | ⟨j, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h0_not :
      (0 : Fin d →₀ ℕ) ∉ Finset.univ.image (fun j : Fin d ↦ Finsupp.single j 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h
    have := congrArg (fun f : Fin d →₀ ℕ ↦ f j) h
    simp at this
  conv_lhs =>
    rw [MvPolynomial.as_sum P, map_sum]
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
    rw [Finset.sum_insert h0_not, MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
  congr 1
  rw [Finset.sum_image (fun i _ j _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_single_index (a := j) (h := fun n e ↦ z n ^ e) (pow_zero (z j)), pow_one]

/-- Any polynomial `q ∈ polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1` preserves convex
combinations. -/
theorem polyFunSubmodule_one_eval_convex {d n : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1)
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    q (∑ i : Fin n, w i • pts i) = ∑ i : Fin n, w i * q (pts i) := by
  obtain ⟨P, hP, hPeval⟩ := (Module.mem_polyFunSubmodule_euclidean_iff).mp hq
  have haff : ∀ x : EuclideanSpace ℝ (Fin d),
      q x = P.coeff 0 + ∑ j : Fin d, P.coeff (Finsupp.single j 1) * x j := fun x ↦ by
    rw [hPeval x]
    exact mvPolynomial_degree_one_eval hP x.ofLp
  rw [haff]
  have hcoord : ∀ j : Fin d, (∑ i : Fin n, w i • pts i) j = ∑ i : Fin n, w i * pts i j :=
    fun j ↦ by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rfl
  simp_rw [hcoord, haff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Global bound preservation for `p = 1` on any `d`-simplex**: if `q ∈ ℙ¹(ℝᵈ)` satisfies
`lo ≤ q(v_i) ≤ hi` at every vertex `v_i` of `S`, then `lo ≤ q(x) ≤ hi` on `S.closedInterior`. -/
theorem polyFunSubmodule_one_bounds_on_simplex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1)
    {lo hi : ℝ}
    (hverts : ∀ i : Fin (d + 1), lo ≤ q (S.points i) ∧ q (S.points i) ≤ hi)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.closedInterior) :
    lo ≤ q x ∧ q x ≤ hi := by
  let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨S.points, S.independent,
      S.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  have hsum : ∑ i : Fin (d + 1), b.coord i x = 1 := b.sum_coord_apply_eq_one x
  have hx_comb : Finset.univ.affineCombination ℝ S.points (fun i ↦ b.coord i x) = x :=
    b.affineCombination_coord_eq_self x
  have hx_eq : ∑ i : Fin (d + 1), b.coord i x • S.points i = x := by
    have h := hx_comb
    rw [Finset.univ.affineCombination_eq_linear_combination S.points _ hsum] at h
    simpa [vadd_eq_add, add_zero] using h
  have hnonneg : ∀ i : Fin (d + 1), 0 ≤ b.coord i x := fun i ↦ by
    have hx' : Finset.univ.affineCombination ℝ S.points (fun i ↦ b.coord i x) ∈
        S.closedInterior := by
      rwa [hx_comb]
    exact ((S.affineCombination_mem_closedInterior_iff hsum).mp hx' i).1
  have hq_eq : q x = ∑ i : Fin (d + 1), b.coord i x * q (S.points i) := by
    conv_lhs => rw [← hx_eq]
    exact polyFunSubmodule_one_eval_convex hq hsum S.points
  rw [hq_eq]
  refine ⟨?_, ?_⟩
  · calc lo = ∑ i : Fin (d + 1), b.coord i x * lo := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hverts i).1 (hnonneg i)
  · calc _ ≤ ∑ i : Fin (d + 1), b.coord i x * hi :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hverts i).2 (hnonneg i)
      _ = hi := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **1D `p = 1` global bound preservation**: on `intervalSimplex a b hab` (`a ≤ b`), nodal bounds
at the principal degree-1 Lagrange nodes `{a, b}` imply global bounds on `[a, b]`. -/
theorem polyFunSubmodule_one_bounds_on_intervalSimplex {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : q ∈ Module.polyFunSubmodule ℝ 1) {lo hi : ℝ}
    (ha : lo ≤ q a ∧ q a ≤ hi) (hb : lo ≤ q b ∧ q b ≤ hi)
    {x : ℝ} (hx : x ∈ (Affine.Simplex.intervalSimplex a b hab.ne).closedInterior) :
    lo ≤ q x ∧ q x ≤ hi := by
  rw [Affine.Simplex.intervalSimplex_closedInterior, min_eq_left hab.le, max_eq_right hab.le]
    at hx
  obtain ⟨P, hP_deg, hP_eval⟩ := (Polynomial.mem_polyFunSubmodule_real_iff).mp hq
  have hdeg : P.natDegree ≤ 1 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP_deg)
  have hP_lin : ∀ z : ℝ, P.eval z = P.coeff 0 + P.coeff 1 * z := fun z ↦ by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  let t : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hx_eq : x = (1 - t) * a + t * b := by
    dsimp only [t]; field_simp [hba.ne']; ring
  have hqx : q x = (1 - t) * q a + t * q b := by
    rw [hx_eq, hP_eval, hP_eval, hP_eval, hP_lin, hP_lin, hP_lin]
    ring
  rw [hqx]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- **Figure 1 (`nodal_linear.tex`)**: piecewise linear function on `[0, 2], [2, 5], [5, 8]`. -/
def fig1Linear (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => 1.3 - 0.5 * x
  | 1 => 0.3 * (x - 2)
  | 2 => 1.2 - (x - 5) / 3

theorem fig1Linear_mem_polyFun (i : Fin 3) : fig1Linear i ∈ Module.polyFunSubmodule ℝ 1 := by
  rw [Polynomial.mem_polyFunSubmodule_real_iff]
  fin_cases i
  · refine ⟨Polynomial.C 1.3 - Polynomial.C 0.5 * Polynomial.X,
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Linear]⟩
    compute_degree!
  · refine ⟨Polynomial.C 0.3 * (Polynomial.X - Polynomial.C 2),
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Linear]⟩
    compute_degree!
  · refine ⟨Polynomial.C 1.2 - Polynomial.C (1 / 3 : ℝ) * (Polynomial.X - Polynomial.C 5),
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Linear]; ring⟩
    compute_degree!

theorem fig1Linear_nonneg :
    (∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ fig1Linear 0 x) ∧
    (∀ x ∈ Set.Icc (2 : ℝ) 5, 0 ≤ fig1Linear 1 x) ∧
    (∀ x ∈ Set.Icc (5 : ℝ) 8, 0 ≤ fig1Linear 2 x) :=
  ⟨fun x hx ↦ by dsimp [fig1Linear]; linarith [hx.1, hx.2],
   fun x hx ↦ by dsimp [fig1Linear]; linarith [hx.1, hx.2],
   fun x hx ↦ by dsimp [fig1Linear]; linarith [hx.1, hx.2]⟩

/-- **Figure 1 (`nodal_quadratic.tex`)**: piecewise quadratic function on `[0, 2], [2, 5], [5, 8]`
that is nonnegative at every principal degree-2 Lagrange node yet strictly negative in the
interior of `[2, 5]` and `[5, 8]`. -/
def fig1Quadratic (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => 0.5 * (-0.5 * x + 1.5) ^ 2 + 0.2
  | 1 => 0.2 * (x - 2) * (x - 3.5)
  | 2 => 0.3 * (x - 6.5) * (x - 7.7)

theorem fig1Quadratic_mem_polyFun (i : Fin 3) :
    fig1Quadratic i ∈ Module.polyFunSubmodule ℝ 2 := by
  rw [Polynomial.mem_polyFunSubmodule_real_iff]
  fin_cases i
  · refine ⟨Polynomial.C 0.5 * (-Polynomial.C 0.5 * Polynomial.X + Polynomial.C 1.5) ^ 2 +
        Polynomial.C 0.2,
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Quadratic]⟩
    compute_degree!
  · refine ⟨Polynomial.C 0.2 * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3.5),
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Quadratic]⟩
    compute_degree!
  · refine ⟨Polynomial.C 0.3 * (Polynomial.X - Polynomial.C 6.5) *
        (Polynomial.X - Polynomial.C 7.7),
      Polynomial.mem_degreeLE.mpr ?_, fun x ↦ by simp [fig1Quadratic]⟩
    compute_degree!

theorem fig1Quadratic_nodes_nonneg :
    (∀ j ≤ 2, 0 ≤ fig1Quadratic 0
      ((Affine.Simplex.intervalSimplex 0 2 (by norm_num)).principalNode
        (⟨fun _ ↦ 2 - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 2))) ∧
    (∀ j ≤ 2, 0 ≤ fig1Quadratic 1
      ((Affine.Simplex.intervalSimplex 2 5 (by norm_num)).principalNode
        (⟨fun _ ↦ 2 - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 2))) ∧
    (∀ j ≤ 2, 0 ≤ fig1Quadratic 2
      ((Affine.Simplex.intervalSimplex 5 8 (by norm_num)).principalNode
        (⟨fun _ ↦ 2 - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 2))) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro j hj <;>
    rw [Affine.Simplex.principalNode_intervalSimplex_of_pos _ _ _ (by norm_num : 0 < 2) hj] <;>
    interval_cases j <;> norm_num [fig1Quadratic]

theorem fig1Quadratic_interior_neg :
    fig1Quadratic 1 2.75 < 0 ∧ fig1Quadratic 2 7.1 < 0 := by
  norm_num [fig1Quadratic]

end P1GlobalBoundsAndFigure1

end Papers.arxiv_2410_05040

end
