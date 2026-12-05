module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Invariant Frames and Time-Dependent Spacetime Metrics

Formalization of Section 2 (*From KVFs to metric frame*) and Section 4.3 (*To frame a Killing*) of
Scholtens, Seri, Waalkens, and van de Weygaert, *Fundamental Cosmic Anisotropy and its
Ramifications I: Killing vector fields and constructing their metric* (`arXiv:2408.04938v4`), proved
under standard Lean axioms.

## Main declarations

- `PreKLA`: pre-Killing Lie algebra of three smooth vector fields forming a global frame on a
  3-manifold `M` with constant structure constants `C_{ab}^c`, plus `structConst_antisymm`,
  `structConst_self`, `structConst_jacobi`, `PreKLA.adjointMatrix`, and `PreKLA.coords`.
- `InvariantFrame` & `DualFrame`: invariant frame `{X_i}` commuting with `{ξ_a}` and its unique
  smooth dual coframe `{e^i}` (`existsUnique_dualFrame`).
- `mlieDerivForm_dualFrame_eq_zero`, `lieDeriv_constSpatialBilin_eq_zero`, `spatialMetric`,
  `isKillingField_spatialMetric`, `spacetimeMetric`, `isKillingField_liftSpatial`, &
  `spacetimeMetric_eq_minkowski_synchronous`: vanishing Lie derivatives of dual 1-forms and
  constant spatial bilinear forms, invariant spatial metric, synchronous spacetime metric on
  `ℝ × M`, Killing property of spatial lifts of `ξ_a`, and orthonormal synchronous tetrad identity.
- `generalSpacetimeMetric`, `generalSpacetimeMetric_apply`, `isKillingField_liftSpatial_general`,
  & `isKillingField_leviCivitaConnection_liftSpatial_general`: general smooth symmetric
  nondegenerate time-dependent `4 × 4` spacetime metric `g = g_{μν}(t) e^μ e^ν` (allowing
  non-synchronous `g_{0i}(t) ≠ 0`) and Killing property of the spatial lifts of `ξ_a`.
- `bianchiVPreKLA`, `bianchiVInvariantFrame`, `bianchiVDualFrame`,
  `bianchiVGeneralNonSyncMetric`, & `bianchiV_nonsync_metric_witness`: canonical Bianchi V
  benchmark on `ℝ³` together with a non-synchronous time-dependent (`g_{01}(t) = e^t ≠ 0`) witness.

## Source correspondence

- `results.tex`:
  - Section 2 (`\label{sec:table}`, lines 14--37, `\eqref{eq:basisInsight}`,
    `\eqref{eq:separatedFormRecipe}`): `PreKLA`, `InvariantFrame`, `DualFrame`,
    `generalSpacetimeMetric`, `spacetimeMetric`, `spacetimeMetric_eq_minkowski_synchronous`.
- `methodology.tex`:
  - Section 4.3 (`\label{sec:findingFrame}`, lines 140--170): `existsUnique_dualFrame`,
    `mlieDerivForm_dualFrame_eq_zero`, `lieDeriv_constSpatialBilin_eq_zero`, `spatialMetric`,
    `isKillingField_spatialMetric`, `isKillingField_liftSpatial`,
    `isKillingField_liftSpatial_general`, `isKillingField_leviCivitaConnection_liftSpatial_general`,
    `bianchiVPreKLA`, `bianchiVInvariantFrame`, `bianchiVDualFrame`,
    `bianchiVGeneralNonSyncMetric`, `bianchiV_nonsync_metric_witness`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

section PreKLA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **pre-Killing Lie algebra** (pre-KLA) on a smooth 3-manifold `M`: three smooth vector fields
`ξ_a` forming a basis of `T_x M` at every point `x ∈ M` and closed under the Lie bracket with
constant structure coefficients `C_{ab}^c`. -/
structure PreKLA where
  /-- The three smooth vector fields generating the Lie algebra. -/
  ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Pointwise tangent-space basis formed by the three vector fields. -/
  frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x)
  /-- Compatibility of the pointwise basis with the smooth vector fields. -/
  frameAt_apply : ∀ x i, frameAt x i = ξ i x
  /-- Constant structure coefficients `C_{ab}^c` in `[ξ_a, ξ_b] = ∑ c, C_{ab}^c ξ_c`. -/
  structConst : Fin 3 → Fin 3 → Fin 3 → ℝ
  /-- Lie bracket closure with constant structure coefficients. -/
  bracket_eq : ∀ a b x, mlieBracket I (ξ a) (ξ b) x = ∑ c, structConst a b c • ξ c x

end PreKLA

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isLocalFrameOnUniv (s : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hframe : ∀ x i, frameAt x i = s i x) :
    IsLocalFrameOn I E ∞ (fun i x ↦ s i x) Set.univ where
  linearIndependent {x} _ := by
    have h := (frameAt x).linearIndependent
    rwa [show (⇑(frameAt x)) = fun i ↦ s i x from funext (hframe x)] at h
  generating {x} _ := by
    have h := (frameAt x).span_eq.ge
    rwa [show (⇑(frameAt x)) = fun i ↦ s i x from funext (hframe x)] at h
  contMDiffOn i := (s i).contMDiff.contMDiffOn

private theorem eq_of_sum_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) {s : ι → V}
    (hs : ∀ i, b i = s i) {f g : ι → ℝ} (h : ∑ i, f i • s i = ∑ i, g i • s i) :
    ∀ i, f i = g i := by
  classical
  intro i
  have hsum_apply (t : Finset ι) (φ : ι → ι →₀ ℝ) : (∑ x ∈ t, φ x) i = ∑ x ∈ t, φ x i :=
    Finset.induction_on t (by simp) fun a t ha _ ↦ by simp [Finset.sum_insert ha]
  have hrepr := congrArg (fun v ↦ b.repr v i)
    (show ∑ j, f j • b j = ∑ j, g j • b j by simpa [hs] using h)
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hrepr
  rw [hsum_apply, hsum_apply] at hrepr; simpa [Finsupp.single_apply] using hrepr

private theorem mlieBracket_fin3_sum_right [CompleteSpace E]
    (V : Π x : M, TangentSpace I x) (W : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) :
    mlieBracket I V (fun y ↦ ∑ i : Fin 3, W i y) x = ∑ i : Fin 3, mlieBracket I V (W i) x := by
  rw [show (fun y : M ↦ ∑ i : Fin 3, W i y) =
      ((W 0 + W 1 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Π y, TangentSpace I y) + W 2 by
      funext y; simp [Fin.sum_univ_three, add_assoc],
    mlieBracket_add_right ((W 0 + W 1).contMDiff.mdifferentiableAt (by simp))
      ((W 2).contMDiff.mdifferentiableAt (by simp))]
  change mlieBracket I V (⇑(W 0) + ⇑(W 1)) x + mlieBracket I V (⇑(W 2)) x = _
  rw [mlieBracket_add_right ((W 0).contMDiff.mdifferentiableAt (by simp))
    ((W 1).contMDiff.mdifferentiableAt (by simp)), Fin.sum_univ_three]

private theorem mlieBracket_fin3_sum_left [CompleteSpace E]
    (V : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (W : Π x : M, TangentSpace I x)
    (x : M) :
    mlieBracket I (fun y ↦ ∑ i : Fin 3, V i y) W x = ∑ i : Fin 3, mlieBracket I (V i) W x := by
  rw [mlieBracket_swap_apply, mlieBracket_fin3_sum_right W V x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mlieBracket_swap_apply, neg_neg]

private theorem contMDiff_smulRight_section
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (α β : Cₛ^∞⟮J; F →L[ℝ] ℝ, fun p : N ↦ TangentSpace J p →L[ℝ] ℝ⟯) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) p ((α p).smulRight (β p))) := by
  let _ : IsManifold J (∞ + 1) N := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  intro p₀
  let e₀ := trivializationAt F (TangentSpace J : N → Type _) p₀
  let e' := trivializationAt (F →L[ℝ] ℝ) (fun p : N ↦ TangentSpace J p →L[ℝ] ℝ) p₀
  let b := Module.finBasis ℝ F
  have hmem₀ : p₀ ∈ e₀.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J : N → Type _) p₀
  have hmem' : p₀ ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (F →L[ℝ] ℝ)
      (fun p : N ↦ TangentSpace J p →L[ℝ] ℝ) p₀
  have hnhds : e₀.baseSet ∩ e'.baseSet ∈ nhds p₀ :=
    (e₀.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hmem₀, hmem'⟩
  have hfn (j : Fin (Module.finrank ℝ F)) :
      ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun p ↦ TotalSpace.mk' (F →L[ℝ] ℝ) p (((α p).smulRight (β p)) (e₀.localFrame b j p)))
        (e₀.baseSet ∩ e'.baseSet) := by
    have hαj : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun p ↦ (α p) (e₀.localFrame b j p))
        (e₀.baseSet ∩ e'.baseSet) := by
      intro p hp
      have hsec := (α.contMDiff.contMDiffOn.mono Set.inter_subset_left p hp).clm_bundle_apply
        ((e₀.contMDiffOn_localFrame_baseSet ∞ b j).mono Set.inter_subset_left p hp)
      exact (contMDiffWithinAt_totalSpace_iff (IB := J) (F := ℝ) (E := Bundle.Trivial N ℝ)).mp
        hsec |>.2
    have hsm := hαj.smul_section (β.contMDiff.contMDiffOn.mono Set.inter_subset_left)
    refine hsm.congr fun p _ ↦ ?_
    exact congrArg (TotalSpace.mk' (F →L[ℝ] ℝ) p) (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ((TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := e₀) (e' := e') b
    contMDiffOn_id (Set.mapsTo_id _) hfn).contMDiffAt hnhds)

theorem contMDiff_bilinearComb_section
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (α₀ : Cₛ^∞⟮J; F →L[ℝ] ℝ, fun p : N ↦ TangentSpace J p →L[ℝ] ℝ⟯)
    (α : Fin 3 → Cₛ^∞⟮J; F →L[ℝ] ℝ, fun p : N ↦ TangentSpace J p →L[ℝ] ℝ⟯)
    (g₀₀ : N → ℝ) (hg₀₀ : ContMDiff J 𝓘(ℝ, ℝ) ∞ g₀₀)
    (g_sp : Fin 3 → Fin 3 → N → ℝ) (hg_sp : ∀ i j, ContMDiff J 𝓘(ℝ, ℝ) ∞ (g_sp i j)) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) p
        (g₀₀ p • ((α₀ p).smulRight (α₀ p)) +
          ∑ i : Fin 3, ∑ j : Fin 3, g_sp i j p • ((α i p).smulRight (α j p)))) := by
  let _ : IsManifold J (∞ + 1) N := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact (hg₀₀.smul_section (contMDiff_smulRight_section α₀ α₀)).add_section
    (ContMDiff.sum_section fun i _ ↦ ContMDiff.sum_section fun j _ ↦
      (hg_sp i j).smul_section (contMDiff_smulRight_section (α i) (α j)))

end Helpers

section PreKLAAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Global local-frame witness for the pre-KLA generators `{P.ξ a}` on `Set.univ`. -/
theorem PreKLA.toIsLocalFrameOnUniv (P : PreKLA I M) :
    IsLocalFrameOn I E ∞ (fun i x ↦ P.ξ i x) Set.univ :=
  isLocalFrameOnUniv P.ξ P.frameAt P.frameAt_apply

/-- Skew-symmetry of the structure constants of a pre-KLA: `C_{ab}^c = -C_{ba}^c`. -/
theorem structConst_antisymm [Nonempty M] (P : PreKLA I M)
    (a b c : Fin 3) : P.structConst a b c = - P.structConst b a c := by
  obtain ⟨x⟩ := ‹Nonempty M›; have h := P.bracket_eq a b x
  rw [mlieBracket_swap_apply, P.bracket_eq b a x, ← Finset.sum_neg_distrib] at h
  simp_rw [← neg_smul] at h
  exact (eq_of_sum_smul_eq (P.frameAt x) (P.frameAt_apply x) h c).symm

/-- Diagonal vanishing of the structure constants of a pre-KLA: `C_{aa}^c = 0`. -/
theorem structConst_self [Nonempty M] (P : PreKLA I M) (a c : Fin 3) :
    P.structConst a a c = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›; have h := P.bracket_eq a a x
  rw [mlieBracket_self, Pi.zero_apply] at h
  exact (eq_of_sum_smul_eq (P.frameAt x) (P.frameAt_apply x)
    (show ∑ d, (0 : ℝ) • P.ξ d x = ∑ d, P.structConst a a d • P.ξ d x by simpa using h) c).symm

/-- Jacobi identity for the structure constants of a pre-KLA:
`∑ d, (C_{bc}^d C_{ad}^e + C_{ca}^d C_{bd}^e + C_{ab}^d C_{cd}^e) = 0`. -/
theorem structConst_jacobi [Nonempty M] [FiniteDimensional ℝ E] (P : PreKLA I M)
    (a b c e : Fin 3) :
    ∑ d, (P.structConst b c d * P.structConst a d e +
      P.structConst c a d * P.structConst b d e +
      P.structConst a b d * P.structConst c d e) = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hterm (u v w : Fin 3) : mlieBracket I (P.ξ u) (mlieBracket I (P.ξ v) (P.ξ w)) x =
      ∑ r, (∑ d, P.structConst v w d * P.structConst u d r) • P.ξ r x := by
    let W : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      fun d ↦ P.structConst v w d • P.ξ d
    rw [show mlieBracket I (P.ξ v) (P.ξ w) = fun y ↦ ∑ d, W d y from funext fun y ↦ by
        rw [P.bracket_eq v w y]; rfl,
      mlieBracket_fin3_sum_right (P.ξ u) W x]
    have hW (d : Fin 3) : mlieBracket I (P.ξ u) (W d) x =
        P.structConst v w d • mlieBracket I (P.ξ u) (P.ξ d) x := by
      change mlieBracket I (P.ξ u) (fun y ↦ P.structConst v w d • P.ξ d y) x = _
      exact mlieBracket_const_smul_right ((P.ξ d).contMDiff.mdifferentiableAt (by simp))
    simp_rw [hW, P.bracket_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_smul]
  have hjac := jacobi_identity_mlieBracket_apply ((P.ξ a).contMDiff.of_le (by simp) x)
    ((P.ξ b).contMDiff.of_le (by simp) x) ((P.ξ c).contMDiff.of_le (by simp) x)
  rw [hterm a b c, hterm b c a, hterm c a b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    at hjac
  simp_rw [← add_smul, ← Finset.sum_add_distrib] at hjac
  exact eq_of_sum_smul_eq (P.frameAt x) (P.frameAt_apply x) (show ∑ r, (∑ d,
    (P.structConst b c d * P.structConst a d r + P.structConst c a d * P.structConst b d r +
      P.structConst a b d * P.structConst c d r)) • P.ξ r x = ∑ r, (0 : ℝ) • P.ξ r x by
    simpa using hjac) e

/-- The adjoint matrix `(C_a)_c^b = C_{ac}^b` associated to the `a`-th generator of `P`. -/
@[expose] def PreKLA.adjointMatrix (P : PreKLA I M) (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun b c ↦ P.structConst a c b

theorem PreKLA.adjointMatrix_def (P : PreKLA I M) (a : Fin 3) :
    P.adjointMatrix a = Matrix.of fun b c ↦ P.structConst a c b := rfl

@[simp, grind =] theorem PreKLA.adjointMatrix_apply (P : PreKLA I M) (a b c : Fin 3) :
    P.adjointMatrix a b c = P.structConst a c b := rfl

/-- Component functions `c^b : M → ℝ` of a smooth vector field `V` in the pre-KLA frame `{ξ_b}`. -/
@[expose] def PreKLA.coords (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : Fin 3) (x : M) : ℝ :=
  (P.frameAt x).repr (V x) b

theorem PreKLA.coords_def (P : PreKLA I M) (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (b : Fin 3) (x : M) : P.coords V b x = (P.frameAt x).repr (V x) b := rfl

/-- Expansion of a smooth vector field in the pre-KLA frame `{ξ_b}`. -/
theorem PreKLA.sum_coords_smul (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ∑ b, P.coords V b x • P.ξ b x = V x := by
  simp_rw [PreKLA.coords_def, ← P.frameAt_apply x]; exact (P.frameAt x).sum_repr (V x)

/-- Coordinates of a pre-KLA generator itself are Kronecker deltas. -/
@[simp, grind =] theorem PreKLA.coords_xi (P : PreKLA I M) (a b : Fin 3) (x : M) :
    P.coords (P.ξ a) b x = if a = b then 1 else 0 := by
  rw [PreKLA.coords_def, ← P.frameAt_apply x a, Basis.repr_self, Finsupp.single_apply]

/-- Smoothness of the component functions `P.coords V b : M → ℝ`. -/
theorem PreKLA.contMDiff_coords [FiniteDimensional ℝ E] (P : PreKLA I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : Fin 3) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (P.coords V b) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let lf := P.toIsLocalFrameOnUniv
  rw [← contMDiffOn_univ]
  refine (lf.contMDiffOn_coeff isOpen_univ le_rfl V.contMDiff.contMDiffOn b).congr fun x _ ↦ ?_
  have hbasis : lf.toBasisAt (Set.mem_univ x) = P.frameAt x := by
    ext i; simp [IsLocalFrameOn.toBasisAt_coe, P.frameAt_apply]
  simp only [IsLocalFrameOn.coeff_apply_of_mem, Set.mem_univ, hbasis, PreKLA.coords_def]

end PreKLAAPI

section InvariantAndDualFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An **invariant frame** (IF) `{X_i}` for a pre-KLA `P`: three smooth vector fields forming a
pointwise tangent basis on `M` that commute with every generator `P.ξ a`. -/
structure InvariantFrame (P : PreKLA I M) where
  /-- The three smooth invariant frame vector fields. -/
  X : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Commutation `[ξ_a, X_i] = 0` for all `a, i` and `x ∈ M`. -/
  commute : ∀ a i x, mlieBracket I (P.ξ a) (X i) x = 0
  /-- Pointwise tangent-space basis formed by the invariant frame. -/
  frameAt : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace I x)
  /-- Compatibility of the pointwise basis with the smooth sections. -/
  frameAt_apply : ∀ x i, frameAt x i = X i x

/-- A **dual coframe** `{e^i}` for an invariant frame `X`: three smooth 1-forms on `M` dual to
`{X.X j}` at every point. -/
structure DualFrame (P : PreKLA I M) (X : InvariantFrame P) where
  /-- The three smooth dual 1-forms. -/
  e : Fin 3 → SmoothForm I M ℝ 1
  /-- Duality pairing `e^i(X_j) = δ^i_j` at every point `x ∈ M`. -/
  pair_eq : ∀ i j x, (e i).1 x ![X.X j x] = if i = j then 1 else 0

namespace DualFrame

variable {P : PreKLA I M} {X : InvariantFrame P}

/-- The fibrewise continuous linear functional `T_x M →L[ℝ] ℝ` corresponding to `D.e i` at `x`. -/
@[expose] def covector (D : DualFrame P X) (i : Fin 3) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv (D.e i) x

theorem covector_def (D : DualFrame P X) (i : Fin 3) (x : M) :
    D.covector i x = SmoothForm.degreeOneEquiv (D.e i) x := rfl

@[simp, grind =] theorem pair_apply (D : DualFrame P X) (i j : Fin 3) (x : M) :
    (D.e i).1 x ![X.X j x] = if i = j then 1 else 0 := D.pair_eq i j x

@[simp, grind =]
theorem covector_apply_vec (D : DualFrame P X) (i : Fin 3) (x : M) (v : TangentSpace I x) :
    D.covector i x v = (D.e i).1 x ![v] := SmoothForm.degreeOneEquiv_apply_apply_vec (D.e i) x v

@[grind =] theorem covector_apply_frame (D : DualFrame P X) (i j : Fin 3) (x : M) :
    D.covector i x (X.X j x) = if i = j then 1 else 0 := by rw [covector_apply_vec, pair_apply]

/-- Expansion of any tangent vector in the invariant frame using the dual coframe. -/
theorem eq_sum_apply_smul (D : DualFrame P X) (x : M) (v : TangentSpace I x) :
    ∑ i, (D.e i).1 x ![v] • X.X i x = v := by
  have hv : v = ∑ j, (X.frameAt x).repr v j • X.X j x := by
    simp_rw [← X.frameAt_apply x]; exact ((X.frameAt x).sum_repr v).symm
  have hcoord (i : Fin 3) : (D.e i).1 x ![v] = (X.frameAt x).repr v i := by
    rw [← D.covector_apply_vec]; conv_lhs => rw [hv]; simp [D.covector_apply_frame]
  simp_rw [hcoord, ← X.frameAt_apply x]; exact (X.frameAt x).sum_repr v

/-- Two dual coframes for the same invariant frame are equal. -/
@[ext] theorem ext {D₁ D₂ : DualFrame P X} (h : ∀ i x, (D₁.e i).1 x = (D₂.e i).1 x) : D₁ = D₂ := by
  cases D₁; cases D₂; congr 1; funext i; exact Subtype.ext (funext (h i))

/-- Smooth section of `T^* M` assigning to each `x ∈ M` the `i`-th coordinate functional of
`X.frameAt x`. -/
@[expose] def dualCovectorSection [FiniteDimensional ℝ E] (P : PreKLA I M) (X : InvariantFrame P)
    (i : Fin 3) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ :=
  ⟨fun x ↦ LinearMap.toContinuousLinearMap ((X.frameAt x).coord i), by
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    let lf := isLocalFrameOnUniv X.X X.frameAt X.frameAt_apply
    intro x₀
    let e₀ := trivializationAt E (TangentSpace I : M → Type _) x₀
    let e' := trivializationAt ℝ (Bundle.Trivial M ℝ : M → Type _) x₀
    let b := Module.finBasis ℝ E
    have hmem₀ : x₀ ∈ e₀.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀
    have hnhds : e₀.baseSet ∈ nhds x₀ := e₀.open_baseSet.mem_nhds hmem₀
    have hu : MapsTo (id : M → M) e₀.baseSet (e₀.baseSet ∩ e'.baseSet) :=
      fun x hx ↦ ⟨hx, by simp [e']⟩
    have hcoeff (j : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E := Bundle.Trivial M ℝ) ℝ x
          (LinearMap.toContinuousLinearMap ((X.frameAt x).coord i)
            (e₀.localFrame b j x))) e₀.baseSet := by
      intro x hx
      rw [contMDiffWithinAt_totalSpace_iff (IB := I) (F := ℝ) (E := Bundle.Trivial M ℝ)]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      refine (((lf.mono (Set.subset_univ e₀.baseSet)).contMDiffOn_coeff e₀.open_baseSet le_rfl
        (e₀.contMDiffOn_localFrame_baseSet ∞ b j) i).congr fun y hy ↦ ?_) x hx
      have hbasis : (lf.mono (Set.subset_univ e₀.baseSet)).toBasisAt hy = X.frameAt y := by
        ext k; simp [IsLocalFrameOn.toBasisAt_coe, X.frameAt_apply]
      rw [IsLocalFrameOn.coeff_apply_of_mem _ hy, hbasis]; rfl
    exact ((TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := e₀) (e' := e') b
      contMDiffOn_id hu hcoeff).contMDiffAt hnhds)⟩

/-- Construct the canonical smooth dual coframe of an invariant frame `X`. -/
def ofInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M) (X : InvariantFrame P) :
    DualFrame P X :=
  ⟨fun i ↦ SmoothForm.degreeOneEquiv.symm (dualCovectorSection P X i), fun i j x ↦ by
    simp [dualCovectorSection, ← X.frameAt_apply x j, Finsupp.single_apply, eq_comm]⟩

theorem unique (D₁ D₂ : DualFrame P X) : D₁ = D₂ := by
  ext i x v; rw [show v = ![v 0] by ext k; fin_cases k; rfl,
    ← D₁.covector_apply_vec, ← D₂.covector_apply_vec]
  conv_lhs => rw [← D₁.eq_sum_apply_smul x (v 0), map_sum]
  conv_rhs => rw [← D₁.eq_sum_apply_smul x (v 0), map_sum]
  simp only [map_smul, smul_eq_mul, covector_apply_frame]

instance instUnique [FiniteDimensional ℝ E] (P : PreKLA I M) (X : InvariantFrame P) :
    Unique (DualFrame P X) where
  default := ofInvariantFrame P X; uniq D := unique D (ofInvariantFrame P X)

end DualFrame

/-- Existence and uniqueness of the smooth dual coframe `{e^i}` for any invariant frame `X`. -/
theorem existsUnique_dualFrame [FiniteDimensional ℝ E] (P : PreKLA I M) (X : InvariantFrame P) :
    Nonempty (DualFrame P X) ∧ Subsingleton (DualFrame P X) :=
  ⟨⟨DualFrame.ofInvariantFrame P X⟩, ⟨DualFrame.unique⟩⟩

end InvariantAndDualFrame

section LieDerivAndMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Each dual 1-form `e^i` of an invariant frame has vanishing Lie derivative along every
pre-KLA generator `ξ_a`: `𝓛_{ξ_a} e^i = 0`. -/
theorem mlieDerivForm_dualFrame_eq_zero (P : PreKLA I M) {X : InvariantFrame P}
    (D : DualFrame P X) (a i : Fin 3) :
    TauCeti.mlieDerivForm (P.ξ a) (D.e i : RoughForm I M ℝ 1) = 0 := by
  ext x v; rw [show v = ![v 0] by ext k; fin_cases k; rfl, Pi.zero_apply]
  let L : TangentSpace I x →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
      (TauCeti.mlieDerivForm (P.ξ a) (D.e i : RoughForm I M ℝ 1) x)
  have hL (w : TangentSpace I x) :
      TauCeti.mlieDerivForm (P.ξ a) (D.e i : RoughForm I M ℝ 1) x ![w] = L w := by
    simp [L, Matrix.vec_single_eq_const]
  rw [show (TauCeti.mlieDerivForm (P.ξ a) (D.e i : RoughForm I M ℝ 1) x) ![v 0] = L (v 0) from
    hL (v 0), ← D.eq_sum_apply_smul x (v 0), map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, smul_eq_mul, ← hL]
  have hlie := TauCeti.mlieDerivForm_apply_one (I := I) (φ := (D.e i : RoughForm I M ℝ 1))
    (V := P.ξ a) (W := X.X j) (x := x) ((D.e i).mdifferentiableAt x)
    ((X.X j).contMDiff.mdifferentiableAt (by simp))
  rw [show (fun y ↦ (D.e i).1 y ![X.X j y]) = fun _ ↦ if i = j then (1 : ℝ) else 0 from
      funext (D.pair_eq i j),
    mvfderiv_const (if i = j then (1 : ℝ) else 0), zero_apply,
    X.commute a j x, show (![(0 : TangentSpace I x)] : Fin 1 → TangentSpace I x) = 0 by
      ext k; fin_cases k; rfl, ContinuousAlternatingMap.map_zero, sub_self] at hlie
  rw [hlie, mul_zero]

private theorem mvfderiv_dualFrame_apply {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (a i : Fin 3) {W : Π x : M, TangentSpace I x} {x : M}
    (hW : MDiffAt (T% W) x) :
    mvfderiv I (fun y ↦ D.covector i y (W y)) x (P.ξ a x) =
      D.covector i x (mlieBracket I (P.ξ a) W x) := by
  have hlie := TauCeti.mlieDerivForm_apply_one (I := I) (φ := (D.e i : RoughForm I M ℝ 1))
    (V := P.ξ a) (W := W) (x := x) ((D.e i).mdifferentiableAt x) hW
  have hzero : TauCeti.mlieDerivForm (P.ξ a) (D.e i : RoughForm I M ℝ 1) x ![W x] = 0 := by
    rw [mlieDerivForm_dualFrame_eq_zero P D a i]; rfl
  simp only [D.covector_apply_vec]; linarith

/-- Spatial bilinear form `B_x = ∑ i j, γ_{ij} e^i_x ⊗ e^j_x` built from a dual coframe and a
constant matrix `γ`. -/
@[expose] def constSpatialBilin {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ∑ i, ∑ j, γ i j • ((D.covector i x).smulRight (D.covector j x))

theorem constSpatialBilin_def {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (x : M) :
    constSpatialBilin D γ x = ∑ i, ∑ j, γ i j • ((D.covector i x).smulRight (D.covector j x)) := rfl

@[simp, grind =]
theorem constSpatialBilin_apply {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (x : M) (u v : TangentSpace I x) :
    constSpatialBilin D γ x u v = ∑ i, ∑ j, γ i j * ((D.e i).1 x ![u] * (D.e j).1 x ![v]) := by
  simp [constSpatialBilin_def]

/-- Vanishing of the Lie derivative of `constSpatialBilin D γ` along every `P.ξ a`, expressed via
the directional-derivative / Lie-bracket identity
`ξ_a(B(Y, Z)) = B([ξ_a, Y], Z) + B(Y, [ξ_a, Z])`. -/
theorem lieDeriv_constSpatialBilin_eq_zero (P : PreKLA I M) {X : InvariantFrame P}
    (D : DualFrame P X) (γ : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ constSpatialBilin D γ y (Y y) (Z y)) x (P.ξ a x) =
      constSpatialBilin D γ x (mlieBracket I (P.ξ a) Y x) (Z x) +
        constSpatialBilin D γ x (Y x) (mlieBracket I (P.ξ a) Z x) := by
  have hdY (i : Fin 3) : MDiffAt (fun y ↦ D.covector i y (Y y)) x :=
    ((mdifferentiableAt_totalSpace I _).mp (((SmoothForm.degreeOneEquiv (D.e i)).contMDiff
      |>.mdifferentiable (by simp) x).clm_bundle_apply hY)).2
  have hdZ (j : Fin 3) : MDiffAt (fun y ↦ D.covector j y (Z y)) x :=
    ((mdifferentiableAt_totalSpace I _).mp (((SmoothForm.degreeOneEquiv (D.e j)).contMDiff
      |>.mdifferentiable (by simp) x).clm_bundle_apply hZ)).2
  have hmvf_sum : ∀ (t : Finset (Fin 3)) (f : Fin 3 → M → ℝ),
      (∀ k ∈ t, MDiffAt (f k) x) →
        MDiffAt (fun y ↦ ∑ k ∈ t, f k y) x ∧
          mvfderiv I (fun y ↦ ∑ k ∈ t, f k y) x (P.ξ a x) =
            ∑ k ∈ t, mvfderiv I (f k) x (P.ξ a x) := by
    classical
    intro t f hf
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨mdifferentiableAt_const (c := (0 : ℝ)), ?_⟩
      simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
    | insert k s hk ih =>
      have hk_diff : MDiffAt (f k) x := hf k (Finset.mem_insert_self k s)
      obtain ⟨hs_diff, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hfn : (fun y ↦ ∑ j ∈ insert k s, f j y) = f k + fun y ↦ ∑ j ∈ s, f j y := by
        funext y; exact Finset.sum_insert hk
      rw [hfn]
      exact ⟨hk_diff.add hs_diff, by
        rw [mvfderiv_add hk_diff hs_diff, add_apply, hs_eq, Finset.sum_insert hk]⟩
  have hprod (i j : Fin 3) :
      mvfderiv I (fun y ↦ γ i j * (D.covector i y (Y y) * D.covector j y (Z y))) x (P.ξ a x) =
        γ i j * (D.covector i x (Y x) * mvfderiv I (fun y ↦ D.covector j y (Z y)) x (P.ξ a x) +
          D.covector j x (Z x) * mvfderiv I (fun y ↦ D.covector i y (Y y)) x (P.ξ a x)) := by
    have hmul := mvfderiv_mul (hdY i) (hdZ j)
    have hsm := mvfderiv_smul (a := fun _ : M ↦ γ i j) (mdifferentiableAt_const (c := γ i j))
      ((hdY i).mul (hdZ j))
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (P.ξ a x)) hsm
    simp only [smul_eq_mul, mvfderiv_const, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, zero_mul, add_zero, hmul] at h1
    exact h1
  let term : Fin 3 → Fin 3 → M → ℝ :=
    fun i j y ↦ γ i j * (D.covector i y (Y y) * D.covector j y (Z y))
  have hterm_diff (i j : Fin 3) : MDiffAt (term i j) x :=
    (mdifferentiableAt_const (c := γ i j)).mul ((hdY i).mul (hdZ j))
  let outerRow : Fin 3 → M → ℝ := fun i y ↦ ∑ j ∈ Finset.univ, term i j y
  have houter_diff (i : Fin 3) : MDiffAt (outerRow i) x :=
    (hmvf_sum Finset.univ (term i) fun j _ ↦ hterm_diff i j).1
  rw [show (fun y ↦ constSpatialBilin D γ y (Y y) (Z y)) =
        fun y ↦ ∑ i ∈ Finset.univ, outerRow i y by
      funext y; simp [constSpatialBilin_apply, outerRow, term],
    (hmvf_sum Finset.univ outerRow fun i _ ↦ houter_diff i).2]
  simp_rw [outerRow,
    fun i : Fin 3 ↦ (hmvf_sum Finset.univ (term i) fun j _ ↦ hterm_diff i j).2,
    term, hprod, mvfderiv_dualFrame_apply D a _ hY, mvfderiv_dualFrame_apply D a _ hZ,
    constSpatialBilin_apply, D.covector_apply_vec, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem constSpatialBilin_symm {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (hγ_symm : γ.IsSymm) (x : M) :
    (constSpatialBilin D γ x).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩; simp only [ContinuousLinearMap.toBilinForm_apply, constSpatialBilin_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hγ_symm.apply i j, mul_comm ((D.e i).1 x ![v])]

/-- Smooth nondegenerate metric on `M` built from a dual coframe `{e^i}` and a constant symmetric
nondegenerate `3 × 3` matrix `γ`. -/
def spatialMetric [FiniteDimensional ℝ E] {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (γ : Matrix (Fin 3) (Fin 3) ℝ) (hγ_symm : γ.IsSymm)
    (hγ_det : IsUnit γ.det) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨constSpatialBilin D γ, by
      let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
        TangentBundle.contMDiffVectorBundle
      have heq : constSpatialBilin D γ = fun x ↦ ∑ i, ∑ j,
          γ i j • (((SmoothForm.degreeOneEquiv (D.e i) x)).smulRight
            (SmoothForm.degreeOneEquiv (D.e j) x)) := rfl
      rw [heq]
      exact ContMDiff.sum_section fun i _ ↦ ContMDiff.sum_section fun j _ ↦
        contMDiff_const.smul_section (contMDiff_smulRight_section
          (SmoothForm.degreeOneEquiv (D.e i)) (SmoothForm.degreeOneEquiv (D.e j)))⟩
  symm := constSpatialBilin_symm D γ hγ_symm
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace I x,
        (∀ v : TangentSpace I x, (constSpatialBilin D γ x).toBilinForm u v = 0) → u = 0 := by
      intro u hu; let w : Fin 3 → ℝ := fun i ↦ (D.e i).1 x ![u]
      have hmul : γ *ᵥ w = 0 := by
        ext j; have huj := hu (X.X j x)
        simp only [ContinuousLinearMap.toBilinForm_apply, constSpatialBilin_apply, D.pair_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at huj
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
        exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hγ_symm.apply j i]) huj
      have hw0 : w = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul γ hγ_det] using
          congrArg (fun z ↦ γ⁻¹ *ᵥ z) hmul
      rw [← D.eq_sum_apply_smul x u]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show (D.e i).1 x ![u] = 0 from congrFun hw0 i, zero_smul]
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦
      ((constSpatialBilin_symm D γ hγ_symm x).eq v u).trans
        (by change (constSpatialBilin D γ x).toBilinForm u v = 0; exact hv u)⟩

@[simp, grind =]
theorem spatialMetric_apply [FiniteDimensional ℝ E] {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (γ : Matrix (Fin 3) (Fin 3) ℝ) (hγ_symm : γ.IsSymm)
    (hγ_det : IsUnit γ.det) (x : M) (u v : TangentSpace I x) :
    spatialMetric D γ hγ_symm hγ_det x u v =
      ∑ i, ∑ j, γ i j * ((D.e i).1 x ![u] * (D.e j).1 x ![v]) :=
  constSpatialBilin_apply D γ x u v

/-- Every pre-KLA generator `P.ξ a` is a Killing vector field of `spatialMetric D γ`. -/
theorem isKillingField_spatialMetric [FiniteDimensional ℝ E] (P : PreKLA I M)
    {X : InvariantFrame P} (D : DualFrame P X)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) (hγ_symm : γ.IsSymm) (hγ_det : IsUnit γ.det)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : (spatialMetric D γ hγ_symm hγ_det).IsLeviCivitaConnection cov) (a : Fin 3) :
    (spatialMetric D γ hγ_symm hγ_det).IsKillingField cov (P.ξ a) := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  intro x u v
  rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    ← D.eq_sum_apply_smul x u, ← D.eq_sum_apply_smul x v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_)
  have hlie := hcov.lieDerivMetric_eq_mvfderiv (V := P.ξ a) (X := X.X i) (Y := X.X j) (x := x)
    ((P.ξ a).contMDiff.mdifferentiableAt (by simp)) ((X.X i).contMDiff.mdifferentiableAt (by simp))
    ((X.X j).contMDiff.mdifferentiableAt (by simp))
  have hbr := lieDeriv_constSpatialBilin_eq_zero P D γ a (x := x)
    ((X.X i).contMDiff.mdifferentiableAt (by simp)) ((X.X j).contMDiff.mdifferentiableAt (by simp))
  rw [hlie]
  change mvfderiv I (fun y ↦ constSpatialBilin D γ y (X.X i y) (X.X j y)) x (P.ξ a x) -
    constSpatialBilin D γ x (mlieBracket I (P.ξ a) (X.X i) x) (X.X j x) -
    constSpatialBilin D γ x (X.X i x) (mlieBracket I (P.ξ a) (X.X j) x) = 0
  rw [hbr]; ring

/-! ### Synchronous Spacetime Metric on `ℝ × M` -/

/-- Spatial lift of a vector field `V` on `M` to the spacetime product `ℝ × M`: `(0, V x)`. -/
@[expose] def liftSpatial (V : Π x : M, TangentSpace I x) :
    Π p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  prodVectorField (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) V

omit [IsManifold I ∞ M] in
@[simp, grind =]
theorem liftSpatial_apply (V : Π x : M, TangentSpace I x) (p : ℝ × M) :
    liftSpatial V p = ((0 : ℝ), V p.2) :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

/-- Smoothness of the spatial lift of a smooth vector field on `M`. -/
theorem contMDiff_liftSpatial (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞ (T% (liftSpatial (I := I) V)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) V.contMDiff

/-- Smooth covector section `dt` on `ℝ × M` projecting tangent vectors onto their temporal
component. -/
@[expose] def dtCovector :
    Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; (ℝ × E) →L[ℝ] ℝ,
      fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ⟯ :=
  ⟨fun p ↦ ContinuousLinearMap.fst ℝ ℝ (TangentSpace I p.2), by
    let _ : IsManifold (𝓘(ℝ, ℝ).prod I) (∞ + 1) (ℝ × M) :=
      IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let Vprod : (ℝ × M) → Type _ := TangentSpace (𝓘(ℝ, ℝ).prod I)
    let _ : TopologicalSpace (TotalSpace (ℝ × E) Vprod) := inferInstance
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (V := Vprod)
      (W := Bundle.Trivial (ℝ × M) ℝ) (c := fun _ ↦ ContinuousLinearMap.fst ℝ ℝ E)
      fun p₀ p hp₁ _ ↦ ?_
    apply ContinuousLinearMap.ext; intro u
    have hp1' : p ∈ (chartAt (ModelProd ℝ H) p₀).source := by
      simpa [Vprod, TangentBundle.trivializationAt_baseSet] using hp₁
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst']
    have h1 := congrArg Prod.fst
      (tangentSpaceProdEquiv_symmL_trivializationAt (I := 𝓘(ℝ, ℝ)) (J := I) hp1' u)
    rw [tangentSpaceProdEquiv_apply, TangentBundle.symmL_model_space] at h1
    exact h1⟩

/-- Pullback of the `i`-th spatial dual covector `D.covector i` to the spacetime product `ℝ × M`. -/
@[expose] def spatialSpacetimeCovector {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (i : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; (ℝ × E) →L[ℝ] ℝ,
      fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ⟯ :=
  ⟨fun p ↦ (D.covector i p.2).comp (ContinuousLinearMap.snd ℝ ℝ (TangentSpace I p.2)), by
    let _ : IsManifold (𝓘(ℝ, ℝ).prod I) (∞ + 1) (ℝ × M) :=
      IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    intro p₀
    let Vprod : (ℝ × M) → Type _ := TangentSpace (𝓘(ℝ, ℝ).prod I)
    let _ : TopologicalSpace (TotalSpace (ℝ × E) Vprod) := inferInstance
    let e_prod := trivializationAt (ℝ × E) Vprod p₀
    have hmem : p₀ ∈ e_prod.baseSet := FiberBundle.mem_baseSet_trivializationAt (ℝ × E) Vprod p₀
    have hnhds : e_prod.baseSet ∈ nhds p₀ := e_prod.open_baseSet.mem_nhds hmem
    rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
    refine ((((contMDiffAt_hom_bundle _).mp
      ((SmoothForm.degreeOneEquiv (D.e i)).contMDiff p₀.2)).2.comp p₀
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := I))).clm_comp (contMDiffAt_const (c :=
      ContinuousLinearMap.snd ℝ ℝ E))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p hp
    apply ContinuousLinearMap.ext; intro u
    have hp' : p ∈ (chartAt (ModelProd ℝ H) p₀).source := by
      simpa [e_prod, Vprod, TangentBundle.trivializationAt_baseSet] using hp
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_snd', D.covector_def]
    have h2 := congrArg Prod.snd
      (tangentSpaceProdEquiv_symmL_trivializationAt (I := 𝓘(ℝ, ℝ)) (J := I) hp' u)
    rw [tangentSpaceProdEquiv_apply] at h2
    exact congrArg (SmoothForm.degreeOneEquiv (D.e i) p.2) h2⟩

/-- The four spacetime frame vector fields `{∂_t, X_1, X_2, X_3}` on `ℝ × M`. -/
@[expose] def spacetimeFrame {P : PreKLA I M} (X : InvariantFrame P) :
    Fin 4 → Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; ℝ × E,
      (TangentSpace (𝓘(ℝ, ℝ).prod I) : ℝ × M → Type _)⟯ :=
  Fin.cases
    ⟨prodVectorField (fun _ : ℝ ↦ (1 : ℝ)) 0,
      contMDiff_prodVectorField ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
        (contMDiff_zeroSection ℝ _)⟩
    fun i ↦ ⟨liftSpatial (X.X i), contMDiff_liftSpatial (X.X i)⟩

@[simp, grind =] theorem spacetimeFrame_zero {P : PreKLA I M} (X : InvariantFrame P) (p : ℝ × M) :
    spacetimeFrame X 0 p = ((1 : ℝ), (0 : TangentSpace I p.2)) :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

@[simp, grind =]
theorem spacetimeFrame_succ {P : PreKLA I M} (X : InvariantFrame P) (i : Fin 3) (p : ℝ × M) :
    spacetimeFrame X i.succ p = ((0 : ℝ), X.X i p.2) :=
  Prod.ext (prodVectorField_fst _ _ p) (prodVectorField_snd _ _ p)

/-- The four spacetime dual covector fields `{dt, e^1, e^2, e^3}` on `ℝ × M`. -/
def spacetimeCovector {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X) :
    Fin 4 → Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; (ℝ × E) →L[ℝ] ℝ,
      fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ⟯ :=
  Fin.cases dtCovector (spatialSpacetimeCovector D)

/-- The four spacetime dual 1-forms `{dt, e^1, e^2, e^3}` on `ℝ × M`. -/
@[expose] def spacetimeCoframe {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X) :
    Fin 4 → SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
  fun μ ↦ SmoothForm.degreeOneEquiv.symm (spacetimeCovector D μ)

@[simp, grind =]
theorem spacetimeCoframe_zero_apply {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (p : ℝ × M) (u : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    (spacetimeCoframe D 0).1 p ![u] = u.1 := by
  rw [spacetimeCoframe, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change dtCovector p u = u.1
  rfl

@[simp, grind =]
theorem spacetimeCoframe_succ_apply {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (i : Fin 3) (p : ℝ × M) (u : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    (spacetimeCoframe D i.succ).1 p ![u] = (D.e i).1 p.2 ![u.2] := by
  rw [spacetimeCoframe, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change D.covector i p.2 u.2 = (D.e i).1 p.2 ![u.2]
  exact D.covector_apply_vec i p.2 u.2

@[simp, grind =]
theorem spacetimeCoframe_pair {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (μ ν : Fin 4) (p : ℝ × M) :
    (spacetimeCoframe D μ).1 p ![spacetimeFrame X ν p] = if μ = ν then 1 else 0 := by
  have h0 : (![(0 : TangentSpace I p.2)] : Fin 1 → TangentSpace I p.2) = 0 := by
    ext k; fin_cases k; rfl
  induction μ using Fin.cases with
  | zero =>
    induction ν using Fin.cases with
    | zero => rw [spacetimeCoframe_zero_apply, spacetimeFrame_zero]; simp
    | succ j =>
      rw [spacetimeCoframe_zero_apply, spacetimeFrame_succ]
      simp [Ne.symm (Fin.succ_ne_zero j)]
  | succ i =>
    induction ν using Fin.cases with
    | zero => rw [spacetimeCoframe_succ_apply, spacetimeFrame_zero]; simp [h0]
    | succ j => rw [spacetimeCoframe_succ_apply, spacetimeFrame_succ]; simp

/-- Block-diagonal `4 × 4` matrix `diag(g₀₀, g_sp)` built from a scalar `g₀₀` and `3 × 3` matrix
`g_sp`. -/
@[expose] def blockDiag4 (g₀₀ : ℝ) (g_sp : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases (Fin.cases g₀₀ (fun _ ↦ 0) ν) (fun i ↦ Fin.cases 0 (fun j ↦ g_sp i j) ν) μ

@[simp, grind =] theorem blockDiag4_zero_zero (g₀₀ : ℝ) (g_sp : Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiag4 g₀₀ g_sp 0 0 = g₀₀ := rfl

@[simp, grind =]
theorem blockDiag4_zero_succ (g₀₀ : ℝ) (g_sp : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    blockDiag4 g₀₀ g_sp 0 j.succ = 0 := rfl

@[simp, grind =]
theorem blockDiag4_succ_zero (g₀₀ : ℝ) (g_sp : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    blockDiag4 g₀₀ g_sp i.succ 0 = 0 := rfl

@[simp, grind =]
theorem blockDiag4_succ_succ (g₀₀ : ℝ) (g_sp : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    blockDiag4 g₀₀ g_sp i.succ j.succ = g_sp i j := rfl

/-- Diagonal Minkowski metric matrix `η = diag(-1, 1, 1, 1)`. -/
@[expose] def minkowskiDiag : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

@[simp, grind =] theorem minkowskiDiag_apply (μ ν : Fin 4) :
    minkowskiDiag μ ν = if μ = ν then ![-1, 1, 1, 1] μ else 0 := by
  simp [minkowskiDiag, Matrix.diagonal_apply]

theorem spacetimeBilin_apply_aux {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (g₀₀ : ℝ → ℝ) (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (p : ℝ × M) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    ((g₀₀ p.1 • ((dtCovector p).smulRight (dtCovector p)) +
      ∑ i : Fin 3, ∑ j : Fin 3, g_spatial p.1 i j •
        ((spatialSpacetimeCovector D i p).smulRight
          (spatialSpacetimeCovector D j p))) :
      TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ) u v =
      g₀₀ p.1 * (u.1 * v.1) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          g_spatial p.1 i j * ((D.e i).1 p.2 ![u.2] * (D.e j).1 p.2 ![v.2]) := by
  have hdt : dtCovector p u * dtCovector p v = u.1 * v.1 := rfl
  have hsp (i : Fin 3) (w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
      spatialSpacetimeCovector D i p w = (D.e i).1 p.2 ![w.2] := D.covector_apply_vec i p.2 w.2
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hdt, hsp]

theorem spacetimeBilin_symm_aux {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (g₀₀ : ℝ → ℝ) (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (p : ℝ × M) :
    (g₀₀ p.1 • ((dtCovector p).smulRight (dtCovector p)) +
      ∑ i : Fin 3, ∑ j : Fin 3, g_spatial p.1 i j •
        ((spatialSpacetimeCovector D i p).smulRight
          (spatialSpacetimeCovector D j p))).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, spacetimeBilin_apply_aux]
  congr 1; · ring
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [(hg_sp_symm p.1).apply i j]; ring

/-- Synchronous nondegenerate spacetime metric `g = g₀₀(t) dt² + ∑ i j, g_{ij}(t) e^i ⊗ e^j` on
`ℝ × M` constructed from a dual coframe `{e^i}`, smooth nonvanishing `g₀₀`, and smooth symmetric
nondegenerate `g_spatial`. -/
def spacetimeMetric [FiniteDimensional ℝ E] {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M) where
  toContMDiffSection :=
    ⟨fun p ↦ g₀₀ p.1 • ((dtCovector p).smulRight (dtCovector p)) +
        ∑ i : Fin 3, ∑ j : Fin 3, g_spatial p.1 i j •
          ((spatialSpacetimeCovector D i p).smulRight (spatialSpacetimeCovector D j p)),
      contMDiff_bilinearComb_section (J := 𝓘(ℝ, ℝ).prod I) (N := ℝ × M)
        dtCovector (spatialSpacetimeCovector D) (fun p ↦ g₀₀ p.1)
        (hg₀₀_smooth.contMDiff.comp contMDiff_fst) (fun i j p ↦ g_spatial p.1 i j)
        (fun i j ↦ (hg_sp_smooth i j).contMDiff.comp contMDiff_fst)⟩
  symm p := spacetimeBilin_symm_aux D g₀₀ g_spatial hg_sp_symm p
  nondegenerate p := by
    let B : TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
      g₀₀ p.1 • ((dtCovector p).smulRight (dtCovector p)) +
        ∑ i : Fin 3, ∑ j : Fin 3, g_spatial p.1 i j •
          ((spatialSpacetimeCovector D i p).smulRight (spatialSpacetimeCovector D j p))
    have h0vec : (![(0 : TangentSpace I p.2)] : Fin 1 → TangentSpace I p.2) = 0 := by
      ext k; fin_cases k; rfl
    have hsep : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod I) p,
        (∀ v : TangentSpace (𝓘(ℝ, ℝ).prod I) p, B.toBilinForm u v = 0) → u = 0 := by
      intro u hu
      have hu0 : B u ((1 : ℝ), (0 : TangentSpace I p.2)) = 0 :=
        hu ((1 : ℝ), (0 : TangentSpace I p.2))
      rw [spacetimeBilin_apply_aux D g₀₀ g_spatial p u ((1 : ℝ), (0 : TangentSpace I p.2))] at hu0
      simp only [h0vec, ContinuousAlternatingMap.map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, mul_one] at hu0
      let w : Fin 3 → ℝ := fun i ↦ (D.e i).1 p.2 ![u.2]
      have hmul : g_spatial p.1 *ᵥ w = 0 := by
        ext j
        have huj : B u ((0 : ℝ), X.X j p.2) = 0 := hu ((0 : ℝ), X.X j p.2)
        rw [spacetimeBilin_apply_aux D g₀₀ g_spatial p u ((0 : ℝ), X.X j p.2)] at huj
        simp only [mul_zero, zero_add, D.pair_apply, mul_ite, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at huj
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [(hg_sp_symm p.1).apply j i]).trans huj
      have hw0 : w = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (g_spatial p.1) (hg_sp_det p.1)] using
          congrArg (fun z ↦ (g_spatial p.1)⁻¹ *ᵥ z) hmul
      refine Prod.ext ((mul_eq_zero.mp hu0).resolve_left (hg₀₀_ne p.1)) ?_
      rw [← D.eq_sum_apply_smul p.2 u.2]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : (D.e i).1 p.2 ![u.2] = 0 := congrFun hw0 i
      rw [hi0]
      exact zero_smul ℝ (X.X i p.2)
    exact ⟨fun u hu ↦ hsep u (fun v ↦ hu v), fun v hv ↦ hsep v fun u ↦ by
      have hsymm := (spacetimeBilin_symm_aux D g₀₀ g_spatial hg_sp_symm p).eq v u
      exact hsymm.trans (hv u)⟩

@[simp, grind =]
theorem spacetimeMetric_apply [FiniteDimensional ℝ E] {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    (p : ℝ × M) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm hg_sp_det p u v =
      g₀₀ p.1 * (u.1 * v.1) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          g_spatial p.1 i j * ((D.e i).1 p.2 ![u.2] * (D.e j).1 p.2 ![v.2]) :=
  spacetimeBilin_apply_aux D g₀₀ g_spatial p u v

theorem spacetimeMetric_apply_coframe [FiniteDimensional ℝ E] {P : PreKLA I M}
    {X : InvariantFrame P} (D : DualFrame P X)
    (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    (p : ℝ × M) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm hg_sp_det p u v =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        blockDiag4 (g₀₀ p.1) (g_spatial p.1) μ ν *
          ((spacetimeCoframe D μ).1 p ![u] * (spacetimeCoframe D ν).1 p ![v]) := by
  rw [Fin.sum_univ_succ]; simp only [Fin.sum_univ_succ, blockDiag4_zero_zero,
    blockDiag4_zero_succ, blockDiag4_succ_zero, blockDiag4_succ_succ, spacetimeCoframe_zero_apply,
    spacetimeCoframe_succ_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  exact spacetimeMetric_apply D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
    hg_sp_det p u v

private theorem eq_sum_spacetimeFrame {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (p : ℝ × M) (w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    w = w.1 • spacetimeFrame X 0 p +
      ∑ i : Fin 3, (D.e i).1 p.2 ![w.2] • spacetimeFrame X i.succ p := by
  let f0 : ℝ × TangentSpace I p.2 := spacetimeFrame X 0 p
  let fi : Fin 3 → ℝ × TangentSpace I p.2 := fun i ↦ spacetimeFrame X i.succ p
  have hf0 : f0 = ((1 : ℝ), (0 : TangentSpace I p.2)) := spacetimeFrame_zero X p
  have hfi : ∀ i, fi i = ((0 : ℝ), X.X i p.2) := fun i ↦ spacetimeFrame_succ X i p
  let rhs : ℝ × TangentSpace I p.2 := w.1 • f0 + ∑ i : Fin 3, (D.e i).1 p.2 ![w.2] • fi i
  change (w : ℝ × TangentSpace I p.2) = rhs
  refine Prod.ext ?_ ?_
  · simp [rhs, hf0, hfi, Fin.sum_univ_three]
  · simp only [rhs, hf0, hfi, Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
      zero_add]
    have hsum := D.eq_sum_apply_smul p.2 w.2
    rw [Fin.sum_univ_three] at hsum
    exact hsum.symm

private theorem mlieBracket_liftSpatial_spacetimeFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (X : InvariantFrame P) (a : Fin 3) (μ : Fin 4) (p : ℝ × M) :
    mlieBracket (𝓘(ℝ, ℝ).prod I) (liftSpatial (I := I) (P.ξ a)) (spacetimeFrame X μ) p = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) ℝ :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have h0R : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hξa : MDiffAt (T% (P.ξ a : Π y : M, TangentSpace I y)) p.2 :=
    (P.ξ a).contMDiff.mdifferentiableAt (by simp)
  induction μ using Fin.cases with
  | zero =>
    have h1R : MDiffAt (T% (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y))) p.1 :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    change mlieBracket (𝓘(ℝ, ℝ).prod I) (prodVectorField 0 (P.ξ a))
      (prodVectorField (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y)) 0) p = 0
    rw [mlieBracket_swap_apply, mlieBracket_prodVectorField_horizontal_vertical h1R hξa, neg_zero]
  | succ i =>
    change mlieBracket (𝓘(ℝ, ℝ).prod I) (prodVectorField 0 (P.ξ a))
      (prodVectorField 0 (X.X i)) p = 0
    rw [mlieBracket_prodVectorField h0R h0R hξa ((X.X i).contMDiff.mdifferentiableAt (by simp))]
    exact Prod.ext ((prodVectorField_fst _ _ p).trans (mlieBracket_const_model_space 0 0 p.1))
      ((prodVectorField_snd _ _ p).trans (X.commute a i p.2))

private theorem isKillingField_liftSpatial_of_coframe [FiniteDimensional ℝ E] (P : PreKLA I M)
    {X : InvariantFrame P} (D : DualFrame P X)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M))
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_eval : ∀ μ ν (q : ℝ × M),
      g q (spacetimeFrame X μ q) (spacetimeFrame X ν q) = g_mat q.1 μ ν)
    (a : Fin 3) :
    g.IsKillingField cov (liftSpatial (I := I) (P.ξ a)) := by
  let V : Π p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p := liftSpatial (I := I) (P.ξ a)
  have hframe (μ ν : Fin 4) (p : ℝ × M) :
      g.lieDerivMetric cov V p (spacetimeFrame X μ p) (spacetimeFrame X ν p) = 0 := by
    rw [hcov.lieDerivMetric_eq_mvfderiv
      ((contMDiff_liftSpatial (P.ξ a)).mdifferentiableAt (by simp))
      ((spacetimeFrame X μ).contMDiff.mdifferentiableAt (by simp))
      ((spacetimeFrame X ν).contMDiff.mdifferentiableAt (by simp)),
      mlieBracket_liftSpatial_spacetimeFrame P X a μ p,
      mlieBracket_liftSpatial_spacetimeFrame P X a ν p,
      show g p 0 ((spacetimeFrame X ν) p) = 0 by simp,
      show g p ((spacetimeFrame X μ) p) 0 = 0 by simp, sub_zero, sub_zero]
    have hcomp := mvfderiv_comp_apply p ((hg_smooth μ ν).contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I)) (V p)
    have hVp : mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst p (V p) = 0 := by
      rw [(hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p).mfderiv]; change (V p).1 = 0; simp [V]
    rw [show (fun q : ℝ × M ↦ g q (spacetimeFrame X μ q) (spacetimeFrame X ν q)) =
        (fun t ↦ g_mat t μ ν) ∘ Prod.fst from funext fun q ↦ hg_eval μ ν q,
      hcomp, hVp, map_zero]
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  intro p u v
  rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply]
  conv_lhs => rw [eq_sum_spacetimeFrame D p u, eq_sum_spacetimeFrame D p v]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  dsimp only [V] at hframe
  simp only [hframe, mul_zero, Finset.sum_const_zero, add_zero]

/-- For every `a : Fin 3`, the spatial lift of `P.ξ a` to `ℝ × M` is a **Killing vector field**
of the synchronous spacetime metric `spacetimeMetric`. -/
theorem isKillingField_liftSpatial [FiniteDimensional ℝ E] (P : PreKLA I M)
    {X : InvariantFrame P} (D : DualFrame P X)
    (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p)}
    (hcov : (spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
      hg_sp_det).IsLeviCivitaConnection cov) (a : Fin 3) :
    (spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
      hg_sp_det).IsKillingField cov (liftSpatial (I := I) (P.ξ a)) := by
  refine isKillingField_liftSpatial_of_coframe P D _ hcov
    (fun t ↦ blockDiag4 (g₀₀ t) (g_spatial t)) (fun μ ν ↦ ?_) (fun μ ν q ↦ ?_) a
  · induction μ using Fin.cases with
    | zero => induction ν using Fin.cases <;> [exact hg₀₀_smooth; exact contDiff_const]
    | succ i => induction ν using Fin.cases <;> [exact contDiff_const; exact hg_sp_smooth i _]
  · rw [spacetimeMetric_apply_coframe]
    simp only [spacetimeCoframe_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- Specialization of `isKillingField_liftSpatial` to the canonical Levi-Civita connection
`spacetimeMetric.leviCivitaConnection`. -/
theorem isKillingField_leviCivitaConnection_liftSpatial [FiniteDimensional ℝ E] (P : PreKLA I M)
    {X : InvariantFrame P} (D : DualFrame P X) (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀)
    (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0) (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    (a : Fin 3) :
    (spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
      hg_sp_det).IsKillingField
      (spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
        hg_sp_det).leviCivitaConnection (liftSpatial (I := I) (P.ξ a)) :=
  isKillingField_liftSpatial P D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm
    hg_sp_det (ContMDiffNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection _) a

/-- Synchronous tetrad covectors `ẽ^μ = ∑ ν, b^μ_ν(t) e^ν` on `ℝ × M`. -/
def synchronousCovector {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (b : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
  ∑ ν : Fin 4, b p.1 μ ν • SmoothForm.degreeOneEquiv (spacetimeCoframe D ν) p

@[simp, grind =]
theorem synchronousCovector_apply {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (b : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (p : ℝ × M)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    synchronousCovector D b μ p u = ∑ ν : Fin 4, b p.1 μ ν * (spacetimeCoframe D ν).1 p ![u] := by
  simp [synchronousCovector]

/-- **Orthonormal synchronous form identity**: if
`(b t)ᵀ * minkowskiDiag * b t = blockDiag4 (g₀₀ t) (g_spatial t)`, then `spacetimeMetric`
equals the Minkowski combination of `ẽ^μ = ∑ ν, b^μ_ν(t) e^ν`. -/
theorem spacetimeMetric_eq_minkowski_synchronous [FiniteDimensional ℝ E] {P : PreKLA I M}
    {X : InvariantFrame P} (D : DualFrame P X) (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀)
    (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0) (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    (b : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hb : ∀ t, (b t)ᵀ * minkowskiDiag * b t = blockDiag4 (g₀₀ t) (g_spatial t))
    (p : ℝ × M) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm hg_sp_det p u v =
      ∑ μ : Fin 4, (![-1, 1, 1, 1] μ) *
        (synchronousCovector D b μ p u * synchronousCovector D b μ p v) := by
  rw [spacetimeMetric_apply_coframe]
  simp only [synchronousCovector_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext ρ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← show ∑ μ : Fin 4, (![-1, 1, 1, 1] μ) * (b p.1 μ ν * b p.1 μ ρ) =
      blockDiag4 (g₀₀ p.1) (g_spatial p.1) ν ρ from by
    simpa [Matrix.mul_apply, mul_comm, mul_left_comm, mul_assoc] using
      congrFun (congrFun (hb p.1) ν) ρ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-! ### General Time-Dependent Spacetime Metric on `ℝ × M` -/

private def generalSpacetimeBilin {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, g_mat p.1 μ ν •
    ((SmoothForm.degreeOneEquiv (spacetimeCoframe D μ) p).smulRight
      (SmoothForm.degreeOneEquiv (spacetimeCoframe D ν) p))

private lemma generalBilin_symm_aux {P : PreKLA I M} {X : InvariantFrame P} (D : DualFrame P X)
    (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (hg_symm : ∀ t, (g_mat t).IsSymm) (p : ℝ × M) :
    (generalSpacetimeBilin D g_mat p).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, generalSpacetimeBilin, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
    rw [(hg_symm p.1).apply μ ν]; ring

/-- General smooth nondegenerate time-dependent spacetime metric `g = g_{μν}(t) e^μ e^ν` on
`ℝ × M` constructed from any dual coframe `{e^μ}` (allowing non-synchronous `g_{0i}(t) ≠ 0`). -/
def generalSpacetimeMetric [FiniteDimensional ℝ E] {P : PreKLA I M} {X : InvariantFrame P}
    (D : DualFrame P X) (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M) where
  toContMDiffSection :=
    ⟨generalSpacetimeBilin D g_mat, by
      let J := 𝓘(ℝ, ℝ).prod I
      let _ : IsManifold J (∞ + 1) (ℝ × M) := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ∞ (ℝ × E) (TangentSpace J : ℝ × M → Type _) J :=
        TangentBundle.contMDiffVectorBundle
      exact ContMDiff.sum_section fun μ _ ↦ ContMDiff.sum_section fun ν _ ↦
        ((hg_smooth μ ν).contMDiff.comp contMDiff_fst).smul_section
          (contMDiff_smulRight_section (SmoothForm.degreeOneEquiv (spacetimeCoframe D μ))
            (SmoothForm.degreeOneEquiv (spacetimeCoframe D ν)))⟩
  symm := generalBilin_symm_aux D g_mat hg_symm
  nondegenerate p := by
    have hsep : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod I) p,
        (∀ v, (generalSpacetimeBilin D g_mat p).toBilinForm u v = 0) → u = 0 := by
      intro u hu
      let w : Fin 4 → ℝ := fun μ ↦ (spacetimeCoframe D μ).1 p ![u]
      have hmul : g_mat p.1 *ᵥ w = 0 := by
        ext ν
        have huν := hu (spacetimeFrame X ν p)
        simp only [ContinuousLinearMap.toBilinForm_apply, generalSpacetimeBilin, sum_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          SmoothForm.degreeOneEquiv_apply_apply_vec, spacetimeCoframe_pair, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at huν
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
        exact (Finset.sum_congr rfl fun μ _ ↦ by rw [(hg_symm p.1).apply ν μ]).trans huν
      have hw0 : w = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (g_mat p.1) (hg_det p.1)] using
          congrArg (fun z ↦ (g_mat p.1)⁻¹ *ᵥ z) hmul
      have hu_eq : u = ∑ μ : Fin 4, w μ • spacetimeFrame X μ p := by
        rw [Fin.sum_univ_succ]
        simpa [w, spacetimeCoframe_zero_apply, spacetimeCoframe_succ_apply] using
          eq_sum_spacetimeFrame D p u
      rw [hu_eq]
      exact Finset.sum_eq_zero fun μ _ ↦ by rw [show w μ = 0 from congrFun hw0 μ, zero_smul]
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦
      ((generalBilin_symm_aux D g_mat hg_symm p).eq v u).trans (hv u)⟩

@[simp, grind =]
theorem generalSpacetimeMetric_apply [FiniteDimensional ℝ E] {P : PreKLA I M}
    {X : InvariantFrame P} (D : DualFrame P X) (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det)
    (p : ℝ × M) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    generalSpacetimeMetric D g_mat hg_smooth hg_symm hg_det p u v =
      ∑ μ : Fin 4, ∑ ν : Fin 4, g_mat p.1 μ ν *
        ((spacetimeCoframe D μ).1 p ![u] * (spacetimeCoframe D ν).1 p ![v]) := by
  change generalSpacetimeBilin D g_mat p u v = _
  simp [generalSpacetimeBilin]

/-- For every `a : Fin 3`, the spatial lift of `P.ξ a` to `ℝ × M` is a **Killing vector field**
of any general time-dependent spacetime metric `generalSpacetimeMetric`. -/
theorem isKillingField_liftSpatial_general [FiniteDimensional ℝ E] (P : PreKLA I M)
    {X : InvariantFrame P} (D : DualFrame P X) (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det)
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ, ℝ).prod I) p)}
    (hcov : (generalSpacetimeMetric D g_mat hg_smooth hg_symm hg_det).IsLeviCivitaConnection cov)
    (a : Fin 3) :
    (generalSpacetimeMetric D g_mat hg_smooth hg_symm hg_det).IsKillingField cov
      (liftSpatial (I := I) (P.ξ a)) := by
  refine isKillingField_liftSpatial_of_coframe P D _ hcov g_mat hg_smooth (fun μ ν q ↦ ?_) a
  simp only [generalSpacetimeMetric_apply, spacetimeCoframe_pair, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Specialization of `isKillingField_liftSpatial_general` to the canonical Levi-Civita
connection `(generalSpacetimeMetric ...).leviCivitaConnection`. -/
theorem isKillingField_leviCivitaConnection_liftSpatial_general [FiniteDimensional ℝ E]
    (P : PreKLA I M) {X : InvariantFrame P} (D : DualFrame P X)
    (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det) (a : Fin 3) :
    (generalSpacetimeMetric D g_mat hg_smooth hg_symm hg_det).IsKillingField
      (generalSpacetimeMetric D g_mat hg_smooth hg_symm hg_det).leviCivitaConnection
      (liftSpatial (I := I) (P.ξ a)) :=
  isKillingField_liftSpatial_general P D g_mat hg_smooth hg_symm hg_det
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection _) a

end LieDerivAndMetric

section BianchiVBenchmark

/-- Standard `i`-th basis vector of `Fin 3 → ℝ` used in the Bianchi V benchmark. -/
@[expose] def bianchiVBasis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

private def bianchiVProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)

@[simp] private lemma bianchiVProj_apply (i : Fin 3) (v : Fin 3 → ℝ) :
    bianchiVProj i v = v i := rfl

/-- Coordinate functions of the canonical Bianchi V pre-KLA generators
`(∂_0, e^{x_0} ∂_1, e^{x_0} ∂_2)`. -/
@[expose] def bianchiVXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![bianchiVBasis 0, Real.exp (x 0) • bianchiVBasis 1, Real.exp (x 0) • bianchiVBasis 2] a

/-- Smooth sections of the canonical Bianchi V pre-KLA generators on `Fin 3 → ℝ`. -/
def bianchiVXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiVXiFun a x), by
    exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun x : Fin 3 → ℝ ↦ bianchiVXiFun a x)).2 (by
        fin_cases a <;> [exact contDiff_const;
          exact (Real.contDiff_exp.comp (bianchiVProj 0).contDiff).smul contDiff_const;
          exact (Real.contDiff_exp.comp (bianchiVProj 0).contDiff).smul contDiff_const])⟩

private theorem bianchiV_mlieBracket_eq (x : Fin 3 → ℝ)
    (U V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {U' V' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hU : HasFDerivAt U U' x) (hV : HasFDerivAt V V' x) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (V' (U x) - U' (V x)) := by
  have h1 := congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := Fin 3 → ℝ)
    (V := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
    (W := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y))) x
  have h2 : VectorField.lieBracket ℝ U V x = V' (U x) - U' (V x) := by
    rw [VectorField.lieBracket, hU.fderiv, hV.fderiv]
  exact h1.trans h2

private noncomputable def bianchiVXiDeriv (x : Fin 3 → ℝ) :
    Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0, (Real.exp (x 0) • bianchiVProj 0).smulRight (bianchiVBasis 1),
    (Real.exp (x 0) • bianchiVProj 0).smulRight (bianchiVBasis 2)]

private theorem bianchiVXi_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (bianchiVXiFun a) (bianchiVXiDeriv x a) x := by
  have hexp := (Real.hasDerivAt_exp (bianchiVProj 0 x)).comp_hasFDerivAt x
    (bianchiVProj 0).hasFDerivAt
  fin_cases a <;> [exact hasFDerivAt_const _ x; exact hexp.smul_const _; exact hexp.smul_const _]

/-- Canonical non-abelian **Bianchi V pre-KLA** on `ℝ³`, with generators
`ξ₀ = ∂_x`, `ξ₁ = e^x ∂_y`, `ξ₂ = e^x ∂_z` and `[ξ₀, ξ₁] = ξ₁`, `[ξ₀, ξ₂] = ξ₂`, `[ξ₁, ξ₂] = 0`. -/
def bianchiVPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := bianchiVXi
  frameAt x :=
    ((Pi.basisFun ℝ (Fin 3)).unitsSMul
      ![1, Units.mk0 (Real.exp (x 0)) (Real.exp_ne_zero _),
        Units.mk0 (Real.exp (x 0)) (Real.exp_ne_zero _)]).map
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.unitsSMul_apply, Pi.basisFun_apply]
    fin_cases i <;> simp [bianchiVXiFun, bianchiVBasis]
  structConst a b c :=
    if a = 0 ∧ b = 1 then (Pi.single 1 1 : Fin 3 → ℝ) c
    else if a = 0 ∧ b = 2 then (Pi.single 2 1 : Fin 3 → ℝ) c
    else if a = 1 ∧ b = 0 then - (Pi.single 1 1 : Fin 3 → ℝ) c
    else if a = 2 ∧ b = 0 then - (Pi.single 2 1 : Fin 3 → ℝ) c else 0
  bracket_eq a b x := by
    have hbr := bianchiV_mlieBracket_eq x (bianchiVXiFun a) (bianchiVXiFun b)
      (bianchiVXi_hasFDerivAt x a) (bianchiVXi_hasFDerivAt x b)
    let sc : Fin 3 → ℝ := fun c ↦
      if a = 0 ∧ b = 1 then (Pi.single 1 1 : Fin 3 → ℝ) c
      else if a = 0 ∧ b = 2 then (Pi.single 2 1 : Fin 3 → ℝ) c
      else if a = 1 ∧ b = 0 then - (Pi.single 1 1 : Fin 3 → ℝ) c
      else if a = 2 ∧ b = 0 then - (Pi.single 2 1 : Fin 3 → ℝ) c else 0
    have hsum : (∑ c : Fin 3, sc c • (bianchiVXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (∑ c : Fin 3, sc c • bianchiVXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVXiFun b y)) x =
      ∑ c : Fin 3, sc c • (bianchiVXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [Fin.sum_univ_three, sc, bianchiVXiFun, bianchiVXiDeriv, bianchiVBasis,
        Pi.single_apply]

/-- Coordinate functions of the normalized Bianchi V invariant frame
`(∂_0 + x_1 ∂_1 + x_2 ∂_2, ∂_1, ∂_2)`. -/
@[expose] def bianchiVXFun (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![bianchiVBasis 0 + x 1 • bianchiVBasis 1 + x 2 • bianchiVBasis 2,
    bianchiVBasis 1, bianchiVBasis 2] i

/-- Smooth sections of the normalized Bianchi V invariant frame on `Fin 3 → ℝ`. -/
def bianchiVX (i : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiVXFun i x), by
    exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun x : Fin 3 → ℝ ↦ bianchiVXFun i x)).2 (by
        fin_cases i <;>
          [exact (contDiff_const.add ((bianchiVProj 1).contDiff.smul contDiff_const)).add
            ((bianchiVProj 2).contDiff.smul contDiff_const);
            exact contDiff_const; exact contDiff_const])⟩

/-- Pointwise invertible linear shear mapping standard basis vectors to `bianchiVXFun · x`. -/
def bianchiVShear (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := v + (v 0 * x 1) • bianchiVBasis 1 + (v 0 * x 2) • bianchiVBasis 2
  invFun v := v - (v 0 * x 1) • bianchiVBasis 1 - (v 0 * x 2) • bianchiVBasis 2
  left_inv v := by
    ext k; fin_cases k <;> simp [bianchiVBasis]
  right_inv v := by
    ext k; fin_cases k <;> simp [bianchiVBasis]
  map_add' u v := by
    ext k
    fin_cases k
    · simp [bianchiVBasis]
    · simp [bianchiVBasis]; ring
    · simp [bianchiVBasis]; ring
  map_smul' r v := by
    ext k
    fin_cases k
    · simp [bianchiVBasis]
    · simp [bianchiVBasis]; ring
    · simp [bianchiVBasis]; ring

/-- Canonical **Bianchi V Invariant Frame** normalized at `0 ∈ ℝ³`:
`X₀ = ∂_x + y ∂_y + z ∂_z`, `X₁ = ∂_y`, `X₂ = ∂_z`. -/
def bianchiVInvariantFrame : InvariantFrame bianchiVPreKLA where
  X := bianchiVX
  commute a i x := by
    let xDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ![(bianchiVProj 1).smulRight (bianchiVBasis 1) +
        (bianchiVProj 2).smulRight (bianchiVBasis 2), 0, 0]
    have hxDeriv (k : Fin 3) : HasFDerivAt (bianchiVXFun k) (xDeriv k) x := by
      fin_cases k
      · change HasFDerivAt (fun y : Fin 3 → ℝ ↦
            bianchiVBasis 0 + y 1 • bianchiVBasis 1 + y 2 • bianchiVBasis 2)
            ((bianchiVProj 1).smulRight (bianchiVBasis 1) +
              (bianchiVProj 2).smulRight (bianchiVBasis 2)) x
        simpa [bianchiVProj_apply] using ((hasFDerivAt_const (bianchiVBasis 0) x).add
          ((bianchiVProj 1).hasFDerivAt.smul_const (bianchiVBasis 1))).add
          ((bianchiVProj 2).hasFDerivAt.smul_const (bianchiVBasis 2))
      · exact hasFDerivAt_const _ x
      · exact hasFDerivAt_const _ x
    have hbr := bianchiV_mlieBracket_eq x (bianchiVXiFun a) (bianchiVXFun i)
      (bianchiVXi_hasFDerivAt x a) (hxDeriv i)
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVXFun i y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm 0
    rw [hbr]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases i <;> fin_cases m <;>
      simp [bianchiVXiFun, bianchiVXFun, bianchiVXiDeriv, bianchiVBasis, xDeriv]
  frameAt x :=
    ((Pi.basisFun ℝ (Fin 3)).map (bianchiVShear x)).map
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    fin_cases i <;>
      · refine funext fun k ↦ ?_
        fin_cases k <;> simp [bianchiVXFun, bianchiVShear, bianchiVBasis]

/-- Canonical **Bianchi V Dual Coframe** on `ℝ³`. -/
def bianchiVDualFrame : DualFrame bianchiVPreKLA bianchiVInvariantFrame :=
  DualFrame.ofInvariantFrame bianchiVPreKLA bianchiVInvariantFrame

private def bianchiVNonSyncMat (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, Real.exp t, 0, 0; Real.exp t, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma bianchiVNonSyncMat_smooth (μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun t ↦ bianchiVNonSyncMat t μ ν) := by
  fin_cases μ <;> fin_cases ν <;>
    simpa [bianchiVNonSyncMat] using (by first | exact contDiff_const | exact Real.contDiff_exp)

private lemma bianchiVNonSyncMat_symm (t : ℝ) : (bianchiVNonSyncMat t).IsSymm := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> rfl

private lemma bianchiVNonSyncMat_det_isUnit (t : ℝ) : IsUnit (bianchiVNonSyncMat t).det := by
  have hdet : (bianchiVNonSyncMat t).det = -1 - Real.exp t ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, bianchiVNonSyncMat, Fin.succAbove]; ring
  exact (lt_of_eq_of_lt hdet (by linarith [sq_nonneg (Real.exp t)])).ne.isUnit

/-- Concrete non-synchronous (`g_{01}(t) = e^t ≠ 0`), time-dependent Bianchi V spacetime metric
`g = -dt² + 2 e^t dt e¹ + (e¹)² + (e²)² + (e³)²` built via `generalSpacetimeMetric`. -/
def bianchiVGeneralNonSyncMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) :=
  generalSpacetimeMetric bianchiVDualFrame bianchiVNonSyncMat
    bianchiVNonSyncMat_smooth bianchiVNonSyncMat_symm bianchiVNonSyncMat_det_isUnit

/-- Non-vacuity witness instantiating `generalSpacetimeMetric` and
`isKillingField_leviCivitaConnection_liftSpatial_general` on a non-synchronous (`g_{01}(t) ≠ 0`),
time-dependent Bianchi V spacetime metric. -/
theorem bianchiV_nonsync_metric_witness :
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      bianchiVGeneralNonSyncMetric (t, x) (spacetimeFrame bianchiVInvariantFrame 0 (t, x))
        (spacetimeFrame bianchiVInvariantFrame 1 (t, x)) = Real.exp t ∧
      bianchiVGeneralNonSyncMetric (t, x) (spacetimeFrame bianchiVInvariantFrame 0 (t, x))
        (spacetimeFrame bianchiVInvariantFrame 1 (t, x)) ≠ 0) ∧
    (∀ (x : Fin 3 → ℝ),
      bianchiVGeneralNonSyncMetric (0, x) (spacetimeFrame bianchiVInvariantFrame 0 (0, x))
        (spacetimeFrame bianchiVInvariantFrame 1 (0, x)) ≠
      bianchiVGeneralNonSyncMetric (1, x) (spacetimeFrame bianchiVInvariantFrame 0 (1, x))
        (spacetimeFrame bianchiVInvariantFrame 1 (1, x))) ∧
    (∀ a : Fin 3, bianchiVGeneralNonSyncMetric.IsKillingField
      bianchiVGeneralNonSyncMetric.leviCivitaConnection
      (liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiVPreKLA.ξ a))) := by
  have hcomp (t : ℝ) (x : Fin 3 → ℝ) :
      bianchiVGeneralNonSyncMetric (t, x) (spacetimeFrame bianchiVInvariantFrame 0 (t, x))
        (spacetimeFrame bianchiVInvariantFrame 1 (t, x)) = Real.exp t := by
    rw [bianchiVGeneralNonSyncMetric, generalSpacetimeMetric_apply]
    simp only [spacetimeCoframe_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rfl
  refine ⟨fun t x ↦ ⟨hcomp t x, by rw [hcomp t x]; exact Real.exp_ne_zero t⟩, fun x ↦ ?_,
    fun a ↦ ?_⟩
  · rw [hcomp 0 x, hcomp 1 x, Real.exp_zero]; exact ne_of_lt (Real.one_lt_exp_iff.mpr one_pos)
  · exact isKillingField_leviCivitaConnection_liftSpatial_general bianchiVPreKLA
      bianchiVDualFrame bianchiVNonSyncMat bianchiVNonSyncMat_smooth bianchiVNonSyncMat_symm
      bianchiVNonSyncMat_det_isUnit a

end BianchiVBenchmark

end Papers.arxiv_2408_04938

end
