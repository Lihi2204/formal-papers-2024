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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2408_04938.InvariantFrame

import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.WithTopology
import Papers.arxiv_2408_04938.BianchiFramesBase
import Papers.arxiv_2408_04938.Characteristics
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization

/-!
# Global Existence of Invariant Frames on Simply Connected Manifolds

Global existence of a normalized invariant frame `X : InvariantFrame P` for any `P : PreKLA I S`
on a boundaryless, simply connected finite-dimensional smooth manifold `S`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `exists_invariantFrame_at_of_simplyConnectedSpace`: for any `P : PreKLA I S` and `x₀ : S` on a
  boundaryless, simply connected finite-dimensional smooth manifold `S`, there exists an invariant
  frame `X : InvariantFrame P` with `X.X i x₀ = P.ξ i x₀` for all `i : Fin 3`.
* `nonempty_invariantFrame_of_simplyConnectedSpace`: existence of an invariant frame on any
  nonempty simply connected manifold as above.
* `exists_invariantFrame_dualFrame_of_simplyConnectedSpace`: simultaneous existence of the
  normalized invariant frame `X` and its smooth dual coframe `D : DualFrame P X`.

## Source correspondence

* `results.tex:7`, `methodology.tex:341`,
  `corollaries.tex:125-130` (`arXiv:2408.04938v4`): simple-connectedness hypothesis for global
  path-independence and existence of an invariant frame (and hence a dual coframe) for any pre-KLA.
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

section DualCoframeAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private def xiDualCovector (P : PreKLA I S) (a : Fin 3) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : S ↦ TangentSpace I x →L[ℝ] ℝ⟯ :=
  ⟨fun x ↦ LinearMap.toContinuousLinearMap ((P.frameAt x).coord a), by
    let _ : IsManifold I (∞ + 1) S := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : S → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    let lf := P.toIsLocalFrameOnUniv
    intro x₀
    let e₀ := trivializationAt E (TangentSpace I : S → Type _) x₀
    let e' := trivializationAt ℝ (Bundle.Trivial S ℝ : S → Type _) x₀
    let b := Module.finBasis ℝ E
    have hmem₀ : x₀ ∈ e₀.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : S → Type _) x₀
    have hnhds : e₀.baseSet ∈ nhds x₀ := e₀.open_baseSet.mem_nhds hmem₀
    have hu : MapsTo (id : S → S) e₀.baseSet (e₀.baseSet ∩ e'.baseSet) :=
      fun x hx ↦ ⟨hx, by simp [e']⟩
    have hcoeff (j : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E := Bundle.Trivial S ℝ) ℝ x
          (LinearMap.toContinuousLinearMap ((P.frameAt x).coord a)
            (e₀.localFrame b j x))) e₀.baseSet := by
      intro x hx
      rw [contMDiffWithinAt_totalSpace_iff (IB := I) (F := ℝ) (E := Bundle.Trivial S ℝ)]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      refine (((lf.mono (Set.subset_univ e₀.baseSet)).contMDiffOn_coeff e₀.open_baseSet le_rfl
        (e₀.contMDiffOn_localFrame_baseSet ∞ b j) a).congr fun y hy ↦ ?_) x hx
      have hbasis : (lf.mono (Set.subset_univ e₀.baseSet)).toBasisAt hy = P.frameAt y := by
        ext k; simp [IsLocalFrameOn.toBasisAt_coe, P.frameAt_apply]
      rw [IsLocalFrameOn.coeff_apply_of_mem _ hy, hbasis]; rfl
    exact ((TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := e₀) (e' := e') b
      contMDiffOn_id hu hcoeff).contMDiffAt hnhds)⟩

private def xiDualForm (P : PreKLA I S) (a : Fin 3) : SmoothForm I S ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm (xiDualCovector P a)

private lemma xiDualForm_pair (P : PreKLA I S) (a b : Fin 3) (x : S) :
    (xiDualForm P a).1 x ![P.ξ b x] = if a = b then 1 else 0 := by
  rw [xiDualForm, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change (P.frameAt x).coord a (P.ξ b x) = _
  rw [← P.frameAt_apply x b, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private lemma eq_sum_xiDualForm_smul (P : PreKLA I S) (x : S) (v : TangentSpace I x) :
    v = ∑ a : Fin 3, (xiDualForm P a).1 x ![v] • P.ξ a x := by
  have hv : v = ∑ b : Fin 3, (P.frameAt x).repr v b • P.ξ b x := by
    simp_rw [← P.frameAt_apply x]; exact ((P.frameAt x).sum_repr v).symm
  have hcoord (a : Fin 3) : (xiDualForm P a).1 x ![v] = (P.frameAt x).repr v a := by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec,
      xiDualForm_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoord, ← P.frameAt_apply x]; exact ((P.frameAt x).sum_repr v).symm

private lemma mextDeriv_xiDualForm_apply (P : PreKLA I S) (a : Fin 3) (x : S)
    (v w : TangentSpace I x) :
    mextDeriv (xiDualForm P a).1 x ![v, w] =
      - ∑ b : Fin 3, ∑ c : Fin 3,
        P.structConst b c a * ((xiDualForm P b).1 x ![v] * (xiDualForm P c).1 x ![w]) := by
  let _ : Nonempty S := ⟨x⟩
  have hcartan := (cartanStructure_form_iff_mlieBracket P.ξ P.frameAt P.frameAt_apply
    (xiDualForm P) (xiDualForm_pair P) (fun i j k ↦ P.structConst j k i)
    (fun i j k ↦ structConst_antisymm P j k i)).mpr P.bracket_eq a x
  rw [hcartan]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
    TauCeti.SmoothForm.wedge_apply_one_one]
  have hsum : (∑ b : Fin 3, ∑ c : Fin 3, P.structConst b c a *
      ((xiDualForm P b).1 x ![v] * (xiDualForm P c).1 x ![w] -
       (xiDualForm P b).1 x ![w] * (xiDualForm P c).1 x ![v])) =
      2 * ∑ b : Fin 3, ∑ c : Fin 3,
        P.structConst b c a * ((xiDualForm P b).1 x ![v] * (xiDualForm P c).1 x ![w]) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : (∑ b : Fin 3, ∑ c : Fin 3, P.structConst b c a *
        ((xiDualForm P b).1 x ![w] * (xiDualForm P c).1 x ![v])) =
        - ∑ b : Fin 3, ∑ c : Fin 3, P.structConst b c a *
          ((xiDualForm P b).1 x ![v] * (xiDualForm P c).1 x ![w]) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [structConst_antisymm P c b a]
      ring
    rw [hswap]
    ring
  rw [hsum]
  ring

private lemma adjointMatrix_commutator (P : PreKLA I S) [Nonempty S] (b c : Fin 3) :
    P.adjointMatrix b * P.adjointMatrix c - P.adjointMatrix c * P.adjointMatrix b =
      ∑ a : Fin 3, P.structConst b c a • P.adjointMatrix a := by
  ext r s
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    PreKLA.adjointMatrix_apply]
  have hjac := structConst_jacobi P s b c r
  rw [← sub_eq_zero]
  have hdiff : (∑ k : Fin 3, P.structConst b k r * P.structConst c s k) -
      (∑ k : Fin 3, P.structConst c k r * P.structConst b s k) -
      (∑ k : Fin 3, P.structConst b c k * P.structConst k s r) =
      ∑ k : Fin 3, (P.structConst c s k * P.structConst b k r +
        P.structConst s b k * P.structConst c k r +
        P.structConst b c k * P.structConst s k r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [structConst_antisymm P s b k, structConst_antisymm P s k r]
    ring
  rw [hdiff, ← hjac]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end DualCoframeAndCurvature

section LocalFrobeniusExistence

private abbrev Mat3 := Fin 3 → Fin 3 → ℝ

private def matOf (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 := fun i j ↦ M i j

private def matOne : Mat3 := fun i j ↦ if i = j then 1 else 0

private def matMul (A B : Mat3) : Mat3 := fun i j ↦ ∑ k : Fin 3, A i k * B k j

private lemma matOf_inj {M N : Matrix (Fin 3) (Fin 3) ℝ} (h : matOf M = matOf N) : M = N := by
  ext i j; exact congrFun (congrFun h i) j

private lemma matOf_one : matOf (1 : Matrix (Fin 3) (Fin 3) ℝ) = matOne := by
  ext i j; simp [matOf, matOne, Matrix.one_apply]

private lemma matOf_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matOf (M * N) = matMul (matOf M) (matOf N) := by
  ext i j; simp [matOf, matMul, Matrix.mul_apply]

private lemma matOf_smul (r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matOf (r • M) = r • matOf M := rfl

private lemma matOf_sub (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matOf (M - N) = matOf M - matOf N := rfl

private lemma matOf_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    matOf (∑ a ∈ s, f a) = ∑ a ∈ s, matOf (f a) := by
  ext i j; simp [matOf]

private lemma matMul_assoc (A B C : Mat3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  ext i j
  simpa [matMul, matOf, Matrix.mul_apply] using
    congrFun (congrFun (Matrix.mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C)) i) j

private lemma matMul_one (A : Mat3) : matMul A matOne = A := by
  ext i j; simp [matMul, matOne]

private lemma one_matMul (A : Mat3) : matMul matOne A = A := by
  ext i j; simp [matMul, matOne]

private lemma matMul_zero (A : Mat3) : matMul A 0 = 0 := by
  ext i j; simp [matMul]

private lemma neg_matMul (A B : Mat3) : matMul (-A) B = -matMul A B := by
  ext i j; simp [matMul]

private lemma matMul_neg (A B : Mat3) : matMul A (-B) = -matMul A B := by
  ext i j; simp [matMul]

private lemma matMul_sub (A B C : Mat3) : matMul A (B - C) = matMul A B - matMul A C := by
  ext i j; simp [matMul, mul_sub, Finset.sum_sub_distrib]

private lemma sub_matMul (A B C : Mat3) : matMul (A - B) C = matMul A C - matMul B C := by
  ext i j; simp [matMul, sub_mul, Finset.sum_sub_distrib]

private lemma matMul_smul (A : Mat3) (r : ℝ) (B : Mat3) :
    matMul A (r • B) = r • matMul A B := by
  ext i j
  simp only [matMul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma smul_matMul (r : ℝ) (A B : Mat3) :
    matMul (r • A) B = r • matMul A B := by
  ext i j
  simp only [matMul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma matMul_sum {ι : Type*} (s : Finset ι) (A : Mat3) (f : ι → Mat3) :
    matMul A (∑ a ∈ s, f a) = ∑ a ∈ s, matMul A (f a) := by
  ext i j; simp [matMul, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := s)]

private lemma sum_matMul {ι : Type*} (s : Finset ι) (f : ι → Mat3) (B : Mat3) :
    matMul (∑ a ∈ s, f a) B = ∑ a ∈ s, matMul (f a) B := by
  ext i j; simp [matMul, Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := s)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private def entryCLM (b i : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A b i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma entryCLM_apply (b i : Fin 3) (A : Mat3) : entryCLM b i A = A b i := rfl

private def leftMulCLM (A : Mat3) : Mat3 →L[ℝ] Mat3 :=
  LinearMap.toContinuousLinearMap
    { toFun := matMul A
      map_add' := fun B C ↦ by ext i j; simp [matMul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r B ↦ matMul_smul A r B }

private def matMulCLM : Mat3 →L[ℝ] Mat3 →L[ℝ] Mat3 :=
  LinearMap.toContinuousLinearMap
    { toFun := leftMulCLM
      map_add' := fun A B ↦ by
        ext C i j; simp [leftMulCLM, matMul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        ext C i j; simpa [leftMulCLM] using congrFun (congrFun (smul_matMul r A C) i) j }

@[simp] private lemma matMulCLM_apply (A B : Mat3) : matMulCLM A B = matMul A B := rfl

private def rightMulCLM (C : Mat3) : Mat3 →L[ℝ] Mat3 := matMulCLM.flip C

@[simp] private lemma rightMulCLM_apply (C A : Mat3) : rightMulCLM C A = matMul A C := rfl

private def connApplyCLM (A : Mat3) (ℓ : E →L[ℝ] ℝ) : Mat3 →L[ℝ] (E →L[ℝ] Mat3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ ℓ.smulRight (matMul A W)
      map_add' := fun W₁ W₂ ↦ by
        ext v i j; simp [matMul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r W ↦ by
        ext v i j
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
          matMul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }

private def connCLM (A : Mat3) : (E →L[ℝ] ℝ) →L[ℝ] (Mat3 →L[ℝ] E →L[ℝ] Mat3) :=
  LinearMap.toContinuousLinearMap
    { toFun := connApplyCLM A
      map_add' := fun ℓ₁ ℓ₂ ↦ by
        ext W v i j; simp [connApplyCLM, add_mul]
      map_smul' := fun r ℓ ↦ by
        ext W v i j; simp [connApplyCLM]; ring }

@[simp] private lemma connCLM_apply (A : Mat3) (ℓ : E →L[ℝ] ℝ) (W : Mat3) (v : E) :
    connCLM (E := E) A ℓ W v = ℓ v • matMul A W := rfl

private def chartDualCovector (P : PreKLA I S) (p : S) (a : Fin 3) (z : E) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm
    (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p z)

@[simp] private lemma chartDualCovector_apply (P : PreKLA I S) (p : S) (a : Fin 3) (z v : E) :
    chartDualCovector P p a z v =
      RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p z ![v] := by
  change RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p z (fun _ ↦ v) = _
  congr 1; ext k; fin_cases k; rfl

private def localChartConn (P : PreKLA I S) (p : S) (z : E) : Mat3 →L[ℝ] E →L[ℝ] Mat3 :=
  ∑ a : Fin 3, connCLM (matOf (P.adjointMatrix a)) (chartDualCovector P p a z)

private lemma localChartConn_apply (P : PreKLA I S) (p : S) (z : E) (W : Mat3) (v : E) :
    localChartConn P p z W v =
      ∑ a : Fin 3,
        (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p z ![v]) •
          matMul (matOf (P.adjointMatrix a)) W := by
  simp [localChartConn, sum_apply, chartDualCovector_apply]

private lemma contDiffOn_chartDualCovector [I.Boundaryless] (P : PreKLA I S) (p : S)
    (a : Fin 3) :
    ContDiffOn ℝ ∞ (chartDualCovector P p a) (extChartAt I p).target := by
  let _ : IsManifold I (∞ + 1) S := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  have hform :
      ContDiffOn ℝ ∞ (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p)
        (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      (xiDualForm P a).isSmoothForm.contDiffOn_inChartAt_interior_target p
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfn :
      chartDualCovector P p a =
        ⇑L ∘ RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p := by
    ext z v
    simp [L, chartDualCovector]
  rw [hfn]
  exact L.contDiff.comp_contDiffOn hform

private lemma contDiffOn_localChartConn [I.Boundaryless] (P : PreKLA I S) (p : S) :
    ContDiffOn ℝ ∞ (localChartConn P p) (extChartAt I p).target := by
  unfold localChartConn
  exact ContDiffOn.sum fun a _ ↦
    (connCLM (E := E) (matOf (P.adjointMatrix a))).contDiff.comp_contDiffOn
      (contDiffOn_chartDualCovector P p a)

private lemma fderiv_chartDualCovector_sub [I.Boundaryless] (P : PreKLA I S) (p : S) (a : Fin 3)
    {z : E} (hz : z ∈ (extChartAt I p).target) (u v : E) :
    fderiv ℝ (chartDualCovector P p a) z u v - fderiv ℝ (chartDualCovector P p a) z v u =
      ((mextDeriv (xiDualForm P a).1).inChartAt p z ![u, v]) := by
  let _ : IsManifold I (∞ + 1) S := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : IsManifold I 2 S := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hz_int : z ∈ interior (extChartAt I p).target := by
    rwa [(isOpen_extChartAt_target (I := I) p).interior_eq]
  have hcd :
      ContDiffAt ℝ ∞ (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p) z := by
    have hin :
        ContDiffOn ℝ ∞ (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p)
          (extChartAt I p).target := by
      simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
        (xiDualForm P a).isSmoothForm.contDiffOn_inChartAt_interior_target p
    exact hin.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hdiff :
      DifferentiableAt ℝ (RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p) z :=
    hcd.differentiableAt (by simp)
  have hdiff_chart : DifferentiableAt ℝ (chartDualCovector P p a) z :=
    ((contDiffOn_chartDualCovector P p a).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hext := ((xiDualForm P a).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv p
    hz_int
  rw [hext, extDeriv_apply hdiff ![u, v], Fin.sum_univ_two]
  have hev (w₁ w₂ : E) (vvec : Fin 1 → E) (hv : ∀ j, vvec j = w₂) :
      fderiv ℝ (fun ζ ↦ RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p ζ vvec) z w₁ =
        fderiv ℝ (chartDualCovector P p a) z w₁ w₂ := by
    have hfun :
        (fun ζ ↦ RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p ζ vvec) =
          ⇑(ContinuousLinearMap.apply ℝ ℝ w₂) ∘ chartDualCovector P p a := by
      ext ζ
      have hv' : vvec = fun _ ↦ w₂ := funext hv
      rw [hv']
      rfl
    rw [hfun, ((ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt.comp z
      hdiff_chart.hasFDerivAt).fderiv]
    rfl
  have h0 : fderiv ℝ (fun ζ ↦ RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p ζ
      ((0 : Fin 2).removeNth ![u, v])) z u =
      fderiv ℝ (chartDualCovector P p a) z u v :=
    hev u v _ fun j ↦ by fin_cases j; rfl
  have h1 : fderiv ℝ (fun ζ ↦ RoughForm.inChartAt (xiDualForm P a : RoughForm I S ℝ 1) p ζ
      ((1 : Fin 2).removeNth ![u, v])) z v =
      fderiv ℝ (chartDualCovector P p a) z v u :=
    hev v u _ fun j ↦ by fin_cases j; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h0, h1]
  ring

private lemma localChartConn_curvature_eq_zero [I.Boundaryless] (P : PreKLA I S) (p : S)
    {z : E} (hz : z ∈ (extChartAt I p).target) (W : Mat3) (u v : E) :
    fderiv ℝ (localChartConn P p) z u W v - fderiv ℝ (localChartConn P p) z v W u +
      localChartConn P p z (localChartConn P p z W v) u -
      localChartConn P p z (localChartConn P p z W u) v = 0 := by
  let _ : Nonempty S := ⟨p⟩
  have hα_diff (a : Fin 3) : DifferentiableAt ℝ (chartDualCovector P p a) z :=
    ((contDiffOn_chartDualCovector P p a).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hΓ_deriv : HasFDerivAt (localChartConn P p)
      (∑ a : Fin 3, (connCLM (E := E) (matOf (P.adjointMatrix a))).comp
        (fderiv ℝ (chartDualCovector P p a) z)) z := by
    have heach (a : Fin 3) : HasFDerivAt
        (fun ζ ↦ connCLM (E := E) (matOf (P.adjointMatrix a)) (chartDualCovector P p a ζ))
        ((connCLM (E := E) (matOf (P.adjointMatrix a))).comp
          (fderiv ℝ (chartDualCovector P p a) z)) z :=
      (connCLM (E := E) (matOf (P.adjointMatrix a))).hasFDerivAt.comp z
        (hα_diff a).hasFDerivAt
    convert HasFDerivAt.sum fun a _ ↦ heach a using 1
    ext ζ W' w; simp [localChartConn]
  have hderiv_sub : fderiv ℝ (localChartConn P p) z u W v -
      fderiv ℝ (localChartConn P p) z v W u =
      ∑ a : Fin 3, ((mextDeriv (xiDualForm P a).1).inChartAt p z ![u, v]) •
        matMul (matOf (P.adjointMatrix a)) W := by
    rw [hΓ_deriv.fderiv]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, connCLM_apply,
      ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fderiv_chartDualCovector_sub P p a hz u v]
  let y : S := (extChartAt I p).symm z
  let u' : TangentSpace I y := mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z u
  let v' : TangentSpace I y := mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z v
  have hα_val (b : Fin 3) (w : E) :
      RoughForm.inChartAt (xiDualForm P b : RoughForm I S ℝ 1) p z ![w] =
      (xiDualForm P b).1 y ![mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z w] := by
    rw [RoughForm.inChartAt_apply]
    congr 1; ext k; fin_cases k; rfl
  have hmext_val (a : Fin 3) : (mextDeriv (xiDualForm P a).1).inChartAt p z ![u, v] =
      - ∑ b : Fin 3, ∑ c : Fin 3,
        P.structConst b c a * ((xiDualForm P b).1 y ![u'] * (xiDualForm P c).1 y ![v']) := by
    rw [RoughForm.inChartAt_apply]
    have hpair : (fun i : Fin 2 ↦
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (![u, v] i)) = ![u', v'] := by
      ext i; fin_cases i <;> rfl
    rw [hpair, mextDeriv_xiDualForm_apply]
  have hterm1 : fderiv ℝ (localChartConn P p) z u W v -
      fderiv ℝ (localChartConn P p) z v W u =
      - ∑ b : Fin 3, ∑ c : Fin 3,
        ((xiDualForm P b).1 y ![u'] * (xiDualForm P c).1 y ![v']) •
          matMul (∑ a : Fin 3, P.structConst b c a • matOf (P.adjointMatrix a)) W := by
    rw [hderiv_sub]
    simp_rw [hmext_val, neg_smul, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.sum_smul, sum_matMul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_matMul, smul_smul, mul_comm (P.structConst b c a)]
  have hterm2 : localChartConn P p z (localChartConn P p z W v) u -
      localChartConn P p z (localChartConn P p z W u) v =
      ∑ b : Fin 3, ∑ c : Fin 3,
        ((xiDualForm P b).1 y ![u'] * (xiDualForm P c).1 y ![v']) •
          matMul (matMul (matOf (P.adjointMatrix b)) (matOf (P.adjointMatrix c)) -
            matMul (matOf (P.adjointMatrix c)) (matOf (P.adjointMatrix b))) W := by
    simp only [localChartConn_apply, hα_val, matMul_sum, matMul_smul, Finset.smul_sum,
      ← matMul_assoc]
    rw [Finset.sum_comm (f := fun c b ↦ ((xiDualForm P c).1 y ![v']) •
      (((xiDualForm P b).1 y ![u']) •
        matMul (matMul (matOf (P.adjointMatrix c)) (matOf (P.adjointMatrix b))) W))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ((xiDualForm P b).1 y ![u']) • ((xiDualForm P c).1 y ![v']) •
        matMul (matMul (matOf (P.adjointMatrix b)) (matOf (P.adjointMatrix c))) W -
      ((xiDualForm P c).1 y ![v']) • ((xiDualForm P b).1 y ![u']) •
        matMul (matMul (matOf (P.adjointMatrix c)) (matOf (P.adjointMatrix b))) W = _
    rw [smul_smul, smul_smul, mul_comm ((xiDualForm P c).1 y ![v']),
      sub_matMul, matMul_assoc, matMul_assoc, smul_sub]
  have hcomm_mat (b c : Fin 3) :
      matMul (matOf (P.adjointMatrix b)) (matOf (P.adjointMatrix c)) -
          matMul (matOf (P.adjointMatrix c)) (matOf (P.adjointMatrix b)) =
        ∑ a : Fin 3, P.structConst b c a • matOf (P.adjointMatrix a) := by
    rw [← matOf_mul, ← matOf_mul, ← matOf_sub, adjointMatrix_commutator P b c, matOf_sum]
    rfl
  rw [add_sub_assoc, hterm1, hterm2]
  simp_rw [hcomm_mat]
  rw [neg_add_cancel]

private structure IsInvFrameSolOn (P : PreKLA I S) (g : S → GL (Fin 3) ℝ) (U : Set S) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, Mat3) ∞ (fun y ↦ matOf (g y : Matrix (Fin 3) (Fin 3) ℝ)) U
  pde : ∀ a : Fin 3, ∀ y ∈ U,
    mvfderiv I (fun z ↦ matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)) y (P.ξ a y) =
      - matMul (matOf (P.adjointMatrix a)) (matOf (g y : Matrix (Fin 3) (Fin 3) ℝ))

omit [FiniteDimensional ℝ E] in
private lemma IsInvFrameSolOn.mono {P : PreKLA I S} {g : S → GL (Fin 3) ℝ} {U V : Set S}
    (hg : IsInvFrameSolOn P g U) (hV : IsOpen V) (hVU : V ⊆ U) : IsInvFrameSolOn P g V :=
  ⟨hV, hg.contMDiffOn.mono hVU, fun a y hy ↦ hg.pde a y (hVU hy)⟩

omit [FiniteDimensional ℝ E] in
private lemma IsInvFrameSolOn.mul_const {P : PreKLA I S} {g : S → GL (Fin 3) ℝ} {U : Set S}
    (hg : IsInvFrameSolOn P g U) (c : GL (Fin 3) ℝ) :
    IsInvFrameSolOn P (fun y ↦ g y * c) U := by
  refine ⟨hg.isOpen, ?_, fun a y hy ↦ ?_⟩
  · have hfn : (fun y ↦ matOf ((g y * c : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
        rightMulCLM (matOf (c : Matrix (Fin 3) (Fin 3) ℝ)) ∘
          fun y ↦ matOf (g y : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext y i j; simp [rightMulCLM_apply, matMul, matOf, Matrix.mul_apply]
    rw [hfn]
    exact (rightMulCLM (matOf (c : Matrix (Fin 3) (Fin 3) ℝ))).contMDiff.comp_contMDiffOn
      hg.contMDiffOn
  · have hcomp := mvfderiv_comp_apply y
      (rightMulCLM (matOf (c : Matrix (Fin 3) (Fin 3) ℝ))).mdifferentiableAt
      ((hg.contMDiffOn y hy).contMDiffAt (hg.isOpen.mem_nhds hy) |>.mdifferentiableAt (by simp))
      (P.ξ a y)
    have hfn : (fun z ↦ matOf ((g z * c : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
        rightMulCLM (matOf (c : Matrix (Fin 3) (Fin 3) ℝ)) ∘
          fun z ↦ matOf (g z : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext z i j; simp [rightMulCLM_apply, matMul, matOf, Matrix.mul_apply]
    rw [hfn, hcomp, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change rightMulCLM (matOf (c : Matrix (Fin 3) (Fin 3) ℝ))
        (mvfderiv I (fun z ↦ matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)) y (P.ξ a y)) = _
    rw [rightMulCLM_apply, hg.pde a y hy, neg_matMul, matMul_assoc, ← matOf_mul]
    rfl

omit [IsManifold I ∞ S] in
private lemma mvfderiv_matMul_apply [I.Boundaryless] {f₁ f₂ : S → Mat3} {y : S}
    (hf₁ : MDifferentiableAt I 𝓘(ℝ, Mat3) f₁ y)
    (hf₂ : MDifferentiableAt I 𝓘(ℝ, Mat3) f₂ y) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ matMul (f₁ z) (f₂ z)) y v =
      matMul (mvfderiv I f₁ y v) (f₂ y) + matMul (f₁ y) (mvfderiv I f₂ y v) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c := extChartAt I y
  have h₁ : DifferentiableAt ℝ (f₁ ∘ c.symm) (c y) :=
    hf₁.differentiableAt_comp_extChartAt_symm
  have h₂ : DifferentiableAt ℝ (f₂ ∘ c.symm) (c y) :=
    hf₂.differentiableAt_comp_extChartAt_symm
  have hleft : HasFDerivAt (fun ζ ↦ matMulCLM (f₁ (c.symm ζ)))
      (matMulCLM.comp (fderiv ℝ (f₁ ∘ c.symm) (c y))) (c y) :=
    matMulCLM.hasFDerivAt.comp (c y) h₁.hasFDerivAt
  have hmul :
      HasFDerivAt (fun ζ ↦ matMulCLM (f₁ (c.symm ζ)) (f₂ (c.symm ζ)))
        (matMulCLM (f₁ (c.symm (c y))) ∘SL fderiv ℝ (f₂ ∘ c.symm) (c y) +
          (matMulCLM.comp (fderiv ℝ (f₁ ∘ c.symm) (c y))).flip (f₂ (c.symm (c y))))
        (c y) :=
    hleft.clm_apply h₂.hasFDerivAt
  have hcomp : mvfderiv I (fun z ↦ matMul (f₁ z) (f₂ z)) y v =
      fderiv ℝ (fun ζ ↦ matMulCLM (f₁ (c.symm ζ)) (f₂ (c.symm ζ))) (c y)
        (tangentSpaceCastModel I y v) :=
    TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm (fun z ↦ matMul (f₁ z) (f₂ z)) y v
  rw [hcomp, hmul.fderiv, c.left_inv (mem_extChartAt_source y)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    matMulCLM_apply, c, ← TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm]
  exact add_comm _ _

omit [FiniteDimensional ℝ E] in
private lemma differentiableAt_matInv {f : E → Mat3} {z : E}
    (hf : DifferentiableAt ℝ f z) (hdet : (Matrix.of (f z)).det ≠ 0) :
    DifferentiableAt ℝ (fun ζ ↦ matOf (Matrix.of (f ζ))⁻¹) z := by
  have hij (i j : Fin 3) : DifferentiableAt ℝ (fun ζ ↦ f ζ i j) z :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hf i) j
  have hdet_diff : DifferentiableAt ℝ (fun ζ ↦ (Matrix.of (f ζ)).det) z := by
    simp only [Matrix.det_fin_three]
    change DifferentiableAt ℝ (fun ζ ↦
      f ζ 0 0 * f ζ 1 1 * f ζ 2 2 - f ζ 0 0 * f ζ 1 2 * f ζ 2 1 -
      f ζ 0 1 * f ζ 1 0 * f ζ 2 2 + f ζ 0 1 * f ζ 1 2 * f ζ 2 0 +
      f ζ 0 2 * f ζ 1 0 * f ζ 2 1 - f ζ 0 2 * f ζ 1 1 * f ζ 2 0) z
    exact (((((((hij 0 0).mul (hij 1 1)).mul (hij 2 2)).sub
      (((hij 0 0).mul (hij 1 2)).mul (hij 2 1))).sub
      (((hij 0 1).mul (hij 1 0)).mul (hij 2 2))).add
      (((hij 0 1).mul (hij 1 2)).mul (hij 2 0))).add
      (((hij 0 2).mul (hij 1 0)).mul (hij 2 1))).sub
      (((hij 0 2).mul (hij 1 1)).mul (hij 2 0))
  have hinv_det : DifferentiableAt ℝ (fun ζ ↦ ((Matrix.of (f ζ)).det)⁻¹) z :=
    hdet_diff.inv hdet
  have hadj_diff (i j : Fin 3) : DifferentiableAt ℝ (fun ζ ↦ (Matrix.of (f ζ)).adjugate i j) z := by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply]
    · exact ((hij 1 1).mul (hij 2 2)).sub ((hij 1 2).mul (hij 2 1))
    · exact (((hij 0 1).mul (hij 2 2)).neg).add ((hij 0 2).mul (hij 2 1))
    · exact ((hij 0 1).mul (hij 1 2)).sub ((hij 0 2).mul (hij 1 1))
    · exact (((hij 1 0).mul (hij 2 2)).neg).add ((hij 1 2).mul (hij 2 0))
    · exact ((hij 0 0).mul (hij 2 2)).sub ((hij 0 2).mul (hij 2 0))
    · exact (((hij 0 0).mul (hij 1 2)).neg).add ((hij 0 2).mul (hij 1 0))
    · exact ((hij 1 0).mul (hij 2 1)).sub ((hij 1 1).mul (hij 2 0))
    · exact (((hij 0 0).mul (hij 2 1)).neg).add ((hij 0 1).mul (hij 2 0))
    · exact ((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  have hfun : (fun ζ ↦ matOf (Matrix.of (f ζ))⁻¹ i j) =
      fun ζ ↦ ((Matrix.of (f ζ)).det)⁻¹ * (Matrix.of (f ζ)).adjugate i j := by
    ext ζ
    rw [matOf, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  exact hinv_det.mul (hadj_diff i j)

private lemma IsInvFrameSolOn.isOpen_setOf_eq [I.Boundaryless] {P : PreKLA I S}
    {g h : S → GL (Fin 3) ℝ} {U V : Set S}
    (hg : IsInvFrameSolOn P g U) (hh : IsInvFrameSolOn P h V) :
    IsOpen {y | y ∈ U ∧ y ∈ V ∧ g y = h y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hyU, hyV, hy⟩
  have hUV : IsOpen (U ∩ V) := hg.isOpen.inter hh.isOpen
  let Q : S → Mat3 := fun z ↦ matOf (((h z)⁻¹ * g z : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  have hg_diff {z : S} (hz : z ∈ U ∩ V) :
      MDifferentiableAt I 𝓘(ℝ, Mat3) (fun w ↦ matOf (g w : Matrix (Fin 3) (Fin 3) ℝ)) z :=
    ((hg.contMDiffOn z hz.1).contMDiffAt (hg.isOpen.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hh_diff {z : S} (hz : z ∈ U ∩ V) :
      MDifferentiableAt I 𝓘(ℝ, Mat3) (fun w ↦ matOf (h w : Matrix (Fin 3) (Fin 3) ℝ)) z :=
    ((hh.contMDiffOn z hz.2).contMDiffAt (hh.isOpen.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hinv_diff {z : S} (hz : z ∈ U ∩ V) :
      MDifferentiableAt I 𝓘(ℝ, Mat3) (fun w ↦ matOf ((h w)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) z := by
    rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm]
    have hcomp :
        (fun w ↦ matOf ((h w)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) ∘ (extChartAt I z).symm =
          fun ζ ↦ matOf (Matrix.of (matOf (h ((extChartAt I z).symm ζ) :
            Matrix (Fin 3) (Fin 3) ℝ)))⁻¹ := by
      ext ζ i j
      simp only [Function.comp_apply]
      rfl
    rw [hcomp]
    refine differentiableAt_matInv ((hh_diff hz).differentiableAt_comp_extChartAt_symm) ?_
    rw [(extChartAt I z).left_inv (mem_extChartAt_source z)]
    exact (h z).det.isUnit.ne_zero
  have hQ_diff : MDifferentiableOn I 𝓘(ℝ, Mat3) Q (U ∩ V) := fun z hz ↦ by
    have hmul :
        DifferentiableAt ℝ
          (fun ζ ↦ matMul (matOf ((h ((extChartAt I z).symm ζ))⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))
            (matOf (g ((extChartAt I z).symm ζ) : Matrix (Fin 3) (Fin 3) ℝ)))
          (extChartAt I z z) :=
      (matMulCLM.hasFDerivAt.comp _
        ((hinv_diff hz).differentiableAt_comp_extChartAt_symm.hasFDerivAt)).clm_apply
        ((hg_diff hz).differentiableAt_comp_extChartAt_symm.hasFDerivAt) |>.differentiableAt
    have hQ_comp :
        (Q ∘ (extChartAt I z).symm) =
          fun ζ ↦ matMul (matOf ((h ((extChartAt I z).symm ζ))⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))
            (matOf (g ((extChartAt I z).symm ζ) : Matrix (Fin 3) (Fin 3) ℝ)) := by
      ext ζ i j; simp [Q, matMul, matOf, Matrix.mul_apply]
    exact (TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
      (hQ_comp ▸ hmul)).mdifferentiableWithinAt
  have hprod_eq (w : S) :
      matMul (matOf (h w : Matrix (Fin 3) (Fin 3) ℝ)) (Q w) =
        matOf (g w : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← matOf_mul]
    simp
  have hzero : ∀ z ∈ U ∩ V, mfderiv I 𝓘(ℝ, Mat3) Q z = 0 := by
    intro z hz
    have hQat : MDifferentiableAt I 𝓘(ℝ, Mat3) Q z :=
      (hQ_diff z hz).mdifferentiableAt (hUV.mem_nhds hz)
    have hξ_zero (a : Fin 3) : mvfderiv I Q z (P.ξ a z) = 0 := by
      have hmul := mvfderiv_matMul_apply (hh_diff hz) hQat (P.ξ a z)
      have hLHS :
          mvfderiv I (fun w ↦ matMul (matOf (h w : Matrix (Fin 3) (Fin 3) ℝ)) (Q w)) z
            (P.ξ a z) =
          - matMul (matOf (P.adjointMatrix a)) (matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [show (fun w ↦ matMul (matOf (h w : Matrix (Fin 3) (Fin 3) ℝ)) (Q w)) =
            fun w ↦ matOf (g w : Matrix (Fin 3) (Fin 3) ℝ) from funext hprod_eq]
        exact hg.pde a z hz.1
      rw [hLHS, hh.pde a z hz.2, neg_matMul, matMul_assoc, hprod_eq z] at hmul
      have hz_mul : matMul (matOf (h z : Matrix (Fin 3) (Fin 3) ℝ)) (mvfderiv I Q z (P.ξ a z)) =
          0 := by
        linear_combination -hmul
      have hz_inv :=
        congrArg (fun M : Mat3 ↦ matMul (matOf ((h z)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) M) hz_mul
      rw [← matMul_assoc, ← matOf_mul, Matrix.nonsing_inv_mul _ (h z).det.isUnit,
        matOf_one, one_matMul, matMul_zero] at hz_inv
      exact hz_inv
    ext v
    have hv := eq_sum_xiDualForm_smul P z v
    change mvfderiv I Q z v = 0
    rw [hv, map_sum]
    simp only [map_smul, hξ_zero, smul_zero, Finset.sum_const_zero]
  filter_upwards [hQ_diff.eventuallyEq_const_of_mfderiv_eq_zero hUV hzero ⟨hyU, hyV⟩,
    hUV.mem_nhds ⟨hyU, hyV⟩] with z hz hzUV
  refine ⟨hzUV.1, hzUV.2, Units.ext (matOf_inj ?_)⟩
  have hQy : Q y = matOne := by simp [Q, hy, matOf_one]
  have hQz : Q z = matOne := hz.trans hQy
  calc matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)
      = matMul (matOf (h z : Matrix (Fin 3) (Fin 3) ℝ)) (Q z) := (hprod_eq z).symm
    _ = matOf (h z : Matrix (Fin 3) (Fin 3) ℝ) := by rw [hQz, matMul_one]

private def toGL (A : Mat3) : GL (Fin 3) ℝ := by
  classical
  let M := Matrix.of A
  exact if h : IsUnit M.det then
    ⟨M, M⁻¹, Matrix.mul_nonsing_inv M h, Matrix.nonsing_inv_mul M h⟩
  else 1

private lemma toGL_val {A : Mat3} (h : IsUnit (Matrix.of A).det) :
    matOf (toGL A : Matrix (Fin 3) (Fin 3) ℝ) = A := by
  classical
  dsimp only [toGL]
  split_ifs
  rfl

private lemma exists_local_invFrameSol [I.Boundaryless] (P : PreKLA I S) (p : S) :
    ∃ (g : S → GL (Fin 3) ℝ) (U : Set S), p ∈ U ∧ IsInvFrameSolOn P g U ∧ g p = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c := extChartAt I p
  let z₀ : E := c p
  let f : E × Mat3 → E →L[ℝ] Mat3 := fun q ↦ - localChartConn P p q.1 q.2
  have hT_open : IsOpen c.target := isOpen_extChartAt_target p
  have hz₀_mem : z₀ ∈ c.target := mem_extChartAt_target p
  have hf_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f (c.target ×ˢ Set.univ) := by
    have hcomp : ContDiffOn ℝ ∞ (localChartConn P p ∘ Prod.fst) (c.target ×ˢ Set.univ) :=
      (contDiffOn_localChartConn P p).comp (contDiff_fst (E := E) (F := Mat3)).contDiffOn
        fun _ h ↦ h.1
    have happ : ContDiffOn ℝ ∞ (fun q : E × Mat3 ↦ -(localChartConn P p q.1) q.2)
        (c.target ×ˢ Set.univ) :=
      (hcomp.clm_apply contDiff_snd.contDiffOn).neg
    simpa using happ
  have hf_int : ∀ᶠ q in 𝓝 (z₀, matOne), IsFrobeniusIntegrableAt f q := by
    have hnhds : (c.target ×ˢ Set.univ) ∈ 𝓝 (z₀, matOne) :=
      (hT_open.prod isOpen_univ).mem_nhds ⟨hz₀_mem, Set.mem_univ _⟩
    filter_upwards [hnhds] with q hq
    have hΓ_diff : DifferentiableAt ℝ (localChartConn P p) q.1 :=
      ((contDiffOn_localChartConn P p).contDiffAt (hT_open.mem_nhds hq.1)).differentiableAt
        (by simp)
    exact TauCeti.isFrobeniusIntegrableAt_neg_clm_apply q.2 hΓ_diff
      (localChartConn_curvature_eq_zero P p hq.1 q.2)
  obtain ⟨uFam, W, hW_open, hz₀_W, huFam_cd, huFam₀, -, huFam_sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := (⊤ : ℕ∞)) hf_smooth
      ((hT_open.prod isOpen_univ).mem_nhds ⟨hz₀_mem, Set.mem_univ _⟩) hf_int
  let u : E → Mat3 := fun z ↦ uFam (z, matOne)
  let V₁ : Set E := (fun z : E ↦ (z, matOne)) ⁻¹' W
  have hV₁_open : IsOpen V₁ := hW_open.preimage (continuous_id.prodMk continuous_const)
  have hz₀_V₁ : z₀ ∈ V₁ := hz₀_W
  have hu_cd_V₁ : ContDiffOn ℝ ∞ u V₁ :=
    huFam_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (mapsTo_preimage _ _)
  have hu_sol_V₁ : ∀ z ∈ V₁, HasFDerivAt u (- localChartConn P p z (u z)) z := fun z hz ↦
    huFam_sol (z, matOne) hz
  have hu₀ : u z₀ = matOne := huFam₀
  have hdet_cont : ContinuousAt (fun z ↦ (Matrix.of (u z)).det) z₀ :=
    (Continuous.matrix_det continuous_id).continuousAt.comp
      (hu_cd_V₁.continuousOn.continuousAt (hV₁_open.mem_nhds hz₀_V₁))
  have hdet_ne : ∀ᶠ z in 𝓝 z₀, (Matrix.of (u z)).det ≠ 0 := by
    refine hdet_cont.eventually_ne ?_
    rw [hu₀, ← matOf_one]
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0
    simp
  obtain ⟨V₂, hV₂_sub, hV₂_open, hz₀_V₂⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hT_open.mem_nhds hz₀_mem) hdet_ne)
  let V₀ : Set E := V₁ ∩ V₂
  have hV₀_open : IsOpen V₀ := hV₁_open.inter hV₂_open
  have hz₀_V₀ : z₀ ∈ V₀ := ⟨hz₀_V₁, hz₀_V₂⟩
  have hu_cd_V₀ : ContDiffOn ℝ ∞ u V₀ := hu_cd_V₁.mono Set.inter_subset_left
  have hu_sol_V₀ : ∀ z ∈ V₀, HasFDerivAt u (- localChartConn P p z (u z)) z ∧
      IsUnit (Matrix.of (u z)).det := fun z hz ↦
    ⟨hu_sol_V₁ z hz.1, (hV₂_sub hz.2).2.isUnit⟩
  let U : Set S := c.source ∩ c ⁻¹' V₀
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hV₀_open
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, hz₀_V₀⟩
  let g : S → GL (Fin 3) ℝ := fun y ↦ toGL (u (c y))
  have hg_eq {y : S} (hy : y ∈ U) : matOf (g y : Matrix (Fin 3) (Fin 3) ℝ) = u (c y) :=
    toGL_val (hu_sol_V₀ (c y) hy.2).2
  refine ⟨g, U, hpU, ⟨hU_open, ?_, fun a y hy ↦ ?_⟩, Units.ext (matOf_inj ?_)⟩
  · have hcomp : ContMDiffOn I 𝓘(ℝ, Mat3) ∞ (u ∘ c) U :=
      (hu_cd_V₀.contMDiffOn).comp
        ((contMDiffOn_extChartAt (I := I) (x := p)).mono
          (by rw [← extChartAt_source I p]; exact Set.inter_subset_left))
        fun _ h ↦ h.2
    exact hcomp.congr fun y hy ↦ hg_eq hy
  · have hnear : (fun z ↦ matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[𝓝 y] u ∘ c := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact hg_eq hz
    have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c y :=
      mdifferentiableAt_extChartAt (by simpa [c] using hy.1)
    have hcomp := (hu_sol_V₀ (c y) hy.2).1.hasMFDerivAt.comp y hc_diff.hasMFDerivAt
    have hmvf : mvfderiv I (fun z ↦ matOf (g z : Matrix (Fin 3) (Fin 3) ℝ)) y (P.ξ a y) =
        (- localChartConn P p (c y) (u (c y)))
          (tangentSpaceCastModel 𝓘(ℝ, E) (c y) (mfderiv I 𝓘(ℝ, E) c y (P.ξ a y))) :=
      congrArg (fun L : TangentSpace I y →L[ℝ] Mat3 ↦ L (P.ξ a y))
        ((hnear.mfderiv_eq).trans hcomp.mfderiv)
    rw [hmvf, neg_apply, localChartConn_apply, ← hg_eq hy]
    congr 1
    have hinChart (b : Fin 3) :
        RoughForm.inChartAt (xiDualForm P b : RoughForm I S ℝ 1) p (c y)
            ![tangentSpaceCastModel 𝓘(ℝ, E) (c y) (mfderiv I 𝓘(ℝ, E) c y (P.ξ a y))] =
          if b = a then 1 else 0 := by
      have hy' : y ∈ (chartAt H p).source := by simpa only [c, extChartAt_source] using hy.1
      rw [RoughForm.inChartAt_chart_apply (xiDualForm P b : RoughForm I S ℝ 1) p hy.1]
      have harg :
          (fun i : Fin 1 ↦ tangentCoordChange I p y y
            (![tangentSpaceCastModel 𝓘(ℝ, E) (c y)
              (mfderiv I 𝓘(ℝ, E) c y (P.ξ a y))] i)) = ![P.ξ a y] := by
        ext i; fin_cases i
        change (tangentSpaceCastModel I y).symm
            ((tangentBundleCore I S).coordChange (achart H p) (achart H y) y
              (tangentSpaceCastModel 𝓘(ℝ, E) (c y) (mfderiv I 𝓘(ℝ, E) c y (P.ξ a y)))) =
          P.ξ a y
        rw [← TangentBundle.symmL_trivializationAt_eq_core hy',
          TangentBundle.symmL_trivializationAt hy']
        change (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p y) ∘L
          mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) (P.ξ a y) = P.ξ a y
        rw [mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hy.1]
        rfl
      rw [harg, xiDualForm_pair]
    simp only [hinChart, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  · rw [hg_eq hpU, hu₀, Units.val_one, matOf_one]

end LocalFrobeniusExistence

section CoveringLiftAndGlobalExistence

private def InvFrameSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (_P : PreKLA I S) : Type _ :=
  S × GL (Fin 3) ℝ

namespace InvFrameSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private def proj {P : PreKLA I S} (e : InvFrameSpace P) : S := Prod.fst e
private def value {P : PreKLA I S} (e : InvFrameSpace P) : GL (Fin 3) ℝ := Prod.snd e
private def graph (P : PreKLA I S) (g : S → GL (Fin 3) ℝ) (y : S) : InvFrameSpace P := (y, g y)

private instance instTopologicalSpace (P : PreKLA I S) :
    TopologicalSpace (InvFrameSpace P) :=
  .generateFrom {O | ∃ g U, IsInvFrameSolOn P g U ∧ O = graph P g '' U}

omit [FiniteDimensional ℝ E] in
@[simp] private lemma proj_graph (P : PreKLA I S) (g : S → GL (Fin 3) ℝ) (y : S) :
    proj (graph P g y) = y := rfl

omit [FiniteDimensional ℝ E] in
@[simp] private lemma value_graph (P : PreKLA I S) (g : S → GL (Fin 3) ℝ) (y : S) :
    value (graph P g y) = g y := rfl

omit [FiniteDimensional ℝ E] in
private lemma ext {P : PreKLA I S} {e₁ e₂ : InvFrameSpace P}
    (hp : proj e₁ = proj e₂) (hv : value e₁ = value e₂) : e₁ = e₂ :=
  Prod.ext hp hv

omit [FiniteDimensional ℝ E] in
private lemma isOpen_image_graph {P : PreKLA I S} {g : S → GL (Fin 3) ℝ} {U : Set S}
    (hg : IsInvFrameSolOn P g U) : IsOpen (graph P g '' U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨g, U, hg, rfl⟩

private lemma continuousOn_graph [I.Boundaryless] {P : PreKLA I S} {g : S → GL (Fin 3) ℝ}
    {U : Set S} (hg : IsInvFrameSolOn P g U) : ContinuousOn (graph P g) U := by
  refine fun y hy ↦ ContinuousAt.continuousWithinAt ?_
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr ?_
  rintro _ ⟨h, V, hh, rfl⟩ ⟨w, hwV, hw⟩
  have hwy : w = y ∧ h w = g y := ⟨congrArg proj hw, congrArg value hw⟩
  obtain ⟨rfl, hwy⟩ := hwy
  filter_upwards [(hg.isOpen_setOf_eq hh).mem_nhds ⟨hy, hwV, hwy.symm⟩] with z hz
  exact ⟨z, hz.2.1, ext rfl (by simp [hz.2.2])⟩

private lemma isCoveringMap_proj [I.Boundaryless] (P : PreKLA I S) :
    IsCoveringMap (proj (P := P)) := by
  choose g U hxU hgU _ using exists_local_invFrameSol (I := I) (S := S) P
  have : Nonempty (S → InvFrameSpace P) := ⟨graph P (fun _ ↦ 1)⟩
  have : Nonempty (WithDiscreteTopology (GL (Fin 3) ℝ)) := ⟨WithTopology.toTopology _ 1⟩
  let c (i : WithDiscreteTopology (GL (Fin 3) ℝ)) : GL (Fin 3) ℝ := WithTopology.ofTopology i
  let sheet (x : S) (i : WithDiscreteTopology (GL (Fin 3) ℝ)) : Set (InvFrameSpace P) :=
    graph P (fun y ↦ g x y * c i) '' U x
  refine IsCoveringMap.mk _ _ (fun x ↦ (hgU x).isOpen.trivializationDiscrete (sheet x) (U x)
    (fun i W hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩) (fun _ ↦ InjOn.image_of_comp (injOn_id _))
    (fun i y hy ↦ ⟨_, mem_image_of_mem _ hy, proj_graph P _ y⟩) (fun i j hij ↦ ?_) ?_) hxU
  · rw [← LeftInvOn.image_inter' (fun _ _ ↦ rfl : LeftInvOn proj (graph P _) (U x)),
      inter_eq_left.mpr hWU]
    exact isOpen_image_graph (((hgU x).mul_const (c i)).mono hW hWU)
  · convert (continuousOn_graph ((hgU x).mul_const (c i))).isOpen_inter_preimage
      (hgU x).isOpen hW using 1
    ext y
    simp only [mem_inter_iff, mem_preimage, proj_graph]
    exact ⟨fun hy ↦ ⟨hWU hy, hy, mem_image_of_mem _ (hWU hy)⟩, fun hy ↦ hy.2.1⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨y, -, rfl⟩ ⟨z, -, hzy⟩
    have hyz : z = y := congrArg proj hzy
    have hval : g x z * c j = g x y * c i := congrArg value hzy
    rw [hyz] at hval
    exact hij (WithTopology.ofTopology_injective _ (mul_left_cancel hval).symm)
  · intro e he
    refine mem_iUnion.mpr ⟨WithTopology.toTopology _ ((g x (proj e))⁻¹ * value e), proj e, he,
      ext rfl ?_⟩
    simp [c]

private lemma exists_isInvFrameSolOn_eventually_value_eq [I.Boundaryless] (P : PreKLA I S)
    {X : Type*} [TopologicalSpace X] {Γ : X → InvFrameSpace P} {t : X} (hΓ : ContinuousAt Γ t) :
    ∃ g : S → GL (Fin 3) ℝ, ∃ U, proj (Γ t) ∈ U ∧ IsInvFrameSolOn P g U ∧
      ∃ c : GL (Fin 3) ℝ, ∀ᶠ s in 𝓝 t, proj (Γ s) ∈ U ∧ value (Γ s) = g (proj (Γ s)) * c := by
  obtain ⟨g, U, hxU, hgU, -⟩ := exists_local_invFrameSol P (proj (Γ t))
  let c : GL (Fin 3) ℝ := (g (proj (Γ t)))⁻¹ * value (Γ t)
  refine ⟨g, U, hxU, hgU, c, ?_⟩
  have hmem : Γ t ∈ graph P (fun y ↦ g y * c) '' U :=
    ⟨proj (Γ t), hxU, ext rfl (by simp [c])⟩
  filter_upwards [hΓ.preimage_mem_nhds
    ((isOpen_image_graph (hgU.mul_const c)).mem_nhds hmem)] with s ⟨y, hy, hys⟩
  rw [← hys]
  exact ⟨hy, rfl⟩

end InvFrameSpace

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Global existence of a normalized invariant frame on a simply connected manifold**
(`results.tex:7`, `methodology.tex:341`, `corollaries.tex:125-130`): for any pre-KLA `P` on a
boundaryless, simply connected finite-dimensional smooth manifold `S` and any basepoint `x₀ : S`,
there exists a global smooth invariant frame `X : InvariantFrame P` normalized by
`X.X i x₀ = P.ξ i x₀` for all `i : Fin 3`. -/
theorem exists_invariantFrame_at_of_simplyConnectedSpace
    [I.Boundaryless] [SimplyConnectedSpace S]
    (P : PreKLA I S) (x₀ : S) :
    ∃ X : InvariantFrame P, ∀ i : Fin 3, X.X i x₀ = P.ξ i x₀ := by
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H S
  have hp := InvFrameSpace.isCoveringMap_proj (I := I) (S := S) P
  obtain ⟨s, ⟨hs₀, hs_proj⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id S) x₀
      (InvFrameSpace.graph P (fun _ ↦ 1) x₀) (InvFrameSpace.proj_graph P _ x₀)
  have hproj (y : S) : InvFrameSpace.proj (s y) = y := congrFun hs_proj y
  let M : S → GL (Fin 3) ℝ := fun y ↦ InvFrameSpace.value (s y)
  have hM₀ : M x₀ = 1 := congrArg InvFrameSpace.value hs₀
  have hloc (x : S) : ∃ g : S → GL (Fin 3) ℝ, ∃ U, x ∈ U ∧ IsInvFrameSolOn P g U ∧
      ∃ c : GL (Fin 3) ℝ, ∀ᶠ y in 𝓝 x, y ∈ U ∧ M y = g y * c := by
    obtain ⟨g, U, hxU, hgU, c, hc⟩ :=
      InvFrameSpace.exists_isInvFrameSolOn_eventually_value_eq P
        (s.continuous.continuousAt (x := x))
    rw [hproj] at hxU
    exact ⟨g, U, hxU, hgU, c, hc.mono fun y hy ↦ ⟨by simpa [hproj] using hy.1,
      by simpa [M, hproj] using hy.2⟩⟩
  have hM_smooth :
      ContMDiff I 𝓘(ℝ, Mat3) ∞ (fun y ↦ matOf (M y : Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro x
    obtain ⟨g, U, hxU, hgU, c, hc⟩ := hloc x
    have hgc := (hgU.mul_const c).contMDiffOn.contMDiffAt
      ((hgU.mul_const c).isOpen.mem_nhds hxU)
    exact hgc.congr_of_eventuallyEq (hc.mono fun y hy ↦ by simp [hy.2])
  have hM_pde (a : Fin 3) (x : S) :
      mvfderiv I (fun y ↦ matOf (M y : Matrix (Fin 3) (Fin 3) ℝ)) x (P.ξ a x) =
        - matMul (matOf (P.adjointMatrix a)) (matOf (M x : Matrix (Fin 3) (Fin 3) ℝ)) := by
    obtain ⟨g, U, hxU, hgU, c, hc⟩ := hloc x
    have heq : (fun y ↦ matOf (M y : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[𝓝 x]
        fun y ↦ matOf ((g y * c : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) :=
      hc.mono fun y hy ↦ by simp [hy.2]
    have hmvf : mvfderiv I (fun y ↦ matOf (M y : Matrix (Fin 3) (Fin 3) ℝ)) x (P.ξ a x) =
        mvfderiv I (fun y ↦ matOf ((g y * c : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) x
          (P.ξ a x) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] Mat3 ↦ L (P.ξ a x)) heq.mfderiv_eq
    rw [hmvf, (hgU.mul_const c).pde a x hxU, (hc.self_of_nhds).2]
  let X_sec : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ := fun i ↦
    ⟨fun y ↦ ∑ b : Fin 3, (M y : Matrix (Fin 3) (Fin 3) ℝ) b i • P.ξ b y, by
      let _ : IsManifold I (∞ + 1) S := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : S → Type _) I :=
        TangentBundle.contMDiffVectorBundle
      exact ContMDiff.sum_section fun b _ ↦
        ((entryCLM b i).contMDiff.comp hM_smooth).smul_section (P.ξ b).contMDiff⟩
  have hcoords (i b : Fin 3) (y : S) :
      P.coords (X_sec i) b y = (M y : Matrix (Fin 3) (Fin 3) ℝ) b i := by
    rw [PreKLA.coords_def]
    change (P.frameAt y).repr
      (∑ c : Fin 3, (M y : Matrix (Fin 3) (Fin 3) ℝ) c i • P.ξ c y) b = _
    simp_rw [← P.frameAt_apply y]; rw [Basis.repr_sum_self]
  have hcomm (a i : Fin 3) (x : S) : mlieBracket I (P.ξ a) (X_sec i) x = 0 := by
    refine ((commute_iff_coords_pde P (X_sec i) a).mpr fun b y ↦ ?_) x
    have hfn :
        P.coords (X_sec i) b =
          entryCLM b i ∘ fun z ↦ matOf (M z : Matrix (Fin 3) (Fin 3) ℝ) :=
      funext (hcoords i b)
    have hcomp := mvfderiv_comp_apply y (entryCLM b i).mdifferentiableAt
      ((hM_smooth y).mdifferentiableAt (by simp)) (P.ξ a y)
    rw [hfn, hcomp, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change entryCLM b i
        (mvfderiv I (fun z ↦ matOf (M z : Matrix (Fin 3) (Fin 3) ℝ)) y (P.ξ a y)) = _
    rw [hM_pde a y, entryCLM_apply, Pi.neg_apply, Pi.neg_apply, matMul]
    simp only [matOf, PreKLA.adjointMatrix_apply, hcoords]
  let X : InvariantFrame P :=
    { X := X_sec
      commute := hcomm
      frameAt := fun y ↦ table2BasisAt P (M y : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
        (by rw [Matrix.det_transpose]; exact (M y).det.isUnit) y
      frameAt_apply := fun y i ↦ by
        rw [table2BasisAt_apply]
        rfl }
  refine ⟨X, fun i ↦ ?_⟩
  change ∑ b : Fin 3, (M x₀ : Matrix (Fin 3) (Fin 3) ℝ) b i • P.ξ b x₀ = P.ξ i x₀
  simp [hM₀, Matrix.one_apply]

/-- Global existence of an invariant frame on any nonempty boundaryless, simply connected
finite-dimensional smooth manifold `S`. -/
theorem nonempty_invariantFrame_of_simplyConnectedSpace
    [I.Boundaryless] [SimplyConnectedSpace S] [Nonempty S]
    (P : PreKLA I S) :
    Nonempty (InvariantFrame P) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨X, -⟩ := exists_invariantFrame_at_of_simplyConnectedSpace P x₀
  exact ⟨X⟩

/-- Simultaneous global existence of a normalized invariant frame `X` and its smooth dual coframe
`D : DualFrame P X` on a simply connected manifold. -/
theorem exists_invariantFrame_dualFrame_of_simplyConnectedSpace
    [I.Boundaryless] [SimplyConnectedSpace S]
    (P : PreKLA I S) (x₀ : S) :
    ∃ (X : InvariantFrame P) (D : DualFrame P X),
      (∀ i : Fin 3, X.X i x₀ = P.ξ i x₀) ∧
        ∀ i j x, (D.e i).1 x ![X.X j x] = if i = j then 1 else 0 := by
  obtain ⟨X, hX⟩ := exists_invariantFrame_at_of_simplyConnectedSpace P x₀
  let D := DualFrame.ofInvariantFrame P X
  exact ⟨X, D, hX, D.pair_eq⟩

end MainTheorems

end CoveringLiftAndGlobalExistence

end Papers.arxiv_2408_04938

end
