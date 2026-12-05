module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15478.CommutingHamiltonians
public import Papers.arxiv_2410_15478.HamiltonianFlow
public import Papers.arxiv_2410_15478.MetricHamiltonian
public import Papers.arxiv_2410_15478.SL2Solutions
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Intrinsic Cotangent Symplectic Geometry, Poisson Commutativity, and Hamiltonian Lifts

Formalization of the intrinsic `T^* SL(n, ℝ)` symplectic structure connecting the ambient
matrix cotangent bundle `Mat × StrongDual ℝ Mat` and the intrinsic cotangent bundle
`CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)` of Section 4 of Abraham
Bobadilla Osses and Mauricio Godoy Molina, *Left-invariant
distributions and metric Hamiltonians on $\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form*
(`arXiv:2410.15478v1`), under standard Lean axioms:

1. **Symplectic pullback bridge (`q^* ω_SL = j^* ω_amb`)**: defining the ambient embedding
   `slCotangentAmbientMap : SL(n, ℝ) × StrongDual ℝ Mat → Mat × StrongDual ℝ Mat` (`j(A, α) =
   (A.1, α)`) and the surjective cotangent restriction submersion `slCotangentRestrictMap :
   SL(n, ℝ) × StrongDual ℝ Mat → T^* SL(n, ℝ)` (`q(A, α) = slCotangentRestrict n A ...`), we
   prove `C^∞` smoothness, surjectivity of `q` and `dq`, pullback equality of Liouville 1-forms
   (`q^* λ_SL = j^* λ_amb`), and by naturality of exterior derivative `q^* ω_SL = j^* ω_amb`.
2. **Intrinsic Hamiltonian flows and horizontality (`T^* SL(n, ℝ)`)**: every solution `(a, Λ)` of
   `coordHamiltonianSystem n I a Λ A₀.1 Λ₀` starting at `A₀ ∈ SL(n, ℝ)` lifts via
   `t ↦ slCotangentRestrict n (slLiftCurve hn I hsys t) (Λ t)` to an `IsMIntegralCurve` of
   `(CotangentBundle.symplecticForm _ _).hamiltonianVectorField (slMetricHamiltonian n hn I)` on
   `T^* SL(n, ℝ)`; conversely, the projected base curve of any integral curve of
   `slMetricHamiltonian n hn I` is horizontal for `slDistribution n hn I`.
3. **Intrinsic Theorem 4.3 (`{ℋ_∅, ℋ_I^Z} = 0` on `T^* SL(n, ℝ)`)**: pushing forward the
   Poisson bracket on `Mat × StrongDual ℝ Mat` along `q` and `j` yields
   `(CotangentBundle.symplecticForm _ _).poissonBracket (slMetricHamiltonian n hn ∅)
   (slMetricHamiltonianZ n hn I) z = 0` and likewise with `slMetricHamiltonian n hn I` for all
   `z : T^* SL(n, ℝ)`.
4. **Intrinsic `T^* SL(2, ℝ)` lifts**: the explicit hyperbolic (`sl2HyperbolicCurve`) and
   trigonometric (`sl2TrigCurve`) trajectories with reconstructed momenta `sl2ReconstructMomenta`
   are genuine `IsMIntegralCurve`s of `slMetricHamiltonian 2 (by decide) ∅` on `T^* SL(2, ℝ)`.

## Main declarations

* `Papers.arxiv_2410_15478.slCotangentAmbientMap`, `slCotangentRestrictMap`
* `Papers.arxiv_2410_15478.mpullback_liouvilleForm_slCotangentRestrictMap`,
  `mpullback_symplecticForm_slCotangentRestrictMap`
* `Papers.arxiv_2410_15478.isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem`,
  `isHorizontalCurve_proj_of_isMIntegralCurve_slMetricHamiltonian`
* `Papers.arxiv_2410_15478.poissonBracket_slMetricHamiltonian_empty_Z_eq_zero`,
  `poissonBracket_slMetricHamiltonian_empty_eq_zero`
* `Papers.arxiv_2410_15478.isMIntegralCurve_sl2HyperbolicCurve`,
  `isMIntegralCurve_sl2TrigCurve`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`), Section `\label{sec:ham}`:
  Corollary 4.2 (`\eqref{eq:Hamsys}`, lines 453–462), Theorem 4.3 (`\eqref{eq:Hamcomm}`,
  lines 474–479), and Subsection `\label{ssec:n=2}` (lines 629–656).
-/

public section

namespace Papers.arxiv_2410_15478

open Bundle LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ## 1. Ambient and cotangent-restriction maps, smoothness, and submersion property -/

section SubmersionAndPullback

private abbrev SLGroup (n : ℕ) := SpecialLinearGroup (Fin n) ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private noncomputable abbrev SLModel (n : ℕ) := 𝓘(ℝ, Model (Fin n) ℝ)
private noncomputable abbrev DualMat (n : ℕ) := StrongDual ℝ (Mat n)
private noncomputable abbrev SLAmbModel (n : ℕ) := (SLModel n).prod 𝓘(ℝ, DualMat n)
private noncomputable abbrev MatDualModel (n : ℕ) := 𝓘(ℝ, Mat n).prod 𝓘(ℝ, DualMat n)
private noncomputable abbrev SLCotModel (n : ℕ) := (SLModel n).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)

/-- Ambient inclusion `j : SL(n, ℝ) × StrongDual ℝ Mat → Mat × StrongDual ℝ Mat`,
`(A, α) ↦ (A.1, α)`. -/
def slCotangentAmbientMap (n : ℕ)
    (p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ((p.1 : Matrix (Fin n) (Fin n) ℝ), p.2)

theorem slCotangentAmbientMap_def (n : ℕ) :
    slCotangentAmbientMap n =
      fun p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ((p.1 : Matrix (Fin n) (Fin n) ℝ), p.2) := by
  rfl

@[simp, grind =]
theorem slCotangentAmbientMap_apply (n : ℕ)
    (p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    slCotangentAmbientMap n p = ((p.1 : Matrix (Fin n) (Fin n) ℝ), p.2) := by
  rfl

/-- Cotangent restriction submersion `q : SL(n, ℝ) × StrongDual ℝ Mat → T^* SL(n, ℝ)`,
sending `(A, α)` to `(A, α ∘ dι_A)`. -/
noncomputable def slCotangentRestrictMap (n : ℕ)
    (p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ) :=
  slCotangentRestrict n p.1 ((matrixDualEquiv n).symm p.2)

theorem slCotangentRestrictMap_def (n : ℕ) :
    slCotangentRestrictMap n =
      fun p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        slCotangentRestrict n p.1 ((matrixDualEquiv n).symm p.2) := by
  rfl

@[simp, grind =]
theorem slCotangentRestrictMap_apply (n : ℕ)
    (p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    slCotangentRestrictMap n p = slCotangentRestrict n p.1 ((matrixDualEquiv n).symm p.2) := by
  rfl

private lemma matrixDualCLM_symm_eq (n : ℕ) (α : DualMat n) :
    matrixDualCLM n ((matrixDualEquiv n).symm α) = α := by
  ext V
  simpa only [← matrixDualEquiv_apply] using
    congrArg (fun φ : DualMat n ↦ φ V) ((matrixDualEquiv n).apply_symm_apply α)

private lemma slCotangentRestrictMap_eq_mk (n : ℕ) (p : SLGroup n × DualMat n) :
    slCotangentRestrictMap n p =
      TotalSpace.mk' (Model (Fin n) ℝ →L[ℝ] ℝ) p.1
        (p.2.comp ((NormedSpace.fromTangentSpace (p.1 : Mat n)).toContinuousLinearMap.comp
          (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) p.1))) := by
  rw [slCotangentRestrictMap_apply, slCotangentRestrict_def, matrixDualCLM_symm_eq]
  rfl

/-- `slCotangentAmbientMap n` is `C^∞`. -/
theorem contMDiff_slCotangentAmbientMap (n : ℕ) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)))
      (𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ).prod 𝓘(ℝ, StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ))) ∞
      (slCotangentAmbientMap n) :=
  ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ)).comp contMDiff_fst).prodMk contMDiff_snd

/-- `slCotangentRestrictMap n` is `C^∞`. -/
theorem contMDiff_slCotangentRestrictMap (n : ℕ) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)))
      (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) ∞
      (slCotangentRestrictMap n) := by
  let valMap : SLGroup n → Mat n := fun B ↦ (B : Mat n)
  let Φ : SLGroup n × DualMat n → CotangentBundle 𝓘(ℝ, Mat n) (Mat n) :=
    fun p ↦ TotalSpace.mk' (Mat n →L[ℝ] ℝ) (valMap p.1)
      (p.2.comp (NormedSpace.fromTangentSpace (valMap p.1)).toContinuousLinearMap)
  have hΦ : ContMDiff (SLAmbModel n) (𝓘(ℝ, Mat n).prod 𝓘(ℝ, Mat n →L[ℝ] ℝ)) ∞ Φ := by
    intro p₀
    rw [contMDiffAt_hom_bundle (F₁ := Mat n) (F₂ := ℝ) (E₁ := TangentSpace 𝓘(ℝ, Mat n))
      (E₂ := Bundle.Trivial (Mat n) ℝ)]
    refine ⟨((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ)).comp contMDiff_fst) p₀, ?_⟩
    have hcoord : (fun p : SLGroup n × DualMat n ↦ ContinuousLinearMap.inCoordinates (Mat n)
        (TangentSpace 𝓘(ℝ, Mat n)) ℝ (Bundle.Trivial (Mat n) ℝ)
        (Φ p₀).1 (Φ p).1 (Φ p₀).1 (Φ p).1 (Φ p).2) = fun p ↦ p.2 := by
      funext p; ext v
      simp only [Φ, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Bundle.Trivial.eq_trivialization (Mat n) ℝ
          (trivializationAt ℝ (Bundle.Trivial (Mat n) ℝ) (Φ p₀).1),
        Bundle.Trivial.continuousLinearMapAt_trivialization,
        TangentBundle.symmL_model_space]
      rfl
    rw [hcoord]
    exact contMDiffAt_snd
  have hres := TauCeti.CotangentBundle.contMDiff_mk_comp_mfderiv (Ψ := Φ)
    (g := Prod.fst) (f := valMap) (m := ∞) (n := ω)
    (fun _ ↦ rfl) hΦ contMDiff_fst (isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).contMDiff
    (by simp)
  refine hres.congr fun p ↦ ?_
  rw [slCotangentRestrictMap_eq_mk]
  rfl

private lemma sl_mfderiv_subtypeVal_injective (n : ℕ) (A : SLGroup n) :
    Function.Injective (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A) :=
  (isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).1.mfderiv_injective (by simp) A

private lemma dualMap_mfderiv_subtypeVal_surjective (n : ℕ) (A : SLGroup n)
    (δp : TangentSpace (SLModel n) A →L[ℝ] ℝ) :
    ∃ δα : DualMat n,
      δα.comp ((NormedSpace.fromTangentSpace (A : Mat n)).toContinuousLinearMap.comp
        (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A)) = δp := by
  let L := (NormedSpace.fromTangentSpace (A : Mat n)).toContinuousLinearMap.comp
    (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A)
  have hinj : Function.Injective L :=
    (NormedSpace.fromTangentSpace (A : Mat n)).injective.comp (sl_mfderiv_subtypeVal_injective n A)
  have hsurj := (LinearMap.dualMap_surjective_iff (f := L.toLinearMap)).mpr hinj
  obtain ⟨δα, hδα⟩ := hsurj δp.toLinearMap
  refine ⟨δα.toContinuousLinearMap, ContinuousLinearMap.ext fun v ↦ ?_⟩
  exact congrArg (fun φ : Module.Dual ℝ _ ↦ φ v) hδα

/-- `slCotangentRestrictMap n` is surjective onto `T^* SL(n, ℝ)`. -/
theorem surjective_slCotangentRestrictMap (n : ℕ) :
    Function.Surjective (slCotangentRestrictMap n) := by
  intro z
  obtain ⟨α, hα⟩ := dualMap_mfderiv_subtypeVal_surjective n z.proj z.2
  refine ⟨(z.proj, α), ?_⟩
  rw [slCotangentRestrictMap_eq_mk, hα]

private lemma sl_hasMFDerivAt_fiber (n : ℕ) (A : SLGroup n) (α : DualMat n) :
    HasMFDerivAt 𝓘(ℝ, DualMat n) (SLCotModel n)
      (fun α' : DualMat n ↦ slCotangentRestrictMap n (A, α')) α
      ((ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) A)
          (Model (Fin n) ℝ →L[ℝ] ℝ)).comp
        ((ContinuousLinearMap.compL ℝ (Model (Fin n) ℝ) (Mat n) ℝ).flip
          ((NormedSpace.fromTangentSpace (A : Mat n)).toContinuousLinearMap.comp
            (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A)))) := by
  let L : TangentSpace (SLModel n) A →L[ℝ] Mat n :=
    (NormedSpace.fromTangentSpace (A : Mat n)).toContinuousLinearMap.comp
      (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A)
  let compL : DualMat n →L[ℝ] (Model (Fin n) ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Model (Fin n) ℝ) (Mat n) ℝ).flip L
  have hc : HasMFDerivAt 𝓘(ℝ, DualMat n) 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ) compL α compL :=
    hasMFDerivAt_iff_hasFDerivAt.2 compL.hasFDerivAt
  have hmk := TauCeti.CotangentBundle.hasMFDerivAt_mk (I := SLModel n) (M := SLGroup n) A hc
  refine hmk.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α' ↦ ?_)
  exact slCotangentRestrictMap_eq_mk n (A, α')

/-- The differential `d(slCotangentRestrictMap n)_p` is surjective at every point
`p : SL(n, ℝ) × StrongDual ℝ Mat`. -/
theorem surjective_mfderiv_slCotangentRestrictMap (n : ℕ)
    (p : SpecialLinearGroup (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Function.Surjective
      (mfderiv (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)))
        (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ))
        (slCotangentRestrictMap n) p) := by
  have hq : MDifferentiableAt (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) p :=
    (contMDiff_slCotangentRestrictMap n p).mdifferentiableAt (by simp)
  intro w
  let v₁ : TangentSpace (SLAmbModel n) p := (w.1, 0)
  let dq := mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) p
  have hproj : (dq v₁).1 = w.1 := by
    have hprojDiff : MDifferentiableAt (SLCotModel n) (SLModel n)
        (π (Model (Fin n) ℝ →L[ℝ] ℝ) (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ))
        (slCotangentRestrictMap n p) :=
      (Bundle.contMDiff_proj (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ)
        (slCotangentRestrictMap n p)).mdifferentiableAt one_ne_zero
    have hπ := mfderiv_comp_apply p hprojDiff hq v₁
    have hπq : (π (Model (Fin n) ℝ →L[ℝ] ℝ)
        (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ)) ∘
        slCotangentRestrictMap n = Prod.fst :=
      funext fun q ↦ slCotangentRestrict_proj n q.1 ((matrixDualEquiv n).symm q.2)
    rw [Bundle.mfderiv_proj] at hπ
    have hcomp := hπ.symm
    rw [hπq, mfderiv_fst] at hcomp
    exact hcomp
  obtain ⟨δα, hδα⟩ := dualMap_mfderiv_subtypeVal_surjective n p.1 (w.2 - (dq v₁).2)
  let v₂ : TangentSpace (SLAmbModel n) p := (0, δα)
  have hdq₂ : dq v₂ =
      ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) p.1)
        (Model (Fin n) ℝ →L[ℝ] ℝ) (w.2 - (dq v₁).2) := by
    let ins : DualMat n → SLGroup n × DualMat n := fun α' ↦ (p.1, α')
    have hins : HasMFDerivAt 𝓘(ℝ, DualMat n) (SLAmbModel n) ins p.2
        (ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) p.1)
          (TangentSpace 𝓘(ℝ, DualMat n) p.2)) := by
      have hfst : HasMFDerivAt 𝓘(ℝ, DualMat n) (SLModel n) (fun _ : DualMat n ↦ p.1) p.2 0 :=
        hasMFDerivAt_const p.1 p.2
      exact hfst.prodMk (hasMFDerivAt_id p.2)
    have hcomp : HasMFDerivAt 𝓘(ℝ, DualMat n) (SLCotModel n)
        (slCotangentRestrictMap n ∘ ins) p.2
        (dq.comp (ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) p.1)
          (TangentSpace 𝓘(ℝ, DualMat n) p.2))) :=
      (hq.hasMFDerivAt).comp p.2 hins
    have hfib := sl_hasMFDerivAt_fiber n p.1 p.2
    have hmf := hcomp.mfderiv.symm.trans hfib.mfderiv
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, DualMat n) p.2 →L[ℝ]
        TangentSpace (SLCotModel n) (slCotangentRestrictMap n p) ↦ L δα) hmf
    have hlhs : (dq.comp (ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) p.1)
        (TangentSpace 𝓘(ℝ, DualMat n) p.2))) δα = dq v₂ := rfl
    rw [hlhs] at h1
    refine h1.trans (congrArg (ContinuousLinearMap.inr ℝ (TangentSpace (SLModel n) p.1)
      (Model (Fin n) ℝ →L[ℝ] ℝ)) ?_)
    exact hδα
  refine ⟨v₁ + v₂, ?_⟩
  rw [map_add, hdq₂]
  refine Prod.ext ?_ ?_
  · change (dq v₁).1 + 0 = w.1; rw [hproj, add_zero]
  · change (dq v₁).2 + (w.2 - (dq v₁).2) = w.2; exact add_sub_cancel _ _

/-- Tautological Liouville smooth 1-form on the ambient matrix cotangent space
`Mat × StrongDual ℝ Mat`. -/
noncomputable def ambientLiouvilleForm (n : ℕ) :
    SmoothForm 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ))
      (Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) ℝ 1 :=
  let φ : RoughForm 𝓘(ℝ, Mat n × DualMat n) (Mat n × DualMat n) ℝ 1 :=
    fun x ↦ (TauCeti.cotangentLiouvilleForm x).compContinuousLinearMap
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  ⟨φ, ((isSmoothForm_modelSpace_iff (E := Mat n × DualMat n)).mpr
    (TauCeti.contDiff_cotangentLiouvilleForm (V := Mat n))).mem_smoothBundleForms⟩

@[simp]
theorem ambientLiouvilleForm_apply (n : ℕ)
    (x : Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ))
    (v : Fin 1 → TangentSpace
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) x) :
    (ambientLiouvilleForm n).1 x v = x.2 (v 0).1 := by
  change ((TauCeti.cotangentLiouvilleForm x).compContinuousLinearMap
    (NormedSpace.fromTangentSpace x).toContinuousLinearMap) v = x.2 (v 0).1
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, TauCeti.cotangentLiouvilleForm_apply]
  rfl

/-- `slCotangentAmbientMap n` is `C^∞` into `𝓘(ℝ, Mat n × DualMat n)`. -/
theorem contMDiff_slCotangentAmbientMap_self (n : ℕ) :
    ContMDiff (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)))
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ × StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ)) ∞
      (slCotangentAmbientMap n) :=
  ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ)).comp contMDiff_fst).prodMk_space contMDiff_snd

/-- Pullback identity for the Liouville 1-form: `q^* λ_SL = j^* λ_amb` on
`SL(n, ℝ) × StrongDual ℝ Mat`. -/
theorem mpullback_liouvilleForm_slCotangentRestrictMap (n : ℕ) :
    SmoothForm.mpullback (slCotangentRestrictMap n) (contMDiff_slCotangentRestrictMap n)
        (CotangentBundle.liouvilleForm 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) =
      SmoothForm.mpullback (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n)
        (ambientLiouvilleForm n) := by
  apply Subtype.ext; funext p; ext v
  have hlhs :
      (SmoothForm.mpullback (slCotangentRestrictMap n) (contMDiff_slCotangentRestrictMap n)
          (CotangentBundle.liouvilleForm 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ))).1
        p v =
        (slCotangentRestrictMap n p).2
          (mfderiv (SLAmbModel n) (SLModel n) Prod.fst p (v 0)) := by
    rw [SmoothForm.coe_mpullback]
    exact TauCeti.CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
      (ψ := slCotangentRestrictMap n) (g := Prod.fst)
      (fun q ↦ slCotangentRestrict_proj n q.1 ((matrixDualEquiv n).symm q.2))
      ((contMDiff_slCotangentRestrictMap n p).mdifferentiableAt (by simp)) v
  have hrhs :
      (SmoothForm.mpullback (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n)
          (ambientLiouvilleForm n)).1 p v =
        p.2 (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n)
          (slCotangentAmbientMap n) p (v 0)).1 := by
    rw [SmoothForm.mpullback_apply, ambientLiouvilleForm_apply]
    rfl
  rw [hlhs, hrhs, slCotangentRestrictMap_eq_mk]
  have hj : (fun x : SLGroup n ↦ (x : Mat n)) ∘ Prod.fst = Prod.fst ∘ slCotangentAmbientMap n :=
    rfl
  have hcomp_j :
      mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n) (Prod.fst ∘ slCotangentAmbientMap n) p (v 0) =
        (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n)
          (slCotangentAmbientMap n) p (v 0)).1 := by
    have hfst : MDifferentiableAt 𝓘(ℝ, Mat n × DualMat n) 𝓘(ℝ, Mat n)
        (Prod.fst : Mat n × DualMat n → Mat n) (slCotangentAmbientMap n p) :=
      (ContinuousLinearMap.fst ℝ (Mat n) (DualMat n)).differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp_apply p hfst
      ((contMDiff_slCotangentAmbientMap_self n p).mdifferentiableAt (by simp)) (v 0)
    have hdrv : mfderiv 𝓘(ℝ, Mat n × DualMat n) 𝓘(ℝ, Mat n)
        (Prod.fst : Mat n × DualMat n → Mat n) (slCotangentAmbientMap n p) =
        ContinuousLinearMap.fst ℝ (Mat n) (DualMat n) := by
      rw [mfderiv_eq_fderiv]
      exact (ContinuousLinearMap.fst ℝ (Mat n) (DualMat n)).hasFDerivAt.fderiv
    rw [hdrv] at h1
    exact h1
  have hcomp_sl :
      mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) p.1
          (mfderiv (SLAmbModel n) (SLModel n) Prod.fst p (v 0)) =
        (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n)
          (slCotangentAmbientMap n) p (v 0)).1 := by
    have hL := mfderiv_comp_apply p
      ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞) p.1).mdifferentiableAt (by simp))
      ((contMDiff_fst (I := SLModel n) (J := 𝓘(ℝ, DualMat n)) (n := ∞) p).mdifferentiableAt
        (by simp)) (v 0)
    rw [hj] at hL
    exact hL.symm.trans hcomp_j
  change p.2 (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) p.1
      (mfderiv (SLAmbModel n) (SLModel n) Prod.fst p (v 0))) =
    p.2 (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) p (v 0)).1
  rw [hcomp_sl]

private lemma neg_mextDerivₗ_ambientLiouvilleForm (n : ℕ) :
    -mextDerivₗ 𝓘(ℝ, Mat n × DualMat n) 1 (ambientLiouvilleForm n) =
      (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth := by
  apply Subtype.ext; funext x; ext v
  rw [NegMemClass.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    TauCeti.mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  have hneg_lin : -extDeriv (TauCeti.cotangentLiouvilleForm (V := Mat n)) x v =
      TauCeti.strongDualCotangentSymplecticForm (v 0) (v 1) :=
    TauCeti.neg_extDeriv_cotangentLiouvilleForm_apply x v
  have hconst : ((TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth).1 x v =
      TauCeti.strongDualCotangentSymplecticForm (v 0) (v 1) := by
    have h0 : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [h0, ← SmoothBundleForm.eval₂_apply]
    exact TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply
      (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)) x (v 0) (v 1)
  have hφ : (ambientLiouvilleForm n).1 = TauCeti.cotangentLiouvilleForm (V := Mat n) := by
    funext y; ext u
    rw [ambientLiouvilleForm_apply]
    exact (TauCeti.cotangentLiouvilleForm_apply y u).symm
  rw [hφ]
  exact hneg_lin.trans hconst.symm

/-- Pullback identity for the canonical symplectic form: `q^* ω_SL = j^* ω_amb` on
`SL(n, ℝ) × StrongDual ℝ Mat`. -/
theorem mpullback_symplecticForm_slCotangentRestrictMap (n : ℕ) :
    SmoothForm.mpullback (slCotangentRestrictMap n) (contMDiff_slCotangentRestrictMap n)
        (CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) =
      SmoothForm.mpullback (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n)
        (TauCeti.strongDualCotangentSymplecticForm
          (V := Matrix (Fin n) (Fin n) ℝ)).constSmooth := by
  have hnatL := SmoothForm.mextDerivₗ_mpullback (slCotangentRestrictMap n)
    (contMDiff_slCotangentRestrictMap n) 1
    (CotangentBundle.liouvilleForm (SLModel n) (SLGroup n))
  have hnatR := SmoothForm.mextDerivₗ_mpullback
    (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n) 1
    (ambientLiouvilleForm n)
  have hL1 := congrArg (SmoothForm.mpullback (slCotangentRestrictMap n)
    (contMDiff_slCotangentRestrictMap n))
    (TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ (I := SLModel n) (M := SLGroup n))
  have hL :
      SmoothForm.mpullback (slCotangentRestrictMap n) (contMDiff_slCotangentRestrictMap n)
          (CotangentBundle.symplecticForm (SLModel n) (SLGroup n)) =
        -mextDerivₗ (SLAmbModel n) 1
          (SmoothForm.mpullback (slCotangentRestrictMap n) (contMDiff_slCotangentRestrictMap n)
            (CotangentBundle.liouvilleForm (SLModel n) (SLGroup n))) :=
    hL1.trans ((map_neg _ _).trans (congrArg Neg.neg hnatL.symm))
  have hR1 := congrArg (SmoothForm.mpullback (slCotangentAmbientMap n)
    (contMDiff_slCotangentAmbientMap_self n)) (neg_mextDerivₗ_ambientLiouvilleForm n)
  have hR :
      SmoothForm.mpullback (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n)
          (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth =
        -mextDerivₗ (SLAmbModel n) 1
          (SmoothForm.mpullback (slCotangentAmbientMap n) (contMDiff_slCotangentAmbientMap_self n)
            (ambientLiouvilleForm n)) :=
    hR1.symm.trans ((map_neg _ _).trans (congrArg Neg.neg hnatR.symm))
  exact hL.trans ((congrArg (fun φ ↦ -mextDerivₗ (SLAmbModel n) 1 φ)
    (mpullback_liouvilleForm_slCotangentRestrictMap n)).trans hR.symm)

end SubmersionAndPullback

/-! ## 2. Hamiltonian vector field bridge, `IsMIntegralCurve` lift, and converse horizontality -/

section HamiltonianLift

private lemma mfderiv_slCotangentAmbientMap_eq_hamiltonianVectorField {n : ℕ}
    {F : Mat n → Mat n → ℝ}
    (hF : Differentiable ℝ (fun p : Mat n × Mat n ↦ F p.1 p.2))
    (V : SLGroup n → Mat n → sl (Fin n) ℝ)
    (hV : ∀ (A : SLGroup n) (Λ : Mat n),
      Matrix.of (partialMatLambda F A.1 Λ) = A.1 * (V A Λ : Mat n))
    (A : SLGroup n) (α : DualMat n) :
    let Λ := (matrixDualEquiv n).symm α
    let u : TangentSpace (SLAmbModel n) (A, α) :=
      (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (V A Λ)) A,
        matrixDualCLM n (-Matrix.of (partialMatA F A.1 Λ)))
    mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u =
      (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth.hamiltonianVectorField
        (fun q ↦ F q.1 ((matrixDualEquiv n).symm q.2)) (slCotangentAmbientMap n (A, α)) := by
  intro Λ u
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth,
    hamiltonianVectorField_strongDualCotangent_matrix hF (slCotangentAmbientMap n (A, α))]
  have hcomp_1 :
      (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u).1 =
        NormedSpace.fromTangentSpace (A : Mat n)
          (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A u.1) := by
    have hj_fst :
        (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u).1 =
          mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n) (Prod.fst ∘ slCotangentAmbientMap n) (A, α) u := by
      have hpr := mfderiv_comp_apply (A, α)
        ((ContinuousLinearMap.fst ℝ (Mat n) (DualMat n)).differentiableAt.mdifferentiableAt)
        ((contMDiff_slCotangentAmbientMap_self n (A, α)).mdifferentiableAt (by simp)) u
      have hdrv : mfderiv 𝓘(ℝ, Mat n × DualMat n) 𝓘(ℝ, Mat n)
          (ContinuousLinearMap.fst ℝ (Mat n) (DualMat n)) (slCotangentAmbientMap n (A, α)) =
          ContinuousLinearMap.fst ℝ (Mat n) (DualMat n) := by
        rw [mfderiv_eq_fderiv]
        exact (ContinuousLinearMap.fst ℝ (Mat n) (DualMat n)).hasFDerivAt.fderiv
      rw [hdrv] at hpr; exact hpr.symm
    have hSL_fst :
        mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n)
            ((fun B : SLGroup n ↦ (B : Mat n)) ∘ Prod.fst) (A, α) u =
          mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A u.1 := by
      have h1 := mfderiv_comp_apply (A, α)
        ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞) A).mdifferentiableAt (by simp))
        ((contMDiff_fst (I := SLModel n) (J := 𝓘(ℝ, DualMat n)) (n := ∞) (A, α)).mdifferentiableAt
          (by simp)) u
      rw [mfderiv_fst] at h1; exact h1
    rw [hj_fst, show (Prod.fst ∘ slCotangentAmbientMap n : SLGroup n × DualMat n → Mat n) =
      (fun B : SLGroup n ↦ (B : Mat n)) ∘ Prod.fst from rfl, hSL_fst]
    rfl
  have hcomp_2 :
      (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u).2 =
        u.2 := by
    have hsnd := mfderiv_comp_apply (A, α)
      ((ContinuousLinearMap.snd ℝ (Mat n) (DualMat n)).differentiableAt.mdifferentiableAt)
      ((contMDiff_slCotangentAmbientMap_self n (A, α)).mdifferentiableAt (by simp)) u
    have hdrv : mfderiv 𝓘(ℝ, Mat n × DualMat n) 𝓘(ℝ, DualMat n)
        (ContinuousLinearMap.snd ℝ (Mat n) (DualMat n)) (slCotangentAmbientMap n (A, α)) =
        ContinuousLinearMap.snd ℝ (Mat n) (DualMat n) := by
      rw [mfderiv_eq_fderiv]
      exact (ContinuousLinearMap.snd ℝ (Mat n) (DualMat n)).hasFDerivAt.fderiv
    rw [hdrv] at hsnd
    have hpr_snd :
        (⇑(ContinuousLinearMap.snd ℝ (Mat n) (DualMat n)) ∘ slCotangentAmbientMap n :
          SLGroup n × DualMat n → DualMat n) = Prod.snd := rfl
    rw [hpr_snd, mfderiv_snd] at hsnd
    exact hsnd.symm
  refine Prod.ext ?_ ?_
  · rw [hcomp_1]
    change NormedSpace.fromTangentSpace (A : Mat n)
        (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun B : SLGroup n ↦ (B : Mat n)) A
          (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (V A Λ)) A)) =
      Matrix.of (partialMatLambda F A.1 Λ)
    rw [coe_mfderiv_subtypeVal_mulInvariantVectorField, LieEquiv.apply_symm_apply, hV A Λ]
  · exact hcomp_2

private lemma mfderiv_slCotangentRestrictMap_eq_hamiltonianVectorField {n : ℕ}
    {F : Mat n → Mat n → ℝ}
    (hF : Differentiable ℝ (fun p : Mat n × Mat n ↦ F p.1 p.2))
    {ℋ : CotangentBundle (SLModel n) (SLGroup n) → ℝ}
    (hℋ_diff : MDifferentiable (SLCotModel n) 𝓘(ℝ) ℋ)
    (hℋ_eq : ∀ (A : SLGroup n) (Λ : Mat n), ℋ (slCotangentRestrict n A Λ) = F A.1 Λ)
    (V : SLGroup n → Mat n → sl (Fin n) ℝ)
    (hV : ∀ (A : SLGroup n) (Λ : Mat n),
      Matrix.of (partialMatLambda F A.1 Λ) = A.1 * (V A Λ : Mat n))
    (A : SLGroup n) (α : DualMat n) :
    let Λ := (matrixDualEquiv n).symm α
    let u : TangentSpace (SLAmbModel n) (A, α) :=
      (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (V A Λ)) A,
        matrixDualCLM n (-Matrix.of (partialMatA F A.1 Λ)))
    mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) u =
      (CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField ℋ
        (slCotangentRestrictMap n (A, α)) := by
  intro Λ u
  let F_amb : Mat n × DualMat n → ℝ := fun q ↦ F q.1 ((matrixDualEquiv n).symm q.2)
  have hF_amb : Differentiable ℝ F_amb :=
    hF.comp (differentiable_fst.prodMk
      ((matrixDualEquiv n).symm.differentiable.comp differentiable_snd))
  have hXamb :
      mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u =
        (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth.hamiltonianVectorField
          F_amb (slCotangentAmbientMap n (A, α)) :=
    mfderiv_slCotangentAmbientMap_eq_hamiltonianVectorField hF V hV A α
  have hcomp_eq : ℋ ∘ slCotangentRestrictMap n = F_amb ∘ slCotangentAmbientMap n := by
    funext p
    change ℋ (slCotangentRestrict n p.1 ((matrixDualEquiv n).symm p.2)) =
      F p.1.1 ((matrixDualEquiv n).symm p.2)
    exact hℋ_eq p.1 ((matrixDualEquiv n).symm p.2)
  have hsymp :=
    TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := SLModel n) (M := SLGroup n)
  have hsymp_amb := TauCeti.SymplecticForm.isSymplectic_constSmooth
    (TauCeti.strongDualCotangentSymplecticForm (V := Mat n))
  refine ((hsymp.isNondegenerate.isInvertible_flat (slCotangentRestrictMap n (A, α))).injective
    (ContinuousLinearMap.ext fun w ↦ ?_)).symm
  obtain ⟨w₀, rfl⟩ := surjective_mfderiv_slCotangentRestrictMap n (A, α) w
  have hpb := congrArg (fun σ ↦ SmoothBundleForm.eval₂ σ (A, α) u w₀)
    (mpullback_symplecticForm_slCotangentRestrictMap n)
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback] at hpb
  have heval_amb :
      SmoothBundleForm.eval₂
          (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth
          (slCotangentAmbientMap n (A, α))
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u)
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) w₀) =
        mvfderiv 𝓘(ℝ, Mat n × DualMat n) F_amb (slCotangentAmbientMap n (A, α))
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) w₀) := by
    rw [hXamb]
    exact hsymp_amb.isNondegenerate.eval₂_hamiltonianVectorField F_amb
      (slCotangentAmbientMap n (A, α)) _
  have hdiff_comp :
      mvfderiv 𝓘(ℝ, Mat n × DualMat n) F_amb (slCotangentAmbientMap n (A, α))
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) w₀) =
        mvfderiv (SLCotModel n) ℋ (slCotangentRestrictMap n (A, α))
          (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) w₀) := by
    have hL := mvfderiv_comp_apply (A, α) ((hF_amb _).mdifferentiableAt)
      ((contMDiff_slCotangentAmbientMap_self n (A, α)).mdifferentiableAt (by simp)) w₀
    have hR := mvfderiv_comp_apply (A, α) (hℋ_diff (slCotangentRestrictMap n (A, α)))
      ((contMDiff_slCotangentRestrictMap n (A, α)).mdifferentiableAt (by simp)) w₀
    exact hL.symm.trans ((congrArg (fun g ↦ mvfderiv (SLAmbModel n) g (A, α) w₀)
      hcomp_eq.symm).trans hR)
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply]
  calc
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm (SLModel n) (SLGroup n))
        (slCotangentRestrictMap n (A, α))
        ((CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField ℋ
          (slCotangentRestrictMap n (A, α)))
        (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) w₀)
      = mvfderiv (SLCotModel n) ℋ (slCotangentRestrictMap n (A, α))
          (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) w₀) :=
        hsymp.isNondegenerate.eval₂_hamiltonianVectorField ℋ (slCotangentRestrictMap n (A, α)) _
    _ = mvfderiv 𝓘(ℝ, Mat n × DualMat n) F_amb (slCotangentAmbientMap n (A, α))
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) w₀) :=
        hdiff_comp.symm
    _ = SmoothBundleForm.eval₂
          (TauCeti.strongDualCotangentSymplecticForm (V := Mat n)).constSmooth
          (slCotangentAmbientMap n (A, α))
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) u)
          (mfderiv (SLAmbModel n) 𝓘(ℝ, Mat n × DualMat n) (slCotangentAmbientMap n) (A, α) w₀) :=
        heval_amb.symm
    _ = SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm (SLModel n) (SLGroup n))
          (slCotangentRestrictMap n (A, α))
          (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) u)
          (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) w₀) :=
        hpb.symm

private lemma slCotangentRestrictMap_hamVelocity {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) (A : SLGroup n) (α : DualMat n) :
    let Λ := (matrixDualEquiv n).symm α
    let u : TangentSpace (SLAmbModel n) (A, α) :=
      (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I A.1 Λ)) A,
        matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) A.1 Λ)))
    mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) u =
      (CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField
        (slMetricHamiltonian n hn I) (slCotangentRestrictMap n (A, α)) :=
  mfderiv_slCotangentRestrictMap_eq_hamiltonianVectorField
    (differentiable_coordHamiltonian n I)
    ((contMDiff_slMetricHamiltonian hn I).mdifferentiable (by simp))
    (slMetricHamiltonian_slCotangentRestrict n hn I)
    (fun A Λ ↦ hamVelocity n hn I A.1 Λ)
    (fun A Λ ↦ partialMatLambda_coordHamiltonian_eq_mul hn I A.1 Λ) A α

/-- At every point `z : T^* SL(n, ℝ)`, the base projection `dπ(X_{ℋ_I}(z))` of the Hamiltonian
vector field of `slMetricHamiltonian n hn I` lies in `slDistribution n hn I z.proj`. -/
theorem mfderiv_proj_hamiltonianVectorField_slMetricHamiltonian_mem {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    mfderiv (𝓘(ℝ, Model (Fin n) ℝ).prod 𝓘(ℝ, Model (Fin n) ℝ →L[ℝ] ℝ)) 𝓘(ℝ, Model (Fin n) ℝ)
        (Bundle.TotalSpace.proj) z
        ((CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ)
            (SpecialLinearGroup (Fin n) ℝ)).hamiltonianVectorField
          (slMetricHamiltonian n hn I) z) ∈
      slDistribution n hn I z.proj := by
  obtain ⟨⟨A, α⟩, hz⟩ := surjective_slCotangentRestrictMap n z
  rw [← hz]
  let Λ := (matrixDualEquiv n).symm α
  let V : sl (Fin n) ℝ := hamVelocity n hn I A.1 Λ
  let u : TangentSpace (SLAmbModel n) (A, α) :=
    (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm V) A,
      matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) A.1 Λ)))
  have hu := slCotangentRestrictMap_hamVelocity hn I A α
  rw [← hu]
  have hprojDiff : MDifferentiableAt (SLCotModel n) (SLModel n)
      (π (Model (Fin n) ℝ →L[ℝ] ℝ) (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ))
      (slCotangentRestrictMap n (A, α)) :=
    (Bundle.contMDiff_proj (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ)
      (slCotangentRestrictMap n (A, α))).mdifferentiableAt one_ne_zero
  have hqDiff : MDifferentiableAt (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) :=
    (contMDiff_slCotangentRestrictMap n (A, α)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (A, α) hprojDiff hqDiff u
  have hπq : (π (Model (Fin n) ℝ →L[ℝ] ℝ)
      (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ)) ∘
      slCotangentRestrictMap n = Prod.fst :=
    funext fun q ↦ slCotangentRestrict_proj n q.1 ((matrixDualEquiv n).symm q.2)
  change mfderiv (SLCotModel n) (SLModel n)
      (π (Model (Fin n) ℝ →L[ℝ] ℝ) (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ))
      (slCotangentRestrictMap n (A, α))
      (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (A, α) u) ∈
    slDistribution n hn I (slCotangentRestrictMap n (A, α)).proj
  rw [← hcomp, hπq, mfderiv_fst, slCotangentRestrictMap_apply, slCotangentRestrict_proj]
  rw [slDistribution_def, TauCeti.mem_mulInvariantDistribution]
  exact ⟨(groupLieAlgebraEquivSl n).symm V,
    (mem_slDistributionSubspace_iff hn I _).mpr
      (by simpa using hamVelocity_mem_subspaceCI hn I A.1 Λ), rfl⟩

/-- **Intrinsic Hamiltonian lift on `T^* SL(n, ℝ)`**: every coordinate solution `(a, Λ)` of
`coordHamiltonianSystem n I a Λ A₀.1 Λ₀` starting at `A₀ ∈ SL(n, ℝ)` lifts to an
`IsMIntegralCurve` of the Hamiltonian vector field of `slMetricHamiltonian n hn I` on
`T^* SL(n, ℝ)` with respect to `CotangentBundle.symplecticForm`. -/
theorem isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) {a Λ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : SpecialLinearGroup (Fin n) ℝ} {Λ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsys : coordHamiltonianSystem n I a Λ A₀.1 Λ₀) :
    IsMIntegralCurve (fun t ↦ slCotangentRestrict n (slLiftCurve hn I hsys t) (Λ t))
      ((CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ)
        (SpecialLinearGroup (Fin n) ℝ)).hamiltonianVectorField (slMetricHamiltonian n hn I)) := by
  let γSL := slLiftCurve hn I hsys
  let γAmb : ℝ → SLGroup n × DualMat n := fun t ↦ (γSL t, matrixDualCLM n (Λ t))
  have hγSL_hor := isHorizontalCurve_of_coordHamiltonianSystem hn I hsys
  have hγSL_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (SLModel n) γSL t := fun t ↦
    (hγSL_hor.1 t).mdifferentiableAt (by simp)
  rcases (coordHamiltonianSystem_iff n I a Λ A₀.1 Λ₀).mp hsys with ⟨ha_drv, hΛ_drv, _, _⟩
  have hγSL_vel : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1 =
        mulInvariantVectorField
          ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t) := by
    intro t
    apply (isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).1.mfderiv_injective (by simp) (γSL t)
    apply (NormedSpace.fromTangentSpace ((γSL t : Mat n))).injective
    have hval_diff :=
      (contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞) (γSL t)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply t hval_diff (hγSL_diff t) (1 : ℝ)
    have hcomp_a : (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Mat n)) ∘ γSL = a :=
      funext fun s ↦ slLiftCurve_coe hn I hsys s
    have hlhs : NormedSpace.fromTangentSpace (γSL t : Mat n)
        (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun A : SLGroup n ↦ (A : Mat n)) (γSL t)
          (mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1)) =
        a t * (hamVelocity n hn I (a t) (Λ t) : Mat n) := by
      have h1 : mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun A : SLGroup n ↦ (A : Mat n)) (γSL t)
          (mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Mat n) a t 1 := by
        rw [← hcomp_a]; exact hcomp.symm
      rw [h1, mfderiv_eq_fderiv]
      have had : HasDerivAt a (a t * (hamVelocity n hn I (a t) (Λ t) : Mat n)) t := by
        rw [← partialMatLambda_coordHamiltonian_eq_mul hn I (a t) (Λ t)]
        exact hasDerivAt_of_entries (ha_drv t)
      change fderiv ℝ a t 1 = _; rw [had.hasFDerivAt.fderiv]; simp
    have hrhs : NormedSpace.fromTangentSpace (γSL t : Mat n)
        (mfderiv (SLModel n) 𝓘(ℝ, Mat n) (fun A : SLGroup n ↦ (A : Mat n)) (γSL t)
          (mulInvariantVectorField
            ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t))) =
        a t * (hamVelocity n hn I (a t) (Λ t) : Mat n) := by
      rw [coe_mfderiv_subtypeVal_mulInvariantVectorField, LieEquiv.apply_symm_apply,
        slLiftCurve_coe]
    exact hlhs.trans hrhs.symm
  have hΛ_clm : ∀ t : ℝ,
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, DualMat n) (fun s ↦ matrixDualCLM n (Λ s)) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))))) := by
    intro t
    have hΛ_mat : HasDerivAt Λ (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))) t :=
      hasDerivAt_of_entries fun i j ↦ hΛ_drv t i j
    have hclm := ((matrixDualCLM n).hasFDerivAt (x := Λ t)).comp_hasDerivAt t hΛ_mat
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, DualMat n) (fun s ↦ matrixDualCLM n (Λ s)) t
        (ContinuousLinearMap.toSpanSingleton ℝ
          (matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hclm.hasFDerivAt
    exact hmf.congr_mfderiv (ContinuousLinearMap.ext_ring rfl)
  have hγAmb : ∀ t : ℝ,
      HasMFDerivAt 𝓘(ℝ, ℝ) (SLAmbModel n) γAmb t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (mulInvariantVectorField
              ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t),
            matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))))) := by
    intro t
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (SLModel n) γSL t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (mulInvariantVectorField
            ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t))) := by
      have hm := (hγSL_diff t).hasMFDerivAt
      have heq : mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1) := by
        refine ContinuousLinearMap.ext_ring ?_
        change mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1 =
          (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (SLModel n) γSL t 1
        exact (one_smul ℝ _).symm
      rw [heq, hγSL_vel t] at hm; exact hm
    exact h1.prodMk (hΛ_clm t)
  intro t
  have hq : MDifferentiableAt (SLAmbModel n) (SLCotModel n)
      (slCotangentRestrictMap n) (γAmb t) :=
    (contMDiff_slCotangentRestrictMap n (γAmb t)).mdifferentiableAt (by simp)
  have hcomp := hq.hasMFDerivAt.comp t (hγAmb t)
  have hinv_eq : ∀ M : Mat n, (matrixDualEquiv n).symm (matrixDualCLM n M) = M := fun M ↦ by
    have hclm_eq : matrixDualCLM n M = matrixDualEquiv n M := by
      ext V; exact (matrixDualEquiv_apply n M V).symm
    rw [hclm_eq]; exact (matrixDualEquiv n).symm_apply_apply M
  have heq_curve : slCotangentRestrictMap n ∘ γAmb =
      fun s ↦ slCotangentRestrict n (γSL s) (Λ s) := by
    funext s
    rw [Function.comp_apply, slCotangentRestrictMap_apply, hinv_eq (Λ s)]
  have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) (SLCotModel n)
      (fun s ↦ slCotangentRestrict n (γSL s) (Λ s)) t
      ((mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (γAmb t)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (mulInvariantVectorField
              ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t),
            matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t)))))) := by
    rw [← heq_curve]; exact hcomp
  have heq_vf :
      (mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (γAmb t)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (mulInvariantVectorField
                ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t),
              matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField
            (slMetricHamiltonian n hn I) (slCotangentRestrict n (γSL t) (Λ t))) := by
    have hlift := slCotangentRestrictMap_hamVelocity hn I (γSL t) (matrixDualCLM n (Λ t))
    dsimp only at hlift
    rw [hinv_eq (Λ t), slLiftCurve_coe] at hlift
    have hqeq : slCotangentRestrictMap n (γAmb t) = slCotangentRestrict n (γSL t) (Λ t) :=
      congrFun heq_curve t
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv (SLAmbModel n) (SLCotModel n) (slCotangentRestrictMap n) (γAmb t)
        ((1 : ℝ) • (mulInvariantVectorField
            ((groupLieAlgebraEquivSl n).symm (hamVelocity n hn I (a t) (Λ t))) (γSL t),
          matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n I) (a t) (Λ t))))) =
      (1 : ℝ) • (CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField
        (slMetricHamiltonian n hn I) (slCotangentRestrict n (γSL t) (Λ t))
    simp only [one_smul]
    exact hlift.trans (by rw [hqeq])
  exact hcomp'.congr_mfderiv heq_vf
where
  hasDerivAt_of_entries {n : ℕ} {f : ℝ → Mat n} {f' : Mat n} {t : ℝ}
      (hf : ∀ i j : Fin n, HasDerivAt (fun s ↦ f s i j) (f' i j) t) : HasDerivAt f f' t := by
    have hsum : ∀ M : Mat n, M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) :=
      fun M ↦ by ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hf_fun : f = fun s ↦ ∑ i : Fin n, ∑ j : Fin n, f s i j • Matrix.single i j (1 : ℝ) :=
      funext fun s ↦ hsum (f s)
    rw [hf_fun, hsum f']
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hf i j).smul_const (Matrix.single i j (1 : ℝ))

/-- **Converse horizontality on `T^* SL(n, ℝ)`**: for any global integral curve `γ` of the
Hamiltonian vector field of `slMetricHamiltonian n hn I` on `T^* SL(n, ℝ)`, its base projection
`t ↦ (γ t).proj` is a horizontal curve for `slDistribution n hn I`. -/
theorem isHorizontalCurve_proj_of_isMIntegralCurve_slMetricHamiltonian {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2)))
    {γ : ℝ → CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)}
    (hγ : IsMIntegralCurve γ
      ((CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ)
        (SpecialLinearGroup (Fin n) ℝ)).hamiltonianVectorField (slMetricHamiltonian n hn I))) :
    Manifold.IsHorizontalCurve 𝓘(ℝ, Model (Fin n) ℝ) (slDistribution n hn I)
      (fun t ↦ (γ t).proj) := by
  rw [Manifold.isHorizontalCurve_iff]; intro t
  have hprojDiff : MDifferentiableAt (SLCotModel n) (SLModel n)
      (π (Model (Fin n) ℝ →L[ℝ] ℝ) (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ))
      (γ t) :=
    (Bundle.contMDiff_proj (fun x : SLGroup n ↦ TangentSpace (SLModel n) x →L[ℝ] ℝ)
      (γ t)).mdifferentiableAt one_ne_zero
  have hcomp := hprojDiff.hasMFDerivAt.comp t (hγ t)
  have hdrv : mfderiv 𝓘(ℝ, ℝ) (SLModel n) (fun s ↦ (γ s).proj) t 1 =
      mfderiv (SLCotModel n) (SLModel n) Bundle.TotalSpace.proj (γ t)
        ((CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField
          (slMetricHamiltonian n hn I) (γ t)) := by
    have hm := hcomp.mfderiv
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ]
        TangentSpace (SLModel n) (γ t).proj ↦ L (1 : ℝ)) hm
    refine h1.trans ?_
    change mfderiv (SLCotModel n) (SLModel n) Bundle.TotalSpace.proj (γ t)
        ((1 : ℝ) • (CotangentBundle.symplecticForm (SLModel n) (SLGroup n)).hamiltonianVectorField
          (slMetricHamiltonian n hn I) (γ t)) = _
    rw [one_smul]
  rw [hdrv]
  exact mfderiv_proj_hamiltonianVectorField_slMetricHamiltonian_mem hn I (γ t)

end HamiltonianLift

/-! ## 3. Intrinsic Poisson commutativity (`\eqref{eq:Hamcomm}`, Theorem 4.3 on `T^* SL(n, ℝ)`) -/

section IntrinsicPoissonCommutativity

/-- **Intrinsic Theorem 4.3 on `T^* SL(n, ℝ)`**:
`{slMetricHamiltonian n hn ∅, slMetricHamiltonianZ n hn I} = 0` with respect to
`CotangentBundle.symplecticForm` at every point `z : T^* SL(n, ℝ)`. -/
theorem poissonBracket_slMetricHamiltonian_empty_Z_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    (CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ)
        (SpecialLinearGroup (Fin n) ℝ)).poissonBracket
      (slMetricHamiltonian n hn ∅) (slMetricHamiltonianZ n hn I) z = 0 := by
  obtain ⟨⟨A, α⟩, rfl⟩ := surjective_slCotangentRestrictMap n z
  let Λ := (matrixDualEquiv n).symm α
  let u₁ : TangentSpace (SLAmbModel n) (A, α) :=
    (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (hamVelocityEmpty n A.1 Λ)) A,
      matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonian n ∅) A.1 Λ)))
  let u₂ : TangentSpace (SLAmbModel n) (A, α) :=
    (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (hamVelocityZ n hn I A.1 Λ)) A,
      matrixDualCLM n (-Matrix.of (partialMatA (coordHamiltonianZ n I) A.1 Λ)))
  have hq₁ := mfderiv_slCotangentRestrictMap_eq_hamiltonianVectorField
    (differentiable_coordHamiltonian n ∅)
    ((contMDiff_slMetricHamiltonian hn ∅).mdifferentiable (by simp))
    (slMetricHamiltonian_slCotangentRestrict n hn ∅)
    (fun B M ↦ hamVelocityEmpty n B.1 M)
    (fun B M ↦ partialMatLambda_coordHamiltonian_empty_eq_mul n B.1 M) A α
  have hq₂ := mfderiv_slCotangentRestrictMap_eq_hamiltonianVectorField
    (differentiable_coordHamiltonianZ n I)
    ((contMDiff_slMetricHamiltonianZ hn I).mdifferentiable (by simp))
    (slMetricHamiltonianZ_slCotangentRestrict n hn I)
    (fun B M ↦ hamVelocityZ n hn I B.1 M)
    (fun B M ↦ partialMatLambda_coordHamiltonianZ_eq_mul hn I B.1 M) A α
  have hj₁ := mfderiv_slCotangentAmbientMap_eq_hamiltonianVectorField
    (differentiable_coordHamiltonian n ∅)
    (fun B M ↦ hamVelocityEmpty n B.1 M)
    (fun B M ↦ partialMatLambda_coordHamiltonian_empty_eq_mul n B.1 M) A α
  have hj₂ := mfderiv_slCotangentAmbientMap_eq_hamiltonianVectorField
    (differentiable_coordHamiltonianZ n I)
    (fun B M ↦ hamVelocityZ n hn I B.1 M)
    (fun B M ↦ partialMatLambda_coordHamiltonianZ_eq_mul hn I B.1 M) A α
  have hpb := congrArg (fun σ ↦ SmoothBundleForm.eval₂ σ (A, α) u₁ u₂)
    (mpullback_symplecticForm_slCotangentRestrictMap n)
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback] at hpb
  rw [SmoothTwoForm.poissonBracket_def, ← hq₁, ← hq₂, hpb, hj₁, hj₂,
    ← SmoothTwoForm.poissonBracket_def, TauCeti.SymplecticForm.poissonBracket_constSmooth]
  exact poissonBracket_strongDualCotangent_coordHamiltonian_empty_coordHamiltonianZ n I
    (slCotangentAmbientMap n (A, α))

/-- **Intrinsic corollary on `T^* SL(n, ℝ)`**:
`{slMetricHamiltonian n hn ∅, slMetricHamiltonian n hn I} = 0` at every `z : T^* SL(n, ℝ)`. -/
theorem poissonBracket_slMetricHamiltonian_empty_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2)))
    (z : CotangentBundle 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    (CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin n) ℝ)
        (SpecialLinearGroup (Fin n) ℝ)).poissonBracket
      (slMetricHamiltonian n hn ∅) (slMetricHamiltonian n hn I) z = 0 := by
  have hsum : slMetricHamiltonian n hn I =
      slMetricHamiltonian n hn ∅ + slMetricHamiltonianZ n hn I := by
    funext w; rw [Pi.add_apply, slMetricHamiltonianZ_apply]; ring
  rw [hsum, SmoothTwoForm.poissonBracket_add_right
    ((contMDiff_slMetricHamiltonian hn ∅ z).mdifferentiableAt (by simp))
    ((contMDiff_slMetricHamiltonianZ hn I z).mdifferentiableAt (by simp)),
    SmoothTwoForm.poissonBracket_self, zero_add]
  exact poissonBracket_slMetricHamiltonian_empty_Z_eq_zero hn I z

end IntrinsicPoissonCommutativity

/-! ## 4. Intrinsic `T^* SL(2, ℝ)` Hamiltonian lifts -/

section SL2Lifts

/-- Intrinsic cotangent lift of the hyperbolic family `sl2HyperbolicCurve C`:
it is a global `IsMIntegralCurve` of `slMetricHamiltonian 2 (by decide) ∅` on `T^* SL(2, ℝ)`. -/
theorem isMIntegralCurve_sl2HyperbolicCurve (C₁ C : ℝ) :
    let a := fun t ↦ (sl2HyperbolicCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    let Λ := fun t ↦ sl2ReconstructMomenta C₁ C C C₁ (a t)
    IsMIntegralCurve (fun t ↦ slCotangentRestrict 2 (sl2HyperbolicCurve C t) (Λ t))
      ((CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin 2) ℝ)
        (SpecialLinearGroup (Fin 2) ℝ)).hamiltonianVectorField
        (slMetricHamiltonian 2 (by decide) ∅)) := by
  intro a Λ
  have hsys := (sl2HyperbolicCurve_hamiltonian C₁ C).2
  have hcurve := isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem
    (n := 2) (by decide) ∅ hsys
  have hcongr : (fun t ↦ slCotangentRestrict 2 (slLiftCurve (by decide) ∅ hsys t) (Λ t)) =
      fun t ↦ slCotangentRestrict 2 (sl2HyperbolicCurve C t) (Λ t) := by
    funext t; congr 1; apply Subtype.ext; exact slLiftCurve_coe (by decide) ∅ hsys t
  rwa [← hcongr]

/-- Intrinsic cotangent lift of the trigonometric family `sl2TrigCurve C`:
it is a global `IsMIntegralCurve` of `slMetricHamiltonian 2 (by decide) ∅` on `T^* SL(2, ℝ)`. -/
theorem isMIntegralCurve_sl2TrigCurve (C₁ C : ℝ) :
    let a := fun t ↦ (sl2TrigCurve C t : Matrix (Fin 2) (Fin 2) ℝ)
    let Λ := fun t ↦ sl2ReconstructMomenta C₁ C (-C) C₁ (a t)
    IsMIntegralCurve (fun t ↦ slCotangentRestrict 2 (sl2TrigCurve C t) (Λ t))
      ((CotangentBundle.symplecticForm 𝓘(ℝ, Model (Fin 2) ℝ)
        (SpecialLinearGroup (Fin 2) ℝ)).hamiltonianVectorField
        (slMetricHamiltonian 2 (by decide) ∅)) := by
  intro a Λ
  have hsys := (sl2TrigCurve_hamiltonian C₁ C).2
  have hcurve := isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem
    (n := 2) (by decide) ∅ hsys
  have hcongr : (fun t ↦ slCotangentRestrict 2 (slLiftCurve (by decide) ∅ hsys t) (Λ t)) =
      fun t ↦ slCotangentRestrict 2 (sl2TrigCurve C t) (Λ t) := by
    funext t; congr 1; apply Subtype.ext; exact slLiftCurve_coe (by decide) ∅ hsys t
  rwa [← hcongr]

end SL2Lifts

end Papers.arxiv_2410_15478
