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

public import Papers.arxiv_2408_04938.BianchiSpacetime
public import Papers.arxiv_2408_04938.InvariantFrame
public import Papers.arxiv_2408_04938.InvariantFrameExistence

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Separating the Metric (Section 3.3)

Formalization of Subsection 3.3 (*Separating the metric*) of Scholtens, Seri, Waalkens, and van
de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields and
constructing their metric* (`arXiv:2408.04938v4`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `SpatialKillingAlgebra.toPreKLA`: forgets the metric/Killing properties of a transitive
  `SpatialKillingAlgebra` to obtain a `PreKLA` on the spatial manifold `S`.
* `separatedCoeff`, `separatedCoeff_symm`, `contDiff_separatedCoeff`: time-only metric
  coefficients `g_{μν}(t) = g_{(t, x₀)}(X_μ(t, x₀), X_ν(t, x₀))` along a basepoint `x₀ : S`.
* `separated_form_of_invariantFrame`: conditional separated metric expansion given an explicit
  invariant frame `X` on a preconnected spatial manifold `S`.
* `separated_form_of_homogeneous_metric`, `separated_form_of_homogeneous_metric_at`,
  `exists_separated_form_of_homogeneous_metric`: Theorem 3.1 — on any
  boundaryless, simply connected spatially homogeneous spacetime `ℝ × S`, global existence of an
  invariant frame and dual coframe `{dt, e¹, e², e³}` decomposing `g` as
  `g = g_{μν}(t) e^μ e^ν` with smooth symmetric time-only coefficients `g_{μν}(t)`.
* `bianchiIMetric_separated_form_witness`: non-vacuity witness instantiating
  `exists_separated_form_of_homogeneous_metric` on `bianchiIMetric`.
* `separatedCoeff_spacetimeMetric`, `separatedCoeff_zero_zero_ne_zero_of_synchronous`,
  `separatedCoeff_spatialBlock_det_isUnit_of_synchronous`,
  `homogeneous_synchronous_eq_spacetimeMetric`, `homogeneous_spatialSlice_eq_constSpatialBilin`,
  `homogeneous_spatialSlice_eq_spatialMetric`: compatibility with synchronous metrics
  `spacetimeMetric` and invariant spatial slice metrics `spatialMetric`.

## Source correspondence

* `corollaries.tex`:
  * Section 3.3 (*Separating the metric*, lines `123-145`, Theorem 3.1 `\label{thm:separated}`):
    separated form of spatially homogeneous spacetime metrics `g = g_{μν}(t) e^μ e^ν`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

section ToPreKLA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
  {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
    (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}

/-- Canonical `PreKLA` on the spatial manifold `S` induced by a `SpatialKillingAlgebra`. -/
def SpatialKillingAlgebra.toPreKLA (A : SpatialKillingAlgebra g cov) : PreKLA I S where
  ξ := A.ξ
  frameAt := A.spatialFrame
  frameAt_apply := A.spatialFrame_apply
  structConst := A.structureConstants
  bracket_eq a b x := by
    rw [A.lie_bracket a b]
    simp only [Finset.sum_apply, Pi.smul_apply]

@[simp, grind =] theorem SpatialKillingAlgebra.toPreKLA_ξ (A : SpatialKillingAlgebra g cov)
    (a : Fin 3) : A.toPreKLA.ξ a = A.ξ a := by rfl

@[simp, grind =] theorem SpatialKillingAlgebra.toPreKLA_structConst
    (A : SpatialKillingAlgebra g cov) :
    A.toPreKLA.structConst = A.structureConstants := by rfl

end ToPreKLA

section SeparatedForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private lemma contMDiff_metric_pair
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (U V : Cₛ^∞⟮𝓘(ℝ, ℝ).prod I; ℝ × E,
      (TangentSpace (𝓘(ℝ, ℝ).prod I) : ℝ × S → Type _)⟯) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p ↦ g p (U p) (V p)) := by
  let J := 𝓘(ℝ, ℝ).prod I
  let _ : IsManifold J (∞ + 1) (ℝ × S) := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ (ℝ × E) (TangentSpace J : ℝ × S → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  intro p
  exact (Bundle.contMDiffAt_totalSpace_iff (IB := J) (F := ℝ) (E := Bundle.Trivial (ℝ × S) ℝ)).mp
    (ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : ℝ × S ↦ ℝ)
      (g.contMDiff p) (U.contMDiff p) (V.contMDiff p)) |>.2

/-- Time-only metric coefficients `g_{μν}(t) = g_{(t, x₀)}(X_μ(t, x₀), X_ν(t, x₀))` evaluated at
a chosen basepoint `x₀ : S`. -/
def separatedCoeff (P : PreKLA I S)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (X : InvariantFrame P) (x₀ : S) (μ ν : Fin 4) (t : ℝ) : ℝ :=
  g (t, x₀) (spacetimeFrame X μ (t, x₀)) (spacetimeFrame X ν (t, x₀))

theorem separatedCoeff_def (P : PreKLA I S)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (X : InvariantFrame P) (x₀ : S) (μ ν : Fin 4) (t : ℝ) :
    separatedCoeff P g X x₀ μ ν t =
      g (t, x₀) (spacetimeFrame X μ (t, x₀)) (spacetimeFrame X ν (t, x₀)) := by rfl

@[simp, grind =] theorem separatedCoeff_apply (P : PreKLA I S)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (X : InvariantFrame P) (x₀ : S) (μ ν : Fin 4) (t : ℝ) :
    separatedCoeff P g X x₀ μ ν t =
      g (t, x₀) (spacetimeFrame X μ (t, x₀)) (spacetimeFrame X ν (t, x₀)) := by rfl

theorem separatedCoeff_symm (P : PreKLA I S)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (X : InvariantFrame P) (x₀ : S) (μ ν : Fin 4) (t : ℝ) :
    separatedCoeff P g X x₀ μ ν t = separatedCoeff P g X x₀ ν μ t :=
  (g.symm (t, x₀)).eq _ _

theorem contDiff_separatedCoeff (P : PreKLA I S)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × S))
    (X : InvariantFrame P) (x₀ : S) (μ ν : Fin 4) :
    ContDiff ℝ ∞ (separatedCoeff P g X x₀ μ ν) := by
  have hcd := (contMDiff_metric_pair g (spacetimeFrame X μ) (spacetimeFrame X ν)).comp
    (contMDiff_id.prodMk (contMDiff_const (c := x₀)))
  exact contMDiff_iff_contDiff.1 hcd

private lemma eq_sum_spacetimeCoframe {P : PreKLA I S} {X : InvariantFrame P}
    (D : DualFrame P X) (p : ℝ × S) (w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    w = ∑ μ : Fin 4, (spacetimeCoframe D μ).1 p ![w] • spacetimeFrame X μ p := by
  rw [Fin.sum_univ_succ]
  let f0 : ℝ × TangentSpace I p.2 := spacetimeFrame X 0 p
  let fi : Fin 3 → ℝ × TangentSpace I p.2 := fun i ↦ spacetimeFrame X i.succ p
  have hf0 : f0 = ((1 : ℝ), (0 : TangentSpace I p.2)) := spacetimeFrame_zero X p
  have hfi : ∀ i, fi i = ((0 : ℝ), X.X i p.2) := fun i ↦ spacetimeFrame_succ X i p
  let rhs : ℝ × TangentSpace I p.2 :=
    (spacetimeCoframe D 0).1 p ![w] • f0 +
      ∑ i : Fin 3, (spacetimeCoframe D i.succ).1 p ![w] • fi i
  change (w : ℝ × TangentSpace I p.2) = rhs
  refine Prod.ext ?_ ?_
  · simp [rhs, hf0, hfi, Fin.sum_univ_three]
  · simp only [rhs, hf0, hfi, Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
      zero_add, spacetimeCoframe_succ_apply]
    have hsum := D.eq_sum_apply_smul p.2 w.2
    rw [Fin.sum_univ_three] at hsum
    exact hsum.symm

private lemma mlieBracket_spatialLift_spacetimeFrame [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (A : SpatialKillingAlgebra g cov) (X : InvariantFrame A.toPreKLA)
    (a : Fin 3) (μ : Fin 4) (p : ℝ × S) :
    mlieBracket (𝓘(ℝ, ℝ).prod I) (spatialLift (A.ξ a)) (spacetimeFrame X μ) p = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) S :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) ℝ :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have h0R : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hξa : MDiffAt (T% (A.ξ a : Π y : S, TangentSpace I y)) p.2 :=
    (A.ξ a).contMDiff.mdifferentiableAt (by simp)
  have hξ_eq : spatialLift (A.ξ a) =
      prodVectorField (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (A.ξ a) := by
    funext q
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst (spatialLift_apply (A.ξ a) q.1 q.2)).trans
        (prodVectorField_fst (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (A.ξ a) q).symm
    · exact (congrArg Prod.snd (spatialLift_apply (A.ξ a) q.1 q.2)).trans
        (prodVectorField_snd (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (A.ξ a) q).symm
  rw [hξ_eq]
  induction μ using Fin.cases with
  | zero =>
    have h1R : MDiffAt (T% (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y))) p.1 :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    have hX0 : (spacetimeFrame X 0 : Π q : ℝ × S, TangentSpace (𝓘(ℝ, ℝ).prod I) q) =
        prodVectorField (fun _ : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) _))
          (0 : Π y : S, TangentSpace I y) := by
      funext q
      refine Prod.ext ?_ ?_
      · exact (congrArg Prod.fst (spacetimeFrame_zero X q)).trans
          (prodVectorField_fst (fun _ : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) _))
            (0 : Π y : S, TangentSpace I y) q).symm
      · exact (congrArg Prod.snd (spacetimeFrame_zero X q)).trans
          (prodVectorField_snd (fun _ : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) _))
            (0 : Π y : S, TangentSpace I y) q).symm
    rw [hX0, mlieBracket_swap_apply, mlieBracket_prodVectorField_horizontal_vertical h1R hξa,
      neg_zero]
  | succ i =>
    have hXi : (spacetimeFrame X i.succ : Π q : ℝ × S, TangentSpace (𝓘(ℝ, ℝ).prod I) q) =
        prodVectorField (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (X.X i) := by
      funext q
      refine Prod.ext ?_ ?_
      · exact (congrArg Prod.fst (spacetimeFrame_succ X i q)).trans
          (prodVectorField_fst (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (X.X i) q).symm
      · exact (congrArg Prod.snd (spacetimeFrame_succ X i q)).trans
          (prodVectorField_snd (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) (X.X i) q).symm
    rw [hXi, mlieBracket_prodVectorField h0R h0R hξa
      ((X.X i).contMDiff.mdifferentiableAt (by simp))]
    exact Prod.ext ((prodVectorField_fst _ _ p).trans (mlieBracket_const_model_space 0 0 p.1))
      ((prodVectorField_snd _ _ p).trans (X.commute a i p.2))

private lemma mvfderiv_metric_spacetimeFrame_spatialLift [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (X : InvariantFrame A.toPreKLA) (a : Fin 3) (μ ν : Fin 4) (p : ℝ × S) :
    mvfderiv (𝓘(ℝ, ℝ).prod I)
      (fun q ↦ g q (spacetimeFrame X μ q) (spacetimeFrame X ν q)) p
      (spatialLift (A.ξ a) p) = 0 := by
  have hkill := (g.isKillingField_iff_apply cov _).1 (A.isKilling a) p
    (spacetimeFrame X μ p) (spacetimeFrame X ν p)
  rw [← g.lieDerivMetric_apply, hcov.lieDerivMetric_eq_mvfderiv
    ((spatialLiftSection (A.ξ a)).contMDiff.mdifferentiableAt (by simp))
    ((spacetimeFrame X μ).contMDiff.mdifferentiableAt (by simp))
    ((spacetimeFrame X ν).contMDiff.mdifferentiableAt (by simp)),
    coe_spatialLiftSection] at hkill
  rw [mlieBracket_spatialLift_spacetimeFrame A X a μ p,
    mlieBracket_spatialLift_spacetimeFrame A X a ν p,
    show g p 0 (spacetimeFrame X ν p) = 0 by simp,
    show g p (spacetimeFrame X μ p) 0 = 0 by simp, sub_zero, sub_zero] at hkill
  exact hkill

private lemma mfderiv_metric_spacetimeFrame_slice_eq_zero [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (X : InvariantFrame A.toPreKLA) (μ ν : Fin 4) (t : ℝ) (x : S) :
    mfderiv I 𝓘(ℝ, ℝ)
      (fun y : S ↦ g (t, y) (spacetimeFrame X μ (t, y)) (spacetimeFrame X ν (t, y))) x = 0 := by
  let f : ℝ × S → ℝ := fun q ↦ g q (spacetimeFrame X μ q) (spacetimeFrame X ν q)
  have hf_mdiff : MDiffAt f (t, x) :=
    ((contMDiff_metric_pair g (spacetimeFrame X μ) (spacetimeFrame X ν)).mdifferentiable
      (by simp)) (t, x)
  have hmk : HasMFDerivAt I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) x
      ((0 : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    HasMFDerivAt.prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) t x) (hasMFDerivAt_id (I := I) x)
  have hker (a : Fin 3) :
      mfderiv I 𝓘(ℝ, ℝ) (f ∘ Prod.mk t) x (A.ξ a x) = 0 := by
    have hcomp : mfderiv I 𝓘(ℝ, ℝ) (f ∘ Prod.mk t) x (A.ξ a x) =
        mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f (t, x)
          (mfderiv I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) x (A.ξ a x)) :=
      mfderiv_comp_apply x hf_mdiff hmk.mdifferentiableAt (A.ξ a x)
    have hpair :
        mfderiv I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) x (A.ξ a x) = spatialLift (A.ξ a) (t, x) := by
      have hm := congrFun (congrArg DFunLike.coe hmk.mfderiv) (A.ξ a x)
      refine hm.trans ?_
      rw [spatialLift_apply]
      exact Prod.ext rfl rfl
    rw [hpair] at hcomp
    have hvan := mvfderiv_metric_spacetimeFrame_spatialLift hcov A X a μ ν (t, x)
    change mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f (t, x) (spatialLift (A.ξ a) (t, x)) = 0 at hvan
    exact hcomp.trans hvan
  have htop : ⊤ ≤ LinearMap.ker
      (mfderiv I 𝓘(ℝ, ℝ) (f ∘ Prod.mk t) x : TangentSpace I x →L[ℝ] ℝ).toLinearMap := by
    rw [← A.span_eq_top x, Submodule.span_le]
    rintro v ⟨a, rfl⟩
    exact hker a
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v ∈ LinearMap.ker
      (mfderiv I 𝓘(ℝ, ℝ) (f ∘ Prod.mk t) x : TangentSpace I x →L[ℝ] ℝ).toLinearMap :=
    htop Submodule.mem_top
  exact hv

private lemma metric_spacetimeFrame_eq_separatedCoeff [PreconnectedSpace S] [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (X : InvariantFrame A.toPreKLA) (x₀ : S) (μ ν : Fin 4) (t : ℝ) (x : S) :
    g (t, x) (spacetimeFrame X μ (t, x)) (spacetimeFrame X ν (t, x)) =
      separatedCoeff A.toPreKLA g X x₀ μ ν t := by
  let ft : S → ℝ := fun y ↦ g (t, y) (spacetimeFrame X μ (t, y)) (spacetimeFrame X ν (t, y))
  have hft_cd : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft :=
    (contMDiff_metric_pair g (spacetimeFrame X μ) (spacetimeFrame X ν)).comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id)
  exact (hft_cd.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (mfderiv_metric_spacetimeFrame_slice_eq_zero hcov A X μ ν t) x x₀

/-- **Conditional separated form given an explicit invariant frame**: on a preconnected
spatially homogeneous spacetime `(ℝ × S, g)` with spatial Killing algebra `A` and invariant frame
`X` (dual coframe `D := DualFrame.ofInvariantFrame A.toPreKLA X`), the metric coefficients
`g_{μν}(t) := separatedCoeff A.toPreKLA g X x₀ μ ν t` in `{∂_t, X_1, X_2, X_3}` depend only on
time `t`, are smooth (`C^∞`) and symmetric, and decompose `g` as `g = ∑ μ ν, g_{μν}(t) e^μ e^ν`.
-/
theorem separated_form_of_invariantFrame [PreconnectedSpace S] [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA) :
    let D := DualFrame.ofInvariantFrame A.toPreKLA X
    let g_coeff : Fin 4 → Fin 4 → ℝ → ℝ := separatedCoeff A.toPreKLA g X x₀
    (∀ μ ν : Fin 4, ContDiff ℝ ∞ (g_coeff μ ν)) ∧
    (∀ (μ ν : Fin 4) (t : ℝ), g_coeff μ ν t = g_coeff ν μ t) ∧
    (∀ (t : ℝ) (x : S) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x)),
      g (t, x) u v = ∑ μ : Fin 4, ∑ ν : Fin 4,
        g_coeff μ ν t *
          ((spacetimeCoframe D μ).1 (t, x) ![u] * (spacetimeCoframe D ν).1 (t, x) ![v])) := by
  let D := DualFrame.ofInvariantFrame A.toPreKLA X
  refine ⟨fun μ ν ↦ contDiff_separatedCoeff A.toPreKLA g X x₀ μ ν,
    fun μ ν t ↦ separatedCoeff_symm A.toPreKLA g X x₀ μ ν t, fun t x u v ↦ ?_⟩
  conv_lhs =>
    rw [eq_sum_spacetimeCoframe D (t, x) u, eq_sum_spacetimeCoframe D (t, x) v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [metric_spacetimeFrame_eq_separatedCoeff hcov A X x₀ μ ν t x]
  ring

private lemma spacetimeCoframe_linearIndependent_and_span {P : PreKLA I S} {X : InvariantFrame P}
    (D : DualFrame P X) (p : ℝ × S) :
    LinearIndependent ℝ (fun μ : Fin 4 ↦ (spacetimeCoframe D μ).1 p) ∧
      Submodule.span ℝ (Set.range fun μ : Fin 4 ↦ (spacetimeCoframe D μ).1 p) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have h0 := congrArg
      (fun α : TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin 1]→L[ℝ] Bundle.Trivial (ℝ × S) ℝ p ↦
        α ![spacetimeFrame X ν p]) hc
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, spacetimeCoframe_pair,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  · rw [Submodule.eq_top_iff']
    intro α
    have hα_eq : α = ∑ μ : Fin 4, (α ![spacetimeFrame X μ p]) • (spacetimeCoframe D μ).1 p := by
      let L : TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓘(ℝ, ℝ).prod I) p) ℝ
          (0 : Fin 1)).symm α
      have hL (w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) : α ![w] = L w := by
        simp [L, Matrix.vec_single_eq_const]
      ext v
      have hv : v = ![v 0] := by ext k; fin_cases k; rfl
      rw [hv, hL (v 0)]
      conv_lhs => rw [eq_sum_spacetimeCoframe D p (v 0), map_sum]
      simp only [map_smul, smul_eq_mul, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hL (spacetimeFrame X μ p), mul_comm]
    rw [hα_eq]
    exact Submodule.sum_mem _ fun μ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

/-- **Theorem 3.1 (Separating the metric, `corollaries.tex:123-145`)**:
on a boundaryless, simply connected spatially homogeneous spacetime `(ℝ × S, g)` with spatial
Killing algebra `A` and basepoint `x₀ : S`, there exist a global invariant frame `X` normalized by
`X.X i x₀ = A.ξ i x₀` and its dual coframe `D` such that the coefficients
`g_{μν}(t) := separatedCoeff A.toPreKLA g X x₀ μ ν t` depend only on time `t`, are smooth (`C^∞`)
and symmetric, and decompose `g` as `g = ∑ μ ν, g_{μν}(t) e^μ e^ν`. -/
theorem separated_form_of_homogeneous_metric
    [I.Boundaryless] [SimplyConnectedSpace S] [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov) (x₀ : S) :
    ∃ (X : InvariantFrame A.toPreKLA) (D : DualFrame A.toPreKLA X),
      (∀ i : Fin 3, X.X i x₀ = A.ξ i x₀) ∧
      let g_coeff : Fin 4 → Fin 4 → ℝ → ℝ := separatedCoeff A.toPreKLA g X x₀
      (∀ μ ν : Fin 4, ContDiff ℝ ∞ (g_coeff μ ν)) ∧
      (∀ (μ ν : Fin 4) (t : ℝ), g_coeff μ ν t = g_coeff ν μ t) ∧
      (∀ (t : ℝ) (x : S) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x)),
        g (t, x) u v = ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_coeff μ ν t *
            ((spacetimeCoframe D μ).1 (t, x) ![u] * (spacetimeCoframe D ν).1 (t, x) ![v])) := by
  obtain ⟨X, D, hX₀, -⟩ :=
    exists_invariantFrame_dualFrame_of_simplyConnectedSpace A.toPreKLA x₀
  have hD : D = DualFrame.ofInvariantFrame A.toPreKLA X :=
    DualFrame.unique D (DualFrame.ofInvariantFrame A.toPreKLA X)
  have hsep := separated_form_of_invariantFrame hcov A x₀ X
  refine ⟨X, D, hX₀, hsep.1, hsep.2.1, fun t x u v ↦ ?_⟩
  simpa only [hD] using hsep.2.2 t x u v

/-- Point-pair variant of `separated_form_of_homogeneous_metric` for `p : ℝ × S`. -/
theorem separated_form_of_homogeneous_metric_at
    [I.Boundaryless] [SimplyConnectedSpace S] [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov) (x₀ : S) :
    ∃ (X : InvariantFrame A.toPreKLA) (D : DualFrame A.toPreKLA X),
      (∀ i : Fin 3, X.X i x₀ = A.ξ i x₀) ∧
      let g_coeff : Fin 4 → Fin 4 → ℝ → ℝ := separatedCoeff A.toPreKLA g X x₀
      (∀ μ ν : Fin 4, ContDiff ℝ ∞ (g_coeff μ ν)) ∧
      (∀ (μ ν : Fin 4) (t : ℝ), g_coeff μ ν t = g_coeff ν μ t) ∧
      (∀ (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p),
        g p u v = ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_coeff μ ν p.1 *
            ((spacetimeCoframe D μ).1 p ![u] * (spacetimeCoframe D ν).1 p ![v])) := by
  obtain ⟨X, D, hX₀, hcd, hsymm, hexp⟩ := separated_form_of_homogeneous_metric hcov A x₀
  exact ⟨X, D, hX₀, hcd, hsymm, fun p u v ↦ hexp p.1 p.2 u v⟩

/-- **Theorem 3.1 (`\label{thm:separated}`, `corollaries.tex:125-130`)**:
on any boundaryless, simply connected spatially homogeneous spacetime `(ℝ × S, g)`, there exist a
smooth spacetime coframe `{e^μ}` (with `e^0 = dt` and `e^{i+1}` pulled back from spatial 1-forms
on `S`) and smooth symmetric time-dependent coefficients `g_{μν}(t)` such that
`g = ∑ μ ν, g_{μν}(t) e^μ e^ν`. -/
theorem exists_separated_form_of_homogeneous_metric
    [I.Boundaryless] [SimplyConnectedSpace S] [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (hHom : IsSpatiallyHomogeneous g cov) :
    ∃ (e : Fin 4 → SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × S) ℝ 1)
      (g_coeff : Fin 4 → Fin 4 → ℝ → ℝ),
      e 0 = SmoothForm.degreeOneEquiv.symm dtCovector ∧
      (∀ i : Fin 3, ∃ eS : SmoothForm I S ℝ 1,
        ∀ (p : ℝ × S) (u : TangentSpace (𝓘(ℝ, ℝ).prod I) p),
          (e i.succ).1 p ![u] = eS.1 p.2 ![u.2]) ∧
      (∀ p : ℝ × S,
        LinearIndependent ℝ (fun μ : Fin 4 ↦ (e μ).1 p) ∧
        Submodule.span ℝ (Set.range fun μ : Fin 4 ↦ (e μ).1 p) = ⊤) ∧
      (∀ μ ν : Fin 4, ContDiff ℝ ∞ (g_coeff μ ν)) ∧
      (∀ (μ ν : Fin 4) (t : ℝ), g_coeff μ ν t = g_coeff ν μ t) ∧
      (∀ (t : ℝ) (x : S) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x)),
        g (t, x) u v = ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_coeff μ ν t * ((e μ).1 (t, x) ![u] * (e ν).1 (t, x) ![v])) := by
  obtain ⟨A⟩ := (isSpatiallyHomogeneous_iff g cov).mp hHom
  obtain ⟨x₀⟩ := A.nonempty
  obtain ⟨X, D, -, hcd, hsymm, hexp⟩ := separated_form_of_homogeneous_metric hcov A x₀
  have he0 : spacetimeCoframe D 0 = SmoothForm.degreeOneEquiv.symm dtCovector := by
    refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0] := by ext k; fin_cases k; rfl
    rw [SmoothForm.degreeOneEquiv_symm_apply_apply]
    conv_lhs => rw [hv, spacetimeCoframe_zero_apply]
    rfl
  refine ⟨spacetimeCoframe D, separatedCoeff A.toPreKLA g X x₀, he0, ?_,
    fun p ↦ spacetimeCoframe_linearIndependent_and_span D p, hcd, hsymm, hexp⟩
  exact fun i ↦ ⟨D.e i, fun p u ↦ spacetimeCoframe_succ_apply D i p u⟩

end SeparatedForm

section NonVacuityWitness

/-- Concrete non-vacuity witness instantiating `exists_separated_form_of_homogeneous_metric` on
the 4-dimensional Lorentzian Bianchi Type I metric `bianchiIMetric` on `ℝ × (Fin 3 → ℝ)`. -/
theorem bianchiIMetric_separated_form_witness :
    ∃ (e : Fin 4 → SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (ℝ × (Fin 3 → ℝ)) ℝ 1)
      (g_coeff : Fin 4 → Fin 4 → ℝ → ℝ),
      e 0 = SmoothForm.degreeOneEquiv.symm dtCovector ∧
      (∀ i : Fin 3, ∃ eS : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ 1,
        ∀ (p : ℝ × (Fin 3 → ℝ))
          (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p),
          (e i.succ).1 p ![u] = eS.1 p.2 ![u.2]) ∧
      (∀ p : ℝ × (Fin 3 → ℝ),
        LinearIndependent ℝ (fun μ : Fin 4 ↦ (e μ).1 p) ∧
        Submodule.span ℝ (Set.range fun μ : Fin 4 ↦ (e μ).1 p) = ⊤) ∧
      (∀ μ ν : Fin 4, ContDiff ℝ ∞ (g_coeff μ ν)) ∧
      (∀ (μ ν : Fin 4) (t : ℝ), g_coeff μ ν t = g_coeff ν μ t) ∧
      (∀ (t : ℝ) (x : Fin 3 → ℝ)
        (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (t, x)),
        bianchiIMetric (t, x) u v = ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_coeff μ ν t * ((e μ).1 (t, x) ![u] * (e ν).1 (t, x) ![v])) :=
  exists_separated_form_of_homogeneous_metric
    bianchiIMetric.isLeviCivitaConnection_leviCivitaConnection
    bianchiISpacetime_witness.isSpatiallyHomogeneous

end NonVacuityWitness

section ConnectionToSynchronousAndSpatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Evaluating `separatedCoeff` on a synchronous `spacetimeMetric` recovers its block-diagonal
matrix `blockDiag4 (g₀₀ t) (g_spatial t)`. -/
theorem separatedCoeff_spacetimeMetric {P : PreKLA I S} {X : InvariantFrame P}
    (D : DualFrame P X) (g₀₀ : ℝ → ℝ) (hg₀₀_smooth : ContDiff ℝ ∞ g₀₀) (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0)
    (g_spatial : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_smooth : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_spatial t i j))
    (hg_sp_symm : ∀ t, (g_spatial t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_spatial t).det)
    (x₀ : S) (μ ν : Fin 4) (t : ℝ) :
    separatedCoeff P
        (spacetimeMetric D g₀₀ hg₀₀_smooth hg₀₀_ne g_spatial hg_sp_smooth hg_sp_symm hg_sp_det)
        X x₀ μ ν t =
      blockDiag4 (g₀₀ t) (g_spatial t) μ ν := by
  rw [separatedCoeff_apply, spacetimeMetric_apply_coframe]
  simp only [spacetimeCoframe_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Nondegeneracy of a homogeneous metric in synchronous block-diagonal gauge (`g_{0j} = 0`)
forces `g_{00}(t) ≠ 0`. -/
theorem separatedCoeff_zero_zero_ne_zero_of_synchronous [PreconnectedSpace S]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA)
    (hsync : ∀ (j : Fin 3) (t : ℝ), separatedCoeff A.toPreKLA g X x₀ 0 j.succ t = 0)
    (t : ℝ) :
    separatedCoeff A.toPreKLA g X x₀ 0 0 t ≠ 0 := by
  intro h00
  have hexp := (separated_form_of_invariantFrame hcov A x₀ X).2.2 t x₀
  have horth : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀),
      g (t, x₀) (spacetimeFrame X 0 (t, x₀)) v = 0 := by
    intro v
    rw [hexp (spacetimeFrame X 0 (t, x₀)) v, Fin.sum_univ_succ]
    simp only [spacetimeCoframe_pair, ↓reduceIte, one_mul, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Fin.succ_ne_zero]
    rw [Fin.sum_univ_succ]
    simp only [h00, hsync, zero_mul, Finset.sum_const_zero, add_zero]
  have hf0_zero : spacetimeFrame X 0 (t, x₀) = 0 :=
    (g.nondegenerate (t, x₀)).1 (spacetimeFrame X 0 (t, x₀)) horth
  have h1 : (spacetimeFrame X 0 (t, x₀)).1 = (1 : ℝ) := by
    rw [spacetimeFrame_zero]
  rw [hf0_zero] at h1
  exact one_ne_zero h1.symm

/-- Nondegeneracy of a homogeneous metric in synchronous block-diagonal gauge (`g_{0j} = 0`)
forces the spatial `3 × 3` block `(g_{i.succ, j.succ}(t))` to have invertible determinant. -/
theorem separatedCoeff_spatialBlock_det_isUnit_of_synchronous [PreconnectedSpace S]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA)
    (hsync : ∀ (j : Fin 3) (t : ℝ), separatedCoeff A.toPreKLA g X x₀ 0 j.succ t = 0)
    (t : ℝ) :
    IsUnit (Matrix.of fun i j : Fin 3 ↦
      separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t).det := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t
  have hne : M.det ≠ 0 := by
    by_contra hdet
    obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    let D := DualFrame.ofInvariantFrame A.toPreKLA X
    let uS : TangentSpace I x₀ := ∑ j : Fin 3, w j • X.X j x₀
    let u : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀) := ((0 : TangentSpace 𝓘(ℝ, ℝ) t), uS)
    have hcoord0 : (spacetimeCoframe D 0).1 (t, x₀) ![u] = 0 := by
      rw [spacetimeCoframe_zero_apply]; rfl
    have hcoordS (j : Fin 3) : (spacetimeCoframe D j.succ).1 (t, x₀) ![u] = w j := by
      rw [spacetimeCoframe_succ_apply]
      change (D.e j).1 x₀ ![uS] = w j
      rw [← D.covector_apply_vec, map_sum]
      simp_rw [map_smul, smul_eq_mul, D.covector_apply_frame]
      simp [mul_ite]
    have horth : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀), g (t, x₀) u v = 0 := by
      intro v
      rw [(separated_form_of_invariantFrame hcov A x₀ X).2.2 t x₀ u v]
      change ∑ μ : Fin 4, ∑ ν : Fin 4, separatedCoeff A.toPreKLA g X x₀ μ ν t *
        ((spacetimeCoframe D μ).1 (t, x₀) ![u] * (spacetimeCoframe D ν).1 (t, x₀) ![v]) = 0
      rw [Fin.sum_univ_succ]
      simp only [hcoord0, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, hcoordS]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have hrow : ∑ i : Fin 3, separatedCoeff A.toPreKLA g X x₀ i.succ ν t * w i = 0 := by
        induction ν using Fin.cases with
        | zero =>
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [separatedCoeff_symm, hsync i t, zero_mul]
        | succ k =>
          have hkj := congrFun hw_mul k
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply] at hkj
          simpa only [separatedCoeff_symm A.toPreKLA g X x₀ _ k.succ t, mul_comm] using hkj
      have hfact :
          ∑ i : Fin 3, separatedCoeff A.toPreKLA g X x₀ i.succ ν t *
            (w i * (spacetimeCoframe D ν).1 (t, x₀) ![v]) =
          (∑ i : Fin 3, separatedCoeff A.toPreKLA g X x₀ i.succ ν t * w i) *
            (spacetimeCoframe D ν).1 (t, x₀) ![v] := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfact, hrow, zero_mul]
    have hu0 : u = 0 := (g.nondegenerate (t, x₀)).1 u horth
    apply hw_ne
    ext j
    rw [← hcoordS j, hu0, spacetimeCoframe_succ_apply]
    have h0vec : (![(0 : TangentSpace I x₀)] : Fin 1 → TangentSpace I x₀) = 0 := by
      ext k; fin_cases k; rfl
    change (D.e j).1 x₀ ![(0 : TangentSpace I x₀)] = 0
    rw [h0vec, ContinuousAlternatingMap.map_zero]
  exact hne.isUnit

/-- **Synchronous-metric identification**: any spatially homogeneous spacetime metric in
synchronous gauge (`g_{0j} = 0`) equals `spacetimeMetric` for `g₀₀(t) = g_{(t, x₀)}(∂_t, ∂_t)` and
`g_spatial(t)_{ij} = g_{(t, x₀)}(X_i, X_j)`. -/
theorem homogeneous_synchronous_eq_spacetimeMetric [PreconnectedSpace S]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA)
    (hsync : ∀ (j : Fin 3) (t : ℝ), separatedCoeff A.toPreKLA g X x₀ 0 j.succ t = 0)
    (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    let D := DualFrame.ofInvariantFrame A.toPreKLA X
    let g₀₀ : ℝ → ℝ := separatedCoeff A.toPreKLA g X x₀ 0 0
    let g_sp : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t
    g p u v =
      spacetimeMetric D g₀₀
        (contDiff_separatedCoeff A.toPreKLA g X x₀ 0 0)
        (separatedCoeff_zero_zero_ne_zero_of_synchronous hcov A x₀ X hsync)
        g_sp
        (fun i j ↦ contDiff_separatedCoeff A.toPreKLA g X x₀ i.succ j.succ)
        (fun t ↦ Matrix.ext fun i j ↦ separatedCoeff_symm A.toPreKLA g X x₀ j.succ i.succ t)
        (separatedCoeff_spatialBlock_det_isUnit_of_synchronous hcov A x₀ X hsync)
        p u v := by
  dsimp only
  have h1 := (separated_form_of_invariantFrame hcov A x₀ X).2.2 p.1 p.2 u v
  have h2 := spacetimeMetric_apply_coframe
    (DualFrame.ofInvariantFrame A.toPreKLA X)
    (separatedCoeff A.toPreKLA g X x₀ 0 0)
    (contDiff_separatedCoeff A.toPreKLA g X x₀ 0 0)
    (separatedCoeff_zero_zero_ne_zero_of_synchronous hcov A x₀ X hsync)
    (fun t ↦ Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t)
    (fun i j ↦ contDiff_separatedCoeff A.toPreKLA g X x₀ i.succ j.succ)
    (fun t ↦ Matrix.ext fun i j ↦ separatedCoeff_symm A.toPreKLA g X x₀ j.succ i.succ t)
    (separatedCoeff_spatialBlock_det_isUnit_of_synchronous hcov A x₀ X hsync)
    p u v
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  induction μ using Fin.cases with
  | zero =>
    induction ν using Fin.cases with
    | zero => rfl
    | succ j => exact hsync j p.1
  | succ i =>
    induction ν using Fin.cases with
    | zero => rw [separatedCoeff_symm, hsync i p.1]; rfl
    | succ j => rfl

/-- Restricting a spatially homogeneous spacetime metric `g` to spatial vectors `(0, u), (0, v)` at
time `t` yields the invariant bilinear form `constSpatialBilin D (g_{ij}(t))`. -/
theorem homogeneous_spatialSlice_eq_constSpatialBilin [PreconnectedSpace S]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA) (t : ℝ) (x : S) (u v : TangentSpace I x) :
    let D := DualFrame.ofInvariantFrame A.toPreKLA X
    let g_sp : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t
    g (t, x) ((0 : TangentSpace 𝓘(ℝ, ℝ) t), u) ((0 : TangentSpace 𝓘(ℝ, ℝ) t), v) =
      constSpatialBilin D g_sp x u v := by
  dsimp only
  let D := DualFrame.ofInvariantFrame A.toPreKLA X
  let g_sp : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t
  let u' : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) := ((0 : TangentSpace 𝓘(ℝ, ℝ) t), u)
  let v' : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) := ((0 : TangentSpace 𝓘(ℝ, ℝ) t), v)
  change g (t, x) u' v' = constSpatialBilin D g_sp x u v
  rw [(separated_form_of_invariantFrame hcov A x₀ X).2.2 t x u' v',
    constSpatialBilin_apply]
  change ∑ μ : Fin 4, ∑ ν : Fin 4, separatedCoeff A.toPreKLA g X x₀ μ ν t *
      ((spacetimeCoframe D μ).1 (t, x) ![u'] * (spacetimeCoframe D ν).1 (t, x) ![v']) =
    ∑ i : Fin 3, ∑ j : Fin 3, g_sp i j * ((D.e i).1 x ![u] * (D.e j).1 x ![v])
  rw [Fin.sum_univ_succ]
  have h0u : (spacetimeCoframe D 0).1 (t, x) ![u'] = 0 := by
    rw [spacetimeCoframe_zero_apply]; rfl
  have h0v : (spacetimeCoframe D 0).1 (t, x) ![v'] = 0 := by
    rw [spacetimeCoframe_zero_apply]; rfl
  simp only [h0u, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [h0v, mul_zero, zero_add, spacetimeCoframe_succ_apply]
  rfl

/-- When the spatial `3 × 3` block `g_sp(t)` is nondegenerate, the slice metric on `S` at time `t`
is `spatialMetric D (g_sp t)` and admits every `A.ξ a` as a spatial Killing vector field. -/
theorem homogeneous_spatialSlice_eq_spatialMetric [PreconnectedSpace S]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hcov : g.IsLeviCivitaConnection cov) (A : SpatialKillingAlgebra g cov)
    (x₀ : S) (X : InvariantFrame A.toPreKLA) (t : ℝ)
    (hdet : IsUnit (Matrix.of fun i j : Fin 3 ↦
      separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t).det) :
    let D := DualFrame.ofInvariantFrame A.toPreKLA X
    let g_sp : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ separatedCoeff A.toPreKLA g X x₀ i.succ j.succ t
    let hsymm : g_sp.IsSymm :=
      Matrix.ext fun i j ↦ separatedCoeff_symm A.toPreKLA g X x₀ j.succ i.succ t
    let m := spatialMetric D g_sp hsymm hdet
    (∀ (x : S) (u v : TangentSpace I x),
      g (t, x) ((0 : TangentSpace 𝓘(ℝ, ℝ) t), u) ((0 : TangentSpace 𝓘(ℝ, ℝ) t), v) = m x u v) ∧
    (∀ a : Fin 3, m.IsKillingField m.leviCivitaConnection (A.ξ a)) := by
  dsimp only
  refine ⟨fun x u v ↦ ?_, fun a ↦ ?_⟩
  · rw [homogeneous_spatialSlice_eq_constSpatialBilin hcov A x₀ X t x u v,
      constSpatialBilin_apply]
    exact (spatialMetric_apply _ _ _ _ x u v).symm
  · exact isKillingField_spatialMetric A.toPreKLA _ _ _ _
      (ContMDiffNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection _) a

end ConnectionToSynchronousAndSpatial

end Papers.arxiv_2408_04938

end
