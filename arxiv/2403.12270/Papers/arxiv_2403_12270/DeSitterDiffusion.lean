module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.MassShellForms
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Exact Relativistic Fokker–Planck Solutions on Flat-FLRW / de Sitter & Minkowski Spacetimes

This module constructs the `(1 + n)`-dimensional spatially flat Friedmann–Lemaître–Robertson–Walker
(de Sitter / Minkowski) Lorentzian manifold `DeSitterSpace n = Fin (1 + n) → ℝ` with metric
`g_x(u, w) = -u_0 w_0 + e^{2 H x_0} ∑_{i=1}^n u_{1+i} w_{1+i}` (specializing at `H = 0` to
`(1 + n)`-dimensional Minkowski space) and proves that the smooth, strictly positive, rapidly
decaying distribution

`f(x, v) = exp(-((σ² n β) / (2 m²)) x_0 - β v_0)`

is an exact global solution of `SatisfiesMassShellFokkerPlanck` on `DeSitterSpace n` with Hubble
rate `H = σ² β / (2 m²)` (`m > 0`). In addition, we establish polynomial-exponential `L¹`
domination on `(Fin n → ℝ, volume)` and strict positivity of moments and hyperbolic gradient norms
(`β > 0`, `n ≥ 1`), providing non-vacuous smooth solutions for Theorems 13–15 and Corollary 16 as
well as the formal `m = 2` counterexamples to the unscaled Theorem 15 formula in `main.tex:838`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Flat-FLRW / de Sitter (and `H = 0` Minkowski) Lorentzian Manifold -/

/-- Model spacetime `ℝ^{1+n} = Fin (1 + n) → ℝ` carrying the flat-FLRW / de Sitter metric with
expansion rate `H : ℝ` (`H = 0` gives Minkowski space). -/
abbrev DeSitterSpace (n : ℕ) : Type := Fin (1 + n) → ℝ

/-- Standard `K`-th coordinate basis vector in `DeSitterSpace n`. -/
@[expose] def deSitterStdVec (n : ℕ) (K : Fin (1 + n)) : DeSitterSpace n :=
  Pi.single K (1 : ℝ)

@[simp]
theorem deSitterStdVec_apply (n : ℕ) (K L : Fin (1 + n)) :
    deSitterStdVec n K L = (Pi.single K (1 : ℝ) : Fin (1 + n) → ℝ) L := rfl

/-- Continuous linear `K`-th coordinate projection on `DeSitterSpace n`. -/
@[expose] def deSitterProj (n : ℕ) (K : Fin (1 + n)) : DeSitterSpace n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + n) ↦ ℝ) K

theorem deSitterProj_def (n : ℕ) (K : Fin (1 + n)) :
    deSitterProj n K = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + n) ↦ ℝ) K := rfl

/-- Temporal rank-1 bilinear form `-dx⁰ ⊗ dx⁰` on `DeSitterSpace n`. -/
@[expose] def deSitterTimeBilin (n : ℕ) :
    DeSitterSpace n →L[ℝ] DeSitterSpace n →L[ℝ] ℝ :=
  -((deSitterProj n 0).smulRight (deSitterProj n 0))

/-- Euclidean spatial bilinear form `∑_{i=1}^n dx^{1+i} ⊗ dx^{1+i}` on `DeSitterSpace n`. -/
@[expose] def deSitterSpatialBilin (n : ℕ) :
    DeSitterSpace n →L[ℝ] DeSitterSpace n →L[ℝ] ℝ :=
  ∑ i : Fin n, (deSitterProj n (Fin.natAdd 1 i)).smulRight (deSitterProj n (Fin.natAdd 1 i))

/-- Smooth bilinear form field `g_x(u, w) = -u_0 w_0 + e^{2 H x_0} ∑_{i=1}^n u_{1+i} w_{1+i}` on
`DeSitterSpace n`. -/
@[expose] def deSitterBilin (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    DeSitterSpace n →L[ℝ] DeSitterSpace n →L[ℝ] ℝ :=
  deSitterTimeBilin n + Real.exp (2 * H * x 0) • deSitterSpatialBilin n

@[simp]
theorem deSitterBilin_apply (n : ℕ) (H : ℝ) (x u w : DeSitterSpace n) :
    deSitterBilin n H x u w =
      -u 0 * w 0 +
        Real.exp (2 * H * x 0) * ∑ i : Fin n, u (Fin.natAdd 1 i) * w (Fin.natAdd 1 i) := by
  simp only [deSitterBilin, deSitterTimeBilin, deSitterSpatialBilin, deSitterProj,
    FunLike.coe_sum, Finset.sum_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  ring_nf

theorem contDiff_deSitterBilin (n : ℕ) (H : ℝ) :
    ContDiff ℝ ∞ (deSitterBilin n H) := by
  have hexp : ContDiff ℝ ∞ (fun x : DeSitterSpace n ↦ Real.exp (2 * H * x 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (deSitterProj n 0).contDiff)
  exact contDiff_const.add (hexp.smul contDiff_const)

theorem hasFDerivAt_deSitterBilin (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    HasFDerivAt (deSitterBilin n H)
      (((2 * H * Real.exp (2 * H * x 0)) • deSitterProj n 0).smulRight
        (deSitterSpatialBilin n)) x := by
  have hlin : HasFDerivAt (fun y : DeSitterSpace n ↦ 2 * H * y 0)
      ((2 * H) • deSitterProj n 0) x :=
    (((deSitterProj n 0).hasFDerivAt (x := x)).const_mul (2 * H)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hexp : HasFDerivAt (fun y : DeSitterSpace n ↦ Real.exp (2 * H * y 0))
      (Real.exp (2 * H * x 0) • ((2 * H) • deSitterProj n 0)) x :=
    ((Real.hasDerivAt_exp (2 * H * x 0)).comp_hasFDerivAt x hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsmul : HasFDerivAt (fun y : DeSitterSpace n ↦
        Real.exp (2 * H * y 0) • deSitterSpatialBilin n)
      (((Real.exp (2 * H * x 0) • ((2 * H) • deSitterProj n 0))).smulRight
        (deSitterSpatialBilin n)) x :=
    hexp.smul_const (deSitterSpatialBilin n)
  have htot := (hasFDerivAt_const (deSitterTimeBilin n) x).add hsmul
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext a u w
  simp only [zero_add, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

theorem fderiv_deSitterBilin_apply (n : ℕ) (H : ℝ) (x a u w : DeSitterSpace n) :
    fderiv ℝ (deSitterBilin n H) x a u w =
      2 * H * a 0 * Real.exp (2 * H * x 0) *
        ∑ i : Fin n, u (Fin.natAdd 1 i) * w (Fin.natAdd 1 i) := by
  rw [(hasFDerivAt_deSitterBilin n H x).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, deSitterProj,
    ContinuousLinearMap.proj_apply, deSitterSpatialBilin, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  ring_nf

/-- Type-preserving cast from `DeSitterSpace n` to `TangentSpace 𝓘(ℝ, DeSitterSpace n) x` that
remains syntactically typed under `implicit` transparency. -/
@[expose] def deSitterToTangent {n : ℕ} (x : DeSitterSpace n) (u : DeSitterSpace n) :
    TangentSpace 𝓘(ℝ, DeSitterSpace n) x := u

theorem deSitterToTangent_def {n : ℕ} (x : DeSitterSpace n) (u : DeSitterSpace n) :
    deSitterToTangent x u = u := rfl

private lemma trivializationAt_deSitter_symm (n : ℕ) (x y u : DeSitterSpace n) :
    (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symm y u =
      deSitterToTangent y u := by
  let e := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x
  have hy : y ∈ e.baseSet := by simp [e]
  have h := e.symm_apply_apply_mk hy (deSitterToTangent y u)
  rwa [trivializationAt_model_space_apply] at h

private lemma trivializationAt_deSitter_symmL (n : ℕ) (x y u : DeSitterSpace n) :
    (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symmL ℝ y u =
      deSitterToTangent y u := by
  let e := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x
  have hy : y ∈ e.baseSet := by simp [e]
  rw [e.symmL_apply (R := ℝ) hy]
  exact trivializationAt_deSitter_symm n x y u

private lemma trivializationAt_deSitter_clmAt (n : ℕ) (x u : DeSitterSpace n) :
    (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n))
        x).continuousLinearMapAt ℝ x (deSitterToTangent x u) = u := by
  let e := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x
  have hx : x ∈ e.baseSet := by simp [e]
  conv_lhs => rw [← trivializationAt_deSitter_symmL n x x u]
  exact e.continuousLinearMapAt_symmL (R := ℝ) hx u

/-- Smooth nondegenerate flat-FLRW / de Sitter metric on `DeSitterSpace n` (`H = 0` is Minkowski
space). -/
@[expose] def deSitterMetric (n : ℕ) (H : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, DeSitterSpace n)) (M := DeSitterSpace n) where
  toContMDiffSection :=
    { toFun := fun x : DeSitterSpace n ↦
        (deSitterBilin n H x :
          TangentSpace 𝓘(ℝ, DeSitterSpace n) x →L[ℝ]
            TangentSpace 𝓘(ℝ, DeSitterSpace n) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        ((contDiff_deSitterBilin n H).contMDiff.contMDiffAt).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →L[ℝ]
                TangentSpace 𝓘(ℝ, DeSitterSpace n) x →L[ℝ] ℝ :=
              deSitterBilin n H x
            change ((trivializationAt (DeSitterSpace n →L[ℝ] DeSitterSpace n →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, DeSitterSpace n) y →L[ℝ]
                TangentSpace 𝓘(ℝ, DeSitterSpace n) y →L[ℝ] ℝ) x₀)
              ⟨x, b⟩).2 v w = deSitterBilin n H x v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            rw [trivializationAt_deSitter_symm n x₀ x v, trivializationAt_deSitter_symm n x₀ x w]
            rfl }
  symm x := ⟨fun v w ↦ by
    let v' : DeSitterSpace n := v
    let w' : DeSitterSpace n := w
    have h : deSitterBilin n H x v' w' = deSitterBilin n H x w' v' := by
      simp only [deSitterBilin_apply]
      congr 1
      · ring
      · congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact h⟩
  nondegenerate x := by
    have hsep : ∀ v : DeSitterSpace n,
        (∀ w : DeSitterSpace n, deSitterBilin n H x v w = 0) → v = 0 := by
      intro v hv
      ext ⟨_ | i, hi⟩
      · have h0 := hv (deSitterStdVec n 0)
        simp only [deSitterBilin_apply, deSitterStdVec_apply, Pi.single_eq_same, mul_one] at h0
        have hsp : (∑ j : Fin n, v (Fin.natAdd 1 j) *
            (Pi.single (0 : Fin (1 + n)) (1 : ℝ) : Fin (1 + n) → ℝ) (Fin.natAdd 1 j)) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + n)) := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
          rw [Pi.single_eq_of_ne hne, mul_zero]
        rw [hsp, mul_zero, add_zero] at h0
        have h0' : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
        rw [h0', Pi.zero_apply]
        linarith
      · let i₀ : Fin n := ⟨i, by omega⟩
        have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 i₀ := Fin.ext (Nat.add_comm i 1)
        rw [hK, Pi.zero_apply]
        have hi₀ := hv (deSitterStdVec n (Fin.natAdd 1 i₀))
        have hne0 : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        simp only [deSitterBilin_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hne0,
          mul_zero, zero_add] at hi₀
        rw [Finset.sum_eq_single i₀] at hi₀
        · rw [Pi.single_eq_same, mul_one] at hi₀
          exact (mul_eq_zero.mp hi₀).resolve_left (Real.exp_pos _).ne'
        · intro j _ hji
          have hnej : Fin.natAdd 1 j ≠ Fin.natAdd 1 i₀ :=
            fun h ↦ hji ((Fin.natAdd_injective n 1) h)
          rw [Pi.single_eq_of_ne hnej, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
    refine ⟨fun v hv ↦ hsep v hv, fun v hv ↦ hsep v fun w ↦ ?_⟩
    let v' : DeSitterSpace n := v
    let w' : DeSitterSpace n := w
    have h : deSitterBilin n H x w' v' = 0 := hv w
    have hsymm : deSitterBilin n H x v' w' = deSitterBilin n H x w' v' := by
      simp only [deSitterBilin_apply]
      congr 1
      · ring
      · congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hsymm.trans h

@[simp]
theorem deSitterMetric_apply (n : ℕ) (H : ℝ) (x : DeSitterSpace n)
    (u w : TangentSpace 𝓘(ℝ, DeSitterSpace n) x) :
    deSitterMetric n H x u w =
      -(tangentToModel u) 0 * (tangentToModel w) 0 +
        Real.exp (2 * H * x 0) *
          ∑ i : Fin n,
            (tangentToModel u) (Fin.natAdd 1 i) * (tangentToModel w) (Fin.natAdd 1 i) :=
  deSitterBilin_apply n H x (tangentToModel u) (tangentToModel w)

/-- `deSitterMetric n H` is a Lorentzian metric of signature `(n, 1)` for every `n : ℕ` and
`H : ℝ`. -/
theorem deSitterIsLorentzianMetric (n : ℕ) (H : ℝ) :
    IsLorentzianMetric n (deSitterMetric n H) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : DeSitterSpace n)) ?_
  let B_pos : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
    LinearMap.mk₂ ℝ (fun u w ↦ ∑ i : Fin n, u i * w i)
      (fun u₁ u₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c u w ↦ by simp [mul_assoc, Finset.mul_sum])
      (fun u w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c u w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
  let Q_pos : QuadraticForm ℝ (Fin n → ℝ) := B_pos.toQuadraticMap
  let Q_tot : QuadraticForm ℝ ((Fin n → ℝ) × ℝ) :=
    Q_pos.prod (-(QuadraticMap.sq (R := ℝ)))
  let e_lin : DeSitterSpace n ≃ₗ[ℝ] (Fin n → ℝ) × ℝ :=
    { toFun := fun u ↦ (fun i ↦ u (Fin.natAdd 1 i), u 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ prependCoord p.2 p.1
      left_inv := fun u ↦ prependCoord_eta u
      right_inv := fun p ↦ by ext <;> simp }
  let e_iso : ((deSitterMetric n H (0 : DeSitterSpace n)).toBilinForm.toQuadraticMap).IsometryEquiv
      Q_tot :=
    { toLinearEquiv := e_lin
      map_app' := fun u ↦ by
        let u' : DeSitterSpace n := tangentToModel u
        change (∑ i : Fin n, u' (Fin.natAdd 1 i) * u' (Fin.natAdd 1 i)) + -(u' 0 * u' 0) =
          deSitterBilin n H 0 u' u'
        rw [deSitterBilin_apply]
        simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul]
        ring }
  have hQ_pd : Q_pos.PosDef := by
    intro v hv
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    change 0 < ∑ i : Fin n, v i * v i
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀,
      mul_self_pos.mpr hi₀⟩
  have hneg_pos : sigNeg Q_pos = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).1
  have hpos_pos : sigPos Q_pos = n := by
    have hnd : Q_pos.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q_pos hnd
    rw [hneg_pos, Module.finrank_fin_fun] at hsum
    omega
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hsq_pd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e_iso⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos_pos, hneg1, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e_iso⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hneg_pos, hpos1, zero_add]

/-- Standard cosmic time orientation `∂_0 = deSitterStdVec n 0` on `DeSitterSpace n`. -/
@[expose] def deSitterTimeOrientation (n : ℕ) (H : ℝ) : TimeOrientation (deSitterMetric n H) where
  timeField :=
    { toFun := fun x : DeSitterSpace n ↦
        (deSitterStdVec n 0 : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := deSitterStdVec n 0)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀)
              ⟨x, (deSitterStdVec n 0 : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩).2 =
              deSitterStdVec n 0
            rw [trivializationAt_model_space_apply] }
  timelike x := by
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        deSitterStdVec n 0 (Fin.natAdd 1 i) * deSitterStdVec n 0 (Fin.natAdd 1 i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]
    change -(deSitterStdVec n 0 0) * (deSitterStdVec n 0 0) +
      Real.exp (2 * H * x 0) *
        (∑ i : Fin n,
          deSitterStdVec n 0 (Fin.natAdd 1 i) * deSitterStdVec n 0 (Fin.natAdd 1 i)) < 0
    rw [hsp, deSitterStdVec_apply, Pi.single_eq_same, mul_zero, add_zero]
    norm_num

@[simp]
theorem deSitterTimeOrientation_apply (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    tangentToModel (deSitterTimeOrientation n H x) = deSitterStdVec n 0 := rfl

/-- Standard orientation on `DeSitterSpace n` induced by `Pi.basisFun ℝ (Fin (1 + n))`. -/
@[expose] def deSitterOrientation (n : ℕ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, DeSitterSpace n) (DeSitterSpace n) (Fin (1 + n)) :=
  TauCeti.Manifold.Orientation.model (Pi.basisFun ℝ (Fin (1 + n))).orientation (by simp)

/-- Model-space linear equivalence for the comoving frame `e_0 = ∂_0`,
`e_{1+i} = e^{-H x_0} ∂_{1+i}`. -/
@[expose] def deSitterFrameRaw (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    (Fin (1 + n) → ℝ) ≃ₗ[ℝ] DeSitterSpace n where
  toFun c := prependCoord (c 0) (fun i ↦ Real.exp (-H * x 0) * c (Fin.natAdd 1 i))
  map_add' c₁ c₂ := by
    ext ⟨_ | i, hi⟩
    · simp [prependCoord_apply]
    · simp [prependCoord_apply, mul_add]
  map_smul' r c := by
    ext ⟨_ | i, hi⟩
    · simp [prependCoord_apply]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, prependCoord_apply, Nat.succ_ne_zero,
        dite_false]
      ring
  invFun u := prependCoord (u 0) (fun i ↦ Real.exp (H * x 0) * u (Fin.natAdd 1 i))
  left_inv c := by
    ext ⟨_ | i, hi⟩
    · simp [prependCoord_apply]
    · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      dsimp only
      rw [hK, prependCoord_natAdd, prependCoord_natAdd, ← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
  right_inv u := by
    ext ⟨_ | i, hi⟩
    · simp [prependCoord_apply]
    · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      dsimp only
      rw [hK, prependCoord_natAdd, prependCoord_natAdd, ← mul_assoc, ← Real.exp_add]
      ring_nf
      simp

@[simp]
theorem deSitterFrameRaw_zero (n : ℕ) (H : ℝ) (x : DeSitterSpace n) (c : Fin (1 + n) → ℝ) :
    deSitterFrameRaw n H x c 0 = c 0 := rfl

@[simp]
theorem deSitterFrameRaw_natAdd (n : ℕ) (H : ℝ) (x : DeSitterSpace n) (c : Fin (1 + n) → ℝ)
    (i : Fin n) :
    deSitterFrameRaw n H x c (Fin.natAdd 1 i) =
      Real.exp (-H * x 0) * c (Fin.natAdd 1 i) :=
  prependCoord_natAdd (c 0) (fun j ↦ Real.exp (-H * x 0) * c (Fin.natAdd 1 j)) i

private theorem deSitterFrameRaw_stdVec_zero (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    deSitterFrameRaw n H x (deSitterStdVec n 0) = deSitterStdVec n 0 := by
  ext ⟨_ | i, hi⟩
  · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
    rw [h0, deSitterFrameRaw_zero]
  · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
      Fin.ext (Nat.add_comm i 1)
    have hne : Fin.natAdd 1 (⟨i, by omega⟩ : Fin n) ≠ (0 : Fin (1 + n)) := by
      intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
    rw [hK, deSitterFrameRaw_natAdd, deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]

private theorem deSitterFrameRaw_stdVec_natAdd (n : ℕ) (H : ℝ) (x : DeSitterSpace n)
    (i : Fin n) :
    deSitterFrameRaw n H x (deSitterStdVec n (Fin.natAdd 1 i)) =
      Real.exp (-H * x 0) • deSitterStdVec n (Fin.natAdd 1 i) := by
  ext ⟨_ | j, hj⟩
  · have h0 : (⟨0, hj⟩ : Fin (1 + n)) = 0 := rfl
    have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
      intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
    rw [h0, deSitterFrameRaw_zero, Pi.smul_apply, smul_eq_mul, deSitterStdVec_apply,
      Pi.single_eq_of_ne hne, mul_zero]
  · have hK : (⟨j + 1, hj⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨j, by omega⟩ :=
      Fin.ext (Nat.add_comm j 1)
    rw [hK, deSitterFrameRaw_natAdd, Pi.smul_apply, smul_eq_mul]

private theorem deSitterBilin_deSitterFrameRaw_stdVec (n : ℕ) (H : ℝ) (x : DeSitterSpace n)
    (I₁ J₁ : Fin (1 + n)) :
    deSitterBilin n H x
        (deSitterFrameRaw n H x (deSitterStdVec n I₁))
        (deSitterFrameRaw n H x (deSitterStdVec n J₁)) =
      minkowskiMetricMatrix n I₁ J₁ := by
  rcases I₁ with ⟨_ | i, hi⟩
  · have h0I : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
    rw [h0I]
    rcases J₁ with ⟨_ | j, hj⟩
    · have h0J : (⟨0, hj⟩ : Fin (1 + n)) = 0 := rfl
      rw [h0J, deSitterFrameRaw_stdVec_zero, deSitterBilin_apply]
      have hsp : (∑ k : Fin n,
          deSitterStdVec n 0 (Fin.natAdd 1 k) * deSitterStdVec n 0 (Fin.natAdd 1 k)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne : Fin.natAdd 1 k ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero]
      rw [hsp, deSitterStdVec_apply, Pi.single_eq_same, mul_zero, add_zero]
      simp [minkowskiMetricMatrix_def, minkowskiSign_zero]
    · have hKJ : (⟨j + 1, hj⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨j, by omega⟩ :=
        Fin.ext (Nat.add_comm j 1)
      have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 ⟨j, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      rw [hKJ, deSitterFrameRaw_stdVec_zero, deSitterFrameRaw_stdVec_natAdd, deSitterBilin_apply,
        minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hsp : (∑ k : Fin n,
          deSitterStdVec n 0 (Fin.natAdd 1 k) *
            ((Real.exp (-H * x 0) • deSitterStdVec n (Fin.natAdd 1 ⟨j, by omega⟩))
              (Fin.natAdd 1 k))) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hnek : Fin.natAdd 1 k ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [deSitterStdVec_apply, Pi.single_eq_of_ne hnek, zero_mul]
      rw [hsp, mul_zero, add_zero]
      simp [deSitterStdVec_apply]
  · let i₀ : Fin n := ⟨i, by omega⟩
    have hKI : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 i₀ :=
      Fin.ext (Nat.add_comm i 1)
    rw [hKI]
    rcases J₁ with ⟨_ | j, hj⟩
    · have h0J : (⟨0, hj⟩ : Fin (1 + n)) = 0 := rfl
      have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i₀ := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      rw [h0J, deSitterFrameRaw_stdVec_zero, deSitterFrameRaw_stdVec_natAdd, deSitterBilin_apply,
        minkowskiMetricMatrix_def, Matrix.diagonal_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
      have hsp : (∑ k : Fin n,
          ((Real.exp (-H * x 0) • deSitterStdVec n (Fin.natAdd 1 i₀))
            (Fin.natAdd 1 k)) *
            deSitterStdVec n 0 (Fin.natAdd 1 k)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hnek : Fin.natAdd 1 k ≠ (0 : Fin (1 + n)) := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
        rw [deSitterStdVec_apply, Pi.single_eq_of_ne hnek, mul_zero]
      rw [hsp, mul_zero, add_zero]
      simp [deSitterStdVec_apply, Pi.single_eq_of_ne hne]
    · let j₀ : Fin n := ⟨j, by omega⟩
      have hKJ : (⟨j + 1, hj⟩ : Fin (1 + n)) = Fin.natAdd 1 j₀ :=
        Fin.ext (Nat.add_comm j 1)
      have hneI : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i₀ := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      rw [hKJ, deSitterFrameRaw_stdVec_natAdd n H x i₀, deSitterFrameRaw_stdVec_natAdd n H x j₀,
        deSitterBilin_apply]
      simp only [Pi.smul_apply, smul_eq_mul, deSitterStdVec_apply, Pi.single_eq_of_ne hneI,
        mul_zero, neg_zero, zero_mul, zero_add, minkowskiMetricMatrix_def, Matrix.diagonal_apply,
        minkowskiSign_natAdd]
      rw [Finset.sum_eq_single i₀]
      · by_cases hij : i₀ = j₀
        · rw [hij]
          simp only [ite_true, Pi.single_eq_same, mul_one]
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        · have hne_ij : Fin.natAdd 1 i₀ ≠ Fin.natAdd 1 j₀ :=
            fun h ↦ hij ((Fin.natAdd_injective n 1) h)
          simp [hne_ij]
      · intro k _ hki
        have hnek : Fin.natAdd 1 k ≠ Fin.natAdd 1 i₀ :=
          fun h ↦ hki ((Fin.natAdd_injective n 1) h)
        rw [Pi.single_eq_of_ne hnek, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem deSitterFrameRaw_orientation (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    ((Pi.basisFun ℝ (Fin (1 + n))).map (deSitterFrameRaw n H x)).orientation =
      (Pi.basisFun ℝ (Fin (1 + n))).orientation := by
  let u_scale : Fin (1 + n) → ℝˣ := fun K ↦
    if K.1 = 0 then 1 else Units.mk0 (Real.exp (-H * x 0)) (Real.exp_ne_zero _)
  have hbasis_eq : (Pi.basisFun ℝ (Fin (1 + n))).map (deSitterFrameRaw n H x) =
      (Pi.basisFun ℝ (Fin (1 + n))).unitsSMul u_scale := by
    ext K : 1
    rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Pi.basisFun_apply]
    rcases K with ⟨_ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
      rw [h0]
      simpa [u_scale, deSitterStdVec] using deSitterFrameRaw_stdVec_zero n H x
    · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      rw [hK]
      simpa [u_scale, Fin.natAdd, deSitterStdVec] using
        deSitterFrameRaw_stdVec_natAdd n H x ⟨i, by omega⟩
  have hprod_pos_u : 0 < (((∏ K : Fin (1 + n), u_scale K) : ℝˣ) : ℝ) := by
    refine Finset.prod_induction u_scale (fun u : ℝˣ ↦ 0 < (u : ℝ))
      (fun u v hu hv ↦ by rw [Units.val_mul]; exact mul_pos hu hv)
      (by rw [Units.val_one]; exact zero_lt_one) fun K _ ↦ ?_
    dsimp only [u_scale]
    split_ifs
    · exact zero_lt_one
    · exact Real.exp_pos _
  have hprod_pos : 0 < (((∏ K : Fin (1 + n), u_scale K)⁻¹ : ℝˣ) : ℝ) := by
    rw [Units.val_inv_eq_inv_val, inv_pos]
    exact hprod_pos_u
  rw [hbasis_eq, Module.Basis.orientation_unitsSMul]
  exact Module.Ray.units_smul_of_pos _ hprod_pos _

/-- Comoving orthonormal frame `e_0 = ∂_0`, `e_{1+i} = e^{-H x_0} ∂_{1+i}` at
`x ∈ DeSitterSpace n`. -/
@[expose] def deSitterFrameEquiv (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, DeSitterSpace n) x :=
  deSitterFrameRaw n H x

theorem isRestrictedOrthonormalFrame_deSitterFrameEquiv (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    IsRestrictedOrthonormalFrame (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x (deSitterFrameEquiv n H x) := by
  refine ⟨fun I₁ J₁ ↦ deSitterBilin_deSitterFrameRaw_stdVec n H x I₁ J₁, ?_, ?_⟩
  · have hsame : deSitterFrameEquiv n H x (deSitterStdVec n 0) = deSitterTimeOrientation n H x :=
      deSitterFrameRaw_stdVec_zero n H x
    change IsFutureTimelikeVector (deSitterTimeOrientation n H) x
      (deSitterFrameEquiv n H x (deSitterStdVec n 0))
    rw [hsame]
    exact (deSitterTimeOrientation n H).isFutureTimelikeVector_self x
  · rw [deSitterOrientation, TauCeti.Manifold.Orientation.orientationAt_model]
    exact deSitterFrameRaw_orientation n H x

/-- Explicit restricted orthonormal frame section `x ↦ u(x) ∈ SO⁺_x(DeSitterSpace n)` for every
`n : ℕ` and `H : ℝ`. -/
@[expose] def deSitterRestrictedFrame (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x :=
  ⟨deSitterFrameEquiv n H x, isRestrictedOrthonormalFrame_deSitterFrameEquiv n H x⟩

theorem isOrthochronousFrame_deSitterFrameEquiv (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    IsOrthochronousFrame (deSitterTimeOrientation n H) n x (deSitterFrameEquiv n H x) :=
  (deSitterRestrictedFrame n H x).isOrthochronousFrame

/-! ### 2. Exact Christoffel Map of `deSitterMetric n H` -/

/-- Explicit continuous bilinear Christoffel map `Γ_x(u, v)` of `deSitterMetric n H`:
`Γ^0(u, v) = H e^{2 H x_0} ∑_i u_{1+i} v_{1+i}`,
`Γ^{1+i}(u, v) = H (u_0 v_{1+i} + u_{1+i} v_0)`. -/
@[expose] def deSitterChristoffel (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    DeSitterSpace n →L[ℝ] DeSitterSpace n →L[ℝ] DeSitterSpace n :=
  (H * Real.exp (2 * H * x 0)) •
      (∑ i : Fin n,
        (deSitterProj n (Fin.natAdd 1 i)).smulRight
          ((deSitterProj n (Fin.natAdd 1 i)).smulRight (deSitterStdVec n 0))) +
    H •
      (∑ i : Fin n,
        ((deSitterProj n 0).smulRight
            ((deSitterProj n (Fin.natAdd 1 i)).smulRight (deSitterStdVec n (Fin.natAdd 1 i))) +
          (deSitterProj n (Fin.natAdd 1 i)).smulRight
            ((deSitterProj n 0).smulRight (deSitterStdVec n (Fin.natAdd 1 i)))))

theorem deSitterChristoffel_zero (n : ℕ) (H : ℝ) (x u v : DeSitterSpace n) :
    deSitterChristoffel n H x u v 0 =
      H * Real.exp (2 * H * x 0) * ∑ i : Fin n, u (Fin.natAdd 1 i) * v (Fin.natAdd 1 i) := by
  simp only [deSitterChristoffel, FunLike.coe_sum, add_apply, smul_apply,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, deSitterProj,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    deSitterStdVec_apply, Pi.single_eq_same, mul_one]
  have hsp : (∑ i : Fin n,
      (u 0 * (v (Fin.natAdd 1 i) *
          (Pi.single (Fin.natAdd 1 i) (1 : ℝ) : Fin (1 + n) → ℝ) 0) +
        u (Fin.natAdd 1 i) * (v 0 *
          (Pi.single (Fin.natAdd 1 i) (1 : ℝ) : Fin (1 + n) → ℝ) 0))) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hne : (0 : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
      intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
    rw [Pi.single_eq_of_ne hne]
    ring
  rw [hsp, mul_zero, add_zero, Finset.mul_sum]

theorem deSitterChristoffel_natAdd (n : ℕ) (H : ℝ) (x u v : DeSitterSpace n) (i : Fin n) :
    deSitterChristoffel n H x u v (Fin.natAdd 1 i) =
      H * (u 0 * v (Fin.natAdd 1 i) + u (Fin.natAdd 1 i) * v 0) := by
  have hne0 : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
    intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
  simp only [deSitterChristoffel, FunLike.coe_sum, add_apply, smul_apply,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, deSitterProj,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    deSitterStdVec_apply, Pi.single_eq_of_ne hne0, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; ring
  · intro j _ hji
    have hnej : Fin.natAdd 1 i ≠ Fin.natAdd 1 j :=
      fun h ↦ hji ((Fin.natAdd_injective n 1) h.symm)
    rw [Pi.single_eq_of_ne hnej]
    ring
  · intro h; exact absurd (Finset.mem_univ i) h

theorem christoffelSecondKind_deSitterBilin (n : ℕ) (H : ℝ) (x : DeSitterSpace n) :
    christoffelSecondKind (deSitterBilin n H) x = deSitterChristoffel n H x := by
  symm
  refine eq_christoffelSecondKind_of_fderiv_apply_eq
    ((deSitterMetric n H).symm x) ((deSitterMetric n H).nondegenerate x)
    (fun u v ↦ ?_) (fun a v w ↦ ?_)
  · ext ⟨_ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
      rw [h0, deSitterChristoffel_zero, deSitterChristoffel_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      rw [hK, deSitterChristoffel_natAdd, deSitterChristoffel_natAdd]
      ring
  · rw [fderiv_deSitterBilin_apply, deSitterBilin_apply, deSitterBilin_apply,
      deSitterChristoffel_zero, deSitterChristoffel_zero]
    simp only [deSitterChristoffel_natAdd]
    have hsum1 :
        (∑ i : Fin n, H * (a 0 * v (Fin.natAdd 1 i) + a (Fin.natAdd 1 i) * v 0) *
            w (Fin.natAdd 1 i)) =
          H * a 0 * (∑ i : Fin n, v (Fin.natAdd 1 i) * w (Fin.natAdd 1 i)) +
            H * v 0 * (∑ i : Fin n, a (Fin.natAdd 1 i) * w (Fin.natAdd 1 i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 :
        (∑ i : Fin n, v (Fin.natAdd 1 i) *
            (H * (a 0 * w (Fin.natAdd 1 i) + a (Fin.natAdd 1 i) * w 0))) =
          H * a 0 * (∑ i : Fin n, v (Fin.natAdd 1 i) * w (Fin.natAdd 1 i)) +
            H * w 0 * (∑ i : Fin n, a (Fin.natAdd 1 i) * v (Fin.natAdd 1 i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2]
    ring

theorem christoffelMap_deSitterMetric (n : ℕ) (H : ℝ) (x v u : DeSitterSpace n) :
    christoffelMap (Module.finBasis ℝ (DeSitterSpace n))
        ((deSitterMetric n H).leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt (DeSitterSpace n)
            (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).baseSet))
        x v u =
      deSitterChristoffel n H x u v := by
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, DeSitterSpace n) x).source := mem_extChartAt_source x
  have hint : extChartAt 𝓘(ℝ, DeSitterSpace n) x x ∈
      interior (Set.range (𝓘(ℝ, DeSitterSpace n))) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; trivial
  have hchart_eq : (deSitterMetric n H).chartMetric x = deSitterBilin n H := by
    ext z a b
    have hz_src : z ∈ (extChartAt 𝓘(ℝ, DeSitterSpace n) x).source := by
      rw [extChartAt_model_space_eq_id]; trivial
    have hr := (deSitterMetric n H).chartMetric_extChartAt_apply (x₀ := x) (y := z) hz_src a b
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id,
      trivializationAt_deSitter_symm n x z a, trivializationAt_deSitter_symm n x z b] at hr
    exact hr
  rw [(deSitterMetric n H).isLeviCivitaConnection_leviCivitaConnection
    |>.christoffelMap_apply_eq_christoffelSecondKind _ hx_src hint v u,
    hchart_eq, extChartAt_model_space_eq_id]
  exact congrArg (fun C ↦ C u v) (christoffelSecondKind_deSitterBilin n H x)

/-! ### 3. Exact Non-Vacuous Solution of `SatisfiesMassShellFokkerPlanck` -/

/-- Exact smooth non-equilibrium distribution
`f(x, v) = exp(-((σ² n β) / (2 m²)) x_0 - β v_0)` on `TM` over `DeSitterSpace n`. -/
@[expose] def deSitterExponentialDistribution (n : ℕ) (m σ β : ℝ)
    (p : TotalSpace (DeSitterSpace n)
      (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n))) : ℝ :=
  Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * p.1 0 - β * tangentToModel p.2 0)

theorem deSitterExponentialDistribution_def (n : ℕ) (m σ β : ℝ)
    (p : TotalSpace (DeSitterSpace n)
      (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n))) :
    deSitterExponentialDistribution n m σ β p =
      Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * p.1 0 - β * tangentToModel p.2 0) := rfl

theorem deSitterExponentialDistribution_pos (n : ℕ) (m σ β : ℝ)
    (p : TotalSpace (DeSitterSpace n)
      (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n))) :
    0 < deSitterExponentialDistribution n m σ β p :=
  Real.exp_pos _

theorem contDiff_fiber_deSitterExponentialDistribution (n : ℕ) (m σ β : ℝ)
    (x : DeSitterSpace n) :
    ContDiff ℝ ∞ (fun z : DeSitterSpace n ↦
      deSitterExponentialDistribution n m σ β
        ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) := by
  have hlin : ContDiff ℝ ∞ (fun z : DeSitterSpace n ↦
      -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0 - β * z 0) :=
    contDiff_const.sub (contDiff_const.mul (deSitterProj n 0).contDiff)
  exact Real.contDiff_exp.comp hlin

private lemma deSitterExponentialDistribution_mk {n : ℕ} (m σ β : ℝ) (x z : DeSitterSpace n) :
    deSitterExponentialDistribution n m σ β ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ =
      Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0 - β * z 0) := rfl

private theorem hasFDerivAt_fiber_deSitterExponentialDistribution
    (n : ℕ) (m σ β : ℝ) (x z : DeSitterSpace n) :
    HasFDerivAt
      (fun w : DeSitterSpace n ↦
        deSitterExponentialDistribution n m σ β
          ⟨x, (w : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩)
      ((-β * deSitterExponentialDistribution n m σ β
        ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) • deSitterProj n 0) z := by
  let c₀ : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0
  have hlin : HasFDerivAt (fun w : DeSitterSpace n ↦ c₀ - β * w 0)
      (0 - β • deSitterProj n 0) z :=
    (hasFDerivAt_const c₀ z).sub
      ((((deSitterProj n 0).hasFDerivAt (x := z)).const_mul β).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hexp := ((Real.hasDerivAt_exp (c₀ - β * z 0)).comp_hasFDerivAt z hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hexp.congr_fderiv ?_
  ext w
  simp only [smul_apply, sub_apply, zero_apply, deSitterProj, ContinuousLinearMap.proj_apply,
    smul_eq_mul, deSitterExponentialDistribution_mk, c₀]
  ring

private theorem frame_spatial_zero_sq_sum_deSitter {n : ℕ} {H : ℝ}
    (u : RestrictedFrameBundle (deSitterIsLorentzianMetric n H)
      (deSitterTimeOrientation n H) (deSitterOrientation n)) :
    (∑ i : Fin n, (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0) ^ 2) =
      (tangentToModel (frameBasisVec u 0) 0) ^ 2 - 1 := by
  let x := u.1
  let b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, DeSitterSpace n) x := u.2.1
  have hb : IsOrthochronousFrame (deSitterTimeOrientation n H) n x b := u.2.isOrthochronousFrame
  let e0_std : TangentSpace 𝓘(ℝ, DeSitterSpace n) x := deSitterStdVec n 0
  have hpair_K : ∀ K : Fin (1 + n),
      deSitterMetric n H x e0_std (b (deSitterStdVec n K)) =
        -tangentToModel (b (deSitterStdVec n K)) 0 := by
    intro K
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel e0_std) (Fin.natAdd 1 i) *
          (tangentToModel (b (deSitterStdVec n K))) (Fin.natAdd 1 i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change deSitterStdVec n 0 (Fin.natAdd 1 i) * _ = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, zero_mul]
    rw [hsp, mul_zero, add_zero]
    change -(deSitterStdVec n 0 0) * _ = _
    rw [deSitterStdVec_apply, Pi.single_eq_same, neg_one_mul]
  have hcoord : ∀ K : Fin (1 + n),
      b.symm e0_std K = -minkowskiSign n K * tangentToModel (b (deSitterStdVec n K)) 0 := by
    intro K
    have h1 := hpair_K K
    have hlhs : deSitterMetric n H x e0_std (b (deSitterStdVec n K)) =
        minkowskiSign n K * b.symm e0_std K := by
      conv_lhs => rw [← b.apply_symm_apply e0_std]
      rw [g_orthochronousFrame_sum hb, Finset.sum_eq_single K]
      · rw [deSitterStdVec_apply, Pi.single_eq_same, mul_one]
      · intro L _ hLK
        rw [deSitterStdVec_apply, Pi.single_eq_of_ne hLK, mul_zero]
      · intro h; exact absurd (Finset.mem_univ K) h
    rw [hlhs] at h1
    calc b.symm e0_std K
        = (minkowskiSign n K * minkowskiSign n K) * b.symm e0_std K := by
            rw [minkowskiSign_mul_self, one_mul]
      _ = minkowskiSign n K * (minkowskiSign n K * b.symm e0_std K) := by ring
      _ = minkowskiSign n K * (-tangentToModel (b (deSitterStdVec n K)) 0) := by rw [h1]
      _ = -minkowskiSign n K * tangentToModel (b (deSitterStdVec n K)) 0 := by ring
  have hnorm : deSitterMetric n H x e0_std e0_std = -1 := by
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel e0_std) (Fin.natAdd 1 i) *
          (tangentToModel e0_std) (Fin.natAdd 1 i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change deSitterStdVec n 0 (Fin.natAdd 1 i) * _ = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, zero_mul]
    rw [hsp, mul_zero, add_zero]
    change -(deSitterStdVec n 0 0) * (deSitterStdVec n 0 0) = -1
    rw [deSitterStdVec_apply, Pi.single_eq_same]; norm_num
  have hnorm2 : deSitterMetric n H x (b (b.symm e0_std)) (b (b.symm e0_std)) = -1 := by
    rwa [b.apply_symm_apply]
  rw [g_orthochronousFrame_sum hb, sum_fin_one_add] at hnorm2
  simp only [hcoord, minkowskiSign_zero, minkowskiSign_natAdd] at hnorm2
  have hframe : ∀ K : Fin (1 + n), frameBasisVec u K = b (deSitterStdVec n K) := fun _ ↦ rfl
  simp only [hframe]
  have hsum_eq :
      (∑ i : Fin n,
        (1 : ℝ) * (-1 * tangentToModel (b (deSitterStdVec n (Fin.natAdd 1 i))) 0) *
          (-1 * tangentToModel (b (deSitterStdVec n (Fin.natAdd 1 i))) 0)) =
      ∑ i : Fin n, (tangentToModel (b (deSitterStdVec n (Fin.natAdd 1 i))) 0) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq] at hnorm2
  linarith

/-- Hyperbolic fiber gradient squared norm of `deSitterExponentialDistribution`:
`‖grad_{ℍ_x} f‖²(u) = β² ((v_0² / m²) - 1) f(x, v)²` (`m > 0`). -/
theorem massShellFiberGradNormSq_deSitterExponential {n : ℕ} {H m σ β : ℝ} (hm : 0 < m)
    (u : RestrictedFrameBundle (deSitterIsLorentzianMetric n H)
      (deSitterTimeOrientation n H) (deSitterOrientation n)) :
    massShellFiberGradNormSq m (deSitterExponentialDistribution n m σ β) u =
      β ^ 2 * ((tangentToModel (m • frameBasisVec u 0) 0) ^ 2 / m ^ 2 - 1) *
        (deSitterExponentialDistribution n m σ β ⟨u.1, m • frameBasisVec u 0⟩) ^ 2 := by
  let v : DeSitterSpace n := tangentToModel (m • frameBasisVec u 0)
  have hf1 := (hasFDerivAt_fiber_deSitterExponentialDistribution n m σ β u.1 v).fderiv
  rw [massShellFiberGradNormSq_def]
  change (∑ i : Fin n,
      (fderiv ℝ (fun z : DeSitterSpace n ↦
          deSitterExponentialDistribution n m σ β
            ⟨u.1, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) u.1)⟩) v
        (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) ^ 2) = _
  rw [hf1]
  have hsum :
      (∑ i : Fin n,
        (((-β * deSitterExponentialDistribution n m σ β
            ⟨u.1, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) u.1)⟩) • deSitterProj n 0)
          (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) ^ 2) =
      β ^ 2 * (deSitterExponentialDistribution n m σ β
          ⟨u.1, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) u.1)⟩) ^ 2 *
        (∑ i : Fin n, (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, deSitterProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [hsum, frame_spatial_zero_sq_sum_deSitter u]
  have hm0 : m ≠ 0 := hm.ne'
  have hv0 : (tangentToModel (frameBasisVec u 0) 0) ^ 2 = (v 0) ^ 2 / m ^ 2 := by
    have hsm : v 0 = m * tangentToModel (frameBasisVec u 0) 0 := rfl
    rw [hsm]
    field_simp [hm0]
  rw [hv0]
  change _ = β ^ 2 * ((v 0) ^ 2 / m ^ 2 - 1) *
    (deSitterExponentialDistribution n m σ β
      ⟨u.1, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) u.1)⟩) ^ 2
  ring

/-- Vertical hyperbolic Laplacian of `deSitterExponentialDistribution` (`m > 0`):
`(Δ^{\mathrm{ver}}_m f)(u) = ((β² / m²)(v_0² - m²) - (n β / m²) v_0) f(x, v)`. -/
theorem massShellVerticalLaplacian_deSitterExponential {n : ℕ} {H m σ β : ℝ} (hm : 0 < m)
    (u : RestrictedFrameBundle (deSitterIsLorentzianMetric n H)
      (deSitterTimeOrientation n H) (deSitterOrientation n)) :
    massShellVerticalLaplacian m (deSitterExponentialDistribution n m σ β) u =
      ((β ^ 2 / m ^ 2) * ((tangentToModel (m • frameBasisVec u 0) 0) ^ 2 - m ^ 2) -
          ((n : ℝ) * β / m ^ 2) * (tangentToModel (m • frameBasisVec u 0) 0)) *
        deSitterExponentialDistribution n m σ β ⟨u.1, m • frameBasisVec u 0⟩ := by
  let x := u.1
  let v : DeSitterSpace n := tangentToModel (m • frameBasisVec u 0)
  have hf_all : ∀ z : DeSitterSpace n,
      fderiv ℝ (fun w : DeSitterSpace n ↦
          deSitterExponentialDistribution n m σ β
            ⟨x, (w : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) z =
        (-β * deSitterExponentialDistribution n m σ β
          ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) • deSitterProj n 0 :=
    fun z ↦ (hasFDerivAt_fiber_deSitterExponentialDistribution n m σ β x z).fderiv
  have hsecond : ∀ i : Fin n,
      fderiv ℝ (fun w : DeSitterSpace n ↦
        fderiv ℝ (fun z : DeSitterSpace n ↦
            deSitterExponentialDistribution n m σ β
              ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) w
          (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) v
        (tangentToModel (frameBasisVec u (Fin.natAdd 1 i))) =
        β ^ 2 * (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0) ^ 2 *
          deSitterExponentialDistribution n m σ β
            ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ := by
    intro i
    let ei0 : ℝ := tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0
    have hfun :
        (fun w : DeSitterSpace n ↦
          fderiv ℝ (fun z : DeSitterSpace n ↦
              deSitterExponentialDistribution n m σ β
                ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) w
            (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) =
        fun w : DeSitterSpace n ↦
          (-β * ei0) * deSitterExponentialDistribution n m σ β
            ⟨x, (w : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ := by
      ext w
      rw [hf_all w]
      simp only [smul_apply, deSitterProj, ContinuousLinearMap.proj_apply, smul_eq_mul, ei0]
      ring
    rw [hfun]
    have hd := (((hasFDerivAt_fiber_deSitterExponentialDistribution n m σ β x v).const_mul
      (-β * ei0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).fderiv
    rw [hd]
    simp only [smul_apply, deSitterProj, ContinuousLinearMap.proj_apply, smul_eq_mul, ei0]
    ring
  rw [massShellVerticalLaplacian_def]
  change (∑ i : Fin n,
      fderiv ℝ (fun w : DeSitterSpace n ↦
        fderiv ℝ (fun z : DeSitterSpace n ↦
            deSitterExponentialDistribution n m σ β
              ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) w
          (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) v
        (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)))) +
      ((n : ℝ) / m ^ 2) *
        fderiv ℝ (fun z : DeSitterSpace n ↦
            deSitterExponentialDistribution n m σ β
              ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) v v = _
  simp_rw [hsecond, hf_all v]
  simp only [smul_apply, deSitterProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum :
      (∑ i : Fin n,
        β ^ 2 * (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0) ^ 2 *
          deSitterExponentialDistribution n m σ β
            ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) =
      β ^ 2 * (∑ i : Fin n, (tangentToModel (frameBasisVec u (Fin.natAdd 1 i)) 0) ^ 2) *
        deSitterExponentialDistribution n m σ β
          ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hsum, frame_spatial_zero_sq_sum_deSitter u]
  have hm0 : m ≠ 0 := hm.ne'
  have hv0 : (tangentToModel (frameBasisVec u 0) 0) ^ 2 = (v 0) ^ 2 / m ^ 2 := by
    have hsm : v 0 = m * tangentToModel (frameBasisVec u 0) 0 := rfl
    rw [hsm]
    field_simp [hm0]
  rw [hv0]
  change _ = ((β ^ 2 / m ^ 2) * ((v 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * v 0) *
    deSitterExponentialDistribution n m σ β
      ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩
  field_simp [hm0]
  ring

/-- Geodesic spray derivative of `deSitterExponentialDistribution` on `DeSitterSpace n`:
`(𝓛_{L_m} f)(x, v) = (-(σ² n β / (2 m²)) v_0 + β H e^{2 H x_0} ∑_i v_{1+i}²) f(x, v)`. -/
theorem massShellGeodesicSprayDeriv_deSitterExponential (n : ℕ) (H m σ β : ℝ)
    (x v : DeSitterSpace n) :
    massShellGeodesicSprayDeriv (deSitterMetric n H) (deSitterExponentialDistribution n m σ β)
        ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ =
      (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * v 0 +
          β * H * Real.exp (2 * H * x 0) * ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2) *
        deSitterExponentialDistribution n m σ β
          ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ := by
  rw [massShellGeodesicSprayDeriv_def, observerDirectionalDeriv_def]
  change mvfderiv 𝓘(ℝ, DeSitterSpace n)
        (fun y : DeSitterSpace n ↦
          deSitterExponentialDistribution n m σ β
            ⟨y, (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symmL ℝ
              y ((trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n))
                x).continuousLinearMapAt ℝ x (deSitterToTangent x v))⟩)
        x (deSitterToTangent x v) +
      fderiv ℝ (fun z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x ↦
          deSitterExponentialDistribution n m σ β ⟨x, z⟩)
        (deSitterToTangent x v)
        (0 - (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symmL ℝ x
          (christoffelMap (Module.finBasis ℝ (DeSitterSpace n))
            ((deSitterMetric n H).leviCivitaConnection.isCovariantDerivativeOn
              (s := (trivializationAt (DeSitterSpace n)
                (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).baseSet))
            x (deSitterToTangent x v)
            ((trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n))
              x).continuousLinearMapAt ℝ x (deSitterToTangent x v)))) = _
  let α_coeff : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2))
  have hbase_fun :
      (fun y : DeSitterSpace n ↦
        deSitterExponentialDistribution n m σ β
          ⟨y, (trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).symmL ℝ
            y v⟩) =
      fun y : DeSitterSpace n ↦ Real.exp (α_coeff * y 0 - β * v 0) := by
    ext y
    rw [trivializationAt_deSitter_symmL]
    rfl
  have hGamma :
      christoffelMap (Module.finBasis ℝ (DeSitterSpace n))
        ((deSitterMetric n H).leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt (DeSitterSpace n)
            (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x).baseSet))
        x (deSitterToTangent x v) v =
      deSitterChristoffel n H x v v :=
    christoffelMap_deSitterMetric n H x v v
  rw [trivializationAt_deSitter_clmAt, hbase_fun, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_eq_fderiv, zero_sub, hGamma, trivializationAt_deSitter_symmL]
  have hbase_hd :
      HasFDerivAt (fun y : DeSitterSpace n ↦ Real.exp (α_coeff * y 0 - β * v 0))
        ((α_coeff * deSitterExponentialDistribution n m σ β
          ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) • deSitterProj n 0) x := by
    have hlin : HasFDerivAt (fun y : DeSitterSpace n ↦ α_coeff * y 0 - β * v 0)
        (α_coeff • deSitterProj n 0 - 0) x :=
      ((((deSitterProj n 0).hasFDerivAt (x := x)).const_mul α_coeff).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).sub
        (hasFDerivAt_const (β * v 0) x)
    have hexp := ((Real.hasDerivAt_exp (α_coeff * x 0 - β * v 0)).comp_hasFDerivAt x
      hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hexp.congr_fderiv ?_
    ext u
    simp only [smul_apply, sub_apply, zero_apply, deSitterProj, ContinuousLinearMap.proj_apply,
      smul_eq_mul, deSitterExponentialDistribution_mk, α_coeff]
    ring
  have hfib_hd := (hasFDerivAt_fiber_deSitterExponentialDistribution n m σ β x v).fderiv
  change fderiv ℝ (fun y : DeSitterSpace n ↦ Real.exp (α_coeff * y 0 - β * v 0)) x v +
      fderiv ℝ (fun z : DeSitterSpace n ↦
          deSitterExponentialDistribution n m σ β
            ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) v
        (-(deSitterChristoffel n H x v v)) = _
  rw [hbase_hd.fderiv, hfib_hd]
  simp only [smul_apply, map_neg, deSitterProj, ContinuousLinearMap.proj_apply,
    smul_eq_mul, deSitterChristoffel_zero, α_coeff, ← sq]
  ring

/-- **Exact Non-Vacuous Solution of `SatisfiesMassShellFokkerPlanck` on Flat-FLRW / de Sitter
Spacetime**:
For any spatial dimension `n : ℕ`, positive mass `m > 0`, diffusion constant `σ : ℝ`, and inverse
temperature parameter `β : ℝ`, the smooth positive distribution
`deSitterExponentialDistribution n m σ β` satisfies the relativistic mass-shell Fokker–Planck
equation `(𝓛_{L_m} - (σ² / 2) Δ^{\mathrm{ver}}_m) f = 0` on `DeSitterSpace n` with Hubble expansion
rate `H = σ² β / (2 m²)`. -/
theorem satisfiesMassShellFokkerPlanck_deSitterExponential (n : ℕ) {m : ℝ} (hm : 0 < m)
    (σ β : ℝ) :
    let H : ℝ := σ ^ 2 * β / (2 * m ^ 2)
    SatisfiesMassShellFokkerPlanck
      (hg := deSitterIsLorentzianMetric n H)
      (τ_or := deSitterTimeOrientation n H)
      (o := deSitterOrientation n)
      (deSitterMetric n H) m σ
      (deSitterExponentialDistribution n m σ β) := by
  intro H u
  let x : DeSitterSpace n := u.1
  let v : DeSitterSpace n := tangentToModel (m • frameBasisVec u 0)
  have hm0 : m ≠ 0 := hm.ne'
  have hnorm_u0 : deSitterMetric n H x (frameBasisVec u 0) (frameBasisVec u 0) = -1 := by
    rw [g_frameBasisVec u 0 0]
    simp [minkowskiMetricMatrix_def, minkowskiSign_zero]
  have hnorm_v :
      deSitterMetric n H x (m • frameBasisVec u 0) (m • frameBasisVec u 0) = -(m ^ 2) := by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hnorm_u0]
    ring
  rw [deSitterMetric_apply] at hnorm_v
  have hsp_v : Real.exp (2 * H * x 0) * ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2 =
      (v 0) ^ 2 - m ^ 2 := by
    have hsq : (∑ i : Fin n, v (Fin.natAdd 1 i) * v (Fin.natAdd 1 i)) =
        ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    change -(v 0) * (v 0) + Real.exp (2 * H * x 0) *
      ∑ i : Fin n, v (Fin.natAdd 1 i) * v (Fin.natAdd 1 i) = -(m ^ 2) at hnorm_v
    rw [hsq] at hnorm_v
    linarith
  change massShellGeodesicSprayDeriv (deSitterMetric n H)
      (deSitterExponentialDistribution n m σ β)
      ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ =
    (σ ^ 2 / 2) * massShellVerticalLaplacian m (deSitterExponentialDistribution n m σ β) u
  rw [massShellGeodesicSprayDeriv_deSitterExponential,
    massShellVerticalLaplacian_deSitterExponential hm u]
  change (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * v 0 +
      β * H * Real.exp (2 * H * x 0) * ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2) *
      deSitterExponentialDistribution n m σ β ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩ =
    (σ ^ 2 / 2) *
      (((β ^ 2 / m ^ 2) * ((v 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * v 0) *
        deSitterExponentialDistribution n m σ β ⟨x, (v : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩)
  have hassoc : β * H * Real.exp (2 * H * x 0) * ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2 =
      β * H * (Real.exp (2 * H * x 0) * ∑ i : Fin n, (v (Fin.natAdd 1 i)) ^ 2) := by ring
  rw [hassoc, hsp_v]
  dsimp only [H]
  field_simp [hm0]
  ring

/-! ### 4. Polynomial-Exponential `L¹` Domination & Strict Positivity on Hyperbolic Fibers -/

/-- `t ↦ exp(-a |t|)` is integrable on `(ℝ, volume)` for every `a > 0`. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]

/-- `w ↦ exp(-a ∑_i |w_i|)` is integrable on `(Fin n → ℝ, volume)` for every `a > 0`. -/
theorem integrable_exp_neg_mul_sum_abs (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : Fin n → ℝ ↦ Real.exp (-a * ∑ i : Fin n, |w i|)) volume := by
  have hprod : Integrable (fun w : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * |w i|))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_abs ha
  have hfun : (fun w : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * |w i|)) =
      fun w : Fin n → ℝ ↦ Real.exp (-a * ∑ i : Fin n, |w i|) := by
    ext w
    rw [← Real.exp_sum, Finset.mul_sum]
  rwa [hfun] at hprod

lemma abs_coord_le_massShellTimeCoord {n : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Fin n → ℝ) (i : Fin n) :
    |w i| ≤ massShellTimeCoord m w := by
  rw [← Real.sqrt_sq_eq_abs, massShellTimeCoord_def]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (w i) ^ 2 ≤ ∑ j : Fin n, (w j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  linarith [sq_pos_of_pos hm]

/-- Master `L¹` domination lemma on `(Fin n → ℝ, volume)`: for `m > 0`, `c > 0`, and every `k : ℕ`,
`w ↦ (massShellTimeCoord m w)^k * exp(-c * massShellTimeCoord m w)` is integrable. -/
theorem integrable_pow_massShellTimeCoord_mul_exp (n : ℕ) {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (k : ℕ) :
    Integrable
      (fun w : Fin n → ℝ ↦ (massShellTimeCoord m w) ^ k * Real.exp (-c * massShellTimeCoord m w))
      volume := by
  let a : ℝ := c / (2 * ((n : ℝ) + 1))
  have ha_pos : 0 < a := div_pos hc (by positivity)
  let η : ℝ := c / (2 * ((k : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hc (by positivity)
  have hdom : Integrable
      (fun w : Fin n → ℝ ↦ (η⁻¹ ^ k) * Real.exp (-a * ∑ i : Fin n, |w i|)) volume :=
    (integrable_exp_neg_mul_sum_abs n ha_pos).const_mul (η⁻¹ ^ k)
  have hcont : Continuous
      (fun w : Fin n → ℝ ↦
        (massShellTimeCoord m w) ^ k * Real.exp (-c * massShellTimeCoord m w)) :=
    ((contDiff_massShellTimeCoord hm).continuous.pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (contDiff_massShellTimeCoord hm).continuous))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  set R := massShellTimeCoord m w
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  have hnn : 0 ≤ R ^ k * Real.exp (-c * R) :=
    mul_nonneg (pow_nonneg hR_pos.le k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have h_lin : η * R ≤ Real.exp (η * R) := by
    linarith [Real.add_one_le_exp (η * R)]
  have h_pow : (η * R) ^ k ≤ Real.exp ((k : ℝ) * (η * R)) := by
    calc (η * R) ^ k
        ≤ (Real.exp (η * R)) ^ k := pow_le_pow_left₀ (by positivity) h_lin k
      _ = Real.exp ((k : ℝ) * (η * R)) := by
          rw [← Real.exp_nat_mul]
  have hk_le : (k : ℝ) * (η * R) ≤ (c / 2) * R := by
    have hk1 : (k : ℝ) * η ≤ c / 2 := by
      dsimp only [η]
      have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [hc.le]
    nlinarith [hR_pos.le]
  have hR_bound : R ^ k * Real.exp (-c * R) ≤ (η⁻¹ ^ k) * Real.exp (-(c / 2) * R) := by
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have h1 : R ^ k = (η⁻¹ ^ k) * (η * R) ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hη_ne, one_pow, one_mul]
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (η * R) ^ k * Real.exp (-c * R)
        ≤ Real.exp ((k : ℝ) * (η * R)) * Real.exp (-c * R) :=
          mul_le_mul_of_nonneg_right h_pow (Real.exp_pos _).le
      _ ≤ Real.exp ((c / 2) * R) * Real.exp (-c * R) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk_le) (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * R) := by
          rw [← Real.exp_add]
          ring_nf
  have hsum_abs : a * ∑ i : Fin n, |w i| ≤ (c / 2) * R := by
    have hsum_le : (∑ i : Fin n, |w i|) ≤ (n : ℝ) * R := by
      calc (∑ i : Fin n, |w i|)
          ≤ ∑ _ : Fin n, R := Finset.sum_le_sum fun i _ ↦ abs_coord_le_massShellTimeCoord hm w i
        _ = (n : ℝ) * R := by simp
    dsimp only [a]
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have han : c / (2 * ((n : ℝ) + 1)) * (n : ℝ) ≤ c / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [hc.le]
    nlinarith [hR_pos.le]
  refine hR_bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith

/-- Strict positivity of `∫_{ℝ^n} exp(-c √(m² + ‖w‖²)) dw` for `m > 0` and `c > 0`. -/
theorem integral_exp_neg_massShellTimeCoord_pos (n : ℕ) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    0 < ∫ w : Fin n → ℝ, Real.exp (-c * massShellTimeCoord m w) ∂volume := by
  have hint : Integrable (fun w : Fin n → ℝ ↦ Real.exp (-c * massShellTimeCoord m w)) volume := by
    simpa using integrable_pow_massShellTimeCoord_mul_exp n hm hc 0
  exact integral_exp_pos hint

/-- Any continuous function `φ : (Fin n → ℝ) → ℝ` bounded by
`C * (massShellTimeCoord m w)^k * exp(-c * massShellTimeCoord m w)` (`m > 0`, `c > 0`) is
integrable with respect to `volume`. -/
theorem integrable_of_le_pow_massShellTimeCoord_mul_exp {n : ℕ} {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (C : ℝ) (k : ℕ) {φ : (Fin n → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_le : ∀ w : Fin n → ℝ,
      |φ w| ≤ C * (massShellTimeCoord m w) ^ k * Real.exp (-c * massShellTimeCoord m w)) :
    Integrable φ volume := by
  refine ((integrable_pow_massShellTimeCoord_mul_exp n hm hc k).const_mul C).mono'
    hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact hφ_le w

/-- Coordinate norm bound for `deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)`. -/
lemma norm_deSitterFrameRaw_massShell_le {n : ℕ} (H : ℝ) (x : DeSitterSpace n)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    ‖deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)‖ ≤
      max 1 (Real.exp (-H * x 0)) * massShellTimeCoord m w := by
  have hR_nn : 0 ≤ massShellTimeCoord m w := (massShellTimeCoord_pos hm w).le
  have hM_nn : 0 ≤ max 1 (Real.exp (-H * x 0)) := le_trans zero_le_one (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_nn hR_nn)]
  rintro ⟨_ | i, hi⟩
  · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
    rw [h0, Real.norm_eq_abs, deSitterFrameRaw_zero, prependCoord_zero, abs_of_nonneg hR_nn]
    exact le_mul_of_one_le_left hR_nn (le_max_left _ _)
  · have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
      Fin.ext (Nat.add_comm i 1)
    rw [hK, Real.norm_eq_abs, deSitterFrameRaw_natAdd, prependCoord_natAdd, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (le_max_right _ _) (abs_coord_le_massShellTimeCoord hm w _)
      (abs_nonneg _) hM_nn

/-- Value of `deSitterExponentialDistribution` in the `deSitterFrameEquiv` mass-shell chart:
`f(x, v(w)) = exp(-((σ² n β) / (2 m²)) x_0) * exp(-β * massShellTimeCoord m w)`. -/
theorem deSitterExponential_coord_eq (n : ℕ) (H : ℝ) {m : ℝ} (hm : 0 < m) (σ β : ℝ)
    (x : DeSitterSpace n) (w : Fin n → ℝ) :
    deSitterExponentialDistribution n m σ β
        ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H)
          (isOrthochronousFrame_deSitterFrameEquiv n H x) hm w).1⟩ =
      Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
        Real.exp (-β * massShellTimeCoord m w) := by
  rw [massShellCoordHomeomorph_apply_coe]
  have hv0 : tangentToModel
      (deSitterFrameEquiv n H x (prependCoord (massShellTimeCoord m w) w)) 0 =
      massShellTimeCoord m w := by
    change deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w) 0 = _
    rw [deSitterFrameRaw_zero, prependCoord_zero]
  simp only [deSitterExponentialDistribution, hv0, ← Real.exp_add]
  ring_nf

/-- Linear-moment integrability on `(U^m_x M, σ^m_x)` for `deSitterExponentialDistribution`
(`m > 0`, `β > 0`). -/
theorem integrable_moment1_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (σ : ℝ) (x : DeSitterSpace n)
    (α : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →ₗ[ℝ] ℝ) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α v.1 * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩)
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  rw [integrable_massShellHyperbolicMeasure_iff (deSitterIsLorentzianMetric n H) hb hm]
  let α_raw : DeSitterSpace n →ₗ[ℝ] ℝ := α
  let αE : DeSitterSpace n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap α_raw
  let M_x : ℝ := max 1 (Real.exp (-H * x 0))
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  have hcont_V : Continuous (fun w : Fin n → ℝ ↦
      deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
    refine (deSitterFrameRaw n H x).toLinearMap.continuous_of_finiteDimensional.comp ?_
    rw [continuous_pi_iff]
    rintro ⟨_ | i, hi⟩
    · exact (contDiff_massShellTimeCoord hm).continuous
    · exact continuous_apply (⟨i, by omega⟩ : Fin n)
  have hcont : Continuous (fun w : Fin n → ℝ ↦
      (m / massShellTimeCoord m w) •
        (α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1 *
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)) := by
    have hdens : Continuous (fun w : Fin n → ℝ ↦ m / massShellTimeCoord m w) :=
      continuous_const.div (contDiff_massShellTimeCoord hm).continuous
        fun w ↦ (massShellTimeCoord_pos hm w).ne'
    have hα : Continuous (fun w : Fin n → ℝ ↦
        α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) := by
      have heq : (fun w : Fin n → ℝ ↦
          α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) =
          αE ∘ (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]; exact αE.continuous.comp hcont_V
    have hf : Continuous (fun w : Fin n → ℝ ↦
        deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) := by
      have heq : (fun w : Fin n → ℝ ↦
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) =
          (fun z : DeSitterSpace n ↦
            deSitterExponentialDistribution n m σ β
              ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) ∘
            (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]
      exact (contDiff_fiber_deSitterExponentialDistribution n m σ β x).continuous.comp hcont_V
    exact hdens.smul (hα.mul hf)
  refine integrable_of_le_pow_massShellTimeCoord_mul_exp hm hβ
    (m * ‖αE‖ * M_x * C_x) 0 hcont fun w ↦ ?_
  rw [smul_eq_mul, pow_zero, mul_one, deSitterExponential_coord_eq n H hm σ β x w]
  have hR_pos : 0 < massShellTimeCoord m w := massShellTimeCoord_pos hm w
  have hα_le : |α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1| ≤
      ‖αE‖ * (M_x * massShellTimeCoord m w) := by
    rw [massShellCoordHomeomorph_apply_coe]
    calc |αE (deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w))|
        ≤ ‖αE‖ * ‖deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)‖ :=
          αE.le_opNorm _
      _ ≤ ‖αE‖ * (M_x * massShellTimeCoord m w) :=
          mul_le_mul_of_nonneg_left (norm_deSitterFrameRaw_massShell_le H x hm w) (norm_nonneg _)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos), abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc (m / massShellTimeCoord m w) *
        (|α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1| *
          (C_x * Real.exp (-β * massShellTimeCoord m w)))
      ≤ (m / massShellTimeCoord m w) *
          ((‖αE‖ * (M_x * massShellTimeCoord m w)) *
            (C_x * Real.exp (-β * massShellTimeCoord m w))) := by
        gcongr
    _ = (m * ‖αE‖ * M_x * C_x) * Real.exp (-β * massShellTimeCoord m w) := by
        have hR_ne : massShellTimeCoord m w ≠ 0 := hR_pos.ne'
        field_simp [hR_ne]

/-- Quadratic-moment integrability on `(U^m_x M, σ^m_x)` for `deSitterExponentialDistribution`
(`m > 0`, `β > 0`). -/
theorem integrable_moment2_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (σ : ℝ) (x : DeSitterSpace n)
    (α γ : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →ₗ[ℝ] ℝ) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α v.1 * γ v.1 * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩)
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  rw [integrable_massShellHyperbolicMeasure_iff (deSitterIsLorentzianMetric n H) hb hm]
  let α_raw : DeSitterSpace n →ₗ[ℝ] ℝ := α
  let γ_raw : DeSitterSpace n →ₗ[ℝ] ℝ := γ
  let αE : DeSitterSpace n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap α_raw
  let γE : DeSitterSpace n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap γ_raw
  let M_x : ℝ := max 1 (Real.exp (-H * x 0))
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  have hcont_V : Continuous (fun w : Fin n → ℝ ↦
      deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
    refine (deSitterFrameRaw n H x).toLinearMap.continuous_of_finiteDimensional.comp ?_
    rw [continuous_pi_iff]
    rintro ⟨_ | i, hi⟩
    · exact (contDiff_massShellTimeCoord hm).continuous
    · exact continuous_apply (⟨i, by omega⟩ : Fin n)
  have hcont : Continuous (fun w : Fin n → ℝ ↦
      (m / massShellTimeCoord m w) •
        (α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1 *
          γ (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1 *
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)) := by
    have hdens : Continuous (fun w : Fin n → ℝ ↦ m / massShellTimeCoord m w) :=
      continuous_const.div (contDiff_massShellTimeCoord hm).continuous
        fun w ↦ (massShellTimeCoord_pos hm w).ne'
    have hα : Continuous (fun w : Fin n → ℝ ↦
        α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) := by
      have heq : (fun w : Fin n → ℝ ↦
          α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) =
          αE ∘ (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]; exact αE.continuous.comp hcont_V
    have hγ : Continuous (fun w : Fin n → ℝ ↦
        γ (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) := by
      have heq : (fun w : Fin n → ℝ ↦
          γ (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) =
          γE ∘ (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]; exact γE.continuous.comp hcont_V
    have hf : Continuous (fun w : Fin n → ℝ ↦
        deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) := by
      have heq : (fun w : Fin n → ℝ ↦
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) =
          (fun z : DeSitterSpace n ↦
            deSitterExponentialDistribution n m σ β
              ⟨x, (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) x)⟩) ∘
            (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]
      exact (contDiff_fiber_deSitterExponentialDistribution n m σ β x).continuous.comp hcont_V
    exact hdens.smul ((hα.mul hγ).mul hf)
  refine integrable_of_le_pow_massShellTimeCoord_mul_exp hm hβ
    (m * ‖αE‖ * ‖γE‖ * M_x ^ 2 * C_x) 1 hcont fun w ↦ ?_
  rw [smul_eq_mul, pow_one, deSitterExponential_coord_eq n H hm σ β x w]
  have hR_pos : 0 < massShellTimeCoord m w := massShellTimeCoord_pos hm w
  have hα_le : |α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1| ≤
      ‖αE‖ * (M_x * massShellTimeCoord m w) := by
    rw [massShellCoordHomeomorph_apply_coe]
    exact (αE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_deSitterFrameRaw_massShell_le H x hm w) (norm_nonneg _))
  have hγ_le : |γ (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1| ≤
      ‖γE‖ * (M_x * massShellTimeCoord m w) := by
    rw [massShellCoordHomeomorph_apply_coe]
    exact (γE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_deSitterFrameRaw_massShell_le H x hm w) (norm_nonneg _))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos),
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc (m / massShellTimeCoord m w) *
        ((|α (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1| *
            |γ (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1|) *
          (C_x * Real.exp (-β * massShellTimeCoord m w)))
      ≤ (m / massShellTimeCoord m w) *
          (((‖αE‖ * (M_x * massShellTimeCoord m w)) *
              (‖γE‖ * (M_x * massShellTimeCoord m w))) *
            (C_x * Real.exp (-β * massShellTimeCoord m w))) := by
        gcongr
    _ = (m * ‖αE‖ * ‖γE‖ * M_x ^ 2 * C_x) * massShellTimeCoord m w *
          Real.exp (-β * massShellTimeCoord m w) := by
        have hR_ne : massShellTimeCoord m w ≠ 0 := hR_pos.ne'
        field_simp [hR_ne]

/-- Exact closed-form evaluation and strict positivity of the temporal particle-current integral
`∫_{U^m_x M} v_0 f(x, v) dσ^m_x(v) = m exp(-((σ² n β) / (2 m²)) x_0) ∫_{ℝ^n} exp(-β v⁰(w)) dw > 0`
for `m > 0` and `β > 0`. -/
theorem integral_massShellFiber_zero_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n) :
    (∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
        tangentToModel v.1 0 * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x) =
      m * Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
        ∫ w : Fin n → ℝ, Real.exp (-β * massShellTimeCoord m w) ∂volume) ∧
    0 < ∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
        tangentToModel v.1 0 * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x) := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  have heq :
      ∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
          tangentToModel v.1 0 * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩
          ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
            (deSitterTimeOrientation n H) hm x) =
        m * Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
          ∫ w : Fin n → ℝ, Real.exp (-β * massShellTimeCoord m w) ∂volume := by
    rw [integral_massShellHyperbolicMeasure_eq (deSitterIsLorentzianMetric n H) hb hm]
    have hcongr :
        (fun w : Fin n → ℝ ↦
          (m / massShellTimeCoord m w) •
            (tangentToModel
                (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1 0 *
              deSitterExponentialDistribution n m σ β
                ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)) =
        fun w : Fin n → ℝ ↦
          (m * Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)) *
            Real.exp (-β * massShellTimeCoord m w) := by
      ext w
      rw [smul_eq_mul, deSitterExponential_coord_eq n H hm σ β x w,
        massShellCoordHomeomorph_apply_coe]
      have hv0 : tangentToModel
          (deSitterFrameEquiv n H x (prependCoord (massShellTimeCoord m w) w)) 0 =
          massShellTimeCoord m w := by
        change deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w) 0 = _
        rw [deSitterFrameRaw_zero, prependCoord_zero]
      rw [hv0]
      have hR_ne : massShellTimeCoord m w ≠ 0 := (massShellTimeCoord_pos hm w).ne'
      field_simp [hR_ne]
    rw [hcongr, integral_const_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos (mul_pos hm (Real.exp_pos _)) (integral_exp_neg_massShellTimeCoord_pos n hm hβ)

end Papers.arxiv_2403_12270
