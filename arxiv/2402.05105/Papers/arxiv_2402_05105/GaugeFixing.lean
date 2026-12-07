module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v3), https://arxiv.org/abs/2402.05105v3, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.Defs
public import Papers.arxiv_2402_05105.GalileiBargmann
public import Papers.arxiv_2402_05105.InvariantFields
public import Papers.arxiv_2402_05105.HamiltonJacobi
public import Papers.arxiv_2402_05105.CometricParametrization
public import Papers.arxiv_2402_05105.Parametrization
public import TauCeti.Geometry.Manifold.Boundary.Basic

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Gauge Fixing of the Locally Galilei-Invariant Potential (Section 3 & Theorem 1)

This module formalizes Section 3 (`\label{sec:gauge_phi_hat_0}`, Eqs. 3.1–3.10) and Theorem 1 of
von Blanckenburg and Schwartz (`arXiv:2402.05105v3`),
together with the converse local completeness directions of Theorems 2 and 3
(`\label{thm:param_TTNC}` and `\label{thm:param_TTNC_Sigma}`):

1. **Type I and Type II potential transformation formulas (Eqs. 3.1, 3.2, 3.5, 3.6)**:
   exact transformation laws of the locally Galilei-invariant potential `φ̂` under Type I
   (`a ↦ a + dχ`) and Type II (`a ↦ a - L_ζ τ`) gauge transformations.
2. **Local Frobenius coordinates (`exists_frobeniusChart`)**: on any twistless-torsional Galilei
   manifold (`τ ∧ dτ = 0`), local existence of coordinates `(t, x^a)` and a nowhere-vanishing
   integrating factor `f` such that `τ = f dt`.
3. **Section 3.2 spacelike gauge transformation & repaired Eq. (3.10)**: coordinate evaluation
   `L_λ τ = (λ^a ∂_a f / f) τ` (Eqs. 3.7–3.8), the repaired formula
   `λ^a = φ̂ δ^{ab} ∂_b ln f / ∑_c (∂_c ln f)^2` solving `λ^a ∂_a ln f = φ̂` (Eq. 3.9) on the
   locus `dτ ≠ 0`, and compiling counterexamples to the unadjusted square-root denominator in
   Eq. (3.10) and to the `∂_a f(x₀) = 0` boundary case.
4. **Local gauge fixing of `φ̂` to zero and Theorem 1 (`thm_Bargmann_gauge_v_0_typeI`,
   `thm_Bargmann_gauge_v_0_typeII`, `thm_Bargmann_gauge_v_0_typeI_closed`)**: solving the
   associated Hamilton--Jacobi PDEs (`HamiltonJacobi.lean`) for finitely differentiable and
   smooth fields to find a gauge-equivalent Bargmann form and unit timelike vector field `v` with
   `a_v = 0` (`v = v̂`, `φ̂ = 0`), plus closure `dã_v = 0` in Type I.
5. **Converse local parametrisations of TTNC geometries (`thm_param_TTNC_converse`,
   `thm_param_TTNC_Sigma_converse`)**: showing every TTNC geometry locally arises from `(h, v)`
   and from `(Σ, γ)` up to Type I or Type II gauge transformations.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section PotentialTransformations

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
  {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)

/-- **Type I transformation of the locally Galilei-invariant potential** (Eq. 3.1):
under `a ↦ a + dχ`, `φ̂` transforms as `φ̂ ↦ φ̂ + dχ(v̂) + (1/2) h(dχ, dχ)`. -/
theorem BargmannForm.invariantPotentialOn_typeIGauge
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ)
    (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    (B.typeIGauge χ hχ).invariantPotentialOn U v x =
      B.invariantPotentialOn U v x +
        mextDeriv (RoughForm.ofFunction I χ) x ![B.invariantVectorFieldOn U v x] +
        (1 / 2 : ℝ) * G.spaceMetric x
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x)
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) := by
  set a := covectorAt (B.rep U v) x
  set dχ := covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x
  have hrep : covectorAt ((B.typeIGauge χ hχ).rep U v) x = a + dχ := by
    ext w
    simp [covectorAt_apply, a, dχ]
  have h1 : (B.typeIGauge χ hχ).rep U v x ![v x] = a (v x) + dχ (v x) := by
    rw [← covectorAt_apply, hrep, add_apply]
  have h2 : G.spaceMetric x (covectorAt ((B.typeIGauge χ hχ).rep U v) x)
      (covectorAt ((B.typeIGauge χ hχ).rep U v) x) =
      G.spaceMetric x a a + 2 * G.spaceMetric x dχ a + G.spaceMetric x dχ dχ := by
    rw [hrep]
    simp only [map_add, add_apply]
    rw [G.spaceMetric_symm x a dχ]
    ring
  have hdχ_vhat : dχ (B.invariantVectorFieldOn U v x) = dχ (v x) + G.spaceMetric x dχ a := by
    rw [BargmannForm.invariantVectorFieldOn_def, map_add, G.apply_sharp, G.spaceMetric_symm x a dχ]
  rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
    ← covectorAt_apply (mextDeriv (RoughForm.ofFunction I χ)) x (B.invariantVectorFieldOn U v x),
    ← covectorAt_apply (B.rep U v) x (v x), h1, h2, hdχ_vhat]
  change a (v x) + dχ (v x) +
      (1 / 2 : ℝ) * (G.spaceMetric x a a + 2 * G.spaceMetric x dχ a + G.spaceMetric x dχ dχ) =
    a (v x) + (1 / 2 : ℝ) * G.spaceMetric x a a + (dχ (v x) + G.spaceMetric x dχ a) +
      (1 / 2 : ℝ) * G.spaceMetric x dχ dχ
  ring

/-- **Type II transformation of the locally Galilei-invariant potential** (Eq. 3.5):
under `a ↦ a - L_ζ τ`, `φ̂` transforms as
`φ̂ ↦ φ̂ - (L_ζ τ)(v̂) + (1/2) h(L_ζ τ, L_ζ τ)`. -/
theorem BargmannForm.invariantPotentialOn_typeIIGauge
    (ζ : ∀ x : M, TangentSpace I x)
    (hζ : ContMDiff I I.tangent (r + 1) (fun x ↦ (ζ x : TangentBundle I M)))
    (U : Set M) (v : ∀ x : M, TangentSpace I x) (x : M) :
    (B.typeIIGauge ζ hζ).invariantPotentialOn U v x =
      B.invariantPotentialOn U v x -
        mlieDerivForm ζ G.clockForm x ![B.invariantVectorFieldOn U v x] +
        (1 / 2 : ℝ) * G.spaceMetric x
          (covectorAt (mlieDerivForm ζ G.clockForm) x)
          (covectorAt (mlieDerivForm ζ G.clockForm) x) := by
  set a := covectorAt (B.rep U v) x
  set Lζ := covectorAt (mlieDerivForm ζ G.clockForm) x
  have hrep : covectorAt ((B.typeIIGauge ζ hζ).rep U v) x = a - Lζ := by
    ext w
    simp [covectorAt_apply, a, Lζ]
  have h1 : (B.typeIIGauge ζ hζ).rep U v x ![v x] = a (v x) - Lζ (v x) := by
    rw [← covectorAt_apply, hrep, sub_apply]
  have h2 : G.spaceMetric x (covectorAt ((B.typeIIGauge ζ hζ).rep U v) x)
      (covectorAt ((B.typeIIGauge ζ hζ).rep U v) x) =
      G.spaceMetric x a a - 2 * G.spaceMetric x Lζ a + G.spaceMetric x Lζ Lζ := by
    rw [hrep]
    simp only [map_sub, sub_apply]
    rw [G.spaceMetric_symm x a Lζ]
    ring
  have hL_vhat : Lζ (B.invariantVectorFieldOn U v x) = Lζ (v x) + G.spaceMetric x Lζ a := by
    rw [BargmannForm.invariantVectorFieldOn_def, map_add, G.apply_sharp, G.spaceMetric_symm x a Lζ]
  rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
    ← covectorAt_apply (mlieDerivForm ζ G.clockForm) x (B.invariantVectorFieldOn U v x)]
  change (B.typeIIGauge ζ hζ).rep U v x ![v x] +
      (1 / 2 : ℝ) * G.spaceMetric x (covectorAt ((B.typeIIGauge ζ hζ).rep U v) x)
        (covectorAt ((B.typeIIGauge ζ hζ).rep U v) x) =
    (B.rep U v x) ![v x] + (1 / 2 : ℝ) * G.spaceMetric x a a -
      Lζ (B.invariantVectorFieldOn U v x) + (1 / 2 : ℝ) * G.spaceMetric x Lζ Lζ
  rw [h1, h2, hL_vhat, ← covectorAt_apply]
  change a (v x) - Lζ (v x) +
      (1 / 2 : ℝ) * (G.spaceMetric x a a - 2 * G.spaceMetric x Lζ a + G.spaceMetric x Lζ Lζ) =
    a (v x) + (1 / 2 : ℝ) * G.spaceMetric x a a - (Lζ (v x) + G.spaceMetric x Lζ a) +
      (1 / 2 : ℝ) * G.spaceMetric x Lζ Lζ
  ring

/-- **Decomposed Type II transformation of `φ̂` for `ζ = -χ v + λ` with `λ` spacelike** (Eq. 3.5):
`φ̂ ↦ φ̂ + dχ(v̂) + (1/2) h(dχ, dχ) - dτ(ζ, v̂) - h(dτ(ζ, ·), dχ) + (1/2) h(dτ(ζ, ·), dτ(ζ, ·))`. -/
theorem BargmannForm.invariantPotentialOn_typeIIGauge_decomp
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ)
    (v : ∀ x : M, TangentSpace I x) (hv : G.IsUnitTimelike v)
    (hv_smooth : ContMDiff I I.tangent (r + 1) (fun x ↦ (v x : TangentBundle I M)))
    (lam : ∀ x : M, TangentSpace I x) (hlam : G.IsSpacelike lam)
    (hlam_smooth : ContMDiff I I.tangent (r + 1) (fun x ↦ (lam x : TangentBundle I M)))
    (U : Set M) (x : M) :
    let ζ : ∀ y : M, TangentSpace I y := fun y ↦ (-χ y) • v y + lam y
    have hζ : ContMDiff I I.tangent (r + 1) (fun y ↦ (ζ y : TangentBundle I M)) :=
      (hχ.neg.smul_section hv_smooth).add_section hlam_smooth
    (B.typeIIGauge ζ hζ).invariantPotentialOn U v x =
      B.invariantPotentialOn U v x +
        mextDeriv (RoughForm.ofFunction I χ) x ![B.invariantVectorFieldOn U v x] +
        (1 / 2 : ℝ) * G.spaceMetric x
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x)
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) -
        (mextDeriv G.clockForm).interior ζ x ![B.invariantVectorFieldOn U v x] -
        G.spaceMetric x
          (covectorAt ((mextDeriv G.clockForm).interior ζ) x)
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) +
        (1 / 2 : ℝ) * G.spaceMetric x
          (covectorAt ((mextDeriv G.clockForm).interior ζ) x)
          (covectorAt ((mextDeriv G.clockForm).interior ζ) x) := by
  intro ζ hζ
  rw [B.invariantPotentialOn_typeIIGauge ζ hζ U v x]
  have hτ1 : IsSmoothForm I 1 G.clockForm :=
    G.clockForm_smooth.of_le (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
  have hζ1 : MDifferentiable I I.tangent (fun y ↦ (ζ y : TangentBundle I M)) :=
    hζ.mdifferentiable (by simp)
  have hcartan : mlieDerivForm ζ G.clockForm =
      (mextDeriv G.clockForm).interior ζ - mextDeriv (RoughForm.ofFunction I χ) := by
    have hc := mlieDerivForm_eq_interior_mextDeriv_add
      (((isSmoothForm_def 1 _).mp hτ1).mdifferentiable one_ne_zero) hζ1
    have hι : G.clockForm.interior ζ = -RoughForm.ofFunction I χ := by
      ext y w
      have hw : ![ζ y] = Matrix.vecCons (ζ y) w := by ext i; fin_cases i; rfl
      rw [RoughForm.interior_apply, ← hw, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        RoughForm.ofFunction_apply]
      dsimp only [ζ]
      have hlin : G.clockForm y ![(-χ y) • v y + lam y] =
          (-χ y) * G.clockForm y ![v y] + G.clockForm y ![lam y] := by
        rw [← covectorAt_apply, map_add, map_smul, smul_eq_mul, covectorAt_apply, covectorAt_apply]
      rw [hlin, hv y trivial, hlam y trivial]
      ring
    rw [hc, hι, mextDeriv_neg, sub_eq_add_neg]
  set dχ := covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x
  set ιζ := covectorAt ((mextDeriv G.clockForm).interior ζ) x
  have hL : covectorAt (mlieDerivForm ζ G.clockForm) x = ιζ - dχ := by
    ext w
    simp [hcartan, covectorAt_apply, ιζ, dχ]
  have hLv : mlieDerivForm ζ G.clockForm x ![B.invariantVectorFieldOn U v x] =
      (mextDeriv G.clockForm).interior ζ x ![B.invariantVectorFieldOn U v x] -
        mextDeriv (RoughForm.ofFunction I χ) x ![B.invariantVectorFieldOn U v x] := by
    simp [hcartan]
  have hmet : G.spaceMetric x (covectorAt (mlieDerivForm ζ G.clockForm) x)
      (covectorAt (mlieDerivForm ζ G.clockForm) x) =
      G.spaceMetric x ιζ ιζ - 2 * G.spaceMetric x ιζ dχ + G.spaceMetric x dχ dχ := by
    rw [hL]
    simp only [map_sub, sub_apply]
    rw [G.spaceMetric_symm x dχ ιζ]
    ring
  rw [hLv, hmet]
  ring

/-- **Purely timelike Type II transformation (`ζ = -χ v`) of `φ̂`** (Eq. 3.6):
`φ̂ ↦ φ̂ + dχ(v̂) + (1/2) h(dχ, dχ) + χ dτ(v, v̂) + χ h(dτ(v, ·), dχ) +`
`(χ^2 / 2) h(dτ(v, ·), dτ(v, ·))`. -/
theorem BargmannForm.invariantPotentialOn_typeIIGauge_timelike
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r + 1) χ)
    (v : ∀ x : M, TangentSpace I x) (hv : G.IsUnitTimelike v)
    (hv_smooth : ContMDiff I I.tangent (r + 1) (fun x ↦ (v x : TangentBundle I M)))
    (U : Set M) (x : M) :
    let ζ : ∀ y : M, TangentSpace I y := fun y ↦ (-χ y) • v y
    have hζ : ContMDiff I I.tangent (r + 1) (fun y ↦ (ζ y : TangentBundle I M)) :=
      hχ.neg.smul_section hv_smooth
    (B.typeIIGauge ζ hζ).invariantPotentialOn U v x =
      B.invariantPotentialOn U v x +
        mextDeriv (RoughForm.ofFunction I χ) x ![B.invariantVectorFieldOn U v x] +
        (1 / 2 : ℝ) * G.spaceMetric x
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x)
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) +
        χ x * (mextDeriv G.clockForm).interior v x ![B.invariantVectorFieldOn U v x] +
        χ x * G.spaceMetric x
          (covectorAt ((mextDeriv G.clockForm).interior v) x)
          (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) x) +
        (χ x ^ 2 / 2) * G.spaceMetric x
          (covectorAt ((mextDeriv G.clockForm).interior v) x)
          (covectorAt ((mextDeriv G.clockForm).interior v) x) := by
  intro ζ hζ
  have hzero_smooth : ContMDiff I I.tangent (r + 1)
      (fun y : M ↦ ((0 : TangentSpace I y) : TangentBundle I M)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hzero_sp : G.IsSpacelike (fun _ ↦ 0) := fun y _ ↦ by
    rw [← covectorAt_apply, map_zero]
  have hdec := B.invariantPotentialOn_typeIIGauge_decomp χ hχ v hv hv_smooth
    (fun _ ↦ 0) hzero_sp hzero_smooth U x
  have hζeq : (fun y : M ↦ (-χ y) • v y + (0 : TangentSpace I y)) = ζ := by
    ext y; simp [ζ]
  have hι_eq : (mextDeriv G.clockForm).interior ζ = (-χ) • (mextDeriv G.clockForm).interior v := by
    ext y w
    rw [RoughForm.interior_apply]
    change mextDeriv G.clockForm y (Matrix.vecCons (ζ y) w) =
      (-χ y) * ((mextDeriv G.clockForm).interior v y w)
    rw [RoughForm.interior_apply]
    dsimp only [ζ]
    have hcons : Matrix.vecCons ((-χ y) • v y) w =
        Function.update (Matrix.vecCons (v y) w) 0 ((-χ y) • v y) := by
      ext i; fin_cases i <;> rfl
    have hcons0 : Function.update (Matrix.vecCons (v y) w) 0 (v y) = Matrix.vecCons (v y) w := by
      ext i; fin_cases i <;> rfl
    rw [hcons, (mextDeriv G.clockForm y).map_update_smul, hcons0, smul_eq_mul]
  have hι_cov : covectorAt ((mextDeriv G.clockForm).interior ζ) x =
      (-χ x) • covectorAt ((mextDeriv G.clockForm).interior v) x := by
    ext w
    simp [hι_eq, covectorAt_apply]
  have h1 : (B.typeIIGauge ζ hζ).invariantPotentialOn U v x =
      (B.typeIIGauge (fun y ↦ (-χ y) • v y + 0)
        ((hχ.neg.smul_section hv_smooth).add_section hzero_smooth)).invariantPotentialOn U v x := by
    rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
      BargmannForm.typeIIGauge_rep, BargmannForm.typeIIGauge_rep, hζeq]
  have hι_val : ((-χ • (mextDeriv G.clockForm).interior v) x) ![B.invariantVectorFieldOn U v x] =
      (-χ x) * ((mextDeriv G.clockForm).interior v x ![B.invariantVectorFieldOn U v x]) := rfl
  dsimp only at hdec
  rw [h1, hdec, hζeq, hι_cov, hι_eq, hι_val]
  simp only [map_smul, smul_apply, neg_smul, map_neg, neg_apply, smul_eq_mul]
  ring

end PotentialTransformations

section FrobeniusCoordinates

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

/-- Local `C^r` smoothness of pairing two local `C^r` `1`-forms with a `C^r` contravariant
`2`-tensor field `h` on an open set `U`. -/
theorem contMDiffOn_pair_local_forms [T2Space M] [IsManifold I ∞ M]
    {h : ContravariantTwoTensor I M} (hh : IsContMDiffContravariantTwoTensor I r h)
    {U : Set M} (hU : IsOpen U) {α β : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) U) :
    ContMDiffOn I 𝓘(ℝ) r (fun y ↦ h y (covectorAt α y) (covectorAt β y)) U :=
  fun _ hx₀ ↦ (contMDiffAt_pair_local_forms hh hU hx₀ hα hβ).contMDiffWithinAt

/-- Local `C^r` smoothness of `d(ofFunction I f)` on an open set `U` when `f` is `C^{r+1}` on `U`.
-/
theorem contMDiffOn_mextDeriv_ofFunction [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) (r + 1) f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
        (mextDeriv (RoughForm.ofFunction I f) y)) U := by
  classical
  intro x₀ hx₀
  obtain ⟨ρ, -, hρ_tsupp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU.mem_nhds hx₀)
  let g : M → ℝ := fun x ↦ if x ∈ U then ρ x * f x else 0
  have hg_U : ContMDiffOn I 𝓘(ℝ) (r + 1) g U :=
    (contMDiffOn_mul_real
      (ρ.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn hf).congr
      fun x hx ↦ by simp only [g, hx, ↓reduceIte]
  have hg_compl : ContMDiffOn I 𝓘(ℝ) (r + 1) g (tsupport ρ)ᶜ :=
    (contMDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hxU : x ∈ U <;> simp [g, hxU, hρ0]
  have hg : ContMDiff I 𝓘(ℝ) (r + 1) g := fun x ↦ by
    by_cases hx : x ∈ tsupport ρ
    · exact (hg_U x (hρ_tsupp hx)).contMDiffAt (hU.mem_nhds (hρ_tsupp hx))
    · exact (hg_compl x hx).contMDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hdg : IsSmoothForm I r (mextDeriv (RoughForm.ofFunction I g)) :=
    isSmoothForm_mextDeriv ((isSmoothForm_ofFunction_iff (n := r + 1) (f := g)).mpr hg)
      (by exact_mod_cast le_refl (r + 1))
  let W₀ : Set M := interior (U ∩ {x | ρ x = 1})
  have hx₀W₀ : x₀ ∈ W₀ :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hU.mem_nhds hx₀) ρ.eventuallyEq_one)
  refine (((isSmoothForm_def r _).mp hdg).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [isOpen_interior.mem_nhds hx₀W₀] with y hy
  have hev_y : ∀ᶠ z in 𝓝 y, RoughForm.ofFunction I f z = RoughForm.ofFunction I g z := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    have hz' := interior_subset hz
    have hρz : ρ z = 1 := hz'.2
    ext v; simp [RoughForm.ofFunction_apply, g, hz'.1, hρz]
  exact congrArg (TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y) (mextDeriv_congr_of_eventuallyEq hev_y)

/-- The kernel distribution `x ↦ τ.ker x` of a Galilei manifold `(M, τ, h)` of regularity `C^s`
(`1 ≤ s`, `s ≤ r`) is a `C^s` distribution of rank `n` (`finrank ℝ E = n + 1`). -/
theorem GalileiManifold.isContMDiffDistribution_ker [T2Space M] [IsManifold I ∞ M]
    (G : GalileiManifold I M r n) {s : ℕ∞} (_hs1 : 1 ≤ s) (hsr : s ≤ r) :
    IsContMDiffDistribution I s n G.clockForm.ker := by
  have hr1 : 1 ≤ r := le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg
  have hr_eq : (r - 1) + 1 = r := tsub_add_cancel_of_le hr1
  have _ : IsManifold I (((r - 1 : ℕ∞) : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : (r - 1) + 1 + 1 ≤ ⊤))
  let G₀ : GalileiManifold I M ((r - 1) + 1) n :=
    { G with
      two_le_reg := by rw [hr_eq]; exact G.two_le_reg
      clockForm_smooth := by rw [hr_eq]; exact G.clockForm_smooth
      spaceMetric_smooth := by rw [hr_eq]; exact G.spaceMetric_smooth }
  rw [isContMDiffDistribution_iff]
  intro x₀
  obtain ⟨U, F, hU, hx₀U⟩ := G₀.exists_local_smooth_frame x₀
  refine ⟨U, hU, hx₀U, F.spacelike, ?_⟩
  have hsr' : (s : WithTop ℕ∞) ≤ (((r - 1) + 1 : ℕ∞) : WithTop ℕ∞) := by
    rw [hr_eq]; exact WithTop.coe_le_coe.mpr hsr
  have hsp_sm : ∀ a, ContMDiffOn I I.tangent s (fun x ↦ (F.spacelike a x : TangentBundle I M)) U :=
    fun a ↦ (F.spacelike_smooth a).of_le hsr'
  refine ⟨hsp_sm, ?_, ?_⟩
  · intro x hx
    exact (F.linearIndependent hx).comp (fun a : Fin n ↦ some a) (Option.some_injective _)
  · intro x hx
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact RoughForm.mem_ker.mpr (F.clockForm_spacelike hx a)
    · intro u hu
      have hτu : G.clockForm x ![u] = 0 := RoughForm.mem_ker.mp hu
      let b := F.frameBasis hx
      have hb_sum : u = (b.repr u none) • F.timelike x +
          ∑ a : Fin n, (b.repr u (some a)) • F.spacelike a x := by
        have h1 := (b.sum_repr u).symm
        rw [Fintype.sum_option] at h1
        dsimp only [b] at h1 ⊢
        rw [F.frameBasis_none hx] at h1
        simpa only [F.frameBasis_some hx] using h1
      have hc0 : b.repr u none = 0 := by
        have h1 := congrArg (covectorAt G.clockForm x) hb_sum
        rw [covectorAt_apply, hτu, map_add, map_smul, map_sum, smul_eq_mul, covectorAt_apply,
          F.timelike_unit x hx, mul_one] at h1
        have hsum0 : ∑ a : Fin n, (covectorAt G.clockForm x)
            ((b.repr u (some a)) • F.spacelike a x) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [map_smul, smul_eq_mul, covectorAt_apply, F.clockForm_spacelike hx a, mul_zero]
        linarith
      rw [hb_sum, hc0, zero_smul, zero_add]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- If a Galilei manifold `(M, τ, h)` satisfies the twistless torsion condition `τ ∧ dτ = 0`, then
its spacelike distribution `ker τ` is involutive. -/
theorem GalileiManifold.isInvolutiveDistribution_ker (G : GalileiManifold I M r n)
    (htt : G.IsTwistlessTorsional) :
    IsInvolutiveDistribution I G.clockForm.ker := by
  rw [isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVker hWker x hx
  have hτ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) x :=
    (((isSmoothForm_def r G.clockForm).mp G.clockForm_smooth).contMDiffAt).of_le
      (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hbr := RoughForm.apply_mlieBracket_eq_neg_mextDeriv
    (hτ1.mdifferentiableAt one_ne_zero)
    ((hV x hx).mdifferentiableAt hUx) ((hW x hx).mdifferentiableAt hUx)
    (eventually_of_mem hUx hVker) (eventually_of_mem hUx hWker)
  have hdτ0 : mextDeriv G.clockForm x ![V x, W x] = 0 :=
    (isTwistlessTorsional_iff_ker_le_mextDeriv G).mp htt x (V x) (W x) (hVker x hx) (hWker x hx)
  rw [hdτ0, neg_zero] at hbr
  exact RoughForm.mem_ker.mpr hbr

/-- **Local Frobenius coordinates (`τ = f dt`) on a twistless-torsional Galilei manifold**
(Section 3.1, lines 583–587): around any point `x₀` of a boundaryless `C^r` twistless-torsional
Galilei manifold (`2 ≤ r`), there exist an open neighborhood `U` of `x₀`, a map
`ψ : M → ℝ × EuclideanSpace ℝ (Fin n)` which is `C^r` on `U` with invertible differential at every
point of `U` and `ψ x₀ = (0, 0)`, and a nowhere-vanishing `C^{r-1}` function `f : M → ℝ` on `U`
such that `τ = f • d(fst ∘ ψ)` on `U`. -/
theorem GalileiManifold.exists_frobeniusChart [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (G : GalileiManifold I M r n) (htt : G.IsTwistlessTorsional)
    (x₀ : M) :
    ∃ (U : TopologicalSpace.Opens M)
      (ψ : M → ℝ × EuclideanSpace ℝ (Fin n))
      (f : M → ℝ),
      x₀ ∈ U ∧ ψ x₀ = (0, 0) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) r ψ U ∧
      (∀ x ∈ U, Function.Bijective (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x)) ∧
      ContMDiffOn I 𝓘(ℝ) (r - 1) f U ∧
      (∀ x ∈ U, f x ≠ 0) ∧
      ∀ x ∈ U, G.clockForm x = f x • mextDeriv (RoughForm.ofFunction I (fun y ↦ (ψ y).1)) x := by
  classical
  have : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have hr1 : 1 ≤ r := le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg
  have hD := G.isContMDiffDistribution_ker hr1 le_rfl
  have hinv := G.isInvolutiveDistribution_ker htt
  obtain ⟨Φ, W, hΦopen, hx₀Φ, hdimW, hΦcd, hΦflat, hΦinj⟩ :=
    hinv.exists_flatChart_extend hr1 (le_refl ((r : WithTop ℕ∞) + 1)) hD
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
  -- Identify `E` linearly with `ℝ × EuclideanSpace ℝ (Fin n)` mapping `W` onto `{0} × ℝ^n`.
  obtain ⟨L, hLW⟩ := Submodule.exists_isCompl W
  have hdimL : Module.finrank ℝ L = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLW.symm
    rw [hdimW, G.dim_eq] at hsum
    omega
  let eL : L ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq L ℝ (by rw [hdimL, Module.finrank_self])
  let eW : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq W (EuclideanSpace ℝ (Fin n)) (by rw [hdimW, finrank_euclideanSpace_fin])
  let eSplit : E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ((Submodule.prodEquivOfIsCompl L W hLW.symm).symm.trans
      (eL.prodCongr eW)).toContinuousLinearEquiv
  have hW_ker : ∀ w : E, w ∈ W ↔ (eSplit w).1 = 0 := fun w ↦ by
    constructor
    · intro hw
      have hdecomp : (Submodule.prodEquivOfIsCompl L W hLW.symm) (0, ⟨w, hw⟩) = w := by simp
      have hsymm : (Submodule.prodEquivOfIsCompl L W hLW.symm).symm w = (0, ⟨w, hw⟩) :=
        (Submodule.prodEquivOfIsCompl L W hLW.symm).symm_apply_eq.mpr hdecomp.symm
      change (eL ((Submodule.prodEquivOfIsCompl L W hLW.symm).symm w).1) = 0
      rw [hsymm]
      simp
    · intro h0
      set p := (Submodule.prodEquivOfIsCompl L W hLW.symm).symm w
      have hp1 : p.1 = 0 := eL.injective (by simpa [eSplit, p] using h0)
      have hw_eq : w = (p.1 : E) + (p.2 : E) := by
        have := (Submodule.prodEquivOfIsCompl L W hLW.symm).apply_symm_apply w
        simpa [p] using this.symm
      rw [hw_eq, hp1, Submodule.coe_zero, zero_add]
      exact p.2.2
  let U : TopologicalSpace.Opens M := ⟨Φ.source, hΦopen⟩
  let ψ : M → ℝ × EuclideanSpace ℝ (Fin n) := fun x ↦ eSplit (Φ x - Φ x₀)
  have hψcd : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) r ψ U :=
    eSplit.contDiff.contMDiff.comp_contMDiffOn (hΦcd.sub contMDiffOn_const)
  have hmf_ψ : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x =
      (eSplit : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)).comp (mfderiv I 𝓘(ℝ, E) Φ x) := by
    intro x hx
    have hΦat : MDifferentiableAt I 𝓘(ℝ, E) Φ x :=
      (hΦcd.contMDiffAt (hΦopen.mem_nhds hx)).mdifferentiableAt
        (by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hr1))
    dsimp only [ψ]
    have hsub := ((hasFDerivAt_id (Φ x)).sub_const (Φ x₀)).hasMFDerivAt.comp x hΦat.hasMFDerivAt
    have hfn := (eSplit.hasMFDerivAt (x := id (Φ x) - Φ x₀)).comp x hsub
    have hmf := hfn.mfderiv
    simp only [Function.comp_def, id_eq] at hmf
    ext u
    exact congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L u) hmf
  have hψbij : ∀ x ∈ U, Function.Bijective (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x) := by
    intro x hx
    rw [hmf_ψ x hx]
    have hinj : Function.Injective
        ((eSplit : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)).comp (mfderiv I 𝓘(ℝ, E) Φ x)) :=
      eSplit.injective.comp (hΦinj x hx)
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
    rw [finrank_tangentSpace_eq x, G.dim_eq,
      finrank_tangentSpace_eq (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) (ψ x),
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  -- Define `f(x) := τ_x(dψ_x⁻¹(1, 0))` on `U`.
  let dtForm : RoughForm I M ℝ 1 := mextDeriv (RoughForm.ofFunction I (fun y ↦ (ψ y).1))
  have hdt_apply : ∀ x ∈ U, ∀ u : TangentSpace I x,
      dtForm x ![u] = (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x u).1 := by
    intro x hx u
    have hψat : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x :=
      (hψcd.contMDiffAt (hΦopen.mem_nhds hx)).mdifferentiableAt
        (by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hr1))
    rw [mextDeriv_ofFunction_apply]
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt.comp x
      hψat.hasMFDerivAt
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) hcomp.mfderiv
  have hdt_ker : ∀ x ∈ U, ∀ u : TangentSpace I x, dtForm x ![u] = 0 ↔ u ∈ G.clockForm.ker x := by
    intro x hx u
    rw [hdt_apply x hx u, hmf_ψ x hx]
    let wE : E := mfderiv I 𝓘(ℝ, E) Φ x u
    change (eSplit wE).1 = 0 ↔ u ∈ G.clockForm.ker x
    rw [← hW_ker wE]
    have hflat_mem : wE ∈ W ↔
        (mfderiv I 𝓘(ℝ, E) Φ x u) ∈
          Submodule.map (mfderiv I 𝓘(ℝ, E) Φ x).toLinearMap (G.clockForm.ker x) :=
      (SetLike.ext_iff.mp (hΦflat x hx) wE).symm
    rw [hflat_mem, Submodule.mem_map]
    constructor
    · rintro ⟨w, hwD, hw_eq⟩
      have huw : w = u := hΦinj x hx hw_eq
      exact huw ▸ hwD
    · intro huD
      exact ⟨u, huD, rfl⟩
  let f' : M → ℝ := fun x ↦
    if hx : x ∈ U then
      G.clockForm x ![(LinearEquiv.ofBijective
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x).toLinearMap
        (hψbij x hx)).symm ((1, 0) : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x))]
    else 0
  have hf'_eq : ∀ x ∈ U, G.clockForm x = f' x • dtForm x := by
    intro x hx
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    let eψ := LinearEquiv.ofBijective
      (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x).toLinearMap (hψbij x hx)
    let vt : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x) := (1, 0)
    have hdt_vt : dtForm x ![eψ.symm vt] = 1 := by
      rw [hdt_apply x hx]
      have hev : mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x (eψ.symm vt) = vt :=
        eψ.apply_symm_apply vt
      rw [hev]
    have hdecomp : v 0 - (dtForm x ![v 0]) • eψ.symm vt ∈ G.clockForm.ker x := by
      rw [← hdt_ker x hx, ← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply,
        covectorAt_apply, hdt_vt]
      ring
    have hτ0 : G.clockForm x ![v 0 - (dtForm x ![v 0]) • eψ.symm vt] = 0 :=
      RoughForm.mem_ker.mp hdecomp
    have hτlin : G.clockForm x ![v 0] -
        (dtForm x ![v 0]) * G.clockForm x ![eψ.symm vt] = 0 := by
      rw [← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply, covectorAt_apply]
        at hτ0
      exact hτ0
    have hf'_pos : f' x = G.clockForm x ![eψ.symm vt] := by simp only [f', hx, ↓reduceDIte, eψ, vt]
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hf'_pos]
    linarith
  have hf'_ne : ∀ x ∈ U, f' x ≠ 0 := by
    intro x hx hf0
    apply G.clockForm_ne_zero x
    rw [hf'_eq x hx, hf0, zero_smul]
  have hf'_cd : ContMDiffOn I 𝓘(ℝ) (r - 1) f' U := by
    have _ : IsManifold I (((r - 1 : ℕ∞) : WithTop ℕ∞) + 1) M :=
      IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : (r - 1) + 1 ≤ ⊤))
    have hdt_cd : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r - 1)
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (dtForm y)) U := by
      have ht_cd : ContMDiffOn I 𝓘(ℝ) ((r - 1 : ℕ∞) + 1) (fun y ↦ (ψ y).1) U := by
        have heq : (((r - 1 : ℕ∞) : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by
          exact_mod_cast tsub_add_cancel_of_le hr1
        rw [heq]
        exact (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).contDiff.contMDiff
          |>.comp_contMDiffOn hψcd
      exact contMDiffOn_mextDeriv_ofFunction U.isOpen ht_cd
    have hτ_rm1 : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r - 1)
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) univ :=
      (((isSmoothForm_def r G.clockForm).mp G.clockForm_smooth).contMDiffOn).of_le
        (WithTop.coe_le_coe.mpr tsub_le_self)
    intro y₀ hy₀
    let e := trivializationAt E (TangentSpace I) y₀
    have hy₀e : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
    have hne : ∃ w₀ : E, G.clockForm y₀ ![e.symmL ℝ y₀ w₀] ≠ 0 := by
      by_contra! hall; apply G.clockForm_ne_zero y₀; ext v
      have heq : v = ![e.symmL ℝ y₀ (e.continuousLinearMapAt ℝ y₀ (v 0))] := by
        ext i; fin_cases i; exact (e.symmL_continuousLinearMapAt hy₀e (v 0)).symm
      rw [heq]; exact hall _
    obtain ⟨w₀, hw₀⟩ := hne
    let X₀ : ∀ y : M, TangentSpace I y := fun y ↦ e.symmL ℝ y w₀
    have hX₀_cd : ContMDiffOn I I.tangent (r - 1) (fun y ↦ (X₀ y : TangentBundle I M))
        ((U : Set M) ∩ e.baseSet) :=
      (symmL_contMDiffOn (I := I) (r := r - 1) y₀ w₀).mono inter_subset_right
    have hnum_cd : ContMDiffOn I 𝓘(ℝ) (r - 1) (fun y ↦ G.clockForm y ![X₀ y])
        ((U : Set M) ∩ e.baseSet) :=
      contMDiffOn_form_apply_vector (U.isOpen.inter e.open_baseSet)
        (hτ_rm1.mono (subset_univ _)) hX₀_cd
    have hden_cd : ContMDiffOn I 𝓘(ℝ) (r - 1) (fun y ↦ dtForm y ![X₀ y])
        ((U : Set M) ∩ e.baseSet) :=
      contMDiffOn_form_apply_vector (U.isOpen.inter e.open_baseSet)
        (hdt_cd.mono inter_subset_left) hX₀_cd
    have hden_y₀ : dtForm y₀ ![X₀ y₀] ≠ 0 := fun h0 ↦ hw₀ <| by
      rw [hf'_eq y₀ hy₀, ContinuousAlternatingMap.smul_apply, h0, smul_zero]
    have hW_nhds : (U : Set M) ∩ e.baseSet ∈ 𝓝 y₀ :=
      (U.isOpen.inter e.open_baseSet).mem_nhds ⟨hy₀, hy₀e⟩
    have hnum_at := (hnum_cd y₀ ⟨hy₀, hy₀e⟩).contMDiffAt hW_nhds
    have hden_at := (hden_cd y₀ ⟨hy₀, hy₀e⟩).contMDiffAt hW_nhds
    have hquot_at : ContMDiffAt I 𝓘(ℝ) (r - 1)
        (fun y ↦ G.clockForm y ![X₀ y] * (dtForm y ![X₀ y])⁻¹) y₀ :=
      contMDiffAt_mul_real hnum_at (hden_at.inv₀ hden_y₀)
    refine (hquot_at.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hden_ev : ∀ᶠ y in 𝓝 y₀, dtForm y ![X₀ y] ≠ 0 :=
      hden_at.continuousAt.eventually_ne hden_y₀
    filter_upwards [U.isOpen.mem_nhds hy₀, hden_ev] with y hyU hdeny
    have hrel := congrArg (fun α : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![X₀ y]) (hf'_eq y hyU)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hrel
    rw [hrel, mul_assoc, mul_inv_cancel₀ hdeny, mul_one]
  refine ⟨U, ψ, f', hx₀Φ, ?_, hψcd, hψbij, hf'_cd, hf'_ne, hf'_eq⟩
  simp only [ψ, sub_self, map_zero]
  rfl

end FrobeniusCoordinates

end Papers.arxiv_2402_05105
