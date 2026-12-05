module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Uday Chand De, "Pseudo
   generalized Ricci-recurrent spacetimes and modified gravity", arXiv:2407.07104 (v1),
   https://arxiv.org/abs/2407.07104, DOI: https://doi.org/10.1142/S0217732324500627. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07104.Defs
public import PaperLib.Geometry.RobertsonWalker.Concircular

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Generalized Robertson–Walker $P(GR_4)$ Spacetimes (§§1.4 & 4)

Formalization of Section 1.4 (`\eqref{1.4}`) and Section 4 (`Theorem A`,
`\eqref{4.1}`–`\eqref{4.13}`, `Theorem 2`, `Corollary 1`) of Krishnendu De and Uday Chand De,
*Pseudo generalized Ricci-recurrent spacetimes and modified gravity* (`arXiv:2407.07104v1`),
with the forced Einstein reduction (`f₁ - f₃ - θ = 0`, `Ric = θ g`), Case-2 refutations of
`Corollary (2)` and `(3)`, and a witness on `flatDeSitterMetric 3 1`.

## Main declarations

- Section 1.4: `einsteinFieldEq_perfectFluid_scalarCurvature`,
  `einsteinFieldEq_perfectFluid_coeff_eq`.
- Theorem A (`\eqref{4.1}`–`\eqref{4.2}`): `grwWarpedMetric_isTorseForming`,
  `grwWarpedMetric_isRicciEigenvector`, `grwWarpedMetric_isTorseForming_and_ricciEigenvector`,
  `grwWarpedMetric_torseForming_nonzero_of_deriv_ne`, `grwWarpedMetric_torseForming_const_eq_zero`.
- Equations `\eqref{4.3}`–`\eqref{4.10}` & Einstein reduction: `grw_eq_4_3`, `grw_eq_4_4`,
  `grw_eq_4_5`, `grw_eq_4_7`, `grw_eq_4_9`, `grw_eq_4_10`, `grw_f1_sub_f3_sub_theta_eq_zero`,
  `grw_ricci_eq_theta_smul_g`, `grw_scalarCurvature_eq_four_mul_theta`.
- `Theorem 2`, `Corollary (1)`–`(4)`, refutations & witness: `theorem2_of_torseForming`,
  `theorem2_of_torseForming_zero`, `theorem2_grwWarpedMetric`, `corollary1_grw_eq_4_11_4_12`,
  `corollary1_sigma_ne_zero`, `corollary1_state_eq_4_13`, `corollary4_dark_energy`,
  `corollary2_condition_impossible`, `corollary2_dust_impossible`,
  `corollary3_condition_impossible`, `corollary3_radiation_impossible`,
  `grw_theorem2_flatDeSitter_witness`.

## Source correspondence (`Pseudo_generalized_2.tex`, `arXiv:2407.07104v1`)

- Lines 87–90 (`\eqref{1.4}`): `einsteinFieldEq_perfectFluid_coeff_eq`.
- Lines 283–292 (`Theorem A`, `\eqref{4.1}`–`\eqref{4.2}`):
  `grwWarpedMetric_isTorseForming_and_ricciEigenvector`,
  `grwWarpedMetric_torseForming_nonzero_of_deriv_ne`.
- Lines 293–326 (`\eqref{4.3}`–`\eqref{4.10}`): `grw_eq_4_3`–`grw_eq_4_10`.
- Lines 328–330 (`Theorem 2`): `theorem2_of_torseForming`, `theorem2_grwWarpedMetric`.
- Lines 332–353 (`\eqref{4.11}`–`\eqref{4.13}`, `Corollary`): `corollary1_grw_eq_4_11_4_12`,
  `corollary1_state_eq_4_13`, `corollary4_dark_energy`, `corollary2_dust_impossible`,
  `corollary3_radiation_impossible`.

## Formalization Notes

Parts `(2)` and `(3)` of `Corollary` (`Pseudo_generalized_2.tex:349-350`) are refuted by
`corollary2_dust_impossible` and `corollary3_radiation_impossible` (witnessed by
`grw_theorem2_flatDeSitter_witness`). See `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07104

/-! ### 1. Equation (1.4): Perfect Fluid Coefficients from Einstein's Field Equations -/

section EinsteinFieldEqCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private lemma eq_zero_of_smul_metric_add_smul_outerSquare
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hu : IsUnitTimelikeForm g u) (hdim : Module.finrank ℝ E = 4) (x : M) {c₁ c₂ : ℝ}
    (h : ∀ a b : TangentSpace I x, c₁ * g x a b + c₂ * (u x a * u x b) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hu' := (isUnitTimelikeForm_iff g u).mp hu
  have hB : c₁ • (g x).toBilinForm + c₂ • outerSquareBilin u x = 0 := by
    ext a b; simpa [ContinuousLinearMap.toBilinForm_apply, outerSquareBilin_apply] using h a b
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim, metricTrace_outerSquareBilin g u x, hu' x,
    metricTrace_zero] at htr
  norm_num at htr
  have hself := h (g.sharp x (u x)) (g.sharp x (u x))
  rw [hu' x, hu.apply_sharp_self x] at hself
  constructor <;> linarith

variable [T2Space M]

/-- Scalar curvature of a `4`-dimensional perfect-fluid Einstein solution: `R = κ (σ - 3 p)`. -/
theorem einsteinFieldEq_perfectFluid_scalarCurvature
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {σ p : M → ℝ} {κ : ℝ}
    (hu : IsUnitTimelikeForm g u) (hdim : Module.finrank ℝ E = 4)
    (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x = κ * (σ x - 3 * p x) := by
  have hefe' := (satisfiesEinsteinFieldEq_iff g (perfectFluidEMT g u σ p) κ).mp hefe
  have hB : κ • perfectFluidEMT g u σ p x - g.leviCivitaConnection.ricciTensor x +
      (g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm = 0 := by
    ext a b; exact hefe' x a b
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [metricTrace_add, metricTrace_sub, metricTrace_smul, metricTrace_smul,
    metricTrace_perfectFluidEMT g hu σ p hdim x, ← g.scalarCurvature_def, metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim, metricTrace_zero] at htr
  linarith

/-- **Equation `(1.4)`**: in `4` dimensions, Einstein's field equations `(1.3)` with perfect-fluid
energy-momentum tensor `(1.2)` and perfect-fluid Ricci form `(1.1)` determine
`α = κ (σ - p) / 2`, `β = κ (σ + p)`, and `R = κ (σ - 3 p)`. -/
theorem einsteinFieldEq_perfectFluid_coeff_eq
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {α β σ p : M → ℝ} {κ : ℝ}
    (hdim : Module.finrank ℝ E = 4) (hpfs : IsPerfectFluidSpacetime g u α β)
    (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ) :
    (∀ x : M, α x = κ * ((σ x - p x) / 2)) ∧ (∀ x : M, β x = κ * (σ x + p x)) ∧
      (∀ x : M, g.scalarCurvature g.leviCivitaConnection x = κ * (σ x - 3 * p x)) := by
  obtain ⟨hu, -, hric⟩ := (isPerfectFluidSpacetime_iff g u α β).mp hpfs
  have hefe' := (satisfiesEinsteinFieldEq_iff g (perfectFluidEMT g u σ p) κ).mp hefe
  have hR := einsteinFieldEq_perfectFluid_scalarCurvature hu hdim hefe
  have hcoeff (x : M) : α x - κ * ((σ x - p x) / 2) = 0 ∧ β x - κ * (σ x + p x) = 0 := by
    refine eq_zero_of_smul_metric_add_smul_outerSquare hu hdim x fun a b ↦ ?_
    have he := hefe' x a b
    rw [hR x, perfectFluidEMT_apply, hric x a b] at he; linarith
  exact ⟨fun x ↦ sub_eq_zero.mp (hcoeff x).1, fun x ↦ sub_eq_zero.mp (hcoeff x).2, hR⟩

end EinsteinFieldEqCoeff

/-! ### 2. Theorem A Forward Direction on `grwWarpedMetric` -/

section GRWTheoremA

private lemma hom_trivial_lowerVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {V : Π x : M, TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (x : M) (k i : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lowerVectorField g V) x k i =
      g x (g.leviCivitaConnection V x k) i := by
  have hlu : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (lowerVectorField g V y)) x :=
    (contMDiff_lowerVectorField g hV x).mdifferentiableAt (by simp)
  rw [CovariantDerivative.hom_apply_eq_extend _ _ hlu k i, CovariantDerivative.trivial_apply]
  have hpair : (fun y ↦ lowerVectorField g V y (extend E i y)) =
      fun y ↦ g y (V y) (extend E i y) := funext fun y ↦ lowerVectorField_apply g V y _
  rw [hpair, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    ((hV x).mdifferentiableAt (by simp)) (mdifferentiableAt_extend I E i) k,
    lowerVectorField_apply, extend_apply_self]; ring

section WarpedMetricSetup

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
  (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

/-- Torse-forming eq. `(4.1)` on `U ×_f F` for `u = ∂_t♭`, `φ(t, y) = f'(t) / f(t)`. -/
theorem grwWarpedMetric_isTorseForming :
    IsTorseFormingUnitTimelikeForm (grwWarpedMetric U f hf hf_pos gF)
      (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
      (fun p ↦ timeDeriv U f p.1 / f p.1) := by
  let g := grwWarpedMetric U f hf hf_pos gF
  let V := grwUnitTimeField (JF := JF) U F
  let u := lowerVectorField g V
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p ↦ (⟨p, V p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod JF) (U × F))) :=
    contMDiff_grwUnitTimeField U
  rw [isTorseFormingUnitTimelikeForm_iff]
  refine ⟨contMDiff_lowerVectorField g hV, (isUnitTimelikeForm_iff g u).mpr fun p ↦ ?_,
    fun p k i ↦ ?_⟩
  · rw [sharp_lowerVectorField]; exact grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF p
  · rw [hom_trivial_lowerVectorField g hV p k i, grwWarpedMetric_apply]
    let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
    have hcov := leviCivitaConnection_grwUnitTimeField U f hf hf_pos gF p k
    have hu_eq (a : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
        u p a = -NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e a).1) := by
      rw [lowerVectorField_apply, grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
        fromTangentSpace_openRealUnitField]; simp [e]
    have hcov1 : (e (g.leviCivitaConnection V p k)).1 = 0 := congr_arg Prod.fst hcov
    have hcov2 : (e (g.leviCivitaConnection V p k)).2 =
        (timeDeriv U f p.1 / f p.1) • (e k).2 := congr_arg Prod.snd hcov
    change -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv p.1 (e (g.leviCivitaConnection V p k)).1) * _) +
        f p.1 ^ 2 * gF.inner p.2 (e (g.leviCivitaConnection V p k)).2 (e i).2 =
      (timeDeriv U f p.1 / f p.1) * (grwWarpedMetric U f hf hf_pos gF p k i + u p k * u p i)
    rw [hcov1, hcov2, map_zero, map_zero, zero_mul, neg_zero, zero_add, map_smul, smul_apply,
      smul_eq_mul, grwWarpedMetric_apply, hu_eq k, hu_eq i]; ring

/-- Ricci eigenvector eq. `(4.2)` on `U ×_f F` (`dim EF = 3`) for `u = ∂_t♭`, `θ = 3 f'' / f`. -/
theorem grwWarpedMetric_isRicciEigenvector (hdim : Module.finrank ℝ EF = 3) :
    IsRicciEigenvectorForm (grwWarpedMetric U f hf hf_pos gF)
      (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
      (fun p ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
  rw [isRicciEigenvectorForm_iff]; intro p i
  rw [sharp_lowerVectorField, ricciTensor_grwWarpedMetric, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField, hdim, lowerVectorField_apply, grwWarpedMetric_apply,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  simp only [Nat.cast_ofNat, mul_one, map_zero, _root_.zero_apply, add_zero, mul_zero]; ring

/-- **Theorem A (forward direction)** on `grwWarpedMetric`: every `4`-dimensional GRW warped
product (`dim EF = 3`) satisfies `(4.1)` (`φ = f' / f`) and `(4.2)` (`θ = 3 f'' / f`). -/
theorem grwWarpedMetric_isTorseForming_and_ricciEigenvector (hdim : Module.finrank ℝ EF = 3) :
    IsTorseFormingUnitTimelikeForm (grwWarpedMetric U f hf hf_pos gF)
        (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
        (fun p ↦ timeDeriv U f p.1 / f p.1) ∧
      IsRicciEigenvectorForm (grwWarpedMetric U f hf hf_pos gF)
        (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
        (fun p ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1) :=
  ⟨grwWarpedMetric_isTorseForming U f hf hf_pos gF,
    grwWarpedMetric_isRicciEigenvector U f hf hf_pos gF hdim⟩

end WarpedMetricSetup

/-- Pointwise non-vanishing of `φ = f' / f` and `θ = 3 f'' / f` when `f', f'' ≠ 0`. -/
theorem grwWarpedMetric_torseForming_nonzero_of_deriv_ne
    {F : Type*} (U : Opens ℝ) (f : U → ℝ) (hf_pos : ∀ t : U, 0 < f t) (p : U × F)
    (hf' : timeDeriv U f p.1 ≠ 0) (hf'' : timeDeriv U (timeDeriv U f) p.1 ≠ 0) :
    (timeDeriv U f p.1 / f p.1 ≠ 0) ∧ (3 * timeDeriv U (timeDeriv U f) p.1 / f p.1 ≠ 0) :=
  ⟨div_ne_zero hf' (hf_pos p.1).ne',
    div_ne_zero (mul_ne_zero (by norm_num) hf'') (hf_pos p.1).ne'⟩

/-- On a static Lorentzian product (`f ≡ c` constant), both `φ` and `θ` vanish identically. -/
theorem grwWarpedMetric_torseForming_const_eq_zero
    {F : Type*} (U : Opens ℝ) (c : ℝ) (p : U × F) :
    (timeDeriv U (fun _ : U ↦ c) p.1 / c = 0) ∧
      (3 * timeDeriv U (timeDeriv U (fun _ : U ↦ c)) p.1 / c = 0) := by
  have h1 : timeDeriv U (fun _ : U ↦ c) = fun _ ↦ 0 := by
    funext t; rw [timeDeriv_def, mvfderiv_const]; rfl
  have h2 : timeDeriv U (fun _ : U ↦ (0 : ℝ)) p.1 = 0 := by
    rw [timeDeriv_def, mvfderiv_const]; rfl
  simp [h1, h2]

end GRWTheoremA

/-! ### 3. Section 4 Equations (4.3)–(4.10) and Forced Einstein Reduction -/

section Section4Equations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}

private lemma leviCivitaConnection_sharp_of_torseForming
    (htorse : IsTorseFormingUnitTimelikeForm g u φ) (x : M) (k : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ g.sharp y (u y)) x k =
      φ x • (k + u x k • g.sharp x (u x)) := by
  obtain ⟨hu_sm, -, htor⟩ := (isTorseFormingUnitTimelikeForm_iff g u φ).mp htorse
  let U : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (u y)
  have hU : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, U y⟩ : TangentBundle I M)) :=
    g.contMDiff_sharp le_rfl hu_sm
  have hlu : lowerVectorField g U = u := by
    funext y; ext z; rw [lowerVectorField_apply, g.apply_sharp_apply]; rfl
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun i ↦ ?_
  have hg : g x (g.sharp x (u x)) i = u x i := g.apply_sharp_apply x (u x) i
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ← hom_trivial_lowerVectorField g hU x k i, hlu, htor x k i, map_smul, map_add, map_smul,
    smul_apply, _root_.add_apply, smul_apply, smul_eq_mul, smul_eq_mul, hg]; ring

/-- **Equation `(4.3)`**: contracting `(1.7)` with `u♯` and using `D(u♯, ·) = 0` yields
`(∇_k Ric)(u♯, j) = u_k Ric(u♯, j) + v_k u_j`. -/
theorem grw_eq_4_3 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (x : M) (j k : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x (g.sharp x (u x)) j k =
      u x k * g.leviCivitaConnection.ricciTensor x (g.sharp x (u x)) j + v x k * u x j := by
  obtain ⟨-, -, -, hpgr'⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  obtain ⟨-, -, -, hD_st, hrec⟩ := (isPseudoGenRicciRecurrent_iff g u v w D).mp hpgr'
  have hrec_x := (satisfiesRicciRecurrenceEq_iff g u v w D).mp hrec x (g.sharp x (u x)) j k
  have hg : g x (g.sharp x (u x)) j = u x j := g.apply_sharp_apply x (u x) j
  rw [hrec_x, hD_st.apply_sharp_left x j, hg, mul_zero, add_zero]

/-- **Equation `(4.4)`**: Leibniz identity expanding `(∇_k Ric)(u♯, j)` as
`∇_k(Ric(u♯, ·))_j - Ric(∇_k u♯, j)` in `(4.3)`. -/
theorem grw_eq_4_4 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ) (x : M) (k j : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap
          (g.sharp y (u y))) x k j -
      g.leviCivitaConnection.ricciTensor x
        (g.leviCivitaConnection (fun y ↦ g.sharp y (u y)) x k) j =
      u x k * g.leviCivitaConnection.ricciTensor x (g.sharp x (u x)) j + v x k * u x j := by
  obtain ⟨hu_sm, -, -⟩ := (isTorseFormingUnitTimelikeForm_iff g u φ).mp htorse
  let cov := g.leviCivitaConnection
  let U : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (u y)
  let A : Π y : M, TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap (U y)
  have hU : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, U y⟩ : TangentBundle I M)) :=
    g.contMDiff_sharp le_rfl hu_sm
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (A y)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff
      (V := TangentSpace I) (W := Bundle.Trivial M ℝ) A).2 fun s hs y ↦ ?_
    rw [contMDiffAt_totalSpace_iff]
    exact ⟨contMDiffAt_id, by simpa [A] using cov.contMDiffAt_ricciTensor_apply (hU y) (hs y)⟩
  have hhom := cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ)
    ((hA x).mdifferentiableAt (by simp)) k j
  rw [CovariantDerivative.trivial_apply] at hhom
  have hderiv := cov.derivRicciTensor_apply ((hU x).mdifferentiableAt (by simp))
    (mdifferentiableAt_extend I E j) k
  rw [extend_apply_self] at hderiv
  change _ = mvfderiv I (fun y ↦ cov.ricciTensor y (U y) (extend E j y)) x k -
    cov.ricciTensor x (U x) (cov (extend E j) x k) at hhom
  linarith [grw_eq_4_3 hpgr x j k]

/-- **Equation `(4.5)`**: substituting `(4.1)` and `(4.2)` into `(4.4)` yields
`φ Ric_{jk} = θ φ g_{jk} + θ_k u_j - θ u_k u_j - v_k u_j`. -/
theorem grw_eq_4_5 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (x : M) (j k : TangentSpace I x) :
    φ x * g.leviCivitaConnection.ricciTensor x j k =
      θ x * φ x * g x j k + mvfderiv I θ x k * u x j -
        θ x * u x k * u x j - v x k * u x j := by
  obtain ⟨hu_sm, -, htor⟩ := (isTorseFormingUnitTimelikeForm_iff g u φ).mp htorse
  have heig' := (isRicciEigenvectorForm_iff g u θ).mp heig
  let cov := g.leviCivitaConnection
  let U : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (u y)
  let A : Π y : M, TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap (U y)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hA_eq : A = θ • u := by
    funext y; ext z; dsimp only [A]
    rw [LinearMap.toContinuousBilinearMap_apply, hLC.ricciTensor_comm y (U y) z, heig' y z,
      Pi.smul_apply', smul_apply, smul_eq_mul]
  have hA_diff : cov.hom (CovariantDerivative.trivial ℝ) A x k j =
      θ x * (φ x * (g x k j + u x k * u x j)) + mvfderiv I θ x k * u x j := by
    have hleib := congr_arg (fun L ↦ L k j)
      ((cov.hom (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.leibniz
        (x := x) ((hu_sm x).mdifferentiableAt (by simp))
        ((hθ x).mdifferentiableAt (by simp)) trivial)
    rw [hA_eq]; dsimp only [cov] at hleib ⊢
    simpa only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, htor x k j] using hleib
  have hRicU : cov.ricciTensor x (cov U x k) j =
      φ x * cov.ricciTensor x j k + φ x * u x k * (θ x * u x j) := by
    rw [leviCivitaConnection_sharp_of_torseForming htorse x k, map_smul, map_add, map_smul,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      hLC.ricciTensor_comm x k j, hLC.ricciTensor_comm x (U x) j, heig' x j]; ring
  have h44 := grw_eq_4_4 hpgr htorse x k j
  change cov.hom (CovariantDerivative.trivial ℝ) A x k j - cov.ricciTensor x (cov U x k) j =
      u x k * cov.ricciTensor x (U x) j + v x k * u x j at h44
  rw [hA_diff, hRicU, hLC.ricciTensor_comm x (U x) j, heig' x j, g.apply_comm x k j] at h44
  linarith

/-- **Equation `(4.7)`**: antisymmetrizing `(4.5)` in `(j, k)` gives
`dθ(k) u_j = dθ(j) u_k + v_k u_j - v_j u_k`. -/
theorem grw_eq_4_7 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (x : M) (j k : TangentSpace I x) :
    mvfderiv I θ x k * u x j = mvfderiv I θ x j * u x k + v x k * u x j - v x j * u x k := by
  have h45 := grw_eq_4_5 hpgr htorse heig hθ x j k
  have h46 := grw_eq_4_5 hpgr htorse heig hθ x k j
  rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x k j,
    g.apply_comm x k j] at h46; linarith

/-- **Equation `(4.9)`**: contracting `(4.7)` with `u♯` gives
`dθ(k) = (f₁ - f₃) u_k + v_k`, where `f₁ = v(u♯)` and `f₃ = dθ(u♯)`. -/
theorem grw_eq_4_9 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (x : M) (k : TangentSpace I x) :
    mvfderiv I θ x k =
      (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x))) * u x k + v x k := by
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have h47 := grw_eq_4_7 hpgr htorse heig hθ x (g.sharp x (u x)) k
  rw [hu.apply_sharp_self x] at h47; linarith

/-- **Equation `(4.10)`**: substituting `(4.9)` into `(4.5)` and dividing by `φ ≠ 0` yields
`Ric_{jk} = θ g_{jk} + ((f₁ - f₃ - θ) / φ) u_j u_k`. -/
theorem grw_eq_4_10 (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (x : M) (j k : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x j k =
      θ x * g x j k +
        ((v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x) / φ x) *
          (u x j * u x k) := by
  have h45 := grw_eq_4_5 hpgr htorse heig hθ x j k
  rw [grw_eq_4_9 hpgr htorse heig hθ x k] at h45
  refine mul_left_cancel₀ (hφ x) ?_; rw [h45]; field_simp [hφ x]; ring

/-- **Critical forced identity**: contracting `(4.5)` with `u♯` forces `f₁ - f₃ - θ = 0`. -/
theorem grw_f1_sub_f3_sub_theta_eq_zero
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (x : M) :
    v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x = 0 := by
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have hu' := (isUnitTimelikeForm_iff g u).mp hu
  have heig' := (isRicciEigenvectorForm_iff g u θ).mp heig
  have h45 := grw_eq_4_5 hpgr htorse heig hθ x (g.sharp x (u x)) (g.sharp x (u x))
  rw [heig' x (g.sharp x (u x)), hu.apply_sharp_self x, hu' x] at h45; linarith

/-- **Forced Einstein reduction**: `(4.10)` and `f₁ - f₃ - θ = 0` give `Ric = θ g`. -/
theorem grw_ricci_eq_theta_smul_g
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (x : M) (j k : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x j k = θ x * g x j k := by
  rw [grw_eq_4_10 hpgr htorse heig hθ hφ x j k,
    grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x]; simp

/-- Scalar curvature under the forced Einstein reduction: `R = 4 θ`. -/
theorem grw_scalarCurvature_eq_four_mul_theta
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x = 4 * θ x := by
  obtain ⟨hdim, -, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have hB : g.leviCivitaConnection.ricciTensor x = θ x • (g x).toBilinForm := by
    ext j k; exact grw_ricci_eq_theta_smul_g hpgr htorse heig hθ hφ x j k
  rw [g.scalarCurvature_def, hB, metricTrace_smul, metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim]; ring

end Section4Equations

/-! ### 4. Theorem 2, Corollaries (1)–(4), Case-2 Refutations, and Witness -/

section Theorem2AndCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}

/-- **Theorem 2** (general form): a `P(GR_4)` spacetime satisfying `(4.1)`–`(4.2)` with
`φ ≠ 0` and `θ ≠ 0` is a perfect fluid spacetime `(1.1)` with `(θ, (f₁ - f₃ - θ) / φ)`. -/
theorem theorem2_of_torseForming
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0) :
    IsPerfectFluidSpacetime g u θ
      (fun x ↦ (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x) / φ x) := by
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  exact (isPerfectFluidSpacetime_iff g u θ _).mpr
    ⟨hu, fun x ↦ Or.inl (hθ_ne x), fun x a b ↦ grw_eq_4_10 hpgr htorse heig hθ hφ x a b⟩

/-- Companion form of **Theorem 2** displaying the forced Einstein coefficient `β = 0`. -/
theorem theorem2_of_torseForming_zero
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0) :
    IsPerfectFluidSpacetime g u θ 0 := by
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  exact (isPerfectFluidSpacetime_iff g u θ 0).mpr ⟨hu, fun x ↦ Or.inl (hθ_ne x),
    fun x a b ↦ by simp [grw_ricci_eq_theta_smul_g hpgr htorse heig hθ hφ x a b]⟩

/-- **Theorem 2 specialized to `grwWarpedMetric`**: any `4`-dimensional GRW spacetime (`dim EF = 3`)
that is `P(GR_4)` with `u = ∂_t♭` and non-vanishing `f'`, `f''` is a perfect fluid spacetime. -/
theorem theorem2_grwWarpedMetric
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hdim : Module.finrank ℝ EF = 3)
    {v w : (p : U × F) → TangentSpace (𝓘(ℝ, ℝ).prod JF) p →L[ℝ] ℝ}
    {D : (p : U × F) → LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p)}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime (grwWarpedMetric U f hf hf_pos gF)
      (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
      v w D)
    (hf' : ∀ t : U, timeDeriv U f t ≠ 0) (hf'' : ∀ t : U, timeDeriv U (timeDeriv U f) t ≠ 0) :
    IsPerfectFluidSpacetime (grwWarpedMetric U f hf hf_pos gF)
      (lowerVectorField (grwWarpedMetric U f hf hf_pos gF) (grwUnitTimeField (JF := JF) U F))
      (fun p ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1) 0 := by
  have hA := grwWarpedMetric_isTorseForming_and_ricciEigenvector U f hf hf_pos gF hdim
  have hθ_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞
      (fun p : U × F ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1) :=
    ((contMDiff_const.mul (contMDiff_timeDeriv (contMDiff_timeDeriv hf))).div₀ hf
      fun t ↦ (hf_pos t).ne').comp contMDiff_fst
  have hnz (p : U × F) :=
    grwWarpedMetric_torseForming_nonzero_of_deriv_ne U f hf_pos p (hf' p.1) (hf'' p.1)
  exact theorem2_of_torseForming_zero hpgr hA.1 hA.2 hθ_sm (fun p ↦ (hnz p).1) (fun p ↦ (hnz p).2)

/-- **Equations `(4.11)` and `(4.12)`**: combining Theorem 2 with Einstein's field equations
`(1.3)` (`(1.4)`) yields `κ (σ - p) / 2 = θ` and `κ (σ + p) = (f₁ - f₃ - θ) / φ`. -/
theorem corollary1_grw_eq_4_11_4_12
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ) :
    ∀ x : M, κ * ((σ x - p x) / 2) = θ x ∧
      κ * (σ x + p x) =
        (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x) / φ x := by
  obtain ⟨hdim, -, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have h14 := einsteinFieldEq_perfectFluid_coeff_eq hdim
    (theorem2_of_torseForming hpgr htorse heig hθ hφ hθ_ne) hefe
  exact fun x ↦ ⟨(h14.1 x).symm, (h14.2.1 x).symm⟩

/-- Under `(1.3)` with `θ ≠ 0`, the energy density `σ` is nowhere zero. -/
theorem corollary1_sigma_ne_zero
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ)
    (x : M) : σ x ≠ 0 := by
  have h14 := corollary1_grw_eq_4_11_4_12 hpgr htorse heig hθ hφ hθ_ne hefe x
  have h412 := h14.2
  rw [grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x, zero_div] at h412
  intro hσ0; have hks : κ * σ x = 0 := by rw [hσ0, mul_zero]
  exact hθ_ne x (by linarith [h14.1, h412, hks])

/-- **Corollary `(1)` (`\eqref{4.13}`)**: state equation
`p / σ = (f₁ - f₃ - θ - 2 θ φ) / (f₁ - f₃ - θ + 2 θ φ)` when `κ ≠ 0`. -/
theorem corollary1_state_eq_4_13
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ)
    (hκ : κ ≠ 0) (x : M) :
    p x / σ x =
      (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x - 2 * θ x * φ x) /
        (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x + 2 * θ x * φ x) := by
  have h412 := (corollary1_grw_eq_4_11_4_12 hpgr htorse heig hθ hφ hθ_ne hefe x).2
  have h0 := grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x
  rw [h0, zero_div] at h412
  have hσ := corollary1_sigma_ne_zero hpgr htorse heig hθ hφ hθ_ne hefe x
  have hp_neg : p x = -σ x := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h412).resolve_left hκ)
  have hden : 2 * θ x * φ x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (hθ_ne x)) (hφ x)
  rw [hp_neg, neg_div, div_self hσ, h0, zero_sub, zero_add, neg_div, div_self hden]

/-- **Corollary `(4)`**: under `(1.3)` with `κ ≠ 0`, every `P(GR_4)` GRW spacetime satisfies the
dark energy equation of state `σ + p = 0`. -/
theorem corollary4_dark_energy
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ)
    (hκ : κ ≠ 0) : IsDarkEnergy σ p := by
  refine (isDarkEnergy_iff σ p).mpr fun x ↦ ?_
  have h412 := (corollary1_grw_eq_4_11_4_12 hpgr htorse heig hθ hφ hθ_ne hefe x).2
  rw [grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x, zero_div] at h412
  exact (mul_eq_zero.mp h412).resolve_left hκ

/-- **Case-2 Refutation (Corollary `(2)` condition)**: `f₁ = f₃ + θ (1 + 2 φ)` in Corollary `(2)`
(`Pseudo_generalized_2.tex:349`) is impossible when `φ ≠ 0` and `θ ≠ 0`. -/
theorem corollary2_condition_impossible
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0) (x : M) :
    v x (g.sharp x (u x)) ≠ mvfderiv I θ x (g.sharp x (u x)) + θ x * (1 + 2 * φ x) := by
  intro hcond; have h0 := grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x
  exact (mul_eq_zero.mp (by linarith : θ x * φ x = 0)).elim (hθ_ne x) (hφ x)

/-- **Case-2 Refutation of Corollary `(2)`**: under `P(GR_4)` + Theorem A + EFE `(1.3)` (`κ ≠ 0`),
both `f₁ = f₃ + θ (1 + 2 φ)` and a dust matter fluid `IsDustFluid p` are impossible. -/
theorem corollary2_dust_impossible
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ)
    (hκ : κ ≠ 0) (x : M) :
    v x (g.sharp x (u x)) ≠ mvfderiv I θ x (g.sharp x (u x)) + θ x * (1 + 2 * φ x) ∧
      ¬ IsDustFluid p := by
  refine ⟨corollary2_condition_impossible hpgr htorse heig hθ hφ hθ_ne x, fun hdust ↦ ?_⟩
  have hde := (isDarkEnergy_iff σ p).mp
    (corollary4_dark_energy hpgr htorse heig hθ hφ hθ_ne hefe hκ) x
  have h411 := (corollary1_grw_eq_4_11_4_12 hpgr htorse heig hθ hφ hθ_ne hefe x).1
  have hp0 : p x = 0 := (isDustFluid_iff p).mp hdust x
  rw [hp0, (by linarith : σ x = 0)] at h411; simp only [sub_self, zero_div, mul_zero] at h411
  exact hθ_ne x h411.symm

/-- **Case-2 Refutation (Corollary `(3)` condition)**: `f₁ = f₃ + θ (1 + 4 φ)` in Corollary `(3)`
(`Pseudo_generalized_2.tex:350`) is impossible when `φ ≠ 0` and `θ ≠ 0`. -/
theorem corollary3_condition_impossible
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0) (x : M) :
    v x (g.sharp x (u x)) ≠ mvfderiv I θ x (g.sharp x (u x)) + θ x * (1 + 4 * φ x) := by
  intro hcond; have h0 := grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x
  exact (mul_eq_zero.mp (by linarith : θ x * φ x = 0)).elim (hθ_ne x) (hφ x)

/-- **Case-2 Refutation of Corollary `(3)`**: under `P(GR_4)` + Theorem A + EFE `(1.3)` (`κ ≠ 0`),
both `f₁ = f₃ + θ (1 + 4 φ)` and a radiation era fluid `IsRadiationFluid σ p` are impossible. -/
theorem corollary3_radiation_impossible
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    {σ p : M → ℝ} {κ : ℝ} (hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) κ)
    (hκ : κ ≠ 0) (x : M) :
    v x (g.sharp x (u x)) ≠ mvfderiv I θ x (g.sharp x (u x)) + θ x * (1 + 4 * φ x) ∧
      ¬ IsRadiationFluid σ p := by
  refine ⟨corollary3_condition_impossible hpgr htorse heig hθ hφ hθ_ne x, fun hrad ↦ ?_⟩
  have hde := (isDarkEnergy_iff σ p).mp
    (corollary4_dark_energy hpgr htorse heig hθ hφ hθ_ne hefe hκ) x
  have h411 := (corollary1_grw_eq_4_11_4_12 hpgr htorse heig hθ hφ hθ_ne hefe x).1
  have hσp : σ x = 3 * p x := (isRadiationFluid_iff σ p).mp hrad x
  rw [(by linarith : p x = 0), (by linarith : σ x = 0)] at h411
  simp only [sub_self, zero_div, mul_zero] at h411; exact hθ_ne x h411.symm

end Theorem2AndCorollaries

/-! ### 5. Joint Non-Vacuity Witness on 4D Flat-Sliced de Sitter Spacetime -/

section FlatDeSitterWitness

private lemma timeDeriv_exp_one (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (1 * r.1)) t =
      Real.exp (1 * t.1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (1 * s)) (Real.exp (1 * t.1)) t.1 := by
    simpa using ((hasDerivAt_id' t.1).const_mul 1).exp
  rw [show (fun r : (⊤ : Opens ℝ) ↦ Real.exp (1 * r.1)) =
      (fun s : ℝ ↦ Real.exp (1 * s)) ∘ Subtype.val from rfl,
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]

private lemma timeDeriv_timeDeriv_exp_one (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ)
        (timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (1 * r.1))) t =
      Real.exp (1 * t.1) := by
  rw [show timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (1 * r.1)) =
      fun r : (⊤ : Opens ℝ) ↦ Real.exp (1 * r.1) from funext timeDeriv_exp_one]
  exact timeDeriv_exp_one t

/-- **Non-vacuity and instantiation witness on `flatDeSitterMetric 3 1`**: with `u = ∂_t♭`,
`v = -3 u`, `w = u`, `D = 0`, `κ = 1`, `σ = 3`, `p = -3`, `θ = 3`, `φ = 1`, `4`-dimensional
flat-sliced de Sitter spacetime jointly satisfies `IsPseudoGenRicciRecurrentSpacetime`,
Theorem A, Theorem 2, Einstein's field equations `(1.3)`, Corollary `(1)` (`(4.11)`–`(4.13)`),
and Corollary `(4)` (`IsDarkEnergy`), while refuting dust and radiation fluids. -/
theorem grw_theorem2_flatDeSitter_witness :
    let g := flatDeSitterMetric 3 1
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-3 : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ 1) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3) ∧
      IsPerfectFluidSpacetime g u (fun _ ↦ 3) 0 ∧
      SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) 1 ∧
      (∀ x, (1 : ℝ) * ((σ x - p x) / 2) = 3 ∧ (1 : ℝ) * (σ x + p x) = 0 ∧
        p x / σ x = (0 - 2 * 3 * 1) / (0 + 2 * 3 * 1)) ∧
      IsDarkEnergy σ p ∧ ¬ IsDustFluid p ∧ ¬ IsRadiationFluid σ p := by
  dsimp only
  let M := ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)
  let g := flatDeSitterMetric 3 1
  let V := grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))
  let u := lowerVectorField g V
  let v := fun x ↦ (-3 : ℝ) • u x
  let D : (x : M) →
      LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
  let σ : M → ℝ := fun _ ↦ 3
  let p : M → ℝ := fun _ ↦ -3
  have hdim_EF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hdim_E : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim_EF]
  have hL : IsLorentzianMetric 3 g := by
    simpa only [g, flatDeSitterMetric_def, hdim_EF] using isLorentzianMetric_grwWarpedMetric
      (⊤ : Opens ℝ) (fun t ↦ Real.exp (1 * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) 1)
      (fun t ↦ Real.exp_pos (1 * t.1))
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  have hA := grwWarpedMetric_isTorseForming_and_ricciEigenvector (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (1 * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) 1)
    (fun t ↦ Real.exp_pos (1 * t.1))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) hdim_EF
  have hφ_eq : (fun q : M ↦
      timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (1 * t.1)) q.1 / Real.exp (1 * q.1.1)) =
      fun _ ↦ 1 := funext fun q ↦ by rw [timeDeriv_exp_one q.1, div_self (Real.exp_pos _).ne']
  have hθ_eq : (fun q : M ↦ 3 * timeDeriv (⊤ : Opens ℝ)
      (timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (1 * t.1))) q.1 / Real.exp (1 * q.1.1)) =
      fun _ ↦ 3 := funext fun q ↦ by
    rw [timeDeriv_timeDeriv_exp_one q.1]; field_simp [(Real.exp_pos _).ne']
  have htorse : IsTorseFormingUnitTimelikeForm g u (fun _ ↦ 1) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hφ_eq] using hA.1
  have heig : IsRicciEigenvectorForm g u (fun _ ↦ 3) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hθ_eq] using hA.2
  have hu : IsUnitTimelikeForm g u := ((isTorseFormingUnitTimelikeForm_iff g u _).mp htorse).2.1
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hdRic : ∀ x, g.leviCivitaConnection.derivRicciTensor x = 0 := fun x ↦
    hmc.derivRicciTensor_eq_zero_of_isEinsteinWith
      ((ContMDiffNondegenerateMetric.isEinsteinWith_iff g g.leviCivitaConnection 3).mpr
        ricciTensor_flatDeSitterMetric_three_one) x
  have hpgr : IsPseudoGenRicciRecurrentSpacetime g u v u D := by
    rw [isPseudoGenRicciRecurrentSpacetime_iff, isPseudoGenRicciRecurrent_iff,
      isStructureTensor_iff, satisfiesRicciRecurrenceEq_iff]
    refine ⟨hdim_E, hL, hu, fun x ↦ hu.ne_zero x, fun x ↦ smul_ne_zero (by norm_num)
      (hu.ne_zero x), fun x ↦ hu.ne_zero x, ⟨fun _ _ _ ↦ rfl, fun _ ↦ metricTrace_zero _ _,
      fun _ _ ↦ rfl⟩, fun x l k i ↦ ?_⟩
    rw [hdRic x, _root_.zero_apply, _root_.zero_apply, _root_.zero_apply,
      ricciTensor_flatDeSitterMetric_three_one_apply x l k]
    simp only [v, D, smul_apply, smul_eq_mul, Pi.zero_apply, LinearMap.zero_apply, mul_zero,
      add_zero]; ring
  have hφ1 : ∀ _ : M, (1 : ℝ) ≠ 0 := fun _ ↦ one_ne_zero
  have hθ3 : ∀ _ : M, (3 : ℝ) ≠ 0 := fun _ ↦ by norm_num
  have hpfs := theorem2_of_torseForming_zero hpgr htorse heig contMDiff_const hφ1 hθ3
  have hefe : SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) 1 := by
    rw [satisfiesEinsteinFieldEq_iff]; intro x a b
    rw [perfectFluidEMT_apply, ricciTensor_flatDeSitterMetric_three_one_apply,
      scalarCurvature_flatDeSitterMetric_three_one]; dsimp only [σ, p]; ring
  have h14 := corollary1_grw_eq_4_11_4_12 hpgr htorse heig contMDiff_const hφ1 hθ3 hefe
  have h13 := corollary1_state_eq_4_13 hpgr htorse heig contMDiff_const hφ1 hθ3 hefe one_ne_zero
  have hde := corollary4_dark_energy hpgr htorse heig contMDiff_const hφ1 hθ3 hefe one_ne_zero
  let x₀ : M := (⟨0, trivial⟩, 0)
  have href2 := (corollary2_dust_impossible hpgr htorse heig contMDiff_const
    hφ1 hθ3 hefe one_ne_zero x₀).2
  have href3 := (corollary3_radiation_impossible hpgr htorse heig contMDiff_const
    hφ1 hθ3 hefe one_ne_zero x₀).2
  refine ⟨hpgr, htorse, heig, hpfs, hefe, fun x ↦ ?_, hde, href2, href3⟩
  have h14x := h14 x; have h13x := h13 x
  simp only [v, smul_apply, smul_eq_mul, hu.apply_sharp_self x,
    mvfderiv_const, _root_.zero_apply] at h14x h13x
  refine ⟨h14x.1, by linarith [h14x.2], ?_⟩; rw [h13x]; norm_num

end FlatDeSitterWitness

end Papers.arxiv_2407_07104
