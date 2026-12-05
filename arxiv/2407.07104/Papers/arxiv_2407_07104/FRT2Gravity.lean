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

public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Papers.arxiv_2407_07104.Defs
public import Papers.arxiv_2407_07104.GRWSpacetime

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic

/-!
# $P(GR_4)$ GRW Spacetimes in $f(\mathcal{R}, T^2) = \mathcal{R} + T^2$ Gravity (§5)

Formalization of Section 5 (`\eqref{e2}`–`\eqref{e9}` and `Theorem 3`) of Krishnendu De and
Uday Chand De, *Pseudo generalized Ricci-recurrent spacetimes and modified gravity*
(`arXiv:2407.07104v1`), proved under standard Lean axioms.

## Main declarations

- Perfect fluid algebraic tensor identities (`\eqref{e2}`–`\eqref{e3}`, `\eqref{e5}`):
  `metricOp_perfectFluidEMT_apply`, `bilinSquareNorm_perfectFluidEMT`,
  `perfectFluidThetaTensor_eq_variation_identity`.
- Field equation reductions (`\eqref{ee5}`, `\eqref{eee5}`, `\eqref{e6}`–`\eqref{e9}`):
  `grw_ricci_eq_4_10_scalar`, `frt2_eq_e6`, `frt2_eq_e7`, `frt2_eq_e8`, `frt2_eq_e9_raw`,
  `frt2_eq_e9`.
- Exact `P(GR_4)` GRW classification and Case-2 refutations of literal `Theorem 3`:
  `frt2_grw_exact_equations`, `frt2_with_gr_relation_cases`, `frt2_dust_kappa_one_algebraic`,
  `theorem3_stiff_nonvacuum_witness`, `theorem3_refuted_darkEnergy_p_ne_sigma`.

## Source correspondence (`Pseudo_generalized_2.tex`, `arXiv:2407.07104v1`)

- Lines 368–375 (`\eqref{e2}`–`\eqref{e3}`): `perfectFluidThetaTensor_eq_variation_identity`.
- Lines 381–383 (`\eqref{e5}`): `bilinSquareNorm_perfectFluidEMT`.
- Lines 384–391 (`\eqref{ee5}`–`\eqref{eee5}`): `grw_ricci_eq_4_10_scalar`.
- Lines 392–409 (`\eqref{e6}`–`\eqref{e9}`): `frt2_eq_e6`, `frt2_eq_e7`, `frt2_eq_e8`,
  `frt2_eq_e9_raw`, `frt2_eq_e9`.
- Lines 410–418 (`Theorem 3`): `frt2_grw_exact_equations`, `frt2_with_gr_relation_cases`,
  `frt2_dust_kappa_one_algebraic`, `theorem3_stiff_nonvacuum_witness`,
  `theorem3_refuted_darkEnergy_p_ne_sigma`.

## Formalization Notes

Literal `Theorem 3` (`Pseudo_generalized_2.tex:416-418`) is refuted by
`theorem3_stiff_nonvacuum_witness` (non-vacuum stiff fluid in `f(R, T^2) = R + T^2` without
the incompatible GR relation `2 θ = κ (σ - p)`) and `theorem3_refuted_darkEnergy_p_ne_sigma`
(dark energy solution satisfying both `f(R, T^2) = R + T^2` and Einstein's field equations
with `p = -1/4 ≠ 1/4 = σ`, refuting `p = σ = constant`); `frt2_dust_kappa_one_algebraic`
additionally records the algebraic dust exception at `κ = 1`. See
`README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07104

/-! ### 1. Perfect Fluid Algebraic Tensor Identities in Dimension 4 -/

section PerfectFluidIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Raised-index perfect fluid energy-momentum operator:
`(g♯ T)(a) = ((σ + p) u(a)) u♯ + p a`. -/
theorem metricOp_perfectFluidEMT_apply
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (σ p : M → ℝ) (x : M) (a : TangentSpace I x) :
    (g x).toBilinForm.metricOp (g.nondegenerate x) (perfectFluidEMT g u σ p x) a =
      ((σ x + p x) * u x a) • g.sharp x (u x) + p x • a := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun b ↦ ?_)
  change g x ((g x).toBilinForm.metricOp (g.nondegenerate x) (perfectFluidEMT g u σ p x) a -
    (((σ x + p x) * u x a) • g.sharp x (u x) + p x • a)) b = 0
  rw [map_sub, map_add, map_smul, map_smul,
    _root_.sub_apply, _root_.add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show g x ((g x).toBilinForm.metricOp (g.nondegenerate x) (perfectFluidEMT g u σ p x) a) b =
      perfectFluidEMT g u σ p x a b from
      LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x) _ a b,
    perfectFluidEMT_apply]
  have hs := g.apply_sharp_apply x (u x) b
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [hs]
  ring

omit [IsManifold I ∞ M] in
private lemma trace_smulRight_tangentSpace
    (x : M) (f : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (f.toLinearMap.smulRight v) = f v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.smulRight_apply,
    map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
  calc
    ∑ i, f (b i) * b.repr v i = ∑ i, b.repr v i * f (b i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = f (∑ i, b.repr v i • b i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (by rw [map_smul, smul_eq_mul])
    _ = f v := by rw [b.sum_repr v]

/-- **Equation `(e5)`**: for a `4`-dimensional perfect fluid with unit timelike `1`-form `u`,
`T^2 = T_{ij} T^{ij} = 3 p^2 + σ^2`. -/
theorem bilinSquareNorm_perfectFluidEMT
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hu : IsUnitTimelikeForm g u)
    (σ p : M → ℝ) (hdim : Module.finrank ℝ E = 4) (x : M) :
    bilinSquareNorm g x (perfectFluidEMT g u σ p x) = 3 * p x ^ 2 + σ x ^ 2 := by
  let L := (g x).toBilinForm.metricOp (g.nondegenerate x) (perfectFluidEMT g u σ p x)
  have hLsq : L ^ 2 =
      (p x ^ 2 - σ x ^ 2) • (u x).toLinearMap.smulRight (g.sharp x (u x)) +
        (p x ^ 2) • LinearMap.id := by
    ext a
    change L (L a) = _
    rw [metricOp_perfectFluidEMT_apply g σ p x a,
      metricOp_perfectFluidEMT_apply g σ p x (((σ x + p x) * u x a) • g.sharp x (u x) + p x • a)]
    simp only [map_add, map_smul, smul_eq_mul, hu.apply_sharp_self x, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [bilinSquareNorm_def, show (g x).toBilinForm.metricOp (g.nondegenerate x)
      (perfectFluidEMT g u σ p x) = L from rfl, hLsq, map_add, map_smul, map_smul,
    trace_smulRight_tangentSpace x (u x) (g.sharp x (u x)), hu.apply_sharp_self x,
    LinearMap.trace_id, TauCeti.finrank_tangentSpace, hdim, smul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- **Equations `(e2)` → `(e3)`**: for `L_m = p` (metric-independent matter Lagrangian) and
perfect-fluid energy-momentum tensor `T` in dimension `4`, the algebraic variation formula
`(tr(T) g_{jk} - 2 T_{jk}) p + 2 T^l_j T_{lk} - tr(T) T_{jk}` evaluates to
`Θ_{jk} = -(4 p σ + 3 p^2 + σ^2) u_j u_k`. -/
theorem perfectFluidThetaTensor_eq_variation_identity
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hu : IsUnitTimelikeForm g u)
    (σ p : M → ℝ) (hdim : Module.finrank ℝ E = 4) (x : M) (j k : TangentSpace I x) :
    let T := perfectFluidEMT g u σ p x
    let trT := (g x).toBilinForm.metricTrace (g.nondegenerate x) T
    (trT * g x j k - 2 * T j k) * p x +
        2 * T ((g x).toBilinForm.metricOp (g.nondegenerate x) T j) k -
        trT * T j k =
      perfectFluidThetaTensor u σ p x j k := by
  dsimp only
  rw [metricTrace_perfectFluidEMT g hu σ p hdim x,
    metricOp_perfectFluidEMT_apply g σ p x j]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    perfectFluidEMT_apply, perfectFluidThetaTensor_apply, hu.apply_sharp_self x]
  have hs := g.apply_sharp_apply x (u x) k
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [hs]
  ring

end PerfectFluidIdentities

/-! ### 2. Field Equation Reductions (`(ee5)`, `(eee5)`, `(e6)`–`(e9)`) -/

section FieldEquationReductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Equations `(ee5)` and `(eee5)`**: on a `P(GR_4)` spacetime satisfying `(4.1)`–`(4.2)` with
`φ ≠ 0`, contracting `(4.10)` with `g^{jk}` yields `(f₁ - f₃ - θ) / φ = 4 θ - R` and hence
`Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k`. -/
theorem grw_ricci_eq_4_10_scalar
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (x : M) :
    (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x) / φ x =
        4 * θ x - g.scalarCurvature g.leviCivitaConnection x ∧
      ∀ j k : TangentSpace I x,
        g.leviCivitaConnection.ricciTensor x j k =
          θ x * g x j k +
            (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k) := by
  have hee5 : (v x (g.sharp x (u x)) - mvfderiv I θ x (g.sharp x (u x)) - θ x) / φ x =
      4 * θ x - g.scalarCurvature g.leviCivitaConnection x := by
    rw [grw_f1_sub_f3_sub_theta_eq_zero hpgr htorse heig hθ x, zero_div,
      grw_scalarCurvature_eq_four_mul_theta hpgr htorse heig hθ hφ x, sub_self]
  refine ⟨hee5, fun j k ↦ ?_⟩
  rw [grw_eq_4_10 hpgr htorse heig hθ hφ x j k, hee5]

/-- **Equation `(e6)`**: combining `Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k` with the
`f(R, T^2) = R + T^2` field equation `(e1)` in dimension `4` yields
`((R + 3 p^2 + σ^2 + 2 p - 2 θ) / 2) g_{jk} + (3 p^2 + 4 p σ + σ^2 + p + σ - 4 θ + R) u_j u_k = 0`.
-/
theorem frt2_eq_e6
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M) (j k : TangentSpace I x) :
    ((g.scalarCurvature g.leviCivitaConnection x + 3 * p x ^ 2 + σ x ^ 2 + 2 * p x - 2 * θ x) /
          2) *
        g x j k +
      (3 * p x ^ 2 + 4 * p x * σ x + σ x ^ 2 + p x + σ x - 4 * θ x +
          g.scalarCurvature g.leviCivitaConnection x) *
        (u x j * u x k) = 0 := by
  have he1 := (satisfiesFRT2LinearFieldEq_iff g u σ p).mp hfrt x j k
  rw [hRic x j k, perfectFluidThetaTensor_apply, perfectFluidEMT_apply,
    bilinSquareNorm_perfectFluidEMT g hu σ p hdim x] at he1
  linarith

/-- **Equation `(e7)`**: contracting `(e6)` with `u♯` gives
`3 p^2 + 8 p σ + σ^2 + 2 σ - 6 θ + R = 0`. -/
theorem frt2_eq_e7
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M) :
    3 * p x ^ 2 + 8 * p x * σ x + σ x ^ 2 + 2 * σ x - 6 * θ x +
      g.scalarCurvature g.leviCivitaConnection x = 0 := by
  have h6 := frt2_eq_e6 hdim hu hRic hfrt x (g.sharp x (u x)) (g.sharp x (u x))
  rw [(isUnitTimelikeForm_iff g u).mp hu x, hu.apply_sharp_self x] at h6
  linarith

/-- **Equation `(e8)`**: taking the metric trace of `(e6)` in dimension `4` gives
`3 p^2 - 4 p σ + σ^2 - σ + 3 p + R = 0`. -/
theorem frt2_eq_e8
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M) :
    3 * p x ^ 2 - 4 * p x * σ x + σ x ^ 2 - σ x + 3 * p x +
      g.scalarCurvature g.leviCivitaConnection x = 0 := by
  let c₁ := (g.scalarCurvature g.leviCivitaConnection x + 3 * p x ^ 2 + σ x ^ 2 + 2 * p x -
    2 * θ x) / 2
  let c₂ := 3 * p x ^ 2 + 4 * p x * σ x + σ x ^ 2 + p x + σ x - 4 * θ x +
    g.scalarCurvature g.leviCivitaConnection x
  have hB : c₁ • (g x).toBilinForm + c₂ • outerSquareBilin u x = 0 := by
    ext j k
    simpa [ContinuousLinearMap.toBilinForm_apply, outerSquareBilin_apply] using
      frt2_eq_e6 hdim hu hRic hfrt x j k
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim, metricTrace_outerSquareBilin g u x,
    (isUnitTimelikeForm_iff g u).mp hu x, metricTrace_zero] at htr
  dsimp only [c₁, c₂] at htr
  norm_num at htr
  linarith

/-- **Raw difference of `(e7)` and `(e8)`**: without imposing the GR relation `2 θ = κ (σ - p)`,
subtracting `(e8)` from `(e7)` gives `4 p σ + σ - p - 2 θ = 0`. -/
theorem frt2_eq_e9_raw
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M) :
    4 * p x * σ x + σ x - p x - 2 * θ x = 0 := by
  have h7 := frt2_eq_e7 hdim hu hRic hfrt x
  have h8 := frt2_eq_e8 hdim hu hRic hfrt x
  linarith

/-- **Equation `(e9)`**: combining `frt2_eq_e9_raw` with the auxiliary GR relation
`2 θ = κ (σ - p)` gives `4 p σ + (1 - κ) (σ - p) = 0`. -/
theorem frt2_eq_e9
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {κ : ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M)
    (hgr : 2 * θ x = κ * (σ x - p x)) :
    4 * p x * σ x + (1 - κ) * (σ x - p x) = 0 := by
  have hraw := frt2_eq_e9_raw hdim hu hRic hfrt x
  linarith

end FieldEquationReductions

/-! ### 3. Forced `P(GR_4)` GRW Classification and Case Analysis of Equation `(e9)` -/

section ClassificationAndCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Exact `P(GR_4)` GRW equations in `f(R, T^2) = R + T^2` gravity**: combining the forced
Einstein reduction (`R = 4 θ`, `Ric = θ g`) with `(e6)` yields
`2 θ = -(3 p^2 + σ^2 + 2 p)` and `(σ + p) (σ + 3 p + 1) = 0`. -/
theorem frt2_grw_exact_equations [FiniteDimensional ℝ E] [T2Space M]
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ σ p : M → ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hfrt : SatisfiesFRT2LinearFieldEq g u σ p) (x : M) :
    2 * θ x = -(3 * p x ^ 2 + σ x ^ 2 + 2 * p x) ∧
      (σ x + p x) * (σ x + 3 * p x + 1) = 0 := by
  obtain ⟨hdim, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have hRic : ∀ (y : M) (j k : TangentSpace I y),
      g.leviCivitaConnection.ricciTensor y j k =
        θ y * g y j k +
          (4 * θ y - g.scalarCurvature g.leviCivitaConnection y) * (u y j * u y k) :=
    fun y ↦ (grw_ricci_eq_4_10_scalar hpgr htorse heig hθ hφ y).2
  have h7 := frt2_eq_e7 hdim hu hRic hfrt x
  have h8 := frt2_eq_e8 hdim hu hRic hfrt x
  have hR := grw_scalarCurvature_eq_four_mul_theta hpgr htorse heig hθ hφ x
  rw [hR] at h7 h8
  constructor <;> nlinarith

/-- **Algebraic case split of `(e9)` with `2 θ = κ (σ - p)`**:
1. Stiff fluid (`σ = p`) forces `p = σ = 0`, `T = 0`, `θ = 0`.
2. Dust (`p = 0`) with `κ ≠ 1` forces `σ = 0`, `T = 0`, `θ = 0`.
3. Dark energy (`σ + p = 0`) gives either vacuum (`p = σ = θ = 0`) or the constant-density
   solution `p = (κ - 1) / 2`, `σ = (1 - κ) / 2` (with `p = -σ`, not `p = σ`). -/
theorem frt2_with_gr_relation_cases
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {κ : ℝ} (x : M)
    (h9 : 4 * p x * σ x + (1 - κ) * (σ x - p x) = 0)
    (hgr : 2 * θ x = κ * (σ x - p x)) :
    (IsStiffFluid σ p → p x = 0 ∧ σ x = 0 ∧ perfectFluidEMT g u σ p x = 0 ∧ θ x = 0) ∧
      (IsDustFluid p → κ ≠ 1 → σ x = 0 ∧ perfectFluidEMT g u σ p x = 0 ∧ θ x = 0) ∧
      (IsDarkEnergy σ p →
        (p x = 0 ∧ σ x = 0 ∧ θ x = 0) ∨ (p x = (κ - 1) / 2 ∧ σ x = (1 - κ) / 2)) := by
  refine ⟨fun hstiff ↦ ?_, fun hdust hκ1 ↦ ?_, fun hde ↦ ?_⟩
  · have hσp : σ x = p x := (isStiffFluid_iff σ p).mp hstiff x
    rw [hσp] at h9 hgr
    have hp0 : p x = 0 := by nlinarith [sq_nonneg (p x)]
    have hσ0 : σ x = 0 := by linarith
    have hT0 : perfectFluidEMT g u σ p x = 0 := by
      ext a b; simp [perfectFluidEMT_apply, hp0, hσ0]
    exact ⟨hp0, hσ0, hT0, by linarith⟩
  · have hp0 : p x = 0 := (isDustFluid_iff p).mp hdust x
    have hprod : (1 - κ) * σ x = 0 := by rw [hp0] at h9; linarith
    have hσ0 : σ x = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hκ1.symm)
    have hT0 : perfectFluidEMT g u σ p x = 0 := by
      ext a b; simp [perfectFluidEMT_apply, hp0, hσ0]
    rw [hp0, hσ0] at hgr
    exact ⟨hσ0, hT0, by linarith⟩
  · have hsum : σ x + p x = 0 := (isDarkEnergy_iff σ p).mp hde x
    have hσ_neg : σ x = -p x := by linarith
    rw [hσ_neg] at h9 hgr
    have hfac : p x * (2 * p x - (κ - 1)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hp0 | hlin
    · rw [hp0] at hgr hσ_neg
      exact Or.inl ⟨hp0, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **Algebraic dust exception at `κ = 1`**: at `(κ, p, σ, θ, R) = (1, 0, -1, -1/2, -2)`, the
coefficients of `(e6)`, equations `(e7)`–`(e9)`, `2 θ = κ (σ - p)`, and `R = 4 θ` all hold
simultaneously with `σ ≠ 0`. -/
theorem frt2_dust_kappa_one_algebraic :
    let κ : ℝ := 1
    let p : ℝ := 0
    let σ : ℝ := -1
    let θ : ℝ := -1 / 2
    let R : ℝ := -2
    (R + 3 * p ^ 2 + σ ^ 2 + 2 * p - 2 * θ) / 2 = 0 ∧
      3 * p ^ 2 + 4 * p * σ + σ ^ 2 + p + σ - 4 * θ + R = 0 ∧
      3 * p ^ 2 + 8 * p * σ + σ ^ 2 + 2 * σ - 6 * θ + R = 0 ∧
      3 * p ^ 2 - 4 * p * σ + σ ^ 2 - σ + 3 * p + R = 0 ∧
      4 * p * σ + (1 - κ) * (σ - p) = 0 ∧
      2 * θ = κ * (σ - p) ∧
      R = 4 * θ ∧
      σ ≠ 0 := by
  norm_num

end ClassificationAndCases

/-! ### 4. Concrete `P(GR_4)` GRW Spacetime Refutations of Literal Theorem 3 -/

section Theorem3Refutations

private lemma timeDeriv_exp_const (c : ℝ) (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) t =
      c * Real.exp (c * t.1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t.1) * c) t.1 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t.1 := by
      simpa using (hasDerivAt_id' t.1).const_mul c
    exact hmul.exp
  rw [show (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) =
      (fun s : ℝ ↦ Real.exp (c * s)) ∘ Subtype.val from rfl,
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv, mul_comm]

private lemma timeDeriv_timeDeriv_exp_const (c : ℝ) (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ)
        (timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1))) t =
      c ^ 2 * Real.exp (c * t.1) := by
  rw [show timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) =
      (fun s : ℝ ↦ c * Real.exp (c * s)) ∘ Subtype.val from
      funext (timeDeriv_exp_const c)]
  have hd : HasDerivAt (fun s : ℝ ↦ c * Real.exp (c * s))
      (c * (Real.exp (c * t.1) * c)) t.1 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t.1 := by
      simpa using (hasDerivAt_id' t.1).const_mul c
    exact hmul.exp.const_mul c
  rw [timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]
  ring

private lemma inv_sqrt24_sq : (1 / Real.sqrt 24) ^ 2 = (1 / 24 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]

private lemma inv_sqrt24_ne_zero : (1 / Real.sqrt 24 : ℝ) ≠ 0 :=
  one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 24))

private lemma flatDeSitter_geom (H : ℝ) (hH : H ≠ 0) :
    let g := flatDeSitterMetric 3 H
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    IsPseudoGenRicciRecurrentSpacetime g u (fun x ↦ (-(3 * H ^ 2)) • u x) u 0 ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ H) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3 * H ^ 2) ∧
      (∀ x a b, g.leviCivitaConnection.ricciTensor x a b = (3 * H ^ 2) * g x a b) ∧
      (∀ x, g.scalarCurvature g.leviCivitaConnection x = 12 * H ^ 2) := by
  dsimp only
  let M := ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)
  let g := flatDeSitterMetric 3 H
  let V := grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))
  let u := lowerVectorField g V
  have hdim_EF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hdim_E : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim_EF]
  have hL : IsLorentzianMetric 3 g := by
    simpa only [g, flatDeSitterMetric_def, hdim_EF] using isLorentzianMetric_grwWarpedMetric
      (⊤ : Opens ℝ) (fun t ↦ Real.exp (H * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) H)
      (fun t ↦ Real.exp_pos (H * t.1))
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  have hA := grwWarpedMetric_isTorseForming_and_ricciEigenvector (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (H * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) H)
    (fun t ↦ Real.exp_pos (H * t.1))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) hdim_EF
  have hφ_eq : (fun q : M ↦
      timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (H * t.1)) q.1 / Real.exp (H * q.1.1)) =
      fun _ ↦ H := funext fun q ↦ by
    rw [timeDeriv_exp_const H q.1, mul_div_cancel_right₀ H (Real.exp_pos _).ne']
  have hθ_eq : (fun q : M ↦ 3 * timeDeriv (⊤ : Opens ℝ)
      (timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (H * t.1))) q.1 / Real.exp (H * q.1.1)) =
      fun _ ↦ 3 * H ^ 2 := funext fun q ↦ by
    rw [timeDeriv_timeDeriv_exp_const H q.1, ← mul_assoc,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have htorse : IsTorseFormingUnitTimelikeForm g u (fun _ ↦ H) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hφ_eq] using hA.1
  have heig : IsRicciEigenvectorForm g u (fun _ ↦ 3 * H ^ 2) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hθ_eq] using hA.2
  have hu : IsUnitTimelikeForm g u := ((isTorseFormingUnitTimelikeForm_iff g u _).mp htorse).2.1
  have hRic_eq : ∀ x : M, g.leviCivitaConnection.ricciTensor x =
      (3 * H ^ 2) • (g x).toBilinForm := fun x ↦ by
    simpa only [g, Nat.cast_ofNat] using ricciTensor_flatDeSitterMetric 3 H x
  have hRic : ∀ (x : M) (a b : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x),
      g.leviCivitaConnection.ricciTensor x a b = (3 * H ^ 2) * g x a b := fun x a b ↦ by
    rw [hRic_eq x]; rfl
  have hR : ∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 12 * H ^ 2 := fun x ↦ by
    rw [show g = flatDeSitterMetric 3 H from rfl, scalarCurvature_flatDeSitterMetric 3 H x]
    norm_num
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hdRic : ∀ x : M, g.leviCivitaConnection.derivRicciTensor x = 0 := fun x ↦
    hmc.derivRicciTensor_eq_zero_of_isEinsteinWith
      ((ContMDiffNondegenerateMetric.isEinsteinWith_iff g g.leviCivitaConnection (3 * H ^ 2)).mpr
        hRic_eq) x
  have hcoeff_ne : -(3 * H ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH))
  have hpgr : IsPseudoGenRicciRecurrentSpacetime g u (fun x ↦ (-(3 * H ^ 2)) • u x) u 0 := by
    rw [isPseudoGenRicciRecurrentSpacetime_iff, isPseudoGenRicciRecurrent_iff,
      isStructureTensor_iff, satisfiesRicciRecurrenceEq_iff]
    refine ⟨hdim_E, hL, hu, fun x ↦ hu.ne_zero x, fun x ↦ smul_ne_zero hcoeff_ne (hu.ne_zero x),
      fun x ↦ hu.ne_zero x, ⟨fun _ _ _ ↦ rfl, fun _ ↦ metricTrace_zero _ _, fun _ _ ↦ rfl⟩,
      fun x l k i ↦ ?_⟩
    rw [hdRic x, _root_.zero_apply, _root_.zero_apply, _root_.zero_apply, hRic x l k]
    simp only [smul_apply, smul_eq_mul, Pi.zero_apply, LinearMap.zero_apply, mul_zero, add_zero]
    ring
  exact ⟨hpgr, htorse, heig, hRic, hR⟩

private lemma perfectFluidEMT_ne_zero_of_sigma_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {σ p : M → ℝ}
    (hu : IsUnitTimelikeForm g u) {x : M} (hσ : σ x ≠ 0) :
    perfectFluidEMT g u σ p x ≠ 0 := by
  intro h0
  have hev := DFunLike.congr_fun (DFunLike.congr_fun h0 (g.sharp x (u x))) (g.sharp x (u x))
  simp only [LinearMap.zero_apply, perfectFluidEMT_apply, hu.apply_sharp_self x,
    (isUnitTimelikeForm_iff g u).mp hu x] at hev
  exact hσ (by linarith)

private lemma flatDeSitter_invSqrt24_frt2 {σ₀ p₀ : ℝ}
    (h1 : 3 * p₀ ^ 2 + σ₀ ^ 2 + 2 * p₀ + 1 / 4 = 0)
    (h2 : (σ₀ + p₀) * (σ₀ + 3 * p₀ + 1) = 0) :
    let g := flatDeSitterMetric 3 (1 / Real.sqrt 24)
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    SatisfiesFRT2LinearFieldEq g u (fun _ ↦ σ₀) (fun _ ↦ p₀) := by
  dsimp only
  obtain ⟨hpgr, -, -, hRic, hR⟩ := flatDeSitter_geom (1 / Real.sqrt 24) inv_sqrt24_ne_zero
  obtain ⟨hdim, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff _ _ _ _ _).mp hpgr
  have hH2 := inv_sqrt24_sq
  rw [satisfiesFRT2LinearFieldEq_iff]
  intro x a b
  rw [hRic x a b, hR x, hH2, perfectFluidThetaTensor_apply, perfectFluidEMT_apply,
    bilinSquareNorm_perfectFluidEMT _ hu (fun _ ↦ σ₀) (fun _ ↦ p₀) hdim x]
  linear_combination
    -(1 / 2) * h1 * flatDeSitterMetric 3 (1 / Real.sqrt 24) x a b -
      h2 * (lowerVectorField (flatDeSitterMetric 3 (1 / Real.sqrt 24))
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))) x a *
        lowerVectorField (flatDeSitterMetric 3 (1 / Real.sqrt 24))
          (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))) x b)

/-- **Case-2 Refutation of Theorem 3 (stiff fluid branch)**: `flatDeSitterMetric 3 (1 / √24)`
is a `P(GR_4)` GRW spacetime with `φ = 1 / √24 ≠ 0`, `θ = 1 / 8 ≠ 0`, obeying
`f(R, T^2) = R + T^2` gravity (`SatisfiesFRT2LinearFieldEq`) with a **non-vacuum** stiff matter
fluid `σ = p = -1 / 4` (`T ≠ 0` everywhere), refuting the claim in Theorem 3 that no such
spacetime can admit a stiff matter fluid. -/
theorem theorem3_stiff_nonvacuum_witness :
    let H : ℝ := 1 / Real.sqrt 24
    let g := flatDeSitterMetric 3 H
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-1 / 8 : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -1 / 4
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -1 / 4
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ H) ∧
      H ≠ 0 ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 1 / 8) ∧
      (1 / 8 : ℝ) ≠ 0 ∧
      SatisfiesFRT2LinearFieldEq g u σ p ∧
      IsStiffFluid σ p ∧
      ∀ x, perfectFluidEMT g u σ p x ≠ 0 := by
  dsimp only
  obtain ⟨hpgr, htorse, heig, -, -⟩ := flatDeSitter_geom (1 / Real.sqrt 24) inv_sqrt24_ne_zero
  have h3H2 : 3 * (1 / Real.sqrt 24) ^ 2 = (1 / 8 : ℝ) := by rw [inv_sqrt24_sq]; norm_num
  have hneg : -(3 * (1 / Real.sqrt 24) ^ 2) = (-1 / 8 : ℝ) := by rw [h3H2]; norm_num
  rw [hneg] at hpgr
  rw [h3H2] at heig
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff _ _ _ _ _).mp hpgr
  exact ⟨hpgr, htorse, inv_sqrt24_ne_zero, heig, by norm_num,
    flatDeSitter_invSqrt24_frt2 (by norm_num) (by norm_num),
    (isStiffFluid_iff _ _).mpr fun _ ↦ rfl,
    fun _ ↦ perfectFluidEMT_ne_zero_of_sigma_ne_zero hu (by norm_num)⟩

/-- **Case-2 Refutation of Theorem 3 (dark energy branch)**: `flatDeSitterMetric 3 (1 / √24)`
with `σ = 1 / 4`, `p = -1 / 4`, and `κ = 1 / 2` is a `P(GR_4)` GRW spacetime (`φ = 1 / √24 ≠ 0`,
`θ = 1 / 8 ≠ 0`) obeying **both** `f(R, T^2) = R + T^2` gravity (`SatisfiesFRT2LinearFieldEq`)
and Einstein's field equations (`SatisfiesEinsteinFieldEq` with `κ = 1 / 2`, hence
`2 θ = κ (σ - p)` and `(e9)`) with a non-vacuum dark energy fluid (`σ + p = 0`), **yet**
`p x ≠ σ x` everywhere (`-1 / 4 ≠ 1 / 4`), refuting Theorem 3's literal claim `p = σ = constant`.
-/
theorem theorem3_refuted_darkEnergy_p_ne_sigma :
    let H : ℝ := 1 / Real.sqrt 24
    let g := flatDeSitterMetric 3 H
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-1 / 8 : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1 / 4
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -1 / 4
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ H) ∧
      H ≠ 0 ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 1 / 8) ∧
      (1 / 8 : ℝ) ≠ 0 ∧
      SatisfiesFRT2LinearFieldEq g u σ p ∧
      SatisfiesEinsteinFieldEq g (perfectFluidEMT g u σ p) (1 / 2) ∧
      IsDarkEnergy σ p ∧
      (∀ x, perfectFluidEMT g u σ p x ≠ 0) ∧
      ∀ x, p x ≠ σ x := by
  dsimp only
  obtain ⟨hpgr, htorse, heig, hRic, hR⟩ := flatDeSitter_geom (1 / Real.sqrt 24) inv_sqrt24_ne_zero
  have h3H2 : 3 * (1 / Real.sqrt 24) ^ 2 = (1 / 8 : ℝ) := by rw [inv_sqrt24_sq]; norm_num
  have hneg : -(3 * (1 / Real.sqrt 24) ^ 2) = (-1 / 8 : ℝ) := by rw [h3H2]; norm_num
  rw [hneg] at hpgr
  rw [h3H2] at heig
  obtain ⟨-, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff _ _ _ _ _).mp hpgr
  have hefe : SatisfiesEinsteinFieldEq (flatDeSitterMetric 3 (1 / Real.sqrt 24))
      (perfectFluidEMT (flatDeSitterMetric 3 (1 / Real.sqrt 24))
        (lowerVectorField (flatDeSitterMetric 3 (1 / Real.sqrt 24))
          (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))))
        (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 4)) (1 / 2) := by
    rw [satisfiesEinsteinFieldEq_iff]
    intro x a b
    rw [perfectFluidEMT_apply, hRic x a b, hR x, inv_sqrt24_sq]
    ring
  exact ⟨hpgr, htorse, inv_sqrt24_ne_zero, heig, by norm_num,
    flatDeSitter_invSqrt24_frt2 (by norm_num) (by norm_num),
    hefe, (isDarkEnergy_iff _ _).mpr fun _ ↦ by norm_num,
    fun _ ↦ perfectFluidEMT_ne_zero_of_sigma_ne_zero hu (by norm_num), fun _ ↦ by norm_num⟩

end Theorem3Refutations

end Papers.arxiv_2407_07104
