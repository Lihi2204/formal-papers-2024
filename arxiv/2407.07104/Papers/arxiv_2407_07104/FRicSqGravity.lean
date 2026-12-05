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

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2407_07104.Defs
public import Papers.arxiv_2407_07104.GRWSpacetime

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic

/-!
# $P(GR_4)$ GRW Spacetimes in Ricci-Tensor-Squared $f(\mathcal{R}^\ast)$-Gravity (§6 & §6.A)

Formalization of Section 6 (`\eqref{e5.4}`–`\eqref{e5.7}`, `Theorem 4`, `Remark 1`,
`\eqref{5.8}`–`\eqref{5.10}`) and Subsection 6.A (`f(R^*) = \ln(R^*) - \exp(-R^*)`,
`\eqref{5.11}`–`\eqref{5.12}`, and Energy Conditions, Figs. 1–4) of Krishnendu De and
Uday Chand De, *Pseudo generalized Ricci-recurrent spacetimes and modified gravity*
(`arXiv:2407.07104v1`), proved under standard Lean axioms.

## Main declarations

- Ricci operator, contracted squared Ricci tensor, and Ricci-squared scalar
  (`\eqref{5.8}`–`\eqref{5.10}`): `ricciOp_eq_of_ricciForm`,
  `ricciContractSq_eq_of_ricciForm`, `ricciSquared_eq_of_ricciForm`,
  `ricciSquared_eq_four_mul_sq_of_grw`.
- Modified field equations, `Theorem 4`, and `Remark 1` refutation
  (`\eqref{e5.4}`–`\eqref{e5.7}`): `fricSq_eq_e5_4`, `fricSq_eq_e5_5`, `fricSq_eq_e5_6`,
  `fricSq_eq_e5_7`, `theorem4_fricSq_grw`, `theorem4_const_darkEnergy_of_preconnected`,
  `theorem4_flatDeSitter_remark1_witness`.
- Subsection 6.A (`f(R^*) = \ln(R^*) - \exp(-R^*)`) energy-condition verification on `[1, 3]^2`
  and SEC refutation on the GRW locus `R = 4 θ`:
  `modelA_sigma_p_eq_5_11_5_12`, `modelA_energyConditions_on_box`,
  `modelA_violates_SEC_at_one_four`, `modelA_grw_violates_SEC_on_flatDeSitter`.

## Source correspondence (`Pseudo_generalized_2.tex`, `arXiv:2407.07104v1`)

- Lines 445–468 (`\eqref{e5.4}`–`\eqref{e5.7}`, `Theorem 4`): `fricSq_eq_e5_4`,
  `fricSq_eq_e5_5`, `fricSq_eq_e5_6`, `fricSq_eq_e5_7`, `theorem4_fricSq_grw`.
- Lines 469–471 (`Remark 1`): `theorem4_const_darkEnergy_of_preconnected`,
  `theorem4_flatDeSitter_remark1_witness`.
- Lines 474–485 (`\eqref{5.8}`–`\eqref{5.10}`): `ricciOp_eq_of_ricciForm`,
  `ricciContractSq_eq_of_ricciForm`, `ricciSquared_eq_of_ricciForm`,
  `ricciSquared_eq_four_mul_sq_of_grw`.
- Lines 487–520 (Subsection 6.A, `\eqref{5.11}`–`\eqref{5.12}`, Figs. 1–4):
  `modelA_sigma_p_eq_5_11_5_12`, `modelA_energyConditions_on_box`,
  `modelA_violates_SEC_at_one_four`, `modelA_grw_violates_SEC_on_flatDeSitter`.

## Formalization Notes

- `Remark 1` (`Pseudo_generalized_2.tex:469-471`) claims `σ` and `p` are non-constant; on any
  preconnected `P(GR_4)` GRW spacetime, forced Einsteinness (`Ric = θ g`) and Einstein's
  constancy theorem force `θ`, `σ`, and `p` to be constants with `σ + p = 0`
  (`theorem4_const_darkEnergy_of_preconnected`, witnessed by
  `theorem4_flatDeSitter_remark1_witness`).
- Subsection 6.A (`Pseudo_generalized_2.tex:519-520`) claims SEC holds for `P(GR_4)` GRW
  spacetimes in Model A; while all four energy conditions hold on the formal parameter box
  `(θ, R) ∈ [1, 3] × [1, 3]` (`modelA_energyConditions_on_box`), on the true GRW locus
  `R = 4 θ` at `(θ, R) = (1, 4)` (matching the `-2` dip in `fig4.eps.png`) SEC fails
  (`modelA_violates_SEC_at_one_four`, realized geometrically on `flatDeSitterMetric 3 (1 / √3)`
  in `modelA_grw_violates_SEC_on_flatDeSitter`). See `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07104

/-! ### 1. Ricci Operator, Contracted Ricci Square, and Ricci-Squared Scalar -/

section RicciSquaredIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [IsManifold I ∞ M] [T2Space M] in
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
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    _ = f v := by rw [b.sum_repr v]

omit [IsManifold I ∞ M] [T2Space M] in
private lemma trace_id_tangentSpace_eq_four (hdim : Module.finrank ℝ E = 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
      4 := by
  rw [LinearMap.trace_id]
  have hcard : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 4 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
    norm_num
  simpa [Module.finrank_eq_rank] using hcard

private lemma grw_ricciForm_of_pgr
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) :
    Module.finrank ℝ E = 4 ∧ IsUnitTimelikeForm g u ∧
      ∀ (y : M) (j k : TangentSpace I y),
        g.leviCivitaConnection.ricciTensor y j k =
          θ y * g y j k +
            (4 * θ y - g.scalarCurvature g.leviCivitaConnection y) * (u y j * u y k) := by
  obtain ⟨hdim, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  refine ⟨hdim, hu, fun y j k ↦ ?_⟩
  rw [grw_ricci_eq_theta_smul_g hpgr htorse heig hθ hφ y j k,
    grw_scalarCurvature_eq_four_mul_theta hpgr htorse heig hθ hφ y]
  ring

/-- Raised-index Ricci operator under the decomposition
`Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k`:
`Ric♯(a) = θ a + ((4 θ - R) u(a)) u♯`. -/
theorem ricciOp_eq_of_ricciForm
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ R : M → ℝ}
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k + (4 * θ x - R x) * (u x j * u x k))
    (x : M) (a : TangentSpace I x) :
    g.ricciOp g.leviCivitaConnection x a =
      θ x • a + ((4 * θ x - R x) * u x a) • g.sharp x (u x) := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun b ↦ ?_)
  change g x (g.ricciOp g.leviCivitaConnection x a -
    (θ x • a + ((4 * θ x - R x) * u x a) • g.sharp x (u x))) b = 0
  rw [map_sub, map_add, map_smul, map_smul, _root_.sub_apply, _root_.add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, g.apply_ricciOp_apply, hRic x a b]
  have hs := g.apply_sharp_apply x (u x) b
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [hs]
  ring

/-- Contracted squared Ricci tensor `R^h_j R_{kh}` under the decomposition
`Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k` with unit timelike `u`:
`R^h_j R_{kh} = θ^2 g_{jk} + (4 θ - R)(R - 2 θ) u_j u_k`. -/
theorem ricciContractSq_eq_of_ricciForm
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ R : M → ℝ}
    (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k + (4 * θ x - R x) * (u x j * u x k))
    (x : M) (j k : TangentSpace I x) :
    ricciContractSq g x j k =
      θ x ^ 2 * g x j k + (4 * θ x - R x) * (R x - 2 * θ x) * (u x j * u x k) := by
  rw [ricciContractSq_def, ricciOp_eq_of_ricciForm hRic x j, hRic x _ k,
    map_add, map_smul, map_smul, _root_.add_apply, smul_apply, smul_apply,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hu.apply_sharp_self x]
  have hs := g.apply_sharp_apply x (u x) k
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [hs]
  ring

/-- **Ricci-tensor-squared scalar formula** (equations `(5.8)`–`(5.10)`): in dimension `4`,
if `Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k` with unit timelike `u`, then
`R^* = R_{jk} R^{jk} = 12 θ^2 - 6 θ R + R^2`. -/
theorem ricciSquared_eq_of_ricciForm
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ R : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k + (4 * θ x - R x) * (u x j * u x k))
    (x : M) :
    ricciSquared g x = 12 * θ x ^ 2 - 6 * θ x * R x + R x ^ 2 := by
  let L := g.ricciOp g.leviCivitaConnection x
  have hLsq : L ^ 2 =
      (θ x ^ 2) • LinearMap.id +
        ((4 * θ x - R x) * (R x - 2 * θ x)) • (u x).toLinearMap.smulRight (g.sharp x (u x)) := by
    ext a
    change L (L a) = _
    rw [ricciOp_eq_of_ricciForm hRic x a,
      ricciOp_eq_of_ricciForm hRic x (θ x • a + ((4 * θ x - R x) * u x a) • g.sharp x (u x))]
    simp only [map_add, map_smul, smul_eq_mul, hu.apply_sharp_self x, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, smul_add, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [ricciSquared_def, bilinSquareNorm_def, ← g.ricciOp_def,
    show g.ricciOp g.leviCivitaConnection x = L from rfl, hLsq, map_add, map_smul, map_smul,
    trace_id_tangentSpace_eq_four hdim x, trace_smulRight_tangentSpace x (u x) (g.sharp x (u x)),
    hu.apply_sharp_self x, smul_eq_mul, smul_eq_mul]
  ring

/-- On a `P(GR_4)` GRW spacetime (`R = 4 θ`), the Ricci-tensor-squared scalar reduces to
`R^* = 4 θ^2`. -/
theorem ricciSquared_eq_four_mul_sq_of_grw
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (x : M) :
    ricciSquared g x = 4 * θ x ^ 2 := by
  obtain ⟨hdim, hu, hRic⟩ := grw_ricciForm_of_pgr hpgr htorse heig hθ hφ
  rw [ricciSquared_eq_of_ricciForm hdim hu hRic x,
    grw_scalarCurvature_eq_four_mul_theta hpgr htorse heig hθ hφ x]
  ring

end RicciSquaredIdentities

/-! ### 2. Modified Field Equations, Theorem 4, and Remark 1 Refutation -/

section FieldEquationsAndTheorem4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Modified field equation decomposition `(e5.4)`**: substituting the Ricci form
`Ric_{jk} = θ g_{jk} + (4 θ - R) u_j u_k` and the perfect-fluid energy-momentum tensor into the
`f(R^*)` field equation `(e5.3)` yields a linear combination of `g_{jk}` and `u_j u_k`. -/
theorem fricSq_eq_e5_4
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {f : ℝ → ℝ} {κ : ℝ}
    (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ)
    (x : M) (j k : TangentSpace I x) :
    (θ x + 2 * θ x ^ 2 * deriv f (ricciSquared g x) -
          (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 - κ * p x) *
        g x j k +
      (4 * θ x - g.scalarCurvature g.leviCivitaConnection x -
        (16 * θ x ^ 2 - 12 * θ x * g.scalarCurvature g.leviCivitaConnection x +
          2 * g.scalarCurvature g.leviCivitaConnection x ^ 2) *
          deriv f (ricciSquared g x) - κ * p x - κ * σ x) * (u x j * u x k) = 0 := by
  have h53 := (satisfiesFRicSqFieldEq_iff g (perfectFluidEMT g u σ p) f κ).mp hfe x j k
  rw [hRic x j k, ricciContractSq_eq_of_ricciForm hu hRic x j k, perfectFluidEMT_apply] at h53
  linarith

/-- **Energy density equation `(e5.5)`**: contracting `(e5.4)` with `u♯` yields
`κ σ = 3 θ - R - 2 (3 θ - R)^2 f'(R^*) + (R + f(R^*)) / 2`. -/
theorem fricSq_eq_e5_5
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {f : ℝ → ℝ} {κ : ℝ}
    (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (x : M) :
    κ * σ x =
      3 * θ x - g.scalarCurvature g.leviCivitaConnection x -
        2 * (3 * θ x - g.scalarCurvature g.leviCivitaConnection x) ^ 2 *
          deriv f (ricciSquared g x) +
        (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 := by
  have h54 := fricSq_eq_e5_4 hu hRic hfe x (g.sharp x (u x)) (g.sharp x (u x))
  rw [(isUnitTimelikeForm_iff g u).mp hu x, hu.apply_sharp_self x] at h54
  linarith

/-- **Trace equation `(e5.6)`**: taking the metric trace of `(e5.4)` in dimension `4` yields
`3 κ p - κ σ = R + 2 (12 θ^2 - 6 θ R + R^2) f'(R^*) - 2 (R + f(R^*))`. -/
theorem fricSq_eq_e5_6
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {f : ℝ → ℝ} {κ : ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (x : M) :
    3 * κ * p x - κ * σ x =
      g.scalarCurvature g.leviCivitaConnection x +
        2 * (12 * θ x ^ 2 - 6 * θ x * g.scalarCurvature g.leviCivitaConnection x +
          g.scalarCurvature g.leviCivitaConnection x ^ 2) * deriv f (ricciSquared g x) -
        2 * (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) := by
  let c₁ : ℝ := θ x + 2 * θ x ^ 2 * deriv f (ricciSquared g x) -
    (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 - κ * p x
  let c₂ : ℝ := 4 * θ x - g.scalarCurvature g.leviCivitaConnection x -
    (16 * θ x ^ 2 - 12 * θ x * g.scalarCurvature g.leviCivitaConnection x +
      2 * g.scalarCurvature g.leviCivitaConnection x ^ 2) * deriv f (ricciSquared g x) -
    κ * p x - κ * σ x
  have hB : c₁ • (g x).toBilinForm + c₂ • outerSquareBilin u x = 0 := by
    ext j k
    simpa [c₁, c₂, ContinuousLinearMap.toBilinForm_apply, outerSquareBilin_apply] using
      fricSq_eq_e5_4 hu hRic hfe x j k
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim, metricTrace_outerSquareBilin g u x,
    (isUnitTimelikeForm_iff g u).mp hu x, metricTrace_zero] at htr
  norm_num at htr
  dsimp only [c₁, c₂] at htr
  linarith

/-- **Isotropic pressure equation `(e5.7)`**: combining `(e5.5)` and `(e5.6)` yields
`κ p = θ + 2 θ^2 f'(R^*) - (R + f(R^*)) / 2`. -/
theorem fricSq_eq_e5_7
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {θ σ p : M → ℝ} {f : ℝ → ℝ} {κ : ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hRic : ∀ (x : M) (j k : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x j k =
        θ x * g x j k +
          (4 * θ x - g.scalarCurvature g.leviCivitaConnection x) * (u x j * u x k))
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (x : M) :
    κ * p x =
      θ x + 2 * θ x ^ 2 * deriv f (ricciSquared g x) -
        (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 := by
  have h55 := fricSq_eq_e5_5 hu hRic hfe x
  have h56 := fricSq_eq_e5_6 hdim hu hRic hfe x
  linarith

/-- **Theorem 4**: in any `P(GR_4)` GRW spacetime solution of `f(R^*)`-gravity with perfect-fluid
matter, the energy density `σ` and isotropic pressure `p` satisfy `(e5.5)` and `(e5.7)`. -/
theorem theorem4_fricSq_grw
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ σ p : M → ℝ}
    {f : ℝ → ℝ} {κ : ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0)
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (x : M) :
    κ * σ x =
        3 * θ x - g.scalarCurvature g.leviCivitaConnection x -
          2 * (3 * θ x - g.scalarCurvature g.leviCivitaConnection x) ^ 2 *
            deriv f (ricciSquared g x) +
          (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 ∧
      κ * p x =
        θ x + 2 * θ x ^ 2 * deriv f (ricciSquared g x) -
          (g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2 := by
  obtain ⟨hdim, hu, hRic⟩ := grw_ricciForm_of_pgr hpgr htorse heig hθ hφ
  exact ⟨fricSq_eq_e5_5 hu hRic hfe x, fricSq_eq_e5_7 hdim hu hRic hfe x⟩

/-- **Refutation of Remark 1**: on any preconnected `P(GR_4)` GRW spacetime solving
`f(R^*)`-gravity with `κ ≠ 0`, the forced Einstein identity `Ric = θ g` implies (by Einstein's
constancy theorem in dimension `4 ≠ 2`) that `θ` is constant, the fluid obeys the dark energy
equation of state `σ + p = 0`, and both `σ` and `p` are constant. -/
theorem theorem4_const_darkEnergy_of_preconnected [PreconnectedSpace M]
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ σ p : M → ℝ}
    {f : ℝ → ℝ} {κ : ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0)
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (hκ : κ ≠ 0) :
    (∀ x y : M, θ x = θ y) ∧ IsDarkEnergy σ p ∧ (∀ x y : M, σ x = σ y ∧ p x = p y) := by
  obtain ⟨hdim, -, -, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff g u v w D).mp hpgr
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hRic_smul : ∀ y : M, g.leviCivitaConnection.ricciTensor y = θ y • (g y).toBilinForm := by
    intro y; ext j k
    exact grw_ricci_eq_theta_smul_g hpgr htorse heig hθ hφ y j k
  have hθ_const : ∀ x y : M, θ x = θ y :=
    hLC.isMetricCompatible.eq_of_ricciTensor_eq_smul hLC.torsion (by omega) hRic_smul
  have hR (x : M) := grw_scalarCurvature_eq_four_mul_theta hpgr htorse heig hθ hφ x
  have hRsq (x : M) := ricciSquared_eq_four_mul_sq_of_grw hpgr htorse heig hθ hφ x
  have h4 (x : M) := theorem4_fricSq_grw hpgr htorse heig hθ hφ hfe x
  have hde : IsDarkEnergy σ p := by
    refine (isDarkEnergy_iff σ p).mpr fun x ↦ ?_
    have ⟨h55, h57⟩ := h4 x
    rw [hR x] at h55 h57
    have hsum : κ * (σ x + p x) = 0 := by linarith
    exact (mul_eq_zero.mp hsum).resolve_left hκ
  refine ⟨hθ_const, hde, fun x y ↦ ?_⟩
  have ⟨h55x, h57x⟩ := h4 x
  have ⟨h55y, h57y⟩ := h4 y
  rw [hR x, hRsq x] at h55x h57x
  rw [hR y, hRsq y, ← hθ_const x y] at h55y h57y
  exact ⟨mul_left_cancel₀ hκ (by linarith), mul_left_cancel₀ hκ (by linarith)⟩

/-- Explicit negation form of the **Remark 1 refutation**: on any preconnected `P(GR_4)` GRW
spacetime solving `f(R^*)`-gravity with `κ ≠ 0`, neither `σ` nor `p` can be non-constant. -/
theorem remark1_not_nonconstant_of_preconnected [PreconnectedSpace M]
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ σ p : M → ℝ}
    {f : ℝ → ℝ} {κ : ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0)
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) f κ) (hκ : κ ≠ 0) :
    ¬ (∃ x y : M, σ x ≠ σ y) ∧ ¬ (∃ x y : M, p x ≠ p y) := by
  have hconst := (theorem4_const_darkEnergy_of_preconnected hpgr htorse heig hθ hφ hfe hκ).2.2
  exact ⟨fun ⟨x, y, hne⟩ ↦ hne (hconst x y).1, fun ⟨x, y, hne⟩ ↦ hne (hconst x y).2⟩

end FieldEquationsAndTheorem4

/-! ### 3. Subsection 6.A: Model A (`f(R^*) = ln(R^*) - exp(-R^*)`) and Energy Conditions -/

section ModelA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Equations `(5.11)` and `(5.12)`**: for Model A (`f(R^*) = ln(R^*) - exp(-R^*)`), any
`P(GR_4)` GRW spacetime solution with `θ ≠ 0` and `κ ≠ 0` satisfies
`σ = modelASigma κ θ R` and `p = modelAP κ θ R`. -/
theorem modelA_sigma_p_eq_5_11_5_12
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ σ p : M → ℝ} {κ : ℝ}
    (hpgr : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (htorse : IsTorseFormingUnitTimelikeForm g u φ)
    (heig : IsRicciEigenvectorForm g u θ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hφ : ∀ x : M, φ x ≠ 0) (hθ_ne : ∀ x : M, θ x ≠ 0)
    (hfe : SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) modelAF κ) (hκ : κ ≠ 0) (x : M) :
    σ x = modelASigma κ (θ x) (g.scalarCurvature g.leviCivitaConnection x) ∧
      p x = modelAP κ (θ x) (g.scalarCurvature g.leviCivitaConnection x) := by
  obtain ⟨hdim, hu, hRic⟩ := grw_ricciForm_of_pgr hpgr htorse heig hθ hφ
  have hr_eq : ricciSquared g x =
      12 * θ x ^ 2 - 6 * θ x * g.scalarCurvature g.leviCivitaConnection x +
        g.scalarCurvature g.leviCivitaConnection x ^ 2 :=
    ricciSquared_eq_of_ricciForm hdim hu hRic x
  have hr_ne : ricciSquared g x ≠ 0 := by
    rw [ricciSquared_eq_four_mul_sq_of_grw hpgr htorse heig hθ hφ x]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hθ_ne x))
  have ⟨h55, h57⟩ := theorem4_fricSq_grw hpgr htorse heig hθ hφ hfe x
  rw [modelAF_def, deriv_modelAF hr_ne, hr_eq] at h55 h57
  constructor
  · rw [modelASigma_def]
    refine mul_left_cancel₀ hκ ?_
    rw [mul_div_cancel₀ _ hκ, h55]
    ring
  · rw [modelAP_def]
    refine mul_left_cancel₀ hκ ?_
    rw [mul_div_cancel₀ _ hκ, h57]
    ring

private lemma exp_neg_bounds_of_three_le {r : ℝ} (hr : 3 ≤ r) :
    Real.exp (-r) ≤ 1 / 13 ∧ r * Real.exp (-r) ≤ 1 / 4 := by
  have hsum : ∑ i ∈ Finset.range 4, r ^ i / (i.factorial : ℝ) ≤ Real.exp r :=
    Real.sum_le_exp_of_nonneg (by linarith) 4
  have hpoly : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 ≤ Real.exp r := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hpos : 0 < Real.exp r := Real.exp_pos r
  have h13 : 13 ≤ Real.exp r := by nlinarith
  have h4r : 4 * r ≤ Real.exp r := by
    have : 0 ≤ (r - 3) * (r ^ 2 + 6 * r) := by nlinarith
    nlinarith
  rw [Real.exp_neg]
  refine ⟨?_, ?_⟩
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h13
  · rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith

private lemma one_le_log_of_three_le {r : ℝ} (hr : 3 ≤ r) : 1 ≤ Real.log r := by
  have he : Real.exp 1 ≤ r := by linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he

private lemma log_le_div_eight_add {r : ℝ} (hr : 0 < r) :
    Real.log r ≤ r / 8 + 108 / 100 := by
  have hmul : Real.log r = Real.log 8 + Real.log (r / 8) := by
    rw [← Real.log_mul (by norm_num) (div_pos hr (by norm_num)).ne']
    congr 1
    ring
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log (r / 8) ≤ r / 8 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr (by norm_num))
  linarith [Real.log_two_lt_d9]

private lemma modelA_box_SP_nonneg {θ R r : ℝ} (hθ1 : 1 ≤ θ) (hR3 : R ≤ 3)
    (hr_def : r = 12 * θ ^ 2 - 6 * θ * R + R ^ 2) (hr0 : 0 < r)
    (hexp2 : r * Real.exp (-r) ≤ 1 / 4) :
    let u := 3 * θ - R
    let S := 3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
      (1 / 2 + 2 * u ^ 2) * Real.exp (-r)
    let P := θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
      (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)
    0 ≤ S + P := by
  intro u S P
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hfac : S + P = (4 * θ - R) * (1 - 2 * (2 * θ - R) * (r⁻¹ + Real.exp (-r))) := by
    dsimp only [S, P, u]
    have hnum : (-2 * (3 * θ - R) ^ 2 + 2 * θ ^ 2) / r =
        -2 * (4 * θ - R) * (2 * θ - R) * r⁻¹ := by
      rw [div_eq_mul_inv]; ring
    have h1 : 3 * θ - R / 2 - 2 * (3 * θ - R) ^ 2 / r + Real.log r / 2 -
        (1 / 2 + 2 * (3 * θ - R) ^ 2) * Real.exp (-r) +
        (θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 + (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)) =
        (4 * θ - R) + (-2 * (3 * θ - R) ^ 2 + 2 * θ ^ 2) / r -
          2 * (4 * θ - R) * (2 * θ - R) * Real.exp (-r) := by ring
    rw [h1, hnum]; ring
  rw [hfac]
  refine mul_nonneg (by linarith) ?_
  by_cases h2 : 2 * θ - R ≤ 0
  · have : 0 ≤ -(2 * (2 * θ - R)) * (r⁻¹ + Real.exp (-r)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · push Not at h2
    have h4le : 4 * (2 * θ - R) ≤ r := by
      have : r - 4 * (2 * θ - R) = (R - 3 * θ + 2) ^ 2 + 3 * θ ^ 2 + 4 * θ - 4 := by
        rw [hr_def]; ring
      nlinarith
    have h1 : 2 * (2 * θ - R) * r⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]; linarith
    have h2' : 2 * (2 * θ - R) * Real.exp (-r) ≤ 1 / 8 := by
      have : 2 * (2 * θ - R) * Real.exp (-r) ≤ (r / 2) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
      linarith
    linarith

private lemma modelA_box_SmP_nonneg {θ R r u : ℝ} (hθ1 : 1 ≤ θ)
    (hr_eq : r = u ^ 2 + 3 * θ ^ 2) (hr0 : 0 < r)
    (hlog1 : 1 ≤ Real.log r) (hexp1 : Real.exp (-r) ≤ 1 / 13)
    (hexp2 : r * Real.exp (-r) ≤ 1 / 4) :
    let S := 3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
      (1 / 2 + 2 * u ^ 2) * Real.exp (-r)
    let P := θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
      (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)
    0 ≤ S - P := by
  intro S P
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hdiff : S - P = 2 * θ - 2 * (u ^ 2 + θ ^ 2) / r + Real.log r -
      (1 + 2 * (u ^ 2 + θ ^ 2)) * Real.exp (-r) := by
    dsimp only [S, P]; ring
  have hfrac : 2 * (u ^ 2 + θ ^ 2) / r ≤ 2 := by
    rw [div_le_iff₀ hr0]; nlinarith
  have hexp_bd : (1 + 2 * (u ^ 2 + θ ^ 2)) * Real.exp (-r) ≤ 15 / 26 := by
    have hle : (1 + 2 * (u ^ 2 + θ ^ 2)) * Real.exp (-r) ≤ (1 + 2 * r) * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hexp_pos.le
    linarith
  linarith

private lemma modelA_box_S_nonneg {θ R r u : ℝ} (hθ1 : 1 ≤ θ) (hR3 : R ≤ 3)
    (hu_def : u = 3 * θ - R) (hr_eq : r = u ^ 2 + 3 * θ ^ 2) (hr0 : 0 < r)
    (hlog1 : 1 ≤ Real.log r) (hexp1 : Real.exp (-r) ≤ 1 / 13)
    (hexp2 : r * Real.exp (-r) ≤ 1 / 4) :
    0 ≤ 3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
      (1 / 2 + 2 * u ^ 2) * Real.exp (-r) := by
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hfrac : 2 * u ^ 2 / r = 2 - 6 * θ ^ 2 / r := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hr0.ne']; linarith
  have hexp_bd : (1 / 2 + 2 * u ^ 2) * Real.exp (-r) ≤ 7 / 13 := by
    have hle : (1 / 2 + 2 * u ^ 2) * Real.exp (-r) ≤ (1 / 2 + 2 * r) * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hexp_pos.le
    linarith
  have hS_lb : 3 * θ - R / 2 - 53 / 26 + 6 * θ ^ 2 / r ≤
      3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
        (1 / 2 + 2 * u ^ 2) * Real.exp (-r) := by linarith
  by_cases hbig : 53 / 26 ≤ 3 * θ - R / 2
  · have : 0 ≤ 6 * θ ^ 2 / r := by positivity
    linarith
  · push Not at hbig
    have h3θ : 3 * θ ≤ 46 / 13 := by linarith
    have hR_lo : 25 / 13 ≤ R := by linarith
    have hu_lo : 0 ≤ u := by linarith
    have hu_hi : u ≤ 21 / 13 := by linarith
    have hr_hi : r ≤ 8 := by nlinarith
    have hlin : 0 ≤ (3 * θ - R / 2 - 53 / 26) * r + 6 * θ ^ 2 := by nlinarith
    have hdiv : 0 ≤ 3 * θ - R / 2 - 53 / 26 + 6 * θ ^ 2 / r := by
      have hmul : (3 * θ - R / 2 - 53 / 26 + 6 * θ ^ 2 / r) * r =
          (3 * θ - R / 2 - 53 / 26) * r + 6 * θ ^ 2 := by
        rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      nlinarith
    linarith

private lemma modelA_box_S3P_nonneg {θ R r u : ℝ} (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ 3)
    (hR1 : 1 ≤ R) (hR3 : R ≤ 3) (hu_def : u = 3 * θ - R) (hr_eq : r = u ^ 2 + 3 * θ ^ 2)
    (hr0 : 0 < r) (hlog_up : Real.log r ≤ r / 8 + 108 / 100)
    (hexp2 : r * Real.exp (-r) ≤ 1 / 4) :
    let S := 3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
      (1 / 2 + 2 * u ^ 2) * Real.exp (-r)
    let P := θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
      (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)
    0 ≤ S + 3 * P := by
  intro S P
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have h2 : (-2 * u ^ 2 + 6 * θ ^ 2) / r = 2 - 4 * u ^ 2 / r := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hr0.ne']; linarith
  have hexpr : S + 3 * P =
      2 * u + 2 - 4 * u ^ 2 / r - Real.log r + (1 + 6 * θ ^ 2 - 2 * u ^ 2) * Real.exp (-r) := by
    have hsplit : S + 3 * P =
        2 * (3 * θ - R) + (-2 * u ^ 2 + 6 * θ ^ 2) / r - Real.log r +
          (1 + 6 * θ ^ 2 - 2 * u ^ 2) * Real.exp (-r) := by dsimp only [S, P]; ring
    rw [hsplit, h2, ← hu_def]; ring
  have hu0 : 0 ≤ u := by linarith
  have hu8 : u ≤ 8 := by linarith
  have hu_lt : u < 3 * θ := by linarith
  have hru : 3 * r ≤ 4 * u ^ 2 + 6 * u + 9 := by
    have h3θ : 3 * θ ≤ u + 3 := by linarith
    nlinarith
  have hexp_lb : -(1 / 4 : ℝ) ≤ (1 + 6 * θ ^ 2 - 2 * u ^ 2) * Real.exp (-r) := by
    have h1 : -r ≤ 1 + 6 * θ ^ 2 - 2 * u ^ 2 := by nlinarith
    have h2' : (-r) * Real.exp (-r) ≤ (1 + 6 * θ ^ 2 - 2 * u ^ 2) * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right h1 hexp_pos.le
    linarith
  have hbase : 67 / 100 + 2 * u - 4 * u ^ 2 / r - r / 8 ≤ S + 3 * P := by linarith
  by_cases hu2 : u ≤ 2
  · have hr_lb : (8 / 3 : ℝ) * u ≤ r := by
      have : r - (8 / 3 : ℝ) * u = (u - 4 / 3) ^ 2 + 3 * (θ ^ 2 - 1) + 11 / 9 := by linarith
      nlinarith
    have hfrac : 4 * u ^ 2 / r ≤ (3 / 2 : ℝ) * u := by
      rw [div_le_iff₀ hr0]; nlinarith
    nlinarith
  · push Not at hu2
    have hfrac : 4 * u ^ 2 / r ≤ 3 := by
      rw [div_le_iff₀ hr0]; nlinarith
    nlinarith

/-- **Energy conditions on the formal parameter box `[1, 3] × [1, 3]`** (Subsection 6.A,
Figs. 1–4): for any `κ > 0` and `(θ, R) ∈ [1, 3] × [1, 3]`, the Model A expressions `(5.11)` and
`(5.12)` satisfy `NEC`, `WEC`, `DEC`, and `SEC`. -/
theorem modelA_energyConditions_on_box {κ θ R : ℝ} (hκ : 0 < κ)
    (hθ : θ ∈ Set.Icc (1 : ℝ) 3) (hR : R ∈ Set.Icc (1 : ℝ) 3) :
    SatisfiesNEC (modelASigma κ θ R) (modelAP κ θ R) ∧
      SatisfiesWEC (modelASigma κ θ R) (modelAP κ θ R) ∧
      SatisfiesDEC (modelASigma κ θ R) (modelAP κ θ R) ∧
      SatisfiesSEC (modelASigma κ θ R) (modelAP κ θ R) := by
  obtain ⟨hθ1, hθ3⟩ := hθ
  obtain ⟨hR1, hR3⟩ := hR
  let r : ℝ := 12 * θ ^ 2 - 6 * θ * R + R ^ 2
  let u : ℝ := 3 * θ - R
  have hr_eq : r = u ^ 2 + 3 * θ ^ 2 := by dsimp only [r, u]; ring
  have hr3 : 3 ≤ r := by nlinarith
  have hr0 : 0 < r := by linarith
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_three_le hr3
  have hlog_up : Real.log r ≤ r / 8 + 108 / 100 := log_le_div_eight_add hr0
  have ⟨hexp1, hexp2⟩ := exp_neg_bounds_of_three_le hr3
  let S : ℝ := 3 * θ - R / 2 - 2 * u ^ 2 / r + Real.log r / 2 -
    (1 / 2 + 2 * u ^ 2) * Real.exp (-r)
  let P : ℝ := θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
    (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)
  have hσ_eq : modelASigma κ θ R = S / κ := modelASigma_def κ θ R
  have hp_eq : modelAP κ θ R = P / κ := modelAP_def κ θ R
  have hSP_nonneg : 0 ≤ S + P := modelA_box_SP_nonneg hθ1 hR3 rfl hr0 hexp2
  have hSmP_nonneg : 0 ≤ S - P := modelA_box_SmP_nonneg hθ1 hr_eq hr0 hlog1 hexp1 hexp2
  have hS_nonneg : 0 ≤ S := modelA_box_S_nonneg hθ1 hR3 rfl hr_eq hr0 hlog1 hexp1 hexp2
  have hS3P_nonneg : 0 ≤ S + 3 * P :=
    modelA_box_S3P_nonneg hθ1 hθ3 hR1 hR3 rfl hr_eq hr0 hlog_up hexp2
  rw [satisfiesNEC_iff, satisfiesWEC_iff, satisfiesDEC_iff, satisfiesSEC_iff, hσ_eq, hp_eq]
  have h1 : 0 ≤ S / κ + P / κ := by rw [← add_div]; exact div_nonneg hSP_nonneg hκ.le
  have h2 : 0 ≤ S / κ := div_nonneg hS_nonneg hκ.le
  have h3 : 0 ≤ S / κ - P / κ := by rw [← sub_div]; exact div_nonneg hSmP_nonneg hκ.le
  have h4 : 0 ≤ S / κ + 3 * (P / κ) := by
    rw [show S / κ + 3 * (P / κ) = (S + 3 * P) / κ by ring]
    exact div_nonneg hS3P_nonneg hκ.le
  exact ⟨h1, ⟨h1, h2⟩, ⟨h1, h3, h2⟩, ⟨h1, h4⟩⟩

/-- **Refutation of SEC at `(θ, R) = (1, 4)`** (matching the `-2` dip in `fig4.eps.png`):
for any `κ > 0`, at `(θ, R) = (1, 4)` on the GRW locus `R = 4 θ`, `NEC`, `WEC`, and `DEC` hold,
while `SEC` fails strictly (`σ + 3 p = -2 σ < 0`). -/
theorem modelA_violates_SEC_at_one_four {κ : ℝ} (hκ : 0 < κ) :
    SatisfiesNEC (modelASigma κ 1 4) (modelAP κ 1 4) ∧
      SatisfiesWEC (modelASigma κ 1 4) (modelAP κ 1 4) ∧
      SatisfiesDEC (modelASigma κ 1 4) (modelAP κ 1 4) ∧
      ¬ SatisfiesSEC (modelASigma κ 1 4) (modelAP κ 1 4) := by
  have hsum : modelASigma κ 1 4 + modelAP κ 1 4 = 0 := by
    rw [modelASigma_def, modelAP_def]; ring
  have hS_pos : 0 < modelASigma κ 1 4 := by
    rw [modelASigma_def]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hexp4 : (13 : ℝ) ≤ Real.exp 4 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp_neg4 : Real.exp (-4) ≤ 1 / 13 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp4
    have hnum : 0 < (3 * 1 - 4 / 2 - 2 * (3 * 1 - 4) ^ 2 / (12 * 1 ^ 2 - 6 * 1 * 4 + 4 ^ 2) +
        Real.log (12 * 1 ^ 2 - 6 * 1 * 4 + 4 ^ 2) / 2 -
        (1 / 2 + 2 * (3 * 1 - 4) ^ 2) * Real.exp (-(12 * 1 ^ 2 - 6 * 1 * 4 + 4 ^ 2))) := by
      norm_num
      linarith
    exact div_pos hnum hκ
  rw [satisfiesNEC_iff, satisfiesWEC_iff, satisfiesDEC_iff, satisfiesSEC_iff]
  refine ⟨by linarith, ⟨by linarith, hS_pos.le⟩, ⟨by linarith, by linarith, hS_pos.le⟩, ?_⟩
  rintro ⟨-, hsec⟩
  linarith

end ModelA

/-! ### 4. Flat-Sliced de Sitter Witnesses (Remark 1 & Section 6.A SEC Refutation) -/

section FlatDeSitterWitnesses

private lemma timeDeriv_exp_mul (c : ℝ) (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) t =
      c * Real.exp (c * t.1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t.1)) t.1 := by
    have h1 := ((hasDerivAt_id' t.1).const_mul c).exp
    simpa [mul_comm] using h1
  rw [show (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) =
      (fun s : ℝ ↦ Real.exp (c * s)) ∘ Subtype.val from rfl,
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]

private lemma timeDeriv_timeDeriv_exp_mul (c : ℝ) (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ)
        (timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1))) t =
      c ^ 2 * Real.exp (c * t.1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * Real.exp (c * s)) (c ^ 2 * Real.exp (c * t.1)) t.1 := by
    have h1 := (((hasDerivAt_id' t.1).const_mul c).exp).const_mul c
    convert h1 using 1
    ring
  rw [show timeDeriv (⊤ : Opens ℝ) (fun r : (⊤ : Opens ℝ) ↦ Real.exp (c * r.1)) =
      (fun s : ℝ ↦ c * Real.exp (c * s)) ∘ Subtype.val from funext (timeDeriv_exp_mul c),
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]

private lemma flatDeSitter_pgr_setup (c : ℝ) (hc : c ≠ 0) :
    let g := flatDeSitterMetric 3 c
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-(3 * c ^ 2) : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ c) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3 * c ^ 2) ∧
      (∀ (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) a b,
        g.leviCivitaConnection.ricciTensor x a b = (3 * c ^ 2) * g x a b) ∧
      (∀ x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
        g.scalarCurvature g.leviCivitaConnection x = 12 * c ^ 2) := by
  dsimp only
  let M := ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)
  let g := flatDeSitterMetric 3 c
  let V := grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))
  let u := lowerVectorField g V
  let v := fun x ↦ (-(3 * c ^ 2) : ℝ) • u x
  let D : (x : M) →
      LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
  have hdim_EF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hdim_E : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim_EF]
  have hL : IsLorentzianMetric 3 g := by
    simpa only [g, flatDeSitterMetric_def, hdim_EF] using isLorentzianMetric_grwWarpedMetric
      (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) c)
      (fun t ↦ Real.exp_pos (c * t.1))
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  have hA := grwWarpedMetric_isTorseForming_and_ricciEigenvector (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (c * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) c)
    (fun t ↦ Real.exp_pos (c * t.1))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) hdim_EF
  have hφ_eq : (fun q : M ↦
      timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.1)) q.1 / Real.exp (c * q.1.1)) =
      fun _ ↦ c := funext fun q ↦ by
    rw [timeDeriv_exp_mul c q.1, mul_div_cancel_right₀ c (Real.exp_pos _).ne']
  have hθ_eq : (fun q : M ↦ 3 * timeDeriv (⊤ : Opens ℝ)
      (timeDeriv (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.1))) q.1 / Real.exp (c * q.1.1)) =
      fun _ ↦ 3 * c ^ 2 := funext fun q ↦ by
    rw [timeDeriv_timeDeriv_exp_mul c q.1, ← mul_assoc,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have htorse : IsTorseFormingUnitTimelikeForm g u (fun _ ↦ c) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hφ_eq] using hA.1
  have heig : IsRicciEigenvectorForm g u (fun _ ↦ 3 * c ^ 2) := by
    simpa only [M, g, u, V, flatDeSitterMetric_def, hθ_eq] using hA.2
  have hu : IsUnitTimelikeForm g u := ((isTorseFormingUnitTimelikeForm_iff g u _).mp htorse).2.1
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hRic_eq : ∀ x, g.leviCivitaConnection.ricciTensor x =
      (3 * c ^ 2 : ℝ) • (g x).toBilinForm := fun x ↦ by
    simpa only [g, Nat.cast_ofNat] using ricciTensor_flatDeSitterMetric 3 c x
  have hRic_app : ∀ (x : M) (a b), g.leviCivitaConnection.ricciTensor x a b =
      (3 * c ^ 2) * g x a b := fun x a b ↦ by
    rw [hRic_eq x]; rfl
  have hScal : ∀ x : M, g.scalarCurvature g.leviCivitaConnection x = 12 * c ^ 2 := fun x ↦ by
    rw [show g = flatDeSitterMetric 3 c from rfl, scalarCurvature_flatDeSitterMetric 3 c x]
    norm_num
  have hdRic : ∀ x, g.leviCivitaConnection.derivRicciTensor x = 0 := fun x ↦
    hmc.derivRicciTensor_eq_zero_of_isEinsteinWith
      ((ContMDiffNondegenerateMetric.isEinsteinWith_iff g g.leviCivitaConnection (3 * c ^ 2)).mpr
        hRic_eq) x
  have hpgr : IsPseudoGenRicciRecurrentSpacetime g u v u D := by
    rw [isPseudoGenRicciRecurrentSpacetime_iff, isPseudoGenRicciRecurrent_iff,
      isStructureTensor_iff, satisfiesRicciRecurrenceEq_iff]
    have h3c : -(3 * c ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))
    refine ⟨hdim_E, hL, hu, fun x ↦ hu.ne_zero x, fun x ↦ smul_ne_zero h3c (hu.ne_zero x),
      fun x ↦ hu.ne_zero x, ⟨fun _ _ _ ↦ rfl, fun _ ↦ metricTrace_zero _ _, fun _ _ ↦ rfl⟩,
      fun x l k i ↦ ?_⟩
    rw [hdRic x, _root_.zero_apply, _root_.zero_apply, _root_.zero_apply, hRic_app x l k]
    simp only [v, D, smul_apply, smul_eq_mul, Pi.zero_apply, LinearMap.zero_apply, mul_zero,
      add_zero]
    ring
  exact ⟨hpgr, htorse, heig, hRic_app, hScal⟩

private lemma flatDeSitter_modelA_package (c : ℝ) (hc : c ≠ 0) :
    let g := flatDeSitterMetric 3 c
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-(3 * c ^ 2) : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun _ ↦ modelASigma 1 (3 * c ^ 2) (12 * c ^ 2)
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun _ ↦ modelAP 1 (3 * c ^ 2) (12 * c ^ 2)
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ c) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3 * c ^ 2) ∧
      SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) modelAF 1 := by
  dsimp only
  obtain ⟨hpgr, htorse, heig, hRic_app, hScal⟩ := flatDeSitter_pgr_setup c hc
  obtain ⟨hdim_E, -, hu, -⟩ := (isPseudoGenRicciRecurrentSpacetime_iff _ _ _ _ _).mp hpgr
  have hRicForm : ∀ (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) a b,
      (flatDeSitterMetric 3 c).leviCivitaConnection.ricciTensor x a b =
        (3 * c ^ 2) * flatDeSitterMetric 3 c x a b +
          (4 * (3 * c ^ 2) - 12 * c ^ 2) *
            (lowerVectorField (flatDeSitterMetric 3 c)
                (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                  (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))) x a *
              lowerVectorField (flatDeSitterMetric 3 c)
                (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                  (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))) x b) := by
    intro x a b; rw [hRic_app x a b]; ring
  have hRsq (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
      ricciSquared (flatDeSitterMetric 3 c) x = 36 * c ^ 4 := by
    rw [ricciSquared_eq_of_ricciForm hdim_E hu hRicForm x]; ring
  have hRsq_ne (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
      ricciSquared (flatDeSitterMetric 3 c) x ≠ 0 := by
    rw [hRsq x]; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hc)
  have h36 : 12 * (3 * c ^ 2) ^ 2 - 6 * (3 * c ^ 2) * (12 * c ^ 2) + (12 * c ^ 2) ^ 2 =
      36 * c ^ 4 := by ring
  have hσp : modelASigma 1 (3 * c ^ 2) (12 * c ^ 2) + modelAP 1 (3 * c ^ 2) (12 * c ^ 2) = 0 := by
    rw [modelASigma_def, modelAP_def]; ring
  have hp_val : modelAP 1 (3 * c ^ 2) (12 * c ^ 2) =
      3 * c ^ 2 + 2 * ((36 * c ^ 4)⁻¹ + Real.exp (-(36 * c ^ 4))) * (3 * c ^ 2) ^ 2 -
        (12 * c ^ 2 + (Real.log (36 * c ^ 4) - Real.exp (-(36 * c ^ 4)))) / 2 := by
    rw [modelAP_def]; dsimp only; rw [h36, div_eq_mul_inv]; ring
  have hfe : SatisfiesFRicSqFieldEq (flatDeSitterMetric 3 c)
      (perfectFluidEMT (flatDeSitterMetric 3 c)
        (lowerVectorField (flatDeSitterMetric 3 c)
          (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))))
        (fun _ ↦ modelASigma 1 (3 * c ^ 2) (12 * c ^ 2))
        (fun _ ↦ modelAP 1 (3 * c ^ 2) (12 * c ^ 2))) modelAF 1 := by
    rw [satisfiesFRicSqFieldEq_iff]
    intro x a b
    rw [hRic_app x a b, ricciContractSq_eq_of_ricciForm hu hRicForm x a b, hScal x,
      deriv_modelAF (hRsq_ne x), modelAF_def, hRsq x, perfectFluidEMT_apply, hσp, hp_val]
    ring
  exact ⟨hpgr, htorse, heig, hfe⟩

/-- **Non-vacuity and Remark 1 counterexample on `flatDeSitterMetric 3 1`**:
with `θ = 3`, `R = 12`, `R^* = 36`, `f = modelAF`, `κ = 1`, `σ ≡ modelASigma 1 3 12`, and
`p ≡ modelAP 1 3 12`, all hypotheses of Theorem 4 and `SatisfiesFRicSqFieldEq` hold, the fluid
satisfies `IsDarkEnergy σ p`, and both `σ` and `p` are constant. -/
theorem theorem4_flatDeSitter_remark1_witness :
    let g := flatDeSitterMetric 3 1
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-3 : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ modelASigma 1 3 12
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ modelAP 1 3 12
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ 1) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3) ∧
      SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) modelAF 1 ∧
      IsDarkEnergy σ p ∧
      (∀ x y, σ x = σ y ∧ p x = p y) := by
  dsimp only
  have hpkg := flatDeSitter_modelA_package 1 one_ne_zero
  have h1 : (-(3 * (1 : ℝ) ^ 2) : ℝ) = -3 := by norm_num
  have h2 : (3 * (1 : ℝ) ^ 2 : ℝ) = 3 := by norm_num
  have h3 : (12 * (1 : ℝ) ^ 2 : ℝ) = 12 := by norm_num
  rw [h1, h2, h3] at hpkg
  obtain ⟨hpgr, htorse, heig, hfe⟩ := hpkg
  refine ⟨hpgr, htorse, heig, hfe, (isDarkEnergy_iff _ _).mpr fun _ ↦ ?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  rw [modelASigma_def, modelAP_def]
  ring

/-- **Geometric SEC refutation on `flatDeSitterMetric 3 (1 / √3)`**:
with `θ = 1`, `R = 4`, `R^* = 4`, `f = modelAF`, `κ = 1`, `σ ≡ modelASigma 1 1 4`, and
`p ≡ modelAP 1 1 4`, `4`-dimensional flat-sliced de Sitter spacetime jointly satisfies all
`P(GR_4)` GRW and `f(R^*)`-gravity hypotheses together with `NEC`, `WEC`, and `DEC`, while
violating `SEC` at every point (refuting the Section 6.A claim that SEC holds for `P(GR_4)` GRW
spacetimes in Model A). -/
theorem modelA_grw_violates_SEC_on_flatDeSitter :
    let c : ℝ := 1 / Real.sqrt 3
    let g := flatDeSitterMetric 3 c
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    let v := fun x ↦ (-1 : ℝ) • u x
    let D : (x : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
        LinearMap.BilinForm ℝ
          (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) := 0
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ modelASigma 1 1 4
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ modelAP 1 1 4
    IsPseudoGenRicciRecurrentSpacetime g u v u D ∧
      IsTorseFormingUnitTimelikeForm g u (fun _ ↦ c) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 1) ∧
      SatisfiesFRicSqFieldEq g (perfectFluidEMT g u σ p) modelAF 1 ∧
      (∀ x, SatisfiesNEC (σ x) (p x) ∧ SatisfiesWEC (σ x) (p x) ∧
        SatisfiesDEC (σ x) (p x) ∧ ¬ SatisfiesSEC (σ x) (p x)) := by
  dsimp only
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_ne : (1 / Real.sqrt 3 : ℝ) ≠ 0 := div_ne_zero one_ne_zero hsqrt
  have hcsq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpkg := flatDeSitter_modelA_package (1 / Real.sqrt 3) hc_ne
  have h1 : (-(3 * (1 / 3 : ℝ)) : ℝ) = -1 := by norm_num
  have h2 : (3 * (1 / 3 : ℝ) : ℝ) = 1 := by norm_num
  have h3 : (12 * (1 / 3 : ℝ) : ℝ) = 4 := by norm_num
  rw [hcsq, h1, h2, h3] at hpkg
  obtain ⟨hpgr, htorse, heig, hfe⟩ := hpkg
  exact ⟨hpgr, htorse, heig, hfe, fun _ ↦ modelA_violates_SEC_at_one_four one_pos⟩

end FlatDeSitterWitnesses

end Papers.arxiv_2407_07104
