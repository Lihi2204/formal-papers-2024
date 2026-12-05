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

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylDivergence
public import PaperLib.Geometry.RobertsonWalker.Concircular
public import Papers.arxiv_2407_07104.Defs

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformally Flat Pseudo Generalized Ricci-Recurrent Spacetimes

Formalization of Sections 1 (conformal curvature and recurrence identities) and 3 (conformally
flat $P(GR_4)$ spacetimes) of Krishnendu De and Uday Chand De, *Pseudo generalized Ricci-recurrent
spacetimes and modified gravity* (`arXiv:2407.07104v1`).

## Main declarations

- `weylTensor_dim_four_apply`, `sum_derivWeylTensor_dim_four_paper`,
  `mvfderiv_scalarCurvature_of_isPseudoGenRicciRecurrent`: four-dimensional Weyl expansion,
  divergence identity, and scalar-curvature recurrence differential.
- `conformallyFlat_derivRicci_diff`, `conformallyFlat_eq_3_3`, `conformallyFlat_eq_3_4`,
  `conformallyFlat_eq_3_5`, `conformallyFlat_eq_3_7`, `conformallyFlat_v_apply_eq`,
  `conformallyFlat_v_eq_neg_f1_smul_u`, `conformallyFlat_eq_3_10`,
  `hasPQERicciForm_of_conformallyFlat`, `isPseudoQuasiEinstein_of_conformallyFlat_repaired`:
  the algebraic derivation of the PQE Ricci decomposition and the repaired positive PQE
  classification under explicit smoothness and nonvanishing of `(α₁, α₂, α₃)`.
- `curvatureTensor_flatDeSitterMetric`, `weylTensor_flatDeSitterMetric_eq_zero`,
  `weylTensor_flatDeSitterMetric_three_eq_zero`: constant-curvature Riemann tensor formula and
  everywhere vanishing Weyl tensor for `flatDeSitterMetric`.
- `theorem1_flatDeSitter_PGR4_witness`, `theorem1_refuted_by_flatDeSitter`: non-vacuity witness
  and Case-2 disproof showing that literal Section 3 PQE classification fails on 4D flat-sliced
  de Sitter spacetime because `α₂ = 0`.

## Source correspondence

`Pseudo_generalized_2.tex` (`arXiv:2407.07104v1`):
- Eqs `\eqref{1.5}`, `\eqref{1.6}`, `\eqref{1.9}`: `weylTensor_dim_four_apply`,
  `sum_derivWeylTensor_dim_four_paper`, `mvfderiv_scalarCurvature_of_isPseudoGenRicciRecurrent`.
- Eqs `\eqref{3.2}`–`\eqref{3.10}`: `conformallyFlat_derivRicci_diff`,
  `conformallyFlat_eq_3_3`, `conformallyFlat_eq_3_4`, `conformallyFlat_eq_3_5`,
  `conformallyFlat_eq_3_7`, `conformallyFlat_v_apply_eq`, `conformallyFlat_v_eq_neg_f1_smul_u`,
  `conformallyFlat_eq_3_10`, `hasPQERicciForm_of_conformallyFlat`.
- Section 3 main claim: `isPseudoQuasiEinstein_of_conformallyFlat_repaired` (repaired) and
  `theorem1_refuted_by_flatDeSitter` / `theorem1_flatDeSitter_PGR4_witness` (refuted literal).

## Formalization Notes

Literal Section 3 claim fails because `(3.10)` allows `α₁ = 0`, `α₂ = 0`, `α₃ = 0`, or nonsmooth
coefficients; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07104

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold Module
open PseudoRiemannian.Conformal Riemannian.Tensor Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Section 1 Conformal Identities `(1.5)`, `(1.6)`, and `(1.9)` -/

section ConformalIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Four-dimensional expansion of the `(0, 4)` Weyl conformal curvature tensor in terms of the
Riemann tensor, Ricci tensor, scalar curvature, and metric. -/
theorem weylTensor_dim_four_apply (hdim : Module.finrank ℝ E = 4) (x : M)
    (l i j k : TangentSpace I x) :
    g.weylTensor g.leviCivitaConnection x l i j k =
      g.riemannTensor g.leviCivitaConnection x l i j k -
        (1 / 2 : ℝ) *
          (g x i j * g.leviCivitaConnection.ricciTensor x l k -
            g x i k * g.leviCivitaConnection.ricciTensor x l j +
            g x l k * g.leviCivitaConnection.ricciTensor x i j -
            g x l j * g.leviCivitaConnection.ricciTensor x i k) +
        (g.scalarCurvature g.leviCivitaConnection x / 6) *
          (g x l k * g x i j - g x l j * g x i k) := by
  simp only [ContMDiffNondegenerateMetric.weylTensor_apply, kulkarniNomizu_apply,
    ContMDiffNondegenerateMetric.schoutenTensor_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.finrank_tangentSpace, hdim]
  ring

/-- Four-dimensional contracted Weyl divergence identity specialized to the Levi-Civita
connection of `g`. -/
theorem sum_derivWeylTensor_dim_four_paper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i j k : TangentSpace I x) :
    ∑ l, g.derivWeylTensor g.leviCivitaConnection x (b l)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b l) i j k =
      (1 / 2 : ℝ) *
        ((g.leviCivitaConnection.derivRicciTensor x i j k -
            g.leviCivitaConnection.derivRicciTensor x i k j) -
          (1 / 6 : ℝ) *
            (g x i j * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x k -
              g x i k * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x j)) :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.sum_derivWeylTensor_dualBasis_dim_four
      g.isLeviCivitaConnection_leviCivitaConnection.torsion hdim x b i j k

/-- Directional derivative of scalar curvature on a four-dimensional pseudo generalized
Ricci-recurrent manifold: `d Scal(i) = Scal * u(i) + 4 * v(i)`. -/
theorem mvfderiv_scalarCurvature_of_isPseudoGenRicciRecurrent
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hdim : Module.finrank ℝ E = 4) (hPGR : IsPseudoGenRicciRecurrent g u v w D)
    (x : M) (i : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x i =
      g.scalarCurvature g.leviCivitaConnection x * u x i + 4 * v x i := by
  rw [isPseudoGenRicciRecurrent_iff] at hPGR
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  rw [PseudoRiemannian.Conformal.mvfderiv_scalarCurvature_eq_metricTrace hmc x i]
  have hB : LinearMap.mk₂ ℝ (fun l k ↦ g.leviCivitaConnection.derivRicciTensor x l k i)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
      u x i • g.leviCivitaConnection.ricciTensor x +
        v x i • (g x).toBilinForm + w x i • D x := by
    ext l k
    simpa [LinearMap.mk₂_apply] using
      (satisfiesRicciRecurrenceEq_iff g u v w D).mp hPGR.2.2.2.2 x l k i
  rw [hB, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, ← g.scalarCurvature_def g.leviCivitaConnection x,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, hdim,
    hPGR.2.2.2.1.metricTrace_eq_zero x]
  norm_num
  ring

end ConformalIdentities

/-! ### 2. Conformally Flat `P(GR_4)` Equations `(3.2)`–`(3.10)` and Repaired Classification -/

section ConformallyFlatIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- In dimension `4`, vanishing of the Weyl tensor in a neighborhood of `x` implies the
vanishing-Cotton identity relating `∇_k Ric(i, j) - ∇_j Ric(i, k)` to `d Scal`. -/
theorem conformallyFlat_derivRicci_diff (hdim : Module.finrank ℝ E = 4) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (i j k : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x i j k -
        g.leviCivitaConnection.derivRicciTensor x i k j =
      (1 / 6 : ℝ) *
        (g x i j * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x k -
          g x i k * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x j) := by
  have hdW : g.derivWeylTensor g.leviCivitaConnection x = 0 :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.derivWeylTensor_eq_zero_of_eventually_weylTensor_eq_zero hW
  have hsum := sum_derivWeylTensor_dim_four_paper g hdim x
    (Module.finBasis ℝ (TangentSpace I x)) i j k
  simp only [hdW, LinearMap.zero_apply, Finset.sum_const_zero] at hsum
  linarith

/-- Substitution of the pseudo generalized Ricci-recurrent identity and scalar-curvature
differential into the four-dimensional vanishing-Cotton equation. -/
theorem conformallyFlat_eq_3_3 {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hdim : Module.finrank ℝ E = 4) (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (i j k : TangentSpace I x) :
    u x k * g.leviCivitaConnection.ricciTensor x i j + v x k * g x i j + w x k * D x i j -
        u x j * g.leviCivitaConnection.ricciTensor x i k - v x j * g x i k -
        w x j * D x i k =
      (1 / 6 : ℝ) *
        (g.scalarCurvature g.leviCivitaConnection x * (u x k * g x i j - u x j * g x i k) +
          4 * (v x k * g x i j - v x j * g x i k)) := by
  have hdiff := conformallyFlat_derivRicci_diff g hdim hW i j k
  have hPGR' := (isPseudoGenRicciRecurrent_iff g u v w D).mp hPGR
  have hk := (satisfiesRicciRecurrenceEq_iff g u v w D).mp hPGR'.2.2.2.2 x i j k
  have hj := (satisfiesRicciRecurrenceEq_iff g u v w D).mp hPGR'.2.2.2.2 x i k j
  have hSk := mvfderiv_scalarCurvature_of_isPseudoGenRicciRecurrent g hdim hPGR x k
  have hSj := mvfderiv_scalarCurvature_of_isPseudoGenRicciRecurrent g hdim hPGR x j
  rw [hk, hj, hSk, hSj] at hdiff
  linear_combination hdiff

/-- Contraction of the conformally flat `P(GR_4)` differential identity with `u♯` yields the
pre-eigenvector expression for `Ric_{ij}`. -/
theorem conformallyFlat_eq_3_4 {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (i j : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x i j =
      (v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6) * g x i j +
        (g.scalarCurvature g.leviCivitaConnection x / 6) * (u x j * u x i) -
        (1 / 3 : ℝ) * (v x j * u x i) -
        u x j * g.leviCivitaConnection.ricciTensor x i (g.sharp x (u x)) +
        w x (g.sharp x (u x)) * D x i j := by
  have h33 := conformallyFlat_eq_3_3 g hdim hPGR hW i j (g.sharp x (u x))
  have hPGR' := (isPseudoGenRicciRecurrent_iff g u v w D).mp hPGR
  have huu : u x (g.sharp x (u x)) = -1 := hu.apply_sharp_self x
  have hDu : D x i (g.sharp x (u x)) = 0 := hPGR'.2.2.2.1.apply_sharp_right x i
  have hgu : g x i (g.sharp x (u x)) = u x i := by
    rw [g.apply_comm]
    simpa only [ContinuousLinearMap.coe_coe] using g.apply_sharp_apply x (u x) i
  rw [huu, hDu, hgu] at h33
  linarith

/-- Specialization of the contracted identity under the Ricci eigenvector condition
`Ric_{ik} u^k = θ u_i`. -/
theorem conformallyFlat_eq_3_5 {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (hEig : IsRicciEigenvectorForm g u θ) (i j : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x i j =
      (v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6) * g x i j +
        (g.scalarCurvature g.leviCivitaConnection x / 6 - θ x) * (u x i * u x j) -
        (1 / 3 : ℝ) * (v x j * u x i) +
        w x (g.sharp x (u x)) * D x i j := by
  have h34 := conformallyFlat_eq_3_4 g hdim hu hPGR hW i j
  rw [isRicciEigenvectorForm_iff] at hEig
  rw [hEig x i] at h34
  linarith

/-- Skew-cancellation obtained by swapping indices in the Ricci identity:
`v_x(i) u_x(j) = v_x(j) u_x(i)`. -/
theorem conformallyFlat_eq_3_7 {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (hEig : IsRicciEigenvectorForm g u θ) (i j : TangentSpace I x) :
    v x i * u x j = v x j * u x i := by
  have h1 := conformallyFlat_eq_3_5 g hdim hu hPGR hW hEig i j
  have h2 := conformallyFlat_eq_3_5 g hdim hu hPGR hW hEig j i
  have hPGR' := (isPseudoGenRicciRecurrent_iff g u v w D).mp hPGR
  have hRic : g.leviCivitaConnection.ricciTensor x i j =
      g.leviCivitaConnection.ricciTensor x j i :=
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x i j
  have hg : g x i j = g x j i := g.apply_comm x i j
  have hD : D x i j = D x j i := hPGR'.2.2.2.1.comm x i j
  rw [hRic, hg, hD] at h1
  linarith

/-- Pointwise collinearity `v_x(i) = -(v_x(u♯)) * u_x(i)` for a conformally flat `P(GR_4)`
manifold with Ricci eigenvector `1`-form `u`. -/
theorem conformallyFlat_v_apply_eq {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (hEig : IsRicciEigenvectorForm g u θ) (i : TangentSpace I x) :
    v x i = -(v x (g.sharp x (u x))) * u x i := by
  have h37 := conformallyFlat_eq_3_7 g hdim hu hPGR hW hEig i (g.sharp x (u x))
  rw [hu.apply_sharp_self x] at h37
  linarith

/-- Covector-level collinearity `v_x = -(v_x(u♯)) • u_x`. -/
theorem conformallyFlat_v_eq_neg_f1_smul_u {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (hEig : IsRicciEigenvectorForm g u θ) :
    v x = -(v x (g.sharp x (u x))) • u x := by
  ext i
  exact conformallyFlat_v_apply_eq g hdim hu hPGR hW hEig i

/-- Pointwise PQE Ricci decomposition at `x` for a conformally flat `P(GR_4)` manifold with
Ricci eigenvector `1`-form `u`. -/
theorem conformallyFlat_eq_3_10 {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor g.leviCivitaConnection y = 0)
    (hEig : IsRicciEigenvectorForm g u θ) (i j : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x i j =
      (v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6) * g x i j +
        (v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 - θ x) *
          (u x i * u x j) +
        w x (g.sharp x (u x)) * D x i j := by
  have h35 := conformallyFlat_eq_3_5 g hdim hu hPGR hW hEig i j
  have hvj := conformallyFlat_v_apply_eq g hdim hu hPGR hW hEig j
  rw [hvj] at h35
  linarith

/-- Global algebraic PQE Ricci form (`HasPQERicciForm`) for every four-dimensional conformally
flat `P(GR_4)` manifold admitting a unit timelike Ricci eigenvector `1`-form `u`. -/
theorem hasPQERicciForm_of_conformallyFlat {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hu : IsUnitTimelikeForm g u)
    (hPGR : IsPseudoGenRicciRecurrent g u v w D)
    (hW : ∀ x : M, g.weylTensor g.leviCivitaConnection x = 0)
    (hEig : IsRicciEigenvectorForm g u θ) :
    HasPQERicciForm g u D
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6)
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 - θ x)
      (fun x ↦ w x (g.sharp x (u x))) := by
  rw [hasPQERicciForm_iff]
  have hD := (isPseudoGenRicciRecurrent_iff g u v w D).mp hPGR |>.2.2.2.1
  exact ⟨hu, hD, fun x i j ↦
    conformallyFlat_eq_3_10 g hdim hu hPGR (Eventually.of_forall hW) hEig i j⟩

/-- Repaired PQE classification for conformally flat `P(GR_4)` spacetimes with Ricci eigenvector
`1`-form `u`: assuming smoothness and everywhere nonvanishing of the derived coefficients
`α₁ = f₁ / 3 + R / 6`, `α₂ = f₁ / 3 + R / 6 - θ`, and `α₃ = f₂`, `(M, g)` is a pseudo
quasi-Einstein spacetime. -/
theorem isPseudoQuasiEinstein_of_conformallyFlat_repaired
    {u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {θ : M → ℝ}
    (hPGR4 : IsPseudoGenRicciRecurrentSpacetime g u v w D)
    (hW : ∀ x : M, g.weylTensor g.leviCivitaConnection x = 0)
    (hEig : IsRicciEigenvectorForm g u θ)
    (hs₁ : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6))
    (hs₂ : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 - θ x))
    (hs₃ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ w x (g.sharp x (u x))))
    (hne₁ : ∀ x : M,
      v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 ≠ 0)
    (hne₂ : ∀ x : M,
      v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 - θ x ≠ 0)
    (hne₃ : ∀ x : M, w x (g.sharp x (u x)) ≠ 0) :
    IsPseudoQuasiEinstein g u D
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6)
      (fun x ↦ v x (g.sharp x (u x)) / 3 + g.scalarCurvature g.leviCivitaConnection x / 6 - θ x)
      (fun x ↦ w x (g.sharp x (u x))) := by
  rw [isPseudoQuasiEinstein_iff]
  rw [isPseudoGenRicciRecurrentSpacetime_iff] at hPGR4
  exact ⟨hs₁, hs₂, hs₃, hne₁, hne₂, hne₃,
    hasPQERicciForm_of_conformallyFlat g hPGR4.1 hPGR4.2.2.1 hPGR4.2.2.2 hW hEig⟩

end ConformallyFlatIdentities

/-! ### 3. Weyl-Flatness of `flatDeSitterMetric` and Case-2 Refutation -/

section FlatDeSitterWeylFlatness

private lemma timeDeriv_exp_warping (U : Opens ℝ) (c : ℝ) :
    timeDeriv U (fun t : U ↦ Real.exp (c * t.1)) = fun t : U ↦ c * Real.exp (c * t.1) := by
  funext t
  have hcomp : (fun r : U ↦ Real.exp (c * r.1)) =
      (fun s : ℝ ↦ Real.exp (c * s)) ∘ Subtype.val := rfl
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t.1)) t.1 := by
    simpa [mul_comm] using ((hasDerivAt_id' t.1).const_mul c).exp
  rw [hcomp, timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]

private lemma timeDeriv_mul_exp_warping (U : Opens ℝ) (c : ℝ) :
    timeDeriv U (fun t : U ↦ c * Real.exp (c * t.1)) =
      fun t : U ↦ c ^ 2 * Real.exp (c * t.1) := by
  funext t
  have hcomp : (fun r : U ↦ c * Real.exp (c * r.1)) =
      (fun s : ℝ ↦ c * Real.exp (c * s)) ∘ Subtype.val := rfl
  have hd : HasDerivAt (fun s : ℝ ↦ c * Real.exp (c * s)) (c ^ 2 * Real.exp (c * t.1)) t.1 := by
    convert (((hasDerivAt_id' t.1).const_mul c).exp).const_mul c using 1
    ring
  rw [hcomp, timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]

private lemma inner_euclidean_ofLE (m : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y) :
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE (m := ∞) le_top).inner y a b =
      inner ℝ a b := by
  rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma flatDeSitterMetric_unitTime_apply (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    flatDeSitterMetric m c p u
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p) =
      -NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := by
  rw [flatDeSitterMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

private lemma isTimelikeConcircular_flatDeSitter (m : ℕ) (c : ℝ) :
    IsTimelikeConcircularVectorField (flatDeSitterMetric m c)
      (grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) (fun t ↦ Real.exp (c * t.1)))
      (fun q ↦ c * Real.exp (c * q.1.1)) := by
  have hc := isTimelikeConcircularVectorField_grwCanonicalField (⊤ : Opens ℝ)
    (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) c)
    (fun t ↦ Real.exp_pos _)
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)
  rw [← flatDeSitterMetric_def] at hc
  rwa [timeDeriv_exp_warping] at hc

private lemma exp_cancel_curv (e R c gaE gbE gaz gbz : ℝ) (he : e ≠ 0)
    (h : e * R = (-(c ^ 2 * e) * gaE) * gbz - (-(c ^ 2 * e) * gbE) * gaz) :
    R = c ^ 2 * (gbE * gaz - gaE * gbz) := by
  apply mul_left_cancel₀ he
  linear_combination h

private lemma mvfderiv_exp_warping_flatDeSitter (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
        (fun q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m) ↦ c * Real.exp (c * q.1.1)) p u =
      -(c ^ 2 * Real.exp (c * p.1.1)) *
        flatDeSitterMetric m c p u
          (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
            (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p) := by
  have h1 : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      ((fun t : (⊤ : Opens ℝ) ↦ c * Real.exp (c * t.1)) ∘ Prod.fst) p u =
      mvfderiv 𝓘(ℝ, ℝ) (fun t : (⊤ : Opens ℝ) ↦ c * Real.exp (c * t.1)) p.1
        (tangentSpaceProdEquiv p u).1 :=
    (TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun t : (⊤ : Opens ℝ) ↦ c * Real.exp (c * t.1)) p u).trans
      (congrArg (mvfderiv 𝓘(ℝ, ℝ) (fun t : (⊤ : Opens ℝ) ↦ c * Real.exp (c * t.1)) p.1)
        (congrArg Prod.fst (tangentSpaceProdEquiv_apply p u).symm))
  change mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      ((fun t : (⊤ : Opens ℝ) ↦ c * Real.exp (c * t.1)) ∘ Prod.fst) p u = _
  rw [h1, mvfderiv_openReal_eq_mul_timeDeriv, timeDeriv_mul_exp_warping,
    flatDeSitterMetric_unitTime_apply]
  ring

private lemma curvatureTensor_flatDeSitterMetric_canonical (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (a b : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (flatDeSitterMetric m c).leviCivitaConnection.curvatureTensor p a b
        (grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) (fun t ↦ Real.exp (c * t.1)) p) =
      mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (fun q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m) ↦ c * Real.exp (c * q.1.1)) p a •
          b -
        mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (fun q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m) ↦ c * Real.exp (c * q.1.1)) p b •
          a := by
  have hv := (isTimelikeConcircularVectorField_iff _ _ _).mp
    (isTimelikeConcircular_flatDeSitter m c)
  have hμ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ) ∞
      (fun q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m) ↦ c * Real.exp (c * q.1.1)) :=
    (contMDiff_const.mul (contMDiff_exp_warping (⊤ : Opens ℝ) c)).comp contMDiff_fst
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (ℝ × EuclideanSpace ℝ (Fin m)) ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (ℝ × EuclideanSpace ℝ (Fin m)) ∞ b
  have hV_smooth : CMDiff ∞ (T% (grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) (fun t ↦ Real.exp (c * t.1)))) :=
    contMDiff_grwCanonicalField (⊤ : Opens ℝ) (contMDiff_exp_warping (⊤ : Opens ℝ) c)
  rw [(flatDeSitterMetric m c).leviCivitaConnection.curvatureTensor_apply p hX hY hV_smooth]
  exact curvatureOperator_concircular hv.2
    ((hμ_smooth p).mdifferentiableAt (by simp))
    ((hX p).mdifferentiableAt (by simp))
    ((hY p).mdifferentiableAt (by simp))

private lemma riemannTensor_flatDeSitterMetric_unitTime_third (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (a b z : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (flatDeSitterMetric m c).riemannTensor (flatDeSitterMetric m c).leviCivitaConnection p
        a b (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p) z =
      c ^ 2 *
        (flatDeSitterMetric m c p b
            (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
              (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p) *
            flatDeSitterMetric m c p a z -
          flatDeSitterMetric m c p a
            (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
              (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p) *
            flatDeSitterMetric m c p b z) := by
  have hg_eq := congr_arg (fun w ↦ flatDeSitterMetric m c p w z)
    (curvatureTensor_flatDeSitterMetric_canonical m c p a b)
  rw [grwCanonicalField_eq_smul_grwUnitTimeField, map_smul, map_smul, smul_apply, smul_eq_mul,
    ← ContMDiffNondegenerateMetric.riemannTensor_apply, map_sub, map_smul, map_smul,
    _root_.sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mvfderiv_exp_warping_flatDeSitter m c p a,
    mvfderiv_exp_warping_flatDeSitter m c p b] at hg_eq
  exact exp_cancel_curv _ _ _ _ _ _ _ (Real.exp_pos (c * p.1.1)).ne' hg_eq

private lemma flatDeSitterMetric_vertical_apply (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u₂ v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p.2) :
    flatDeSitterMetric m c p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂)) =
      Real.exp (c * p.1.1) ^ 2 * inner ℝ u₂ v₂ := by
  rw [flatDeSitterMetric_apply, (tangentSpaceProdEquiv p).apply_symm_apply,
    (tangentSpaceProdEquiv p).apply_symm_apply]
  simp only [map_zero, mul_zero, neg_zero, zero_add]

private lemma curvatureTensor_flatDeSitterMetric_vertical (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (a₂ b₂ w₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p.2) :
    tangentSpaceProdEquiv p
        ((flatDeSitterMetric m c).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, a₂))
          ((tangentSpaceProdEquiv p).symm (0, b₂))
          ((tangentSpaceProdEquiv p).symm (0, w₂))) =
      (0, (c * Real.exp (c * p.1.1)) ^ 2 • (inner ℝ b₂ w₂ • a₂ - inner ℝ a₂ w₂ • b₂)) := by
  have hcurvE : ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE
      (m := ∞) le_top).toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 = 0 := by
    rw [curvatureTensor_toNondegenerateMetric_eq_of_inner_eq _ (inner_euclidean_ofLE m) p.2]
    exact curvatureTensor_leviCivitaConnection_model_space p.2
  have hv := curvatureTensor_grwWarpedMetric_vertical (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.1))
    (contMDiff_exp_warping (⊤ : Opens ℝ) c) (fun t ↦ Real.exp_pos _)
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top) p a₂ b₂ w₂
  rw [← flatDeSitterMetric_def, hcurvE, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, zero_add, timeDeriv_exp_warping] at hv
  simpa only [inner_euclidean_ofLE] using hv

private lemma riemannTensor_flatDeSitterMetric_vertical (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (a₂ b₂ w₂ z₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p.2) :
    (flatDeSitterMetric m c).riemannTensor (flatDeSitterMetric m c).leviCivitaConnection p
        ((tangentSpaceProdEquiv p).symm (0, a₂))
        ((tangentSpaceProdEquiv p).symm (0, b₂))
        ((tangentSpaceProdEquiv p).symm (0, w₂))
        ((tangentSpaceProdEquiv p).symm (0, z₂)) =
      c ^ 2 *
        (flatDeSitterMetric m c p ((tangentSpaceProdEquiv p).symm (0, b₂))
              ((tangentSpaceProdEquiv p).symm (0, w₂)) *
            flatDeSitterMetric m c p ((tangentSpaceProdEquiv p).symm (0, a₂))
              ((tangentSpaceProdEquiv p).symm (0, z₂)) -
          flatDeSitterMetric m c p ((tangentSpaceProdEquiv p).symm (0, a₂))
              ((tangentSpaceProdEquiv p).symm (0, w₂)) *
            flatDeSitterMetric m c p ((tangentSpaceProdEquiv p).symm (0, b₂))
              ((tangentSpaceProdEquiv p).symm (0, z₂))) := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, flatDeSitterMetric_apply,
    curvatureTensor_flatDeSitterMetric_vertical, (tangentSpaceProdEquiv p).apply_symm_apply,
    flatDeSitterMetric_vertical_apply, flatDeSitterMetric_vertical_apply,
    flatDeSitterMetric_vertical_apply, flatDeSitterMetric_vertical_apply]
  simp only [map_zero, zero_mul, neg_zero, zero_add, inner_sub_left, real_inner_smul_left]
  ring

private lemma kulkarniNomizu_half_sq_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (c : ℝ) (a b w z : V) :
    kulkarniNomizu ((c ^ 2 / 2 : ℝ) • B) B a b w z =
      c ^ 2 * (B b w * B a z - B a w * B b z) := by
  simp only [kulkarniNomizu_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB.eq b w, hB.eq a w, hB.eq b z]
  ring

private lemma riemann_eq_of_unitTime_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (c : ℝ) (e₁ : V) (s : V → ℝ) (vp : V → V) (hsplit : ∀ x : V, x = s x • e₁ + vp x)
    (hR_first : ∀ a b w z, R a b w z = -R b a w z)
    (hR_last : ∀ a b w z, R a b w z = -R a b z w)
    (hR_swap : ∀ a b w z, R a b w z = R w z a b)
    (hR_e₁ : ∀ x y z, R x y e₁ z = c ^ 2 * (B y e₁ * B x z - B x e₁ * B y z))
    (hR_vp : ∀ a b w z,
      R (vp a) (vp b) (vp w) (vp z) =
        c ^ 2 * (B (vp b) (vp w) * B (vp a) (vp z) - B (vp a) (vp w) * B (vp b) (vp z)))
    (a b w z : V) :
    R a b w z = c ^ 2 * (B b w * B a z - B a w * B b z) := by
  let K : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := kulkarniNomizu ((c ^ 2 / 2 : ℝ) • B) B
  let Δ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := R - K
  have hK (x y u v : V) : K x y u v = c ^ 2 * (B y u * B x v - B x u * B y v) :=
    kulkarniNomizu_half_sq_smul_self B hB c x y u v
  have hΔ_apply (x y u v : V) :
      Δ x y u v = R x y u v - c ^ 2 * (B y u * B x v - B x u * B y v) := by
    simp only [Δ, LinearMap.sub_apply, hK]
  have h3 (x y v : V) : Δ x y e₁ v = 0 := by rw [hΔ_apply, hR_e₁, sub_self]
  have h4 (x y u : V) : Δ x y u e₁ = 0 := by
    rw [hΔ_apply, hR_last, hR_e₁, hB.eq x e₁, hB.eq y e₁, hB.eq y u, hB.eq x u]; ring
  have h1 (y u v : V) : Δ e₁ y u v = 0 := by
    rw [hΔ_apply, hR_swap, hR_e₁, hB.eq v e₁, hB.eq u e₁, hB.eq u y, hB.eq v y]; ring
  have h2 (x u v : V) : Δ x e₁ u v = 0 := by
    rw [hΔ_apply, hR_first, hR_swap, hR_e₁, hB.eq v e₁, hB.eq u e₁, hB.eq u x, hB.eq v x]; ring
  have ha : Δ a b w z = Δ (vp a) b w z := by conv_lhs => rw [hsplit a]; simp [h1]
  have hb : Δ (vp a) b w z = Δ (vp a) (vp b) w z := by conv_lhs => rw [hsplit b]; simp [h2]
  have hw : Δ (vp a) (vp b) w z = Δ (vp a) (vp b) (vp w) z := by
    conv_lhs => rw [hsplit w]; simp [h3]
  have hz : Δ (vp a) (vp b) (vp w) z = Δ (vp a) (vp b) (vp w) (vp z) := by
    conv_lhs => rw [hsplit z]; simp [h4]
  have hvp : Δ (vp a) (vp b) (vp w) (vp z) = 0 := by rw [hΔ_apply, hR_vp, sub_self]
  exact sub_eq_zero.mp
    ((hΔ_apply a b w z).symm.trans (ha.trans (hb.trans (hw.trans (hz.trans hvp)))))

/-- Constant-curvature `(0, 4)` Riemann tensor formula for the flat-sliced exponential de Sitter
metric `flatDeSitterMetric m c` in every spatial dimension `m : ℕ` and Hubble parameter `c : ℝ`:
`Rm(a, b, w, z) = c^2 (g(b, w) g(a, z) - g(a, w) g(b, z))`. -/
theorem curvatureTensor_flatDeSitterMetric (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (a b w z : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (flatDeSitterMetric m c).riemannTensor (flatDeSitterMetric m c).leviCivitaConnection p
        a b w z =
      c ^ 2 *
        (flatDeSitterMetric m c p b w * flatDeSitterMetric m c p a z -
          flatDeSitterMetric m c p a w * flatDeSitterMetric m c p b z) := by
  have hLC := (flatDeSitterMetric m c).isLeviCivitaConnection_leviCivitaConnection
  refine riemann_eq_of_unitTime_split
    ((flatDeSitterMetric m c).riemannTensor (flatDeSitterMetric m c).leviCivitaConnection p)
    (flatDeSitterMetric m c p).toBilinForm ((flatDeSitterMetric m c).symm p) c
    (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m)) p)
    (fun x ↦ NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p x).1))
    (fun x ↦ (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p x).2))
    (fun x ↦ by
      apply (tangentSpaceProdEquiv p).injective
      rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        tangentSpaceProdEquiv_grwUnitTimeField]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, add_zero]
        exact eq_smul_openRealUnitField (⊤ : Opens ℝ) p.1 (tangentSpaceProdEquiv p x).1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add])
    (fun x y u v ↦ (flatDeSitterMetric m c).riemannTensor_antisymm_first _ p x y u v)
    (fun x y u v ↦ hLC.isMetricCompatible.riemannTensor_antisymm_last p x y u v)
    (fun x y u v ↦ hLC.isMetricCompatible.riemannTensor_swap_pairs hLC.torsion p x y u v)
    (fun x y v ↦ riemannTensor_flatDeSitterMetric_unitTime_third m c p x y v)
    (fun a' b' w' z' ↦ riemannTensor_flatDeSitterMetric_vertical m c p _ _ _ _)
    a b w z

private lemma schoutenTensor_flatDeSitterMetric (m : ℕ) (hm : m ≠ 1) (hm0 : m ≠ 0) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    (flatDeSitterMetric m c).schoutenTensor
        (flatDeSitterMetric m c).leviCivitaConnection p =
      ((c ^ 2 / 2 : ℝ)) • (flatDeSitterMetric m c p).toBilinForm := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
  have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) = m + 1 := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    ring
  ext u v
  rw [ContMDiffNondegenerateMetric.schoutenTensor_apply,
    ricciTensor_flatDeSitterMetric_apply, scalarCurvature_flatDeSitterMetric, hfin]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  have hsub2 : ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 := by push_cast; ring
  have hsub1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hsub2, hsub1]
  generalize flatDeSitterMetric m c p u v = g_uv
  field_simp [hm_ne, hm1_ne]
  ring

/-- Vanishing of the Weyl conformal curvature tensor everywhere on `flatDeSitterMetric m c` for
every spatial dimension `m ≠ 1`. -/
theorem weylTensor_flatDeSitterMetric_eq_zero (m : ℕ) (hm : m ≠ 1) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    (flatDeSitterMetric m c).weylTensor (flatDeSitterMetric m c).leviCivitaConnection p = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) p) ≤ 1 := by
      rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin]
    exact (flatDeSitterMetric 0 c).weylTensor_eq_zero_of_curvatureTensor_eq_zero
      (flatDeSitterMetric 0 c).leviCivitaConnection p
      ((flatDeSitterMetric 0 c).leviCivitaConnection.curvatureTensor_eq_zero_of_finrank_le_one
        p hfin)
  · have hP := schoutenTensor_flatDeSitterMetric m hm hm0 c p
    ext a b w z
    have hW := (flatDeSitterMetric m c).weylTensor_apply
      (flatDeSitterMetric m c).leviCivitaConnection p a b w z
    have hK₁ := congrArg
      (fun S ↦ kulkarniNomizu S (flatDeSitterMetric m c p).toBilinForm a b w z) hP
    have hK₂ := kulkarniNomizu_half_sq_smul_self (flatDeSitterMetric m c p).toBilinForm
      ((flatDeSitterMetric m c).symm p) c a b w z
    have hR := curvatureTensor_flatDeSitterMetric m c p a b w z
    simp only [LinearMap.zero_apply]
    exact hW.trans (sub_eq_zero.mpr (hR.trans (hK₁.trans hK₂).symm))

/-- Four-dimensional flat-sliced exponential de Sitter spacetime (`m = 3`) is everywhere
conformally flat (`W = 0`). -/
theorem weylTensor_flatDeSitterMetric_three_eq_zero (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 c).weylTensor (flatDeSitterMetric 3 c).leviCivitaConnection p = 0 :=
  weylTensor_flatDeSitterMetric_eq_zero 3 (by decide) c p

/-- Joint non-vacuity witness on 4D flat-sliced de Sitter spacetime (`m = 3, c = 1`): all standing
and Section 3 hypotheses (`IsPseudoGenRicciRecurrentSpacetime`, `W = 0`, and
`IsRicciEigenvectorForm`) hold simultaneously with `u = (∂_t)♭`, `v = -3 u`, `w = u`, `D = 0`,
and `θ = 3`. -/
theorem theorem1_flatDeSitter_PGR4_witness :
    let g := flatDeSitterMetric 3 1
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    IsPseudoGenRicciRecurrentSpacetime g u ((-3 : ℝ) • u) u 0 ∧
      (∀ p, g.weylTensor g.leviCivitaConnection p = 0) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3) := by
  intro g u
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hLor : IsLorentzianMetric 3 g := by
    dsimp only [g]
    rw [flatDeSitterMetric_def]
    simpa only [finrank_euclideanSpace_fin] using
      isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (1 * t.1))
        (contMDiff_exp_warping (⊤ : Opens ℝ) 1) (fun t ↦ Real.exp_pos _)
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  have hu : IsUnitTimelikeForm g u := by
    rw [isUnitTimelikeForm_iff]
    intro p
    dsimp only [u]
    rw [sharp_lowerVectorField]
    dsimp only [g]
    rw [flatDeSitterMetric_def]
    exact grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) (fun t ↦ Real.exp (1 * t.1))
      (contMDiff_exp_warping (⊤ : Opens ℝ) 1) (fun t ↦ Real.exp_pos _)
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) p
  have hu_ne : ∀ p, u p ≠ 0 := hu.ne_zero
  have hv_ne : ∀ p, ((-3 : ℝ) • u) p ≠ 0 := fun p ↦ by
    rw [Pi.smul_apply]
    exact smul_ne_zero (by norm_num) (hu_ne p)
  have hD : IsStructureTensor g u 0 := by
    rw [isStructureTensor_iff]
    exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ LinearMap.BilinForm.metricTrace_zero _ _, fun _ _ ↦ rfl⟩
  have hEin : g.IsEinsteinWith g.leviCivitaConnection 3 := by
    rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff]
    exact ricciTensor_flatDeSitterMetric_three_one
  have hRec : SatisfiesRicciRecurrenceEq g u ((-3 : ℝ) • u) u 0 := by
    rw [satisfiesRicciRecurrenceEq_iff]
    intro p l k i
    have hd0 := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.derivRicciTensor_eq_zero_of_isEinsteinWith hEin p
    dsimp only [g]
    rw [hd0, ricciTensor_flatDeSitterMetric_three_one_apply]
    simp only [_root_.zero_apply, Pi.smul_apply, smul_apply, smul_eq_mul,
      Pi.zero_apply, LinearMap.zero_apply, mul_zero, add_zero]
    ring
  have hW : ∀ p, g.weylTensor g.leviCivitaConnection p = 0 :=
    weylTensor_flatDeSitterMetric_three_eq_zero 1
  have hEig : IsRicciEigenvectorForm g u (fun _ ↦ 3) := by
    rw [isRicciEigenvectorForm_iff]
    intro p i
    have hs := g.apply_sharp_apply p (u p) i
    dsimp only [g] at hs ⊢
    rw [ricciTensor_flatDeSitterMetric_three_one_apply, (flatDeSitterMetric 3 1).apply_comm]
    simp only [ContinuousLinearMap.coe_coe] at hs
    rw [hs]
  rw [isPseudoGenRicciRecurrentSpacetime_iff, isPseudoGenRicciRecurrent_iff]
  exact ⟨⟨hdim, hLor, hu, hu_ne, hv_ne, hu_ne, hD, hRec⟩, hW, hEig⟩

/-- Case-2 refutation of the literal Section 3 claim on 4D flat-sliced de Sitter spacetime
(`flatDeSitterMetric 3 1`): all hypotheses of the theorem hold (`P(GR_4)` spacetime, `W = 0`, and
`Ric_{ij} u^j = 3 u_i`), yet no `(u', D', α₁, α₂, α₃)` can satisfy `IsPseudoQuasiEinstein` because
contracting `3 g = α₁ g + α₂ (u' ⊗ u') + α₃ D'` via `metricTrace` and `(u'♯, u'♯)` forces
`3 α₂ = 0`, contradicting `α₂ ≠ 0`. -/
theorem theorem1_refuted_by_flatDeSitter :
    let g := flatDeSitterMetric 3 1
    let u := lowerVectorField g
      (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)))
    IsPseudoGenRicciRecurrentSpacetime g u ((-3 : ℝ) • u) u 0 ∧
      (∀ p, g.weylTensor g.leviCivitaConnection p = 0) ∧
      IsRicciEigenvectorForm g u (fun _ ↦ 3) ∧
      ¬ ∃ u' D' α₁ α₂ α₃, IsPseudoQuasiEinstein g u' D' α₁ α₂ α₃ := by
  refine ⟨theorem1_flatDeSitter_PGR4_witness.1,
    theorem1_flatDeSitter_PGR4_witness.2.1,
    theorem1_flatDeSitter_PGR4_witness.2.2, ?_⟩
  rintro ⟨u', D', α₁, α₂, α₃, hPQE⟩
  rw [isPseudoQuasiEinstein_iff, hasPQERicciForm_iff] at hPQE
  obtain ⟨-, -, -, -, hα₂_ne, -, hu', hD', hRic⟩ := hPQE
  let p₀ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
  have hu'p := (isUnitTimelikeForm_iff (flatDeSitterMetric 3 1) u').mp hu' p₀
  have hB : (flatDeSitterMetric 3 1).leviCivitaConnection.ricciTensor p₀ =
      α₁ p₀ • (flatDeSitterMetric 3 1 p₀).toBilinForm +
        α₂ p₀ • outerSquareBilin u' p₀ + α₃ p₀ • D' p₀ := by
    ext a b
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      outerSquareBilin_apply, smul_eq_mul] using hRic p₀ a b
  have htr : 12 = 4 * α₁ p₀ - α₂ p₀ := by
    have hs := congr_arg
      ((flatDeSitterMetric 3 1 p₀).toBilinForm.metricTrace
        ((flatDeSitterMetric 3 1).nondegenerate p₀)) hB
    rw [← (flatDeSitterMetric 3 1).scalarCurvature_def _ p₀,
      scalarCurvature_flatDeSitterMetric_three_one p₀,
      LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
      TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin, metricTrace_outerSquareBilin, hu'p,
      hD'.metricTrace_eq_zero p₀] at hs
    norm_num at hs
    linarith
  have happ : -3 = -α₁ p₀ + α₂ p₀ := by
    have hv := hRic p₀ ((flatDeSitterMetric 3 1).sharp p₀ (u' p₀))
      ((flatDeSitterMetric 3 1).sharp p₀ (u' p₀))
    rw [ricciTensor_flatDeSitterMetric_three_one_apply, hu'p, hu'.apply_sharp_self p₀,
      hD'.apply_sharp_right p₀] at hv
    linarith
  exact hα₂_ne p₀ (by linarith)

end FlatDeSitterWeylFlatness

end Papers.arxiv_2407_07104
