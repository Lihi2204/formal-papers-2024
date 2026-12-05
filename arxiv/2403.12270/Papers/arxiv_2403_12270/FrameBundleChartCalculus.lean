module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.FrameBundleDiffusion
public import Papers.arxiv_2403_12270.FrameBundleSymmetries
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Local Chart Calculus on the Frame Bundle `SO⁺(M)`

This module establishes the local coordinate calculus on `FrameChartSpace n E` used in Section 2.3
(`\label{lemma:commutation}`) of Basquens, Lasanta, Mompó, Varo, and Villaseñor
(`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*):

1. Directional derivatives `chartFrameDeriv`, Lie brackets `chartFrameBracket`, linearity, and
   the Schwarz mixed-partial commutator identity `chartFrameDeriv_comm_sub`.
2. Chart representations of the fundamental vertical vector fields `λ(Y)` (`chartFundamentalVec`),
   basic horizontal vector fields `H_v` (`chartBasicVec`), and complete lifts `ξ^c`
   (`chartKillingCompleteLiftVec`).
3. Vertical bracket `[λ(Y), ξ^c] = 0` (`chartFrameBracket_fundamental_killingCompleteLift`),
   Killing Lie derivative of the chart metric (`chartKilling_lieDeriv_chartMetric`), and
   smoothness of chart components (`contDiffAt_chartKillingCoord`, `contDiffAt_chartKillingEndo`,
   `contDiffAt_chartChristoffelMap`).

## Main declarations

* `Papers.«arxiv-2403.12270».chartToAmbientFrame`,
  `Papers.«arxiv-2403.12270».chartFramePullback`,
  `Papers.«arxiv-2403.12270».frameChartPoint`
* `Papers.«arxiv-2403.12270».chartFrameDeriv`,
  `Papers.«arxiv-2403.12270».chartFrameBracket`,
  `Papers.«arxiv-2403.12270».chartFrameDeriv_comm_sub`
* `Papers.«arxiv-2403.12270».chartFundamentalVec`,
  `Papers.«arxiv-2403.12270».chartBasicVec`,
  `Papers.«arxiv-2403.12270».chartKillingCompleteLiftVec`
* `Papers.«arxiv-2403.12270».chartFrameBracket_fundamental_killingCompleteLift`,
  `Papers.«arxiv-2403.12270».chartKilling_lieDeriv_chartMetric`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.3,
  `\label{lemma:commutation}`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

section FrameBundleSymmetries

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}

/-- Embed local frame coordinates `(z, Φ) ∈ FrameChartSpace n E` centered at `x₀` into the ambient
linear-frame bundle `Σ x : M, AmbientFrameMap n I M x`. -/
@[expose] def chartToAmbientFrame (x₀ : M) (q : FrameChartSpace n E) :
    Σ x : M, AmbientFrameMap n I M x :=
  let ψ₀ := extChartAt I x₀
  let e₀ := trivializationAt E (TangentSpace I) x₀
  ⟨ψ₀.symm q.1, (e₀.symmL ℝ (ψ₀.symm q.1)).toLinearMap.comp q.2.toLinearMap⟩

/-- Pull back a scalar function `F` on `Σ x : M, AmbientFrameMap n I M x` to the fixed frame chart
around `x₀ : M`. -/
@[expose] def chartFramePullback (x₀ : M)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) (q : FrameChartSpace n E) : ℝ :=
  F (chartToAmbientFrame x₀ q)

/-- The chart coordinates `frameChartPoint u` of `u ∈ SO⁺(M)` in the chart centered at `u.1`. -/
@[expose] def frameChartPoint (u : RestrictedFrameBundle hg τ_or o) : FrameChartSpace n E :=
  let ψ₀ := extChartAt I u.1
  let e₀ := trivializationAt E (TangentSpace I) u.1
  (ψ₀ u.1,
    (e₀.continuousLinearMapAt ℝ u.1).comp (LinearMap.toContinuousLinearMap u.2.1.toLinearMap))

lemma frameChartPoint_fst (u : RestrictedFrameBundle hg τ_or o) :
    (frameChartPoint u).1 = extChartAt I u.1 u.1 := rfl

lemma frameChartPoint_snd_apply (u : RestrictedFrameBundle hg τ_or o) (w : Fin (1 + n) → ℝ) :
    (frameChartPoint u).2 w =
      (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
        (u.2.1.toLinearMap w) := rfl

theorem chartToAmbientFrame_frameChartPoint (u : RestrictedFrameBundle hg τ_or o) :
    chartToAmbientFrame u.1 (frameChartPoint u) = toAmbientFrame u := by
  rw [toAmbientFrame_def]
  dsimp only [chartToAmbientFrame, frameChartPoint]
  have hmem : u.1 ∈ (trivializationAt E (TangentSpace I) u.1).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) u.1
  have hbase : (extChartAt I u.1).symm ((extChartAt I u.1) u.1) = u.1 :=
    extChartAt_to_inv u.1
  refine Sigma.ext hbase (heq_of_eq ?_)
  ext w
  dsimp only [chartToAmbientFrame, frameChartPoint]
  rw [hbase]
  exact (trivializationAt E (TangentSpace I) u.1).symmL_continuousLinearMapAt hmem _

/-- Directional derivative `W(f)(q) = df_q(W(q))` of a scalar function `f` along a vector field
`W` on `FrameChartSpace n E`. -/
@[expose] def chartFrameDeriv
    (W : FrameChartSpace n E → FrameChartSpace n E)
    (f : FrameChartSpace n E → ℝ)
    (q : FrameChartSpace n E) : ℝ :=
  fderiv ℝ f q (W q)

omit [FiniteDimensional ℝ E] in
theorem chartFrameDeriv_def
    (W : FrameChartSpace n E → FrameChartSpace n E)
    (f : FrameChartSpace n E → ℝ)
    (q : FrameChartSpace n E) :
    chartFrameDeriv W f q = fderiv ℝ f q (W q) :=
  rfl

/-- Lie bracket `[W₁, W₂](q) = d(W₂)_q(W₁(q)) - d(W₁)_q(W₂(q))` of two vector fields on
`FrameChartSpace n E`. -/
@[expose] def chartFrameBracket
    (W₁ W₂ : FrameChartSpace n E → FrameChartSpace n E)
    (q : FrameChartSpace n E) : FrameChartSpace n E :=
  fderiv ℝ W₂ q (W₁ q) - fderiv ℝ W₁ q (W₂ q)

omit [FiniteDimensional ℝ E] in
theorem chartFrameBracket_def
    (W₁ W₂ : FrameChartSpace n E → FrameChartSpace n E)
    (q : FrameChartSpace n E) :
    chartFrameBracket W₁ W₂ q = fderiv ℝ W₂ q (W₁ q) - fderiv ℝ W₁ q (W₂ q) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Schwarz commutator identity**: for any `C²` function `f` and differentiable vector fields
`W₁, W₂` on `FrameChartSpace n E`, `[W₁, W₂](f) = W₁(W₂(f)) - W₂(W₁(f))`. -/
theorem chartFrameDeriv_comm_sub
    {W₁ W₂ : FrameChartSpace n E → FrameChartSpace n E}
    {f : FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf : ContDiffAt ℝ 2 f q)
    (hW₁ : DifferentiableAt ℝ W₁ q)
    (hW₂ : DifferentiableAt ℝ W₂ q) :
    chartFrameDeriv W₁ (chartFrameDeriv W₂ f) q -
      chartFrameDeriv W₂ (chartFrameDeriv W₁ f) q =
      fderiv ℝ f q (chartFrameBracket W₁ W₂ q) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (chartFrameDeriv W₂ f)
      ((fderiv ℝ f q).comp (fderiv ℝ W₂ q) + (fderiv ℝ (fderiv ℝ f) q).flip (W₂ q)) q :=
    hdf.hasFDerivAt.clm_apply hW₂.hasFDerivAt
  have h2 : HasFDerivAt (chartFrameDeriv W₁ f)
      ((fderiv ℝ f q).comp (fderiv ℝ W₁ q) + (fderiv ℝ (fderiv ℝ f) q).flip (W₁ q)) q :=
    hdf.hasFDerivAt.clm_apply hW₁.hasFDerivAt
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  dsimp only [chartFrameDeriv, chartFrameBracket]
  rw [h1.fderiv, h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, map_sub]
  rw [hsymm (W₁ q) (W₂ q)]
  abel

omit [FiniteDimensional ℝ E] in
/-- Linearity of `chartFrameDeriv W` under addition of differentiable functions. -/
theorem chartFrameDeriv_add
    (W : FrameChartSpace n E → FrameChartSpace n E)
    {f₁ f₂ : FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf₁ : DifferentiableAt ℝ f₁ q) (hf₂ : DifferentiableAt ℝ f₂ q) :
    chartFrameDeriv W (fun p ↦ f₁ p + f₂ p) q =
      chartFrameDeriv W f₁ q + chartFrameDeriv W f₂ q := by
  dsimp only [chartFrameDeriv]
  rw [fderiv_fun_add hf₁ hf₂, add_apply]

omit [FiniteDimensional ℝ E] in
/-- Linearity of `chartFrameDeriv W` under subtraction of differentiable functions. -/
theorem chartFrameDeriv_sub
    (W : FrameChartSpace n E → FrameChartSpace n E)
    {f₁ f₂ : FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf₁ : DifferentiableAt ℝ f₁ q) (hf₂ : DifferentiableAt ℝ f₂ q) :
    chartFrameDeriv W (fun p ↦ f₁ p - f₂ p) q =
      chartFrameDeriv W f₁ q - chartFrameDeriv W f₂ q := by
  dsimp only [chartFrameDeriv]
  rw [fderiv_fun_sub hf₁ hf₂, sub_apply]

omit [FiniteDimensional ℝ E] in
/-- Linearity of `chartFrameDeriv W` under scalar multiplication. -/
theorem chartFrameDeriv_const_smul
    (W : FrameChartSpace n E → FrameChartSpace n E)
    (c : ℝ) {f : FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf : DifferentiableAt ℝ f q) :
    chartFrameDeriv W (fun p ↦ c * f p) q = c * chartFrameDeriv W f q := by
  dsimp only [chartFrameDeriv]
  change fderiv ℝ (c • f) q (W q) = c * fderiv ℝ f q (W q)
  rw [fderiv_const_smul hf, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- Linearity of `chartFrameDeriv W` under finite sums. -/
theorem chartFrameDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (W : FrameChartSpace n E → FrameChartSpace n E)
    {f : ι → FrameChartSpace n E → ℝ} {q : FrameChartSpace n E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) q) :
    chartFrameDeriv W (fun p ↦ ∑ i ∈ s, f i p) q =
      ∑ i ∈ s, chartFrameDeriv W (f i) q := by
  dsimp only [chartFrameDeriv]
  rw [fderiv_fun_sum hf, sum_apply]

omit [FiniteDimensional ℝ E] in
/-- Vanishing of `chartFrameDeriv W` on the zero function. -/
theorem chartFrameDeriv_zero
    (W : FrameChartSpace n E → FrameChartSpace n E) (q : FrameChartSpace n E) :
    chartFrameDeriv W (fun _ ↦ 0) q = 0 := by
  dsimp only [chartFrameDeriv]
  rw [fderiv_fun_const]
  simp

/-- Right-multiplication endomorphism on `Fin (1 + n) → ℝ` induced by `Y ∈ 𝔰𝔬(1, n)`. -/
@[expose] def lorentzMatRightCLM (Y : lorentzLieSubalgebra n) :
    (Fin (1 + n) → ℝ) →L[ℝ] (Fin (1 + n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ Y.1 *ᵥ w
      map_add' := fun w₁ w₂ ↦ Matrix.mulVec_add _ w₁ w₂
      map_smul' := fun r w ↦ Matrix.mulVec_smul _ r w }

/-- Fundamental vector field `λ(Y)` in local chart coordinates `(z, Φ) ↦ (0, Φ ∘ Y)`. -/
@[expose] def chartFundamentalVec (Y : lorentzLieSubalgebra n)
    (q : FrameChartSpace n E) : FrameChartSpace n E :=
  (0, q.2.comp (lorentzMatRightCLM Y))

private def chartFundamentalVecCLM (Y : lorentzLieSubalgebra n) :
    (E × ((Fin (1 + n) → ℝ) →L[ℝ] E)) →L[ℝ] (E × ((Fin (1 + n) → ℝ) →L[ℝ] E)) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun q ↦ (0, q.2.comp (lorentzMatRightCLM Y))
       map_add' := fun q₁ q₂ ↦ by ext <;> simp [ContinuousLinearMap.add_comp]
       map_smul' := fun r q ↦ by ext <;> simp [ContinuousLinearMap.smul_comp] } :
      (E × ((Fin (1 + n) → ℝ) →L[ℝ] E)) →ₗ[ℝ] (E × ((Fin (1 + n) → ℝ) →L[ℝ] E)))

/-- Christoffel map `Γ_z : E →L[ℝ] E →L[ℝ] E` in the fixed chart around `x₀ : M`. -/
@[expose] def chartChristoffelMap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  let ψ₀ := extChartAt I x₀
  let e₀ := trivializationAt E (TangentSpace I) x₀
  christoffelMap (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) (ψ₀.symm z)

theorem chartChristoffelMap_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (z : E) :
    chartChristoffelMap g x₀ z =
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        ((extChartAt I x₀).symm z) :=
  rfl

/-- Basic horizontal vector field `H_v` in local chart coordinates around `x₀ : M`:
`(z, Φ) ↦ (Φ v, - Γ_z(Φ v) ∘ Φ)`. -/
@[expose] def chartBasicVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (v : Fin (1 + n) → ℝ)
    (q : FrameChartSpace n E) : FrameChartSpace n E :=
  (q.2 v, -((chartChristoffelMap g x₀ q.1 (q.2 v)).comp q.2))

theorem chartBasicVec_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (v : Fin (1 + n) → ℝ)
    (q : FrameChartSpace n E) :
    chartBasicVec g x₀ v q = (q.2 v, -((chartChristoffelMap g x₀ q.1 (q.2 v)).comp q.2)) :=
  rfl

/-- Coordinate vector field `X^ξ(z) = e₀(ψ₀⁻¹ z)(ξ(ψ₀⁻¹ z))` of `ξ` in the fixed chart at `x₀`. -/
@[expose] def chartKillingCoord (x₀ : M)
    (ξ : ∀ x : M, TangentSpace I x) (z : E) : E :=
  let ψ₀ := extChartAt I x₀
  let e₀ := trivializationAt E (TangentSpace I) x₀
  e₀.continuousLinearMapAt ℝ (ψ₀.symm z) (ξ (ψ₀.symm z))

/-- Coordinate vertical endomorphism `L^ξ_z(u) = e₀(∇_{e₀⁻¹ u} ξ) - Γ_z(X^ξ(z), u)` of the
complete lift `ξ^c` in the fixed chart around `x₀`. -/
@[expose] def chartKillingEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (ξ : ∀ x : M, TangentSpace I x) (z : E) : E →L[ℝ] E :=
  let ψ₀ := extChartAt I x₀
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let y := ψ₀.symm z
  let Γ := chartChristoffelMap g x₀ z
  let X := chartKillingCoord x₀ ξ z
  LinearMap.toContinuousLinearMap
    { toFun := fun u_E ↦
        e₀.continuousLinearMapAt ℝ y (g.leviCivitaConnection ξ y (e₀.symmL ℝ y u_E)) - Γ X u_E
      map_add' := fun u₁ u₂ ↦ by simp only [map_add]; abel
      map_smul' := fun r u_E ↦ by simp only [map_smul, RingHom.id_apply]; module }

lemma chartKillingEndo_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (ξ : ∀ x : M, TangentSpace I x) (z u_E : E) :
    chartKillingEndo g x₀ ξ z u_E =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ ((extChartAt I x₀).symm z)
        (g.leviCivitaConnection ξ ((extChartAt I x₀).symm z)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) u_E)) -
        chartChristoffelMap g x₀ z (chartKillingCoord x₀ ξ z) u_E := rfl

/-- Complete lift `ξ^c` in local chart coordinates around `x₀ : M`:
`(z, Φ) ↦ (X^ξ(z), L^ξ_z ∘ Φ)`. -/
@[expose] def chartKillingCompleteLiftVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (ξ : ∀ x : M, TangentSpace I x)
    (q : FrameChartSpace n E) : FrameChartSpace n E :=
  (chartKillingCoord x₀ ξ q.1, (chartKillingEndo g x₀ ξ q.1).comp q.2)

theorem chartKillingCompleteLiftVec_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (ξ : ∀ x : M, TangentSpace I x)
    (q : FrameChartSpace n E) :
    chartKillingCompleteLiftVec g x₀ ξ q =
      (chartKillingCoord x₀ ξ q.1, (chartKillingEndo g x₀ ξ q.1).comp q.2) :=
  rfl

private lemma chartFrameDeriv_eq_ambient_mat
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : DifferentiableAt ℝ (chartFramePullback u.1 F) (frameChartPoint u))
    (X_base : (y : M) → AmbientFrameMap n I M y → TangentSpace I y)
    (Y_mat : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)
    (W_chart : FrameChartSpace n E → FrameChartSpace n E)
    (hW1 : (W_chart (frameChartPoint u)).1 =
      (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
        (X_base u.1 u.2.1.toLinearMap))
    (hW2 : ∀ w : Fin (1 + n) → ℝ,
      (W_chart (frameChartPoint u)).2 w =
        (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
            (u.2.1.toLinearMap (Y_mat *ᵥ w)) -
          (christoffelMap (Module.finBasis ℝ E)
            (g.leviCivitaConnection.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) u.1).baseSet)) u.1)
            (X_base u.1 u.2.1.toLinearMap)
            ((trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
              (u.2.1.toLinearMap w))) :
    chartFrameDeriv W_chart (chartFramePullback u.1 F) (frameChartPoint u) =
      (let e := trivializationAt E (TangentSpace I) u.1
       let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
         (e.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
       let Γ := christoffelMap (Module.finBasis ℝ E)
         (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1
       let dφ : (Fin (1 + n) → ℝ) →L[ℝ] E :=
         LinearMap.toContinuousLinearMap
           { toFun := fun w ↦
               e.continuousLinearMapAt ℝ u.1 (u.2.1.toLinearMap (Y_mat *ᵥ w)) -
                 Γ (X_base u.1 u.2.1.toLinearMap)
                   (e.continuousLinearMapAt ℝ u.1 (u.2.1.toLinearMap w))
             map_add' := fun w₁ w₂ ↦ by simp only [Matrix.mulVec_add, map_add]; abel
             map_smul' := fun r w ↦ by
               simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]; module }
       mvfderiv I (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩) u.1
           (X_base u.1 u.2.1.toLinearMap) +
         fderiv ℝ
           (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
             F ⟨u.1, (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
           0 dφ) := by
  dsimp only [chartFrameDeriv]
  set ψ₀ := extChartAt I u.1
  set e₀ := trivializationAt E (TangentSpace I) u.1
  set q₀ := frameChartPoint u
  have hbase : ψ₀.symm (ψ₀ u.1) = u.1 := extChartAt_to_inv u.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e₀.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
  let φ_base : E → FrameChartSpace n E := fun z ↦ (z, q₀.2)
  let φ_vert : ((Fin (1 + n) → ℝ) →L[ℝ] E) → FrameChartSpace n E := fun A ↦ (q₀.1, q₀.2 + A)
  have hφ_base : HasFDerivAt φ_base (ContinuousLinearMap.inl ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E))
      q₀.1 :=
    (hasFDerivAt_id q₀.1).prodMk (hasFDerivAt_const q₀.2 q₀.1)
  have hφ_vert : HasFDerivAt φ_vert
      ((0 : ((Fin (1 + n) → ℝ) →L[ℝ] E) →L[ℝ] E).prod
        (ContinuousLinearMap.id ℝ ((Fin (1 + n) → ℝ) →L[ℝ] E))) 0 :=
    (hasFDerivAt_const q₀.1 (0 : (Fin (1 + n) → ℝ) →L[ℝ] E)).prodMk
      ((hasFDerivAt_id (0 : (Fin (1 + n) → ℝ) →L[ℝ] E)).const_add q₀.2)
  have hcomp_base : (fun y : M ↦ F ⟨y, (e₀.symmL ℝ y).toLinearMap.comp E₀⟩) =ᶠ[𝓝 u.1]
      (chartFramePullback u.1 F ∘ φ_base) ∘ ψ₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) u.1] with y hy
    dsimp only [Function.comp_apply, chartFramePullback, chartToAmbientFrame, φ_base, q₀,
      frameChartPoint]
    rw [show (extChartAt I u.1).symm ((extChartAt I u.1) y) = y from ψ₀.left_inv hy]
    rfl
  have hcomp_vert : (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      F ⟨u.1, (e₀.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩) =
      chartFramePullback u.1 F ∘ φ_vert := by
    ext A
    dsimp only [Function.comp_apply, chartFramePullback, chartToAmbientFrame, φ_vert, q₀,
      frameChartPoint]
    rw [hbase]
    rfl
  have hmf : mvfderiv I (fun y : M ↦ F ⟨y, (e₀.symmL ℝ y).toLinearMap.comp E₀⟩) u.1
      (X_base u.1 u.2.1.toLinearMap) =
      fderiv ℝ (chartFramePullback u.1 F) q₀ ((W_chart q₀).1, 0) := by
    have hψ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) ψ₀ u.1 :=
      mdifferentiableAt_extChartAt (mem_chart_source H u.1)
    have h1 : HasFDerivAt (chartFramePullback u.1 F ∘ φ_base)
        ((fderiv ℝ (chartFramePullback u.1 F) q₀).comp
          (ContinuousLinearMap.inl ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E))) (ψ₀ u.1) :=
      hF.hasFDerivAt.comp (ψ₀ u.1) hφ_base
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) ((chartFramePullback u.1 F ∘ φ_base) ∘ ψ₀) u.1
        (((fderiv ℝ (chartFramePullback u.1 F) q₀).comp
          (ContinuousLinearMap.inl ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E))).comp
          (mfderiv I 𝓘(ℝ, E) ψ₀ u.1)) :=
      h1.hasMFDerivAt.comp u.1 hψ_mdiff.hasMFDerivAt
    have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ)
        (fun y : M ↦ F ⟨y, (e₀.symmL ℝ y).toLinearMap.comp E₀⟩) u.1
        (((fderiv ℝ (chartFramePullback u.1 F) q₀).comp
          (ContinuousLinearMap.inl ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E))).comp
          (mfderiv I 𝓘(ℝ, E) ψ₀ u.1)) :=
      h2.congr_of_eventuallyEq hcomp_base
    rw [mvfderiv, h3.mfderiv, mfderiv_extChartAt_eq_id u.1]
    have hvec : (X_base u.1 u.2.1.toLinearMap : E) = (W_chart q₀).1 := by
      rw [hW1]
      exact (continuousLinearMapAt_trivializationAt_self u.1 (X_base u.1 u.2.1.toLinearMap)).symm
    change ((fderiv ℝ (chartFramePullback u.1 F) q₀).comp
        (ContinuousLinearMap.inl ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E)))
        (X_base u.1 u.2.1.toLinearMap : E) =
      fderiv ℝ (chartFramePullback u.1 F) q₀ ((W_chart q₀).1, 0)
    rw [hvec]
    rfl
  have hver : fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        F ⟨u.1, (e₀.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
      0
      (LinearMap.toContinuousLinearMap
        { toFun := fun w ↦
            e₀.continuousLinearMapAt ℝ u.1 (u.2.1.toLinearMap (Y_mat *ᵥ w)) -
              (christoffelMap (Module.finBasis ℝ E)
                (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) u.1)
                (X_base u.1 u.2.1.toLinearMap)
                (e₀.continuousLinearMapAt ℝ u.1 (u.2.1.toLinearMap w))
          map_add' := fun w₁ w₂ ↦ by simp only [Matrix.mulVec_add, map_add]; abel
          map_smul' := fun r w ↦ by
            simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]; module }) =
      fderiv ℝ (chartFramePullback u.1 F) q₀ (0, (W_chart q₀).2) := by
    rw [hcomp_vert]
    have hφ0 : φ_vert 0 = q₀ := by simp [φ_vert, q₀]
    have hF' : DifferentiableAt ℝ (chartFramePullback u.1 F) (φ_vert 0) := by rwa [hφ0]
    rw [fderiv_comp (0 : (Fin (1 + n) → ℝ) →L[ℝ] E) hF' hφ_vert.differentiableAt, hφ_vert.fderiv,
      ContinuousLinearMap.comp_apply, hφ0]
    refine congrArg (fderiv ℝ (chartFramePullback u.1 F) q₀) ?_
    refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
    exact (hW2 w).symm
  rw [hmf, hver, ← map_add]
  congr 1
  ext <;> simp

/-- Agreement of `chartFrameDeriv (chartFundamentalVec Y)` at `frameChartPoint u` with
`fundamentalAmbientDeriv g Y F (toAmbientFrame u)`. -/
theorem chartFrameDeriv_fundamental_eq
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : DifferentiableAt ℝ (chartFramePullback u.1 F) (frameChartPoint u)) :
    chartFrameDeriv (chartFundamentalVec Y) (chartFramePullback u.1 F) (frameChartPoint u) =
      fundamentalAmbientDeriv g Y F (toAmbientFrame u) := by
  rw [fundamentalAmbientDeriv_def, extendAmbientFrameDeriv_def, toAmbientFrame_def]
  refine chartFrameDeriv_eq_ambient_mat F u hF (fun _ _ ↦ 0) Y.1 (chartFundamentalVec Y)
    (by dsimp only [chartFundamentalVec]; exact (ContinuousLinearMap.map_zero _).symm) fun w ↦ ?_
  dsimp only [chartFundamentalVec, lorentzMatRightCLM]
  have hzero : ((christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) u.1).baseSet)) u.1) 0)
      ((trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
        (u.2.1.toLinearMap w)) = 0 := by
    rw [ContinuousLinearMap.map_zero, zero_apply]
  exact (sub_zero _).symm.trans (congrArg (fun z ↦
    (trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1
      (u.2.1.toLinearMap (Y.1 *ᵥ w)) - z) hzero.symm)

/-- Agreement of `chartFrameDeriv (chartBasicVec g u.1 v)` at `frameChartPoint u` with
`basicAmbientDeriv g v F (toAmbientFrame u)`. -/
theorem chartFrameDeriv_basic_eq
    (v : Fin (1 + n) → ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : DifferentiableAt ℝ (chartFramePullback u.1 F) (frameChartPoint u)) :
    chartFrameDeriv (chartBasicVec g u.1 v) (chartFramePullback u.1 F) (frameChartPoint u) =
      basicAmbientDeriv g v F (toAmbientFrame u) := by
  rw [basicAmbientDeriv_def, extendAmbientFrameDeriv_def, toAmbientFrame_def]
  have hbase : (extChartAt I u.1).symm ((extChartAt I u.1) u.1) = u.1 := extChartAt_to_inv u.1
  refine chartFrameDeriv_eq_ambient_mat F u hF (fun _ φ ↦ φ v) 0 (chartBasicVec g u.1 v)
    rfl fun w ↦ ?_
  dsimp only [chartBasicVec, chartChristoffelMap, frameChartPoint]
  rw [hbase]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    continuousLinearMapAt_trivializationAt_self, Matrix.zero_mulVec, map_zero, zero_sub]
  rfl

/-- Agreement of `chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ)` at `frameChartPoint u` with
`killingCompleteLiftAmbientDeriv g ξ F (toAmbientFrame u)`. -/
theorem chartFrameDeriv_killingCompleteLift_eq
    (ξ : ∀ x : M, TangentSpace I x)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hF : DifferentiableAt ℝ (chartFramePullback u.1 F) (frameChartPoint u)) :
    chartFrameDeriv (chartKillingCompleteLiftVec g u.1 ξ) (chartFramePullback u.1 F)
        (frameChartPoint u) =
      killingCompleteLiftAmbientDeriv g ξ F (toAmbientFrame u) := by
  rw [toAmbientFrame_def]
  have hbase : (extChartAt I u.1).symm ((extChartAt I u.1) u.1) = u.1 := extChartAt_to_inv u.1
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) u.1
  have hφ_eq : ∀ w : Fin (1 + n) → ℝ,
      (g.leviCivitaConnection ξ u.1) (u.2.1 w) = u.2.1 (killingFrameEndo g ξ u *ᵥ w) := by
    intro w
    let φ : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
    change (g.leviCivitaConnection ξ u.1) (φ w) = φ (killingFrameEndo g ξ u *ᵥ w)
    apply φ.symm.injective
    rw [φ.symm_apply_apply]
    ext I₀
    rw [Matrix.mulVec, dotProduct]
    have hw : w = ∑ J₀ : Fin (1 + n), w J₀ • Pi.single J₀ 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      killingFrameEndo_apply]
    refine Finset.sum_congr rfl fun J₀ (_ : J₀ ∈ Finset.univ) ↦ ?_
    change w J₀ * φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ =
      φ.symm (g.leviCivitaConnection ξ u.1 (frameBasisVec u J₀)) I₀ * w J₀
    ring
  have hmain := chartFrameDeriv_eq_ambient_mat F u hF (fun y _ ↦ ξ y)
    (killingFrameEndo g ξ u) (chartKillingCompleteLiftVec g u.1 ξ)
    (by
      dsimp only [chartKillingCompleteLiftVec, chartKillingCoord]
      rw [frameChartPoint_fst, hbase])
    (fun w ↦ by
      dsimp only [chartKillingCompleteLiftVec]
      rw [ContinuousLinearMap.comp_apply, frameChartPoint_fst, chartKillingEndo_apply]
      dsimp only [chartKillingCoord, chartChristoffelMap]
      rw [hbase, frameChartPoint_snd_apply,
        (trivializationAt E (TangentSpace I) u.1).symmL_continuousLinearMapAt hmem]
      congr 2
      · exact hφ_eq w
      · simp)
  rw [hmain, killingCompleteLiftAmbientDeriv_def]
  dsimp only
  congr 1
  let D := fderiv ℝ
    (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
      F ⟨u.1, ((trivializationAt E (TangentSpace I) u.1).symmL ℝ u.1).toLinearMap.comp
        (((trivializationAt E (TangentSpace I) u.1).continuousLinearMapAt ℝ u.1).toLinearMap.comp
          u.2.1.toLinearMap + A.toLinearMap)⟩) 0
  change D _ = D _
  congr 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change (Trivialization.continuousLinearMapAt ℝ (trivializationAt E (TangentSpace I) u.1) u.1)
      (u.2.1 (killingFrameEndo g ξ u *ᵥ w)) - _ =
    (Trivialization.continuousLinearMapAt ℝ (trivializationAt E (TangentSpace I) u.1) u.1)
      ((g.leviCivitaConnection ξ u.1) (u.2.1 w)) - _
  congr 2
  exact (hφ_eq w).symm

/-- **Vertical Lie bracket vanishing (`[λ(Y), ξ^c] = 0`)**:
In local frame coordinates, every fundamental vertical vector field `λ(Y)` (`Y ∈ 𝔰𝔬(1, n)`)
commutes with the complete lift `ξ^c` of any differentiable vector field `ξ`. -/
theorem chartFrameBracket_fundamental_killingCompleteLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (Y : lorentzLieSubalgebra n) (ξ : ∀ x : M, TangentSpace I x)
    {q : FrameChartSpace n E}
    (hX : DifferentiableAt ℝ (chartKillingCoord x₀ ξ) q.1)
    (hL : DifferentiableAt ℝ (chartKillingEndo g x₀ ξ) q.1) :
    chartFrameBracket (chartFundamentalVec Y) (chartKillingCompleteLiftVec g x₀ ξ) q = 0 := by
  have hW1_eq : chartFundamentalVec Y = ⇑(chartFundamentalVecCLM (E := E) Y) := rfl
  have hW1_fderiv : fderiv ℝ (chartFundamentalVec Y) q = chartFundamentalVecCLM (E := E) Y := by
    rw [hW1_eq]
    exact (chartFundamentalVecCLM (E := E) Y).fderiv
  have hK_fst := hX.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hK_snd := (hL.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).clm_comp
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hW2 : fderiv ℝ (chartKillingCompleteLiftVec g x₀ ξ) q =
      (fderiv ℝ (chartKillingCoord x₀ ξ) q.1 ∘SL
          ContinuousLinearMap.fst ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E)).prod
        ((ContinuousLinearMap.compL ℝ (Fin (1 + n) → ℝ) E E)
            ((chartKillingEndo g x₀ ξ ∘ Prod.fst) q) ∘SL
            ContinuousLinearMap.snd ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E) +
          (ContinuousLinearMap.compL ℝ (Fin (1 + n) → ℝ) E E).flip q.2 ∘SL
            fderiv ℝ (chartKillingEndo g x₀ ξ) q.1 ∘SL
            ContinuousLinearMap.fst ℝ E ((Fin (1 + n) → ℝ) →L[ℝ] E)) :=
    (hK_fst.prodMk hK_snd).fderiv
  dsimp only [chartFrameBracket]
  rw [hW2, hW1_fderiv]
  refine Prod.ext ?_ ?_
  · simp [chartFundamentalVec, chartFundamentalVecCLM]
  · ext w
    simp [chartFundamentalVec, chartKillingCompleteLiftVec, chartFundamentalVecCLM,
      ContinuousLinearMap.comp_assoc]

/-- **Coordinate identification `L^ξ_z = D X^ξ(z)`**:
In the canonical chart `(extChartAt I x₀, trivializationAt E (TangentSpace I) x₀)`, the vertical
matrix `L^ξ_z(u) = e₀(∇_{e₀⁻¹ u} ξ) - Γ_z(X^ξ(z), u)` of the complete lift `ξ^c` equals the
Fréchet derivative `D X^ξ(z)` of the coordinate vector field `X^ξ` at every interior chart point. -/
theorem chartKillingEndo_eq_fderiv_chartKillingCoord
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (ξ : ∀ x : M, TangentSpace I x)
    {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hint : z ∈ interior (Set.range I))
    (hξ : MDiffAt (T% ξ) ((extChartAt I x₀).symm z)) :
    chartKillingEndo g x₀ ξ z = fderiv ℝ (chartKillingCoord x₀ ξ) z := by
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  set y := ψ₀.symm z
  have hy_src : y ∈ ψ₀.source := ψ₀.map_target hz
  have hy_base : y ∈ e₀.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I) (x := x₀) hz
  have htarget_nhds : ψ₀.target ∈ 𝓝 z := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz
  have hξ_coord : MDifferentiableAt I 𝓘(ℝ, E) (fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w)) y := by
    have hev : (fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w)) =ᶠ[𝓝 y]
        fun w ↦ (e₀ ⟨w, ξ w⟩).2 := by
      filter_upwards [extChartAt_source_mem_nhds' hy_src,
        e₀.open_baseSet.mem_nhds hy_base] with w hw_src hw_base
      dsimp only [chartKillingCoord]
      rw [ψ₀.left_inv hw_src, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hw_base]
    exact ((e₀.mdifferentiableAt_section_iff I ξ hy_base).mp hξ).congr_of_eventuallyEq hev
  have hξ_coord_sec : MDiffAt (T% fun w ↦ e₀.symm w (chartKillingCoord x₀ ξ (ψ₀ w))) y := by
    refine (e₀.mdifferentiableAt_section_iff I
      (fun w ↦ e₀.symm w (chartKillingCoord x₀ ξ (ψ₀ w))) hy_base).mpr ?_
    have hev2 : (fun w ↦ (e₀ ⟨w, e₀.symm w (chartKillingCoord x₀ ξ (ψ₀ w))⟩).2) =ᶠ[𝓝 y]
        fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w) := by
      filter_upwards [e₀.open_baseSet.mem_nhds hy_base] with w hw_base
      exact congrArg Prod.snd (e₀.apply_mk_symm hw_base _)
    exact hξ_coord.congr_of_eventuallyEq hev2
  have hξ_eq : ξ =ᶠ[𝓝 y] fun w ↦ e₀.symm w (chartKillingCoord x₀ ξ (ψ₀ w)) := by
    filter_upwards [extChartAt_source_mem_nhds' hy_src,
      e₀.open_baseSet.mem_nhds hy_base] with w hw_src hw_base
    dsimp only [chartKillingCoord]
    rw [ψ₀.left_inv hw_src, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hw_base]
    have h1 := (e₀.symmL_continuousLinearMapAt (R := ℝ) hw_base (ξ w)).symm
    rw [e₀.symmL_apply hw_base,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hw_base] at h1
    exact h1
  ext u_E
  have hcov_congr : g.leviCivitaConnection ξ y (e₀.symmL ℝ y u_E) =
      g.leviCivitaConnection (fun w ↦ e₀.symm w (chartKillingCoord x₀ ξ (ψ₀ w))) y
        (e₀.symmL ℝ y u_E) := by
    have hcov_eq := g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hξ hξ_coord_sec Filter.univ_mem hξ_eq
    exact congrArg (fun L ↦ L (e₀.symmL ℝ y u_E)) hcov_eq
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [chartKillingEndo_apply, hcov_congr, e₀.symmL_apply hy_base u_E,
    covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) hy_base hξ_coord u_E,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hy_base, e₀.apply_mk_symm hy_base]
  dsimp only [chartChristoffelMap]
  have hcomm : christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y
      (chartKillingCoord x₀ ξ z) u_E =
      christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y
      u_E (chartKillingCoord x₀ ξ z) :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hy_src _ _
  rw [ψ₀.right_inv hz, hcomm, add_sub_cancel_right]
  have hmvf : mvfderiv I (fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w)) y (e₀.symm y u_E) =
      fderiv ℝ (chartKillingCoord x₀ ξ) z u_E := by
    have hev_z : (fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w)) ∘ ψ₀.symm =ᶠ[𝓝 z]
        chartKillingCoord x₀ ξ := by
      filter_upwards [htarget_nhds] with z' hz'
      simp only [Function.comp_apply, ψ₀.right_inv hz']
    have hψ_symm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I ψ₀.symm z :=
      ((contMDiffOn_extChartAt_symm (n := 1) x₀ z hz).contMDiffAt
        htarget_nhds).mdifferentiableAt one_ne_zero
    have h_comp_mdiff :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
          ((fun w ↦ chartKillingCoord x₀ ξ (ψ₀ w)) ∘ ψ₀.symm) z :=
      hξ_coord.comp z hψ_symm_mdiff
    have h_coord_diff : DifferentiableAt ℝ (chartKillingCoord x₀ ξ) z :=
      (h_comp_mdiff.congr_of_eventuallyEq hev_z.symm).differentiableAt
    have hψ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) ψ₀ y :=
      ((contMDiffOn_extChartAt (I := I) (n := 1) (x := x₀) y
        (extChartAt_source I x₀ ▸ hy_src)).contMDiffAt
        (extChartAt_source I x₀ ▸ extChartAt_source_mem_nhds' hy_src)).mdifferentiableAt
        one_ne_zero
    have hmf_inv : mfderiv I 𝓘(ℝ, E) ψ₀ y (e₀.symm y u_E) = u_E := by
      have hid := TangentBundle.symmL_trivializationAt
        (𝕜 := ℝ) (E := E) (H := H) (M := M) (I := I) (x₀ := x₀)
        (extChartAt_source I x₀ ▸ hy_src)
      have hsymm : (trivializationAt E (TangentSpace I) x₀).symmL ℝ y u_E = e₀.symm y u_E :=
        e₀.symmL_apply hy_base u_E
      rw [← hsymm, hid]
      exact congrArg (fun L : E →L[ℝ] E ↦ L u_E)
        (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy_src)
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv I 𝓘(ℝ, E) (chartKillingCoord x₀ ξ ∘ ψ₀) y (e₀.symm y u_E) = _
    rw [mfderiv_comp y (by rw [ψ₀.right_inv hz]; exact h_coord_diff.mdifferentiableAt) hψ_mdiff,
      ContinuousLinearMap.comp_apply, hmf_inv, ψ₀.right_inv hz, mfderiv_eq_fderiv]
    rfl
  exact hmvf

/-- **Coordinate Killing equation
`D G(z)(X^ξ(z))(u, w) + G(z)(L^ξ_z u, w) + G(z)(u, L^ξ_z w) = 0`**:
In the canonical chart at `x₀`, a Killing vector field `ξ` of `(M, g)` satisfies the classical
Lie-derivative metric identity `𝓛_ξ g = 0` in coordinates. -/
theorem chartKilling_lieDeriv_chartMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x}
    (hξ_kill : g.IsKillingField g.leviCivitaConnection ξ)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hint : z ∈ interior (Set.range I))
    (u w : E) :
    fderiv ℝ (g.chartMetric x₀) z (chartKillingCoord x₀ ξ z) u w +
      g.chartMetric x₀ z (chartKillingEndo g x₀ ξ z u) w +
      g.chartMetric x₀ z u (chartKillingEndo g x₀ ξ z w) = 0 := by
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  set y := ψ₀.symm z
  have hy_src : y ∈ ψ₀.source := ψ₀.map_target hz
  have hy_base : y ∈ e₀.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I) (x := x₀) hz
  have hint_y : ψ₀ y ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz]
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hmc :=
    (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible).fderiv_chartMetric_apply
      (Module.finBasis ℝ E) hy_src hint_y (chartKillingCoord x₀ ξ z) u w
  rw [ψ₀.right_inv hz] at hmc
  have hΓ_symm : ∀ a b : E,
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y a b =
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y b a :=
    christoffelMap_comm ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hy_src
  rw [hΓ_symm u, hΓ_symm w] at hmc
  have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection ξ).mp hξ_kill
    y (e₀.symmL ℝ y u) (e₀.symmL ℝ y w)
  have hmetric_rel : ∀ a b : E,
      g.chartMetric x₀ z a b = g y (e₀.symmL ℝ y a) (e₀.symmL ℝ y b) := by
    intro a b
    have hr := g.chartMetric_extChartAt_apply hy_src a b
    rw [ψ₀.right_inv hz] at hr
    rw [e₀.symmL_apply hy_base a, e₀.symmL_apply hy_base b]
    exact hr
  have hL_rel : ∀ a : E,
      e₀.symmL ℝ y (chartKillingEndo g x₀ ξ z a +
        christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y
          (chartKillingCoord x₀ ξ z) a) =
        g.leviCivitaConnection ξ y (e₀.symmL ℝ y a) := by
    intro a
    rw [chartKillingEndo_apply]
    dsimp only [chartChristoffelMap]
    rw [sub_add_cancel, e₀.symmL_continuousLinearMapAt hy_base]
  rw [hmc, hmetric_rel, hmetric_rel, hmetric_rel, hmetric_rel]
  have h1 : g y (e₀.symmL ℝ y
        (christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y
          (chartKillingCoord x₀ ξ z) u))
        (e₀.symmL ℝ y w) +
      g y (e₀.symmL ℝ y (chartKillingEndo g x₀ ξ z u)) (e₀.symmL ℝ y w) =
      g y (g.leviCivitaConnection ξ y (e₀.symmL ℝ y u)) (e₀.symmL ℝ y w) := by
    rw [← add_apply, ← map_add, ← map_add, add_comm, hL_rel u]
  have h2 : g y (e₀.symmL ℝ y u)
        (e₀.symmL ℝ y
          (christoffelMap (Module.finBasis ℝ E)
            (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) y
            (chartKillingCoord x₀ ξ z) w)) +
      g y (e₀.symmL ℝ y u) (e₀.symmL ℝ y (chartKillingEndo g x₀ ξ z w)) =
      g y (e₀.symmL ℝ y u) (g.leviCivitaConnection ξ y (e₀.symmL ℝ y w)) := by
    rw [← map_add, ← map_add, add_comm, hL_rel w]
  linarith

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_chartKillingCoord
    {ξ : ∀ x : M, TangentSpace I x} (hξ_smooth : CMDiff ∞ (T% ξ))
    (x₀ : M) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt I x₀).target)
    (hint : z₀ ∈ interior (Set.range I)) :
    ContDiffAt ℝ ∞ (chartKillingCoord x₀ ξ) z₀ := by
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz₀
  have hψ_symm : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ₀.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀ z₀ hz₀).contMDiffAt htarget_nhds
  have hb₀ : ψ₀.symm z₀ ∈ e₀.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I) (x := x₀) hz₀
  have htriv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun z ↦ (e₀ ⟨ψ₀.symm z, ξ (ψ₀.symm z)⟩).2) z₀ :=
    ((e₀.contMDiffAt_section_iff hb₀).mp (hξ_smooth (ψ₀.symm z₀))).comp z₀ hψ_symm
  have hev : (fun z ↦ (e₀ ⟨ψ₀.symm z, ξ (ψ₀.symm z)⟩).2) =ᶠ[𝓝 z₀] chartKillingCoord x₀ ξ := by
    filter_upwards [htarget_nhds] with z hz'
    have hb : ψ₀.symm z ∈ e₀.baseSet :=
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I) (x := x₀) hz'
    dsimp only [chartKillingCoord]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hb]
  exact htriv.contDiffAt.congr_of_eventuallyEq hev.symm

theorem contDiffAt_chartKillingEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ξ : ∀ x : M, TangentSpace I x} (hξ_smooth : CMDiff ∞ (T% ξ))
    (x₀ : M) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt I x₀).target)
    (hint : z₀ ∈ interior (Set.range I)) :
    ContDiffAt ℝ ∞ (chartKillingEndo g x₀ ξ) z₀ := by
  set ψ₀ := extChartAt I x₀
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz₀
  have hU_nhds : ψ₀.target ∩ interior (Set.range I) ∈ 𝓝 z₀ :=
    Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hint)
  have hX_cd := contDiffAt_chartKillingCoord hξ_smooth x₀ hz₀ hint
  have hL_ev : chartKillingEndo g x₀ ξ =ᶠ[𝓝 z₀] fderiv ℝ (chartKillingCoord x₀ ξ) := by
    filter_upwards [hU_nhds] with z ⟨hz', hint'⟩
    exact chartKillingEndo_eq_fderiv_chartKillingCoord g x₀ ξ hz' hint'
      ((hξ_smooth (ψ₀.symm z)).mdifferentiableAt (by simp))
  exact (hX_cd.fderiv_right (m := ∞) le_rfl).congr_of_eventuallyEq hL_ev

theorem contDiffAt_chartChristoffelMap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt I x₀).target)
    (hint : z₀ ∈ interior (Set.range I)) :
    ContDiffAt ℝ 2 (chartChristoffelMap g x₀) z₀ := by
  set ψ₀ := extChartAt I x₀
  have htarget_nhds : ψ₀.target ∈ 𝓝 z₀ := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin_of_mem hz₀
  have hU_nhds : ψ₀.target ∩ interior (Set.range I) ∈ 𝓝 z₀ :=
    Filter.inter_mem htarget_nhds (isOpen_interior.mem_nhds hint)
  have hG_cd : ContDiffAt ℝ ∞ (g.chartMetric x₀) z₀ :=
    (g.contDiffOn_chartMetric x₀ z₀ hz₀).contDiffAt htarget_nhds
  have hsec_cd : ContDiffAt ℝ 2 (christoffelSecondKind (g.chartMetric x₀)) z₀ :=
    contDiffAt_christoffelSecondKind (m := ∞) (n := 2) hG_cd (by norm_num)
      (g.nondegenerate_chartMetric hz₀)
  have hflip_cd :
      ContDiffAt ℝ 2 (fun z ↦ (christoffelSecondKind (g.chartMetric x₀) z).flip) z₀ :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      (𝕜 := ℝ)).contDiffAt.comp z₀ hsec_cd
  have hev : (fun z ↦ (christoffelSecondKind (g.chartMetric x₀) z).flip) =ᶠ[𝓝 z₀]
      chartChristoffelMap g x₀ := by
    filter_upwards [hU_nhds] with z ⟨hz, hint_z⟩
    have hy : ψ₀.symm z ∈ ψ₀.source := ψ₀.map_target hz
    have hint_y : ψ₀ (ψ₀.symm z) ∈ interior (Set.range I) := by rwa [ψ₀.right_inv hz]
    ext v u
    dsimp only [chartChristoffelMap, ContinuousLinearMap.flip_apply]
    have hEq :=
      g.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
        (Module.finBasis ℝ E) hy hint_y v u
    rw [ψ₀.right_inv hz] at hEq
    exact hEq.symm
  exact hflip_cd.congr_of_eventuallyEq hev.symm

end FrameBundleSymmetries

end Papers.arxiv_2403_12270
