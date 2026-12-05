module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci, Glen
   Wheeler, Valentina-Mira Wheeler, "A simple but effective bushfire model: analysis and
   real-time simulations", arXiv:2402.15753 (v1), https://arxiv.org/abs/2402.15753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Level-Set Geometry and Tangential/Temporal Derivatives of the Fire Front

Formalization of the differential-geometric identities in Section 3 of Serena Dipierro,
Enrico Valdinoci, Glen Wheeler, and Valentina-Mira Wheeler, *A simple but effective bushfire
model: analysis and real-time simulations* (`arXiv:2402.15753v1`), relating the graphical mean
curvature of a level set `{u = Θ₀}` at a critical point of its height parameterization `γ`, the
tangential and normal second derivatives of `u`, the Laplacian decomposition (3.3), and
the temporal level-set transport relation.

## Main declarations
- `Papers.arxiv_2402_15753.partialCoord`, `Papers.arxiv_2402_15753.secondPartialCoord`,
  `Papers.arxiv_2402_15753.laplacian_succ_eq_sum_add_last`: coordinate partial derivatives
  and splitting of the Euclidean Laplacian into tangential and normal parts.
- `Papers.arxiv_2402_15753.graphMeanCurvature_eq_laplacian_of_gradient_eq_zero`: equality of
  `TauCeti.graphMeanCurvature` (and the divergence of `∇γ / √(1 + ‖∇γ‖²)`) with `Δ γ` at a
  critical point `∇ γ(x') = 0`.
- `Papers.arxiv_2402_15753.embedSpace`,
  `Papers.arxiv_2402_15753.first_tangential_deriv_eq_zero`,
  `Papers.arxiv_2402_15753.second_tangential_deriv_eq_zero`: first- and second-order tangential
  differentiation along `u(x', g(x')) = Θ₀`.
- `Papers.arxiv_2402_15753.laplacian_sub_secondNormal_add_norm_grad_mul_meanCurvature`:
  Laplacian–mean-curvature identity `Δ u(0) - ∂²_{x_n} u(0) + ‖∇ u(0)‖ H(0) = 0` (Equation (3.3)).
- `Papers.arxiv_2402_15753.norm_gradient_mul_partialT_add_partialT_eq_zero`: the temporal
  level-set relation `‖∇ u(0,0)‖ ∂_t γ(0,0) + ∂_t u(0,0) = 0`.

## Source correspondence
- `paper1b.tex` (`arXiv:2402.15753v1`, Section 3):
  - Equation (3.2) and mean curvature display: `graphMeanCurvature_eq_div_form`,
    `graphMeanCurvature_eq_laplacian_of_gradient_eq_zero`.
  - First and second tangential derivatives of `u(x', γ(x',t), t) = Θ₀`:
    `first_tangential_deriv_eq_zero`, `gradient_eq_single_last`, `norm_gradient_eq_partial_last`,
    `secondNormalDeriv_eq_secondPartial_last`, `second_tangential_deriv_eq_zero`.
  - Equation (3.3): `laplacian_sub_secondNormal_add_norm_grad_mul_meanCurvature`.
  - Temporal differentiation display: `norm_gradient_mul_partialT_add_partialT_eq_zero`.
-/

public section

open InnerProductSpace Laplacian
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2402_15753

/-! ### Coordinate partial derivatives and Laplacian splitting -/

section CoordinateCalculus

variable {d m : ℕ}

/-- First coordinate partial derivative `∂_{x_i} f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def partialCoord
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Unfolding identity for `partialCoord`. -/
theorem partialCoord_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Second coordinate partial derivative `∂²_{x_i x_j} f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def secondPartialCoord
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Unfolding identity for `secondPartialCoord`. -/
theorem secondPartialCoord_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    secondPartialCoord f i j x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Symmetry of mixed second partial derivatives `∂²_{x_i x_j} f(x) = ∂²_{x_j x_i} f(x)` for
`C²` functions. -/
theorem secondPartialCoord_comm
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    secondPartialCoord f i j x = secondPartialCoord f j i x := by
  rw [secondPartialCoord_def, secondPartialCoord_def]
  exact hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The `i`-th coordinate of `∇ f(x)` equals `partialCoord f i x`. -/
theorem gradient_apply_eq_partialCoord
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∇ f x) i = partialCoord f i x := by
  rw [TauCeti.gradient_euclidean_apply, partialCoord_def]

/-- `∇ f(x) = 0` if and only if all coordinate partial derivatives vanish at `x`. -/
theorem gradient_eq_zero_iff_partialCoord
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ f x = 0 ↔ ∀ i : Fin d, partialCoord f i x = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [← gradient_apply_eq_partialCoord, h, PiLp.zero_apply]
  · ext i
    rw [gradient_apply_eq_partialCoord, h i, PiLp.zero_apply]

/-- The Euclidean Laplacian `Δ f(x)` equals `∑ i, secondPartialCoord f i i x`. -/
theorem laplacian_eq_sum_secondPartialCoord
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = ∑ i : Fin d, secondPartialCoord f i i x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, secondPartialCoord_def]
  simp

/-- Decomposition of `Δ f(x)` on `ℝ^{m+1}` into the sum of the first `m` tangential second
derivatives and the normal second derivative `∂²_{x_{m+1}} f(x)`. -/
theorem laplacian_succ_eq_sum_add_last
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ f x = (∑ k : Fin m, secondPartialCoord f k.castSucc k.castSucc x) +
      secondPartialCoord f (Fin.last m) (Fin.last m) x := by
  rw [laplacian_eq_sum_secondPartialCoord, Fin.sum_univ_castSucc]

end CoordinateCalculus

/-! ### Graphical mean curvature at a critical point -/

section CriticalMeanCurvature

variable {m : ℕ}

/-- Divergence form of `TauCeti.graphMeanCurvature` for a `C²` height function `g : ℝ^m → ℝ`. -/
theorem graphMeanCurvature_eq_div_form
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {x' : EuclideanSpace ℝ (Fin m)}
    (hg : ContDiffAt ℝ 2 g x') :
    TauCeti.graphMeanCurvature g x' =
      ∑ i : Fin m,
        fderiv ℝ (fun y ↦ (∇ g y) i / TauCeti.graphAreaElement g y) x'
          (EuclideanSpace.single i 1) :=
  TauCeti.graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hg

/-- At a critical point `∇ g(x') = 0` of a `C²` height function `g : ℝ^m → ℝ`, the graphical
mean curvature `TauCeti.graphMeanCurvature g x'` equals the tangential Laplacian `Δ g x'`. -/
theorem graphMeanCurvature_eq_laplacian_of_gradient_eq_zero
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {x' : EuclideanSpace ℝ (Fin m)}
    (hg : ContDiffAt ℝ 2 g x') (hgrad : ∇ g x' = 0) :
    TauCeti.graphMeanCurvature g x' = Δ g x' := by
  rw [TauCeti.graphMeanCurvature_eq_sum hg, laplacian_eq_sum_secondPartialCoord]
  have harea : TauCeti.graphAreaElement g x' = 1 := by
    rw [TauCeti.graphAreaElement_apply, hgrad, norm_zero]
    simp
  rw [harea, inv_one, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      (∑ j : Fin m, TauCeti.invGraphMetricMatrix (∇ g x') i j *
        fderiv ℝ (fderiv ℝ g) x' (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * secondPartialCoord g i j x' := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.invGraphMetricMatrix_apply, hgrad, PiLp.zero_apply, PiLp.zero_apply,
      secondPartialCoord_def]
    ring
  rw [hinner]
  simp

end CriticalMeanCurvature

/-! ### Spatial graph embedding and tangential level-set differentiation -/

section SpatialLevelSet

variable {m : ℕ}

/-- Embed `(x', z) ∈ ℝ^m × ℝ` into `ℝ^{m+1}` as `(x'_1, ..., x'_m, z)`. -/
@[expose] noncomputable def embedSpace
    (x' : EuclideanSpace ℝ (Fin m)) (z : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc x'.ofLp z)

/-- Unfolding identity for `embedSpace`. -/
theorem embedSpace_def
    (x' : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    embedSpace x' z = WithLp.toLp 2 (Fin.snoc x'.ofLp z) := rfl

@[simp]
theorem embedSpace_castSucc (x' : EuclideanSpace ℝ (Fin m)) (z : ℝ) (i : Fin m) :
    embedSpace x' z i.castSucc = x' i := by
  simp [embedSpace_def]

@[simp]
theorem embedSpace_last (x' : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    embedSpace x' z (Fin.last m) = z := by
  simp [embedSpace_def]

@[simp]
theorem embedSpace_zero_zero :
    embedSpace (0 : EuclideanSpace ℝ (Fin m)) 0 = 0 := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp

private noncomputable def spatialBaseCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

private theorem spatialBaseCLM_castSucc (x' : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    spatialBaseCLM m x' i.castSucc = x' i := by
  simp [spatialBaseCLM, Pi.single_apply, Fin.castSucc_inj]

private theorem spatialBaseCLM_last (x' : EuclideanSpace ℝ (Fin m)) :
    spatialBaseCLM m x' (Fin.last m) = 0 := by
  simp [spatialBaseCLM, Fin.castSucc_ne_last]

private theorem embedSpace_eq_add (x' : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    embedSpace x' z = spatialBaseCLM m x' + z • EuclideanSpace.single (Fin.last m) (1 : ℝ) := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [spatialBaseCLM_last]
  · simp [spatialBaseCLM_castSucc, Fin.castSucc_ne_last]

private theorem hasFDerivAt_embedSpace_comp
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {x' : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g x') :
    HasFDerivAt (fun y' ↦ embedSpace y' (g y'))
      (spatialBaseCLM m + (fderiv ℝ g x').smulRight (EuclideanSpace.single (Fin.last m) (1 : ℝ)))
      x' := by
  rw [funext fun y' ↦ embedSpace_eq_add y' (g y')]
  exact (spatialBaseCLM m).hasFDerivAt.add
    (hg.hasFDerivAt.smul_const (EuclideanSpace.single (Fin.last m) (1 : ℝ)))

private theorem fderiv_embedSpace_comp_single
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {x' : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g x') (j : Fin m) :
    fderiv ℝ (fun y' ↦ embedSpace y' (g y')) x' (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.castSucc (1 : ℝ) +
        partialCoord g j x' • EuclideanSpace.single (Fin.last m) (1 : ℝ) := by
  rw [(hasFDerivAt_embedSpace_comp hg).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, partialCoord_def]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [spatialBaseCLM_last, Fin.castSucc_ne_last]
  · simp [spatialBaseCLM_castSucc, Fin.castSucc_inj]

/-- Chain-rule formula for the `j`-th tangential partial derivative of
`x' ↦ f (embedSpace x' (g x'))`:
`∂_{x_j} (f(x', g(x'))) = ∂_{x_j} f(x', g(x')) + ∂_{x_n} f(x', g(x')) * ∂_{x_j} g(x')`. -/
theorem partialCoord_comp_embedSpace
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {x' : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f (embedSpace x' (g x')))
    (hg : DifferentiableAt ℝ g x') (j : Fin m) :
    partialCoord (fun y' ↦ f (embedSpace y' (g y'))) j x' =
      partialCoord f j.castSucc (embedSpace x' (g x')) +
        partialCoord f (Fin.last m) (embedSpace x' (g x')) * partialCoord g j x' := by
  rw [partialCoord_def]
  have hcomp :
      fderiv ℝ (fun y' ↦ f (embedSpace y' (g y'))) x' =
        (fderiv ℝ f (embedSpace x' (g x'))).comp
          (fderiv ℝ (fun y' ↦ embedSpace y' (g y')) x') :=
    fderiv_comp x' hf (hasFDerivAt_embedSpace_comp hg).differentiableAt
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_embedSpace_comp_single hg j,
    map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **First-order tangential level-set identity**: if `u₀(x', g(x')) = Θ₀` near `0`, `g(0) = 0`,
and `∇ g(0) = 0`, then `∂_{x_j} u₀(0) = 0` for every tangential coordinate `j : Fin m`. -/
theorem first_tangential_deriv_eq_zero
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ 0)
    (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (j : Fin m) :
    partialCoord u₀ j.castSucc 0 = 0 := by
  have hemb0 : embedSpace (0 : EuclideanSpace ℝ (Fin m)) (g 0) = 0 := by
    rw [hg0, embedSpace_zero_zero]
  have hu₀' : DifferentiableAt ℝ u₀ (embedSpace 0 (g 0)) := by rwa [hemb0]
  have hcomp0 : partialCoord (fun y' ↦ u₀ (embedSpace y' (g y'))) j 0 = 0 := by
    rw [partialCoord_def, hlevel.fderiv_eq, fderiv_const_apply, zero_apply]
  have hgj : partialCoord g j 0 = 0 :=
    (gradient_eq_zero_iff_partialCoord g 0).mp hgrad_g j
  rw [partialCoord_comp_embedSpace hu₀' hg j, hemb0, hgj, mul_zero, add_zero] at hcomp0
  exact hcomp0

/-- Under the level-set parameterization hypotheses at `0`, the gradient `∇ u₀(0)` points purely
along the last coordinate direction `e_n = EuclideanSpace.single (Fin.last m) 1`. -/
theorem gradient_eq_single_last
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ 0)
    (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀) :
    ∇ u₀ 0 = partialCoord u₀ (Fin.last m) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ) := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [gradient_apply_eq_partialCoord]
  · rw [gradient_apply_eq_partialCoord,
      first_tangential_deriv_eq_zero hu₀ hg hg0 hgrad_g hlevel j]
    simp [Fin.castSucc_ne_last j]

/-- When `0 ≤ ∂_{x_n} u₀(0)`, the Euclidean norm `‖∇ u₀(0)‖` equals `∂_{x_n} u₀(0)`. -/
theorem norm_gradient_eq_partial_last
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ 0)
    (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 ≤ partialCoord u₀ (Fin.last m) 0) :
    ‖∇ u₀ 0‖ = partialCoord u₀ (Fin.last m) 0 := by
  have hnorm_e : ‖(EuclideanSpace.single (Fin.last m) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
    simp
  rw [gradient_eq_single_last hu₀ hg hg0 hgrad_g hlevel, norm_smul, hnorm_e, mul_one,
    Real.norm_of_nonneg hpos]

/-- When `0 < ∂_{x_n} u₀(0)` (so the burning region `{u₀ > Θ₀}` corresponds locally to
`{x_n > g(x')}`), the exterior unit normal `ν = - (‖∇ u₀(0)‖⁻¹ • ∇ u₀(0))` equals `-e_n`, and the
second normal derivative `D²u₀(0)(ν, ν)` equals `∂²_{x_n} u₀(0)`. -/
theorem secondNormalDeriv_eq_secondPartial_last
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ 0)
    (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 < partialCoord u₀ (Fin.last m) 0) :
    let ν := -((‖∇ u₀ 0‖)⁻¹ • ∇ u₀ 0)
    fderiv ℝ (fderiv ℝ u₀) 0 ν ν = secondPartialCoord u₀ (Fin.last m) (Fin.last m) 0 := by
  intro ν
  have hν : ν = -EuclideanSpace.single (Fin.last m) (1 : ℝ) := by
    dsimp [ν]
    rw [norm_gradient_eq_partial_last hu₀ hg hg0 hgrad_g hlevel hpos.le,
      gradient_eq_single_last hu₀ hg hg0 hgrad_g hlevel, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hν, secondPartialCoord_def]
  simp

/-- **Second-order tangential level-set identity**: for `C²` `u₀` and `g` with `u₀(x', g(x')) = Θ₀`
near `0`, `g(0) = 0`, and `∇ g(0) = 0`,
`∂²_{x_j x_k} u₀(0) + ∂_{x_n} u₀(0) * ∂²_{x_j x_k} g(0) = 0` for all `j, k : Fin m`. -/
theorem second_tangential_deriv_eq_zero
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : ContDiffAt ℝ 2 u₀ 0)
    (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (j k : Fin m) :
    secondPartialCoord u₀ j.castSucc k.castSucc 0 +
      partialCoord u₀ (Fin.last m) 0 * secondPartialCoord g j k 0 = 0 := by
  have hemb0 : embedSpace (0 : EuclideanSpace ℝ (Fin m)) (g 0) = 0 := by
    rw [hg0, embedSpace_zero_zero]
  have hg_diff : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hgrad_g_coord : ∀ i : Fin m, partialCoord g i 0 = 0 :=
    (gradient_eq_zero_iff_partialCoord g 0).mp hgrad_g
  have hgk : partialCoord g k 0 = 0 := hgrad_g_coord k
  have hgj : partialCoord g j 0 = 0 := hgrad_g_coord j
  let Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y' ↦ embedSpace y' (g y')
  have hΦ0 : Φ 0 = 0 := hemb0
  have hΦ_fd : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 :=
    (hasFDerivAt_embedSpace_comp hg_diff).differentiableAt.hasFDerivAt
  have hΦ_single_k : fderiv ℝ Φ 0 (EuclideanSpace.single k 1) =
      EuclideanSpace.single k.castSucc (1 : ℝ) := by
    rw [fderiv_embedSpace_comp_single hg_diff k, hgk, zero_smul, add_zero]
  have hg_ev_c2 : ∀ᶠ y' in nhds 0, ContDiffAt ℝ 2 g y' := hg.eventually (by simp)
  have hu₀_ev_c2 : ∀ᶠ z in nhds 0, ContDiffAt ℝ 2 u₀ z := hu₀.eventually (by simp)
  have hu₀_emb_ev : ∀ᶠ y' in nhds 0, ContDiffAt ℝ 2 u₀ (Φ y') := by
    rw [← hΦ0] at hu₀_ev_c2
    exact hΦ_fd.continuousAt.eventually hu₀_ev_c2
  have hfirst_ev :
      (fun y' ↦
        partialCoord u₀ j.castSucc (Φ y') +
          partialCoord u₀ (Fin.last m) (Φ y') * partialCoord g j y') =ᶠ[nhds 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg_ev_c2, hu₀_emb_ev, hlevel.eventuallyEq_nhds] with y' hgy' hu₀y' hlevy'
    have h1 := partialCoord_comp_embedSpace
      (hu₀y'.differentiableAt (by norm_num)) (hgy'.differentiableAt (by norm_num)) j
    have h2 : partialCoord (fun z' ↦ u₀ (Φ z')) j y' = 0 := by
      rw [partialCoord_def, hlevy'.fderiv_eq, fderiv_const_apply, zero_apply]
    linarith
  have hd_u₀_dir (v : EuclideanSpace ℝ (Fin (m + 1))) :
      HasFDerivAt (fun y' ↦ fderiv ℝ u₀ (Φ y') v)
        (((fderiv ℝ (fderiv ℝ u₀) 0).flip v).comp (fderiv ℝ Φ 0)) 0 := by
    have h1 : HasFDerivAt (fun z ↦ fderiv ℝ u₀ z v)
        ((fderiv ℝ (fderiv ℝ u₀) 0).flip v) (Φ 0) := by
      rw [hΦ0]
      exact hu₀.hasFDerivAt_fderiv_apply le_rfl v
    exact h1.comp 0 hΦ_fd
  have hd_gj :
      HasFDerivAt (fun y' ↦ partialCoord g j y')
        ((fderiv ℝ (fderiv ℝ g) 0).flip (EuclideanSpace.single j 1)) 0 :=
    hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hd_sum :=
    (hd_u₀_dir (EuclideanSpace.single j.castSucc 1)).fun_add
      ((hd_u₀_dir (EuclideanSpace.single (Fin.last m) 1)).fun_mul hd_gj)
  have hsum_fderiv_zero :
      fderiv ℝ (fun y' ↦
        partialCoord u₀ j.castSucc (Φ y') +
          partialCoord u₀ (Fin.last m) (Φ y') * partialCoord g j y') 0 = 0 := by
    rw [hfirst_ev.fderiv_eq, fderiv_const_apply]
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single k 1)) (hd_sum.fderiv.symm.trans hsum_fderiv_zero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, smul_eq_mul, zero_apply, hΦ_single_k, hΦ0, ← partialCoord_def, hgj, zero_mul,
    add_zero] at hval
  change secondPartialCoord u₀ k.castSucc j.castSucc 0 +
    partialCoord u₀ (Fin.last m) 0 * secondPartialCoord g k j 0 = 0 at hval
  rw [secondPartialCoord_comm hu₀ k.castSucc j.castSucc,
    secondPartialCoord_comm hg k j] at hval
  exact hval

/-- **Laplacian–mean-curvature decomposition**: at a critical point of the local level-set graph,
`Δ u₀(0) - ∂²_{x_n} u₀(0) + ‖∇ u₀(0)‖ * TauCeti.graphMeanCurvature g 0 = 0`. -/
theorem laplacian_sub_secondNormal_add_norm_grad_mul_meanCurvature
    {u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Θ₀ : ℝ}
    (hu₀ : ContDiffAt ℝ 2 u₀ 0)
    (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0)
    (hgrad_g : ∇ g 0 = 0)
    (hlevel : (fun y' ↦ u₀ (embedSpace y' (g y'))) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 ≤ partialCoord u₀ (Fin.last m) 0) :
    Δ u₀ 0 - secondPartialCoord u₀ (Fin.last m) (Fin.last m) 0 +
      ‖∇ u₀ 0‖ * TauCeti.graphMeanCurvature g 0 = 0 := by
  have hu₀_diff : DifferentiableAt ℝ u₀ 0 := hu₀.differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hsum :
      (∑ k : Fin m, secondPartialCoord u₀ k.castSucc k.castSucc 0) +
        partialCoord u₀ (Fin.last m) 0 * Δ g 0 = 0 := by
    rw [laplacian_eq_sum_secondPartialCoord, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦
      second_tangential_deriv_eq_zero hu₀ hg hg0 hgrad_g hlevel k k
  have hlap :
      (∑ k : Fin m, secondPartialCoord u₀ k.castSucc k.castSucc 0) =
        Δ u₀ 0 - secondPartialCoord u₀ (Fin.last m) (Fin.last m) 0 := by
    linarith [laplacian_succ_eq_sum_add_last u₀ 0]
  rw [hlap] at hsum
  rw [graphMeanCurvature_eq_laplacian_of_gradient_eq_zero hg hgrad_g,
    norm_gradient_eq_partial_last hu₀_diff hg_diff hg0 hgrad_g hlevel hpos]
  exact hsum

end SpatialLevelSet

/-! ### Temporal level-set differentiation -/

section TemporalLevelSet

variable {m : ℕ}

/-- **Temporal level-set transport identity**: if `(x, t) ↦ u x t` is differentiable at `(0, 0)`,
`t ↦ γ 0 t` is differentiable at `0` with `γ 0 0 = 0`, `u(0, γ(0, t), t) = Θ₀` near `t = 0`,
and `∇ (u(·, 0))(0)` points in the `+e_n` direction (`0 ≤ ∂_{x_n} u(0, 0)` with
`∇_{x'} γ(0, 0) = 0`), then `‖∇ (u(·, 0))(0)‖ * ∂_t γ(0, 0) + ∂_t u(0, 0) = 0`. -/
theorem norm_gradient_mul_partialT_add_partialT_eq_zero
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → ℝ}
    {γ : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {Θ₀ : ℝ}
    (hu_st : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ u p.1 p.2) (0, 0))
    (hγ_x : DifferentiableAt ℝ (fun y' ↦ γ y' 0) 0)
    (hγ_t : DifferentiableAt ℝ (fun t ↦ γ 0 t) 0)
    (hγ0 : γ 0 0 = 0)
    (hgrad_γ : ∇ (fun y' ↦ γ y' 0) 0 = 0)
    (hlevel_x : (fun y' ↦ u (embedSpace y' (γ y' 0)) 0) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hlevel_t : (fun t ↦ u (embedSpace 0 (γ 0 t)) t) =ᶠ[nhds 0] fun _ ↦ Θ₀)
    (hpos : 0 ≤ partialCoord (fun x ↦ u x 0) (Fin.last m) 0) :
    ‖∇ (fun x ↦ u x 0) 0‖ * deriv (fun t ↦ γ 0 t) 0 + deriv (fun t ↦ u 0 t) 0 = 0 := by
  let U : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → ℝ := fun p ↦ u p.1 p.2
  let ψ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) × ℝ :=
    fun t ↦ (embedSpace (0 : EuclideanSpace ℝ (Fin m)) (γ 0 t), t)
  have hψ0 : ψ 0 = (0, 0) := by
    simp [ψ, hγ0]
  have hu₀_fd :
      HasFDerivAt (fun x ↦ u x 0)
        ((fderiv ℝ U (0, 0)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ)) 0 := by
    have hinl : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (x, (0 : ℝ)))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ) 0 :=
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).hasFDerivAt
    exact HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (m + 1))) hu_st.hasFDerivAt hinl
  have hu₀_diff : DifferentiableAt ℝ (fun x ↦ u x 0) 0 := hu₀_fd.differentiableAt
  have hcurve_deriv :
      HasDerivAt ψ
        (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t ↦ embedSpace (0 : EuclideanSpace ℝ (Fin m)) (γ 0 t))
        (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ)) 0 := by
      have heq : (fun t ↦ embedSpace (0 : EuclideanSpace ℝ (Fin m)) (γ 0 t)) =
          fun t ↦ γ 0 t • EuclideanSpace.single (Fin.last m) (1 : ℝ) := by
        ext t
        rw [embedSpace_eq_add, map_zero, zero_add]
      rw [heq]
      exact hγ_t.hasDerivAt.smul_const (EuclideanSpace.single (Fin.last m) (1 : ℝ))
    exact h1.prodMk (hasDerivAt_id (0 : ℝ))
  have hcomp_deriv :
      HasDerivAt (fun t ↦ u (embedSpace 0 (γ 0 t)) t)
        (fderiv ℝ U (0, 0)
          (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (1 : ℝ))) 0 := by
    have hu_at : HasFDerivAt U (fderiv ℝ U (0, 0)) (ψ 0) := by
      rw [hψ0]
      exact hu_st.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hu_at hcurve_deriv
  have hcomp_zero : deriv (fun t ↦ u (embedSpace 0 (γ 0 t)) t) 0 = 0 := by
    rw [hlevel_t.deriv_eq, deriv_const]
  have hsplit :
      fderiv ℝ U (0, 0)
        (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (1 : ℝ)) =
      deriv (fun t ↦ γ 0 t) 0 * partialCoord (fun x ↦ u x 0) (Fin.last m) 0 +
        deriv (fun t ↦ u 0 t) 0 := by
    have hvec :
        (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (1 : ℝ)) =
        (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (0 : ℝ)) +
          ((0 : EuclideanSpace ℝ (Fin (m + 1))), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add]
    have hx_part :
        fderiv ℝ U (0, 0)
          (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (0 : ℝ)) =
        deriv (fun t ↦ γ 0 t) 0 * partialCoord (fun x ↦ u x 0) (Fin.last m) 0 := by
      have h_inl :
          (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ), (0 : ℝ)) =
          ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
            (deriv (fun t ↦ γ 0 t) 0 • EuclideanSpace.single (Fin.last m) (1 : ℝ)) := rfl
      rw [h_inl, ← ContinuousLinearMap.comp_apply, ← hu₀_fd.fderiv, map_smul, smul_eq_mul,
        partialCoord_def]
    have ht_part :
        fderiv ℝ U (0, 0) ((0 : EuclideanSpace ℝ (Fin (m + 1))), (1 : ℝ)) =
        deriv (fun t ↦ u 0 t) 0 := by
      have hfd_t :
          HasDerivAt (fun t ↦ u 0 t)
            (fderiv ℝ U (0, 0) ((0 : EuclideanSpace ℝ (Fin (m + 1))), (1 : ℝ))) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hu_st.hasFDerivAt
          ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin (m + 1)))).prodMk
            (hasDerivAt_id (0 : ℝ)))
      exact hfd_t.deriv.symm
    rw [hx_part, ht_part]
  rw [norm_gradient_eq_partial_last hu₀_diff hγ_x hγ0 hgrad_γ hlevel_x hpos]
  linarith [hcomp_deriv.deriv.symm.trans hcomp_zero, hsplit]

end TemporalLevelSet

end Papers.arxiv_2402_15753
