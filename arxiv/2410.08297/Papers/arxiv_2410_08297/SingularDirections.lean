module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_08297.Defs
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Avoidance of Singular Directions and Orthogonal Search Distribution

This module formalizes the distribution of projected Gaussian search directions, iterate-sample
independence, almost-sure non-vanishing of the directional cross-term away from right singular
vectors, affine geometry of eigenspace-hitting orthogonal directions (including the sharp
orthogonality dichotomy and explicit counterexample), almost-sure avoidance of right singular
vectors along the stochastic trajectory, and uniform spherical initialization diagnostics for
Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic
Calculation of Operator Norms Without Using Adjoints"* (`arXiv:2410.08297v3`), under standard
Lean axioms.

## Main Results

* `volume_submodule_eq_zero`, `stdGaussian_submodule_eq_zero`,
  `uniformSphereMeasure_submodule_eq_zero`: proper subspaces of a finite-dimensional real inner
  product space have zero Lebesgue, standard Gaussian, and uniform spherical measure.
* `map_orthogonalProjectionOnto_stdGaussian`, `map_orthSearchDir_stdGaussian`,
  `ae_norm_orthSearchDir_eq_one`: orthogonal projections of standard Gaussian vectors are standard
  Gaussian, and normalized orthogonal search directions are uniformly distributed on the unit
  sphere in `(ℝ ∙ v)ᗮ`.
* `indepFun_algV_y`: the $k$-th stochastic iterate `algV A v₀ y k` is independent of the $k$-th
  Gaussian sample `y k`.
* `stepA_ne_zero_ae_stdGaussian`, `algA_ne_zero_ae_of_not_isRightSingularVector`: away from right
  singular vectors, the directional cross-term `algA` is almost surely nonzero.
* `eigenspaceOrthDirections`, `dimension_directions_repaired`, `dimension_directions`,
  `dimension_directions_counterexample`, `dimension_directions_nonempty_witness`: affine-dimension
  classification for orthogonal directions translating `v` into an eigenspace of `gramOp A`,
  together with four-dimensional witnesses for both the empty and nonempty `(r - 1)`-dimensional
  branches.
* `not_isRightSingularVector_gaussUpdate_ae`, `not_isRightSingularVector_algV_succ_ae`,
  `no_sing_vectors_during_iteration`: under `NoHighMultSingularValue A`, iterates almost surely
  avoid all right singular vectors, maintain nonzero cross-terms `algA`, and yield a strictly
  increasing convergent sequence `‖A v^k‖`.
* `hasLaw_normalize_stdGaussian`, `ae_not_isRightSingularVector_of_hasLaw_uniformSphere`,
  `prob_algA_zero_eq_zero_ne_zero_iff`: standard normal normalization yields uniform spherical
  initialization, under which observing `a_0 = 0` with positive probability characterizes scalar
  Gram operators $A^* A = c I_d$.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology ENNReal Pointwise
open Filter MeasureTheory Module ProbabilityTheory Set

/-! ### Nullity of proper subspaces and orthogonal search distribution -/

section SubspaceNullity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Every proper linear subspace of a finite-dimensional real inner product space has Lebesgue
measure zero. -/
theorem volume_submodule_eq_zero {W : Submodule ℝ F} (hW : W ≠ ⊤) :
    (volume : Measure F) (W : Set F) = 0 :=
  Measure.addHaar_submodule volume W hW

/-- Every proper linear subspace of a finite-dimensional real inner product space has standard
Gaussian measure zero. -/
theorem stdGaussian_submodule_eq_zero {W : Submodule ℝ F} (hW : W ≠ ⊤) :
    stdGaussian F (W : Set F) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm F]
  exact withDensity_absolutelyContinuous volume _ (volume_submodule_eq_zero hW)

/-- Every proper linear subspace of a finite-dimensional real inner product space intersects the
unit sphere in a set of `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_submodule_eq_zero {W : Submodule ℝ F} (hW : W ≠ ⊤) :
    TauCeti.Probability.uniformSphereMeasure F
      {x : Metric.sphere (0 : F) 1 | (x : F) ∈ W} = 0 := by
  have : Nontrivial F := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hW (Subsingleton.elim W ⊤)
  set s : Set (Metric.sphere (0 : F) 1) := {x | (x : F) ∈ W}
  have hs : MeasurableSet s :=
    (W.isClosed_of_finiteDimensional.preimage continuous_subtype_val).measurableSet
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' s) ⊆ (W : Set F) := by
    rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
    exact W.smul_mem r hx
  have hcone : (volume : Measure F) (Ioo (0 : ℝ) 1 • ((↑) '' s)) = 0 :=
    measure_mono_null hsub (volume_submodule_eq_zero hW)
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply,
    Measure.toSphere_apply' (μ := (volume : Measure F)) hs, hcone, mul_zero, smul_eq_mul,
    mul_zero]

/-- Orthogonal projection of the standard Gaussian measure onto any submodule yields the standard
Gaussian measure on that submodule. -/
theorem map_orthogonalProjectionOnto_stdGaussian (K : Submodule ℝ F) :
    (stdGaussian F).map K.orthogonalProjectionOnto = stdGaussian K := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map K.orthogonalProjectionOnto.measurable.aemeasurable (by fun_prop),
    charFun_stdGaussian]
  have hinner : ∀ y : F, ⟪K.orthogonalProjectionOnto y, t⟫_ℝ = ⟪y, (t : F)⟫_ℝ := fun y ↦ by
    have h0 : ⟪y - K.starProjection y, (t : F)⟫_ℝ = 0 := K.starProjection_inner_eq_zero y t t.2
    have hsub : ⟪y - K.starProjection y, (t : F)⟫_ℝ =
        ⟪y, (t : F)⟫_ℝ - ⟪K.starProjection y, (t : F)⟫_ℝ :=
      inner_sub_left y (K.starProjection y) (t : F)
    change ⟪(K.orthogonalProjectionOnto y : F), (t : F)⟫_ℝ = ⟪y, (t : F)⟫_ℝ
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    linarith
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, Submodule.norm_coe]

end SubspaceNullity

section SearchDistribution

variable {d : ℕ}

/-- For a unit vector $v \in \mathbb{R}^d$, the orthogonal complement `(ℝ ∙ v)ᗮ` has dimension
`d - 1`. -/
theorem finrank_orthogonal_span_singleton {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
  omega

/-- For $d \ge 2$ and unit $v \in \mathbb{R}^d$, `(ℝ ∙ v)ᗮ` is nontrivial. -/
theorem nontrivial_orthogonal_span_singleton (hd : 2 ≤ d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) : Nontrivial (ℝ ∙ v)ᗮ := by
  refine Module.nontrivial_of_finrank_pos (R := ℝ) (M := (ℝ ∙ v)ᗮ) ?_
  rw [finrank_orthogonal_span_singleton hv]
  omega

private theorem ae_orthProjCompl_ne_zero (hd : 2 ≤ d) {v : EuclideanSpace ℝ (Fin d)} :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)), orthProjCompl v y ≠ 0 := by
  have hne_top : (ℝ ∙ v) ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    intro htop
    have hle : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
      have h1 := finrank_span_le_card (R := ℝ) ({v} : Set (EuclideanSpace ℝ (Fin d)))
      simpa using h1
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  have hnull : stdGaussian (EuclideanSpace ℝ (Fin d)) ((ℝ ∙ v : Submodule ℝ _) : Set _) = 0 :=
    stdGaussian_submodule_eq_zero hne_top
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_not, orthProjCompl_apply, sub_eq_zero] at hy
  rw [hy]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- For $d \ge 2$ and unit $v \in \mathbb{R}^d$, the normalized orthogonal search direction
`orthSearchDir v y` under $y \sim \mathcal{N}(0, I_d)$ has the law of the uniform sphere measure
on `(ℝ ∙ v)ᗮ` embedded into $\mathbb{R}^d$. -/
theorem map_orthSearchDir_stdGaussian (hd : 2 ≤ d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (orthSearchDir v) =
      (TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map
        (fun x : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 ↦
          ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (ℝ ∙ v)ᗮ := nontrivial_orthogonal_span_singleton hd hv
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : (ℝ ∙ v)ᗮ)) (r := (1 : ℝ))).mpr
    zero_le_one
  let e₀ : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 := ⟨e, he⟩
  let incl : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hincl : Measurable incl := continuous_subtype_val.comp continuous_subtype_val |>.measurable
  have hae : orthSearchDir v =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))]
      fun y ↦ incl (TauCeti.sphereDirection e₀ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto y)) := by
    filter_upwards [ae_orthProjCompl_ne_zero hd (v := v)] with y hy
    have hproj_val : ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto y : EuclideanSpace ℝ (Fin d)) =
        orthProjCompl v y := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, orthProjCompl_eq_starProjection hv]
    have hproj_ne : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto y ≠ 0 := by
      intro h0
      apply hy
      rw [← hproj_val, h0, ZeroMemClass.coe_zero]
    change orthSearchDir v y =
      ((TauCeti.sphereDirection e₀ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto y) : (ℝ ∙ v)ᗮ) :
        EuclideanSpace ℝ (Fin d))
    rw [TauCeti.coe_sphereDirection_of_ne_zero e₀ hproj_ne, NormedSpace.normalize,
      Submodule.coe_smul_of_tower, ← Submodule.norm_coe ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto y),
      hproj_val, orthSearchDir_apply]
  have hcomp : (fun y ↦ incl (TauCeti.sphereDirection e₀ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto y))) =
      incl ∘ (TauCeti.sphereDirection e₀ ∘ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto) := rfl
  rw [Measure.map_congr hae, hcomp, ← Measure.map_map hincl
    ((TauCeti.measurable_sphereDirection e₀).comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto.measurable),
    ← Measure.map_map (TauCeti.measurable_sphereDirection e₀)
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto.measurable,
    map_orthogonalProjectionOnto_stdGaussian,
    TauCeti.Probability.stdGaussian_map_sphereDirection e₀]

/-- For $d \ge 2$ and unit $v \in \mathbb{R}^d$, `orthSearchDir v y` almost surely has unit norm
under the standard Gaussian measure. -/
theorem ae_norm_orthSearchDir_eq_one (hd : 2 ≤ d) {v : EuclideanSpace ℝ (Fin d)} :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ‖orthSearchDir v y‖ = 1 := by
  filter_upwards [ae_orthProjCompl_ne_zero hd (v := v)] with y hy
  exact norm_orthSearchDir_of_ne_zero hy

end SearchDistribution

/-! ### Independence of stochastic iterates and fresh Gaussian samples -/

section IterateIndependence

private noncomputable def algVDet {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ k : ℕ, EuclideanSpace ℝ (Fin d) × (Fin k → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)
  | 0 => Prod.fst
  | k + 1 => fun p ↦
      gaussUpdate A (algVDet A k (p.1, fun i : Fin k ↦ p.2 i.castSucc)) (p.2 (Fin.last k))

private theorem measurable_algVDet {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ k : ℕ, Measurable (algVDet A k)
  | 0 => measurable_fst
  | k + 1 => by
      have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) ↦
            (p.1, fun i : Fin k ↦ p.2 i.castSucc)) :=
        measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
          (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd)
      have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) ↦ p.2 (Fin.last k)) :=
        (measurable_pi_apply (Fin.last k)).comp measurable_snd
      exact measurable_gaussUpdate A ((measurable_algVDet A k).comp hm1) hm2

private theorem algV_eq_algVDet {Ω : Type*} {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (ω : Ω), algV A v₀ y k ω = algVDet A k (v₀ ω, fun i : Fin k ↦ y i ω)
  | 0, _ => by rw [algV_zero]; rfl
  | k + 1, ω => by
      rw [algV_succ, algV_eq_algVDet A v₀ y k ω]
      rfl

private theorem indepFun_prodMk_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (h1 : U ⟂ᵢ[P] fun ω ↦ (V ω, W ω)) (h2 : V ⟂ᵢ[P] W) :
    (fun ω ↦ (U ω, V ω)) ⟂ᵢ[P] W := by
  have hUV : U ⟂ᵢ[P] V := h1.comp measurable_id measurable_fst
  have hmapUV : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
    hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  have hmapVW : P.map (fun ω ↦ (V ω, W ω)) = (P.map V).prod (P.map W) :=
    h2.map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable
  have hmapU_VW : P.map (fun ω ↦ (U ω, (V ω, W ω))) =
      (P.map U).prod ((P.map V).prod (P.map W)) := by
    rw [h1.map_prod_eq_prod_map_map hU.aemeasurable (hV.prodMk hW).aemeasurable, hmapVW]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable hW.aemeasurable]
  have hassoc : (((P.map U).prod (P.map V)).prod (P.map W)).map MeasurableEquiv.prodAssoc =
      (P.map U).prod ((P.map V).prod (P.map W)) :=
    Measure.prodAssoc_prod
  have hpush := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm) hmapU_VW
  rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (hU.prodMk (hV.prodMk hW)), ← hassoc,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable] at hpush
  have hsymm_comp : (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc :
      ((α × β) × γ) → ((α × β) × γ)) = id := funext fun x ↦ MeasurableEquiv.prodAssoc.left_inv x
  have hfn : (MeasurableEquiv.prodAssoc.symm ∘ fun ω ↦ (U ω, (V ω, W ω))) =
      fun ω ↦ ((U ω, V ω), W ω) := rfl
  rw [hsymm_comp, Measure.map_id, hfn] at hpush
  rw [hmapUV]
  exact hpush

/-- At step `k`, the stochastic iterate `algV A v₀ y k` is independent of the fresh random sample
`y k`. -/
theorem indepFun_algV_y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d m : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω) (k : ℕ) :
    algV A v₀ y k ⟂ᵢ[P] y k := by
  let V : Ω → Fin k → EuclideanSpace ℝ (Fin d) := fun ω i ↦ y i ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hy_meas i
  have h1 : v₀ ⟂ᵢ[P] fun ω ↦ (V ω, y k ω) := by
    have hproj : Measurable (fun f : ℕ → EuclideanSpace ℝ (Fin d) ↦
        (fun i : Fin k ↦ f i, f k)) :=
      (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply (i : ℕ)).prodMk
        (measurable_pi_apply k)
    exact hv₀_indep.comp measurable_id hproj
  have h2 : V ⟂ᵢ[P] y k := by
    have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
    have hfin := hy_indep.indepFun_finset (Finset.range k) {k} hdisj hy_meas
    have hl : Measurable (fun (g : Finset.range k → EuclideanSpace ℝ (Fin d)) (i : Fin k) ↦
        g ⟨i, Finset.mem_range.mpr i.isLt⟩) :=
      Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply _
    have hr : Measurable (fun g : ({k} : Finset ℕ) → EuclideanSpace ℝ (Fin d) ↦
        g ⟨k, Finset.mem_singleton_self k⟩) :=
      measurable_pi_apply _
    exact hfin.comp hl hr
  have hpair := indepFun_prodMk_of_indepFun_prod hv₀_meas hV_meas (hy_meas k) h1 h2
  have hcomp := hpair.comp (measurable_algVDet A k) measurable_id
  have heq : (algVDet A k ∘ fun ω ↦ (v₀ ω, V ω)) = algV A v₀ y k :=
    funext fun ω ↦ (algV_eq_algVDet A v₀ y k ω).symm
  simpa [heq] using hcomp

/-- Fubini transfer of fiberwise almost-sure properties along two independent random variables. -/
theorem ae_of_indepFun_hasLaw {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure β}
    [IsProbabilityMeasure ν] {X : Ω → α} {Y : Ω → β} {Q : α → β → Prop}
    (hX : Measurable X) (hY : Measurable Y) (hindep : X ⟂ᵢ[P] Y) (hY_law : HasLaw Y ν P)
    (hQ : MeasurableSet {p : α × β | Q p.1 p.2})
    (hfib : ∀ᵐ ω ∂P, ∀ᵐ b ∂ν, Q (X ω) b) :
    ∀ᵐ ω ∂P, Q (X ω) (Y ω) := by
  let bad : Set (α × β) := {p | ¬ Q p.1 p.2}
  have hbad : MeasurableSet bad := hQ.compl
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod ν := by
    rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY_law.map_eq]
  have hf_meas : Measurable (fun a : α ↦ ν (Prod.mk a ⁻¹' bad)) := by
    have h1 : Measurable (fun a : α ↦ ∫⁻ b : β, bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ν) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator hbad)
    have heq : (fun a : α ↦ ∫⁻ b : β, bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ν) =
        fun a : α ↦ ν (Prod.mk a ⁻¹' bad) := funext fun a ↦ by
      have ha_meas : MeasurableSet (Prod.mk a ⁻¹' bad) := hbad.preimage measurable_prodMk_left
      change ∫⁻ b : β, (Prod.mk a ⁻¹' bad).indicator (fun _ ↦ (1 : ℝ≥0∞)) b ∂ν =
        ν (Prod.mk a ⁻¹' bad)
      simp [ha_meas]
    exact heq ▸ h1
  rw [ae_iff]
  change P ((fun ω ↦ (X ω, Y ω)) ⁻¹' bad) = 0
  rw [← Measure.map_apply (hX.prodMk hY) hbad, hmap, Measure.prod_apply hbad,
    lintegral_map hf_meas hX]
  refine (lintegral_eq_zero_iff' (hf_meas.comp hX).aemeasurable).mpr ?_
  filter_upwards [hfib] with ω hω
  simpa [bad, ae_iff] using hω

end IterateIndependence

/-! ### Almost-sure non-vanishing of the directional cross-term -/

section NonVanishingStepA

variable {d m : ℕ}

/-- For a unit vector `v` that is not a right singular vector of `A`, the directional cross-term
`stepA A v (orthSearchDir v y)` is almost surely nonzero under the standard Gaussian measure. -/
theorem stepA_ne_zero_ae_stdGaussian
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hns : ¬ IsRightSingularVector A v) :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)), stepA A v (orthSearchDir v y) ≠ 0 := by
  have hd : 2 ≤ d := two_le_of_not_isRightSingularVector hv hns
  have hres_ne : eigenvectorResidual A v ≠ 0 :=
    mt (eigenvectorResidual_eq_zero_iff hv).mp hns
  let g : (ℝ ∙ v)ᗮ := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (gramOp A v)
  have hg_coe : (g : EuclideanSpace ℝ (Fin d)) = eigenvectorResidual A v := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, eigenvectorResidual_eq_starProjection hv]
  have hg_ne : g ≠ 0 := fun h0 ↦ hres_ne (by rw [← hg_coe, h0, ZeroMemClass.coe_zero])
  have hW_ne_top : (ℝ ∙ g)ᗮ ≠ (⊤ : Submodule ℝ (ℝ ∙ v)ᗮ) := by
    intro htop
    have hmem : g ∈ (ℝ ∙ g)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at hmem
    exact hg_ne hmem
  have hs_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | stepA A v z = 0} :=
    isClosed_eq (continuous_stepA A continuous_const continuous_id) continuous_const
      |>.measurableSet
  let incl : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hincl : Measurable incl := continuous_subtype_val.comp continuous_subtype_val |>.measurable
  rw [ae_iff]
  simp only [not_ne_iff]
  have hmeas_sd : Measurable (orthSearchDir v) :=
    measurable_orthSearchDir measurable_const measurable_id
  change stdGaussian (EuclideanSpace ℝ (Fin d))
    (orthSearchDir v ⁻¹' {z | stepA A v z = 0}) = 0
  rw [← Measure.map_apply hmeas_sd hs_meas, map_orthSearchDir_stdGaussian hd hv]
  change ((TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map incl)
    {z | stepA A v z = 0} = 0
  rw [Measure.map_apply hincl hs_meas]
  refine measure_mono_null (fun x hx ↦ ?_) (uniformSphereMeasure_submodule_eq_zero hW_ne_top)
  simp only [mem_preimage, Set.mem_ofPred_eq, stepA_eq_inner_gramOp] at hx ⊢
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hdiff : gramOp A v - (g : EuclideanSpace ℝ (Fin d)) ∈ (ℝ ∙ v)ᗮᗮ :=
    (ℝ ∙ v)ᗮ.sub_starProjection_mem_orthogonal (gramOp A v)
  have horth : ⟪gramOp A v - (g : EuclideanSpace ℝ (Fin d)), incl x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (ℝ ∙ v)ᗮ _).mp hdiff (x : (ℝ ∙ v)ᗮ) (x : (ℝ ∙ v)ᗮ).2
  have hinner : ⟪(x : (ℝ ∙ v)ᗮ), g⟫_ℝ = ⟪gramOp A v, incl x⟫_ℝ := by
    change ⟪incl x, (g : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪gramOp A v, incl x⟫_ℝ
    rw [real_inner_comm]
    rw [inner_sub_left] at horth
    linarith
  rw [hinner, hx]

/-- If the $k$-th iterate `algV A v₀ y k` is almost surely not a right singular vector of `A`,
then the directional cross-term `algA A v₀ y k` is almost surely nonzero. -/
theorem algA_ne_zero_ae_of_not_isRightSingularVector {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) {k : ℕ}
    (hns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y k ω)) :
    ∀ᵐ ω ∂P, algA A v₀ y k ω ≠ 0 := by
  have hnorm_k : ∀ᵐ ω ∂P, ‖algV A v₀ y k ω‖ = 1 := by
    filter_upwards [hv₀] with ω hω
    clear hns
    induction k with
    | zero => rw [algV_zero]; exact hω
    | succ j ih => rw [algV_succ]; exact norm_gaussUpdate ih (y j ω)
  have hmeasQ : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      stepA A p.1 (orthSearchDir p.1 p.2) ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage
      (measurable_stepA A measurable_fst (measurable_orthSearchDir measurable_fst measurable_snd))
  have hres : ∀ᵐ ω ∂P, stepA A (algV A v₀ y k ω)
      (orthSearchDir (algV A v₀ y k ω) (y k ω)) ≠ 0 := by
    refine ae_of_indepFun_hasLaw
      (Q := fun v₁ y₁ ↦ stepA A v₁ (orthSearchDir v₁ y₁) ≠ 0)
      (measurable_algV hv₀_meas hy_meas k) (hy_meas k)
      (indepFun_algV_y A hv₀_meas hy_meas hy_indep hv₀_indep k) (hy_law k) hmeasQ ?_
    filter_upwards [hnorm_k, hns] with ω hnorm hnot_sing
    exact stepA_ne_zero_ae_stdGaussian hnorm hnot_sing
  filter_upwards [hres] with ω hω
  rw [algA_apply, algX_apply]
  exact hω

end NonVanishingStepA

/-! ### Affine geometry of eigenspace-hitting orthogonal directions -/

section EigenspaceDirections

variable {d m : ℕ}

/-- Affine subspace of orthogonal offsets $x \in \{v\}^\perp$ translating $v$ into the
$\mu$-eigenspace of `gramOp A`. -/
noncomputable def eigenspaceOrthDirections
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' 0 (ℝ ∙ v)ᗮ ⊓
    AffineSubspace.mk' (-v) (Module.End.eigenspace (gramOp A).toLinearMap μ)

/-- Unfolds `eigenspaceOrthDirections` as the intersection of two affine subspaces. -/
theorem eigenspaceOrthDirections_def
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    eigenspaceOrthDirections A μ v =
      AffineSubspace.mk' 0 (ℝ ∙ v)ᗮ ⊓
        AffineSubspace.mk' (-v) (Module.End.eigenspace (gramOp A).toLinearMap μ) := by rfl

/-- Membership characterization for `eigenspaceOrthDirections A μ v`. -/
@[simp] theorem mem_eigenspaceOrthDirections_iff
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (μ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    x ∈ eigenspaceOrthDirections A μ v ↔
      ⟪x, v⟫_ℝ = 0 ∧ v + x ∈ Module.End.eigenspace (gramOp A).toLinearMap μ := by
  rw [eigenspaceOrthDirections_def, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk',
    AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, vsub_eq_sub, sub_neg_eq_add, add_comm x v,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

private theorem eigenspaceOrthDirections_dichotomy_aux
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (gramOp A).toLinearMap μ)
    (hr : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv0 : v ≠ 0) :
    let E := Module.End.eigenspace (gramOp A).toLinearMap μ
    let r := Module.finrank ℝ E
    (v ∈ Eᗮ → (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) = ∅) ∧
      (v ∉ Eᗮ → (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        Module.finrank ℝ (eigenspaceOrthDirections A μ v).direction = r - 1 ∧ 1 ≤ r) ∧
      Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) ≤
        (ℝ ∙ v)ᗮ ∧
      Module.finrank ℝ
        (Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d)))) ≤
          r := by
  set E := Module.End.eigenspace (gramOp A).toLinearMap μ
  set r := Module.finrank ℝ E
  have hr_pos : 1 ≤ r := Submodule.one_le_finrank_iff.mpr hμ
  have hempty : v ∈ Eᗮ →
      (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
    intro hv_orth
    ext x
    simp only [SetLike.mem_coe, mem_eigenspaceOrthDirections_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxv, hvxE⟩
    have horth : ⟪v + x, v⟫_ℝ = 0 := (E.mem_orthogonal v).mp hv_orth (v + x) hvxE
    rw [inner_add_left, hxv, add_zero, inner_self_eq_zero] at horth
    exact hv0 horth
  have hnonempty : v ∉ Eᗮ →
      (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        Module.finrank ℝ (eigenspaceOrthDirections A μ v).direction = r - 1 ∧ 1 ≤ r := by
    intro hv_not_orth
    let p : EuclideanSpace ℝ (Fin d) := E.starProjection v
    have hpE : p ∈ E := E.starProjection_apply_mem v
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hmem := E.sub_starProjection_mem_orthogonal v
      change v - p ∈ Eᗮ at hmem
      rw [hp0, sub_zero] at hmem
      exact hv_not_orth hmem
    have hpv : ⟪p, v⟫_ℝ = ‖p‖ ^ 2 := by
      have h0 : ⟪v - p, p⟫_ℝ = 0 := E.starProjection_inner_eq_zero v p hpE
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h0
      linarith
    let x₀ : EuclideanSpace ℝ (Fin d) := (‖v‖ ^ 2 / ‖p‖ ^ 2) • p - v
    have hx₀ : x₀ ∈ eigenspaceOrthDirections A μ v := by
      rw [mem_eigenspaceOrthDirections_iff]
      refine ⟨?_, ?_⟩
      · have hp_sq : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp_ne)
        rw [inner_sub_left, real_inner_smul_left, hpv, div_mul_cancel₀ _ hp_sq,
          real_inner_self_eq_norm_sq, sub_self]
      · rw [add_sub_cancel]
        exact E.smul_mem _ hpE
    have hdir : (eigenspaceOrthDirections A μ v).direction = (ℝ ∙ v)ᗮ ⊓ E := by
      rw [eigenspaceOrthDirections_def, AffineSubspace.direction_inf_of_mem_inf hx₀,
        AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    have hsup_top : (ℝ ∙ v)ᗮ ⊔ E = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro u hu
      rw [Submodule.mem_orthogonal] at hu
      have hu_span : u ∈ (ℝ ∙ v)ᗮᗮ := fun w hw ↦ hu w (Submodule.mem_sup_left hw)
      have hu_orth : u ∈ Eᗮ := fun w hw ↦ hu w (Submodule.mem_sup_right hw)
      rw [Submodule.orthogonal_orthogonal] at hu_span
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
      rw [Submodule.mem_bot]
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        exact hv_not_orth (by simpa [inv_smul_smul₀ hc] using (Eᗮ).smul_mem c⁻¹ hu_orth)
    have hfin_orth : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hsum
      omega
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ v)ᗮ E
    rw [hsup_top, finrank_top, finrank_euclideanSpace_fin, hfin_orth] at hgrass
    refine ⟨⟨x₀, hx₀⟩, ?_, hr_pos⟩
    rw [hdir]
    omega
  have hspan_le : Submodule.span ℝ
      (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) ≤ (ℝ ∙ v)ᗮ := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (mem_eigenspaceOrthDirections_iff A μ v x).mp hx |>.1
  have hspan_finrank : Module.finrank ℝ
      (Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d)))) ≤ r := by
    by_cases hv_orth : v ∈ Eᗮ
    · rw [hempty hv_orth, Submodule.span_empty, finrank_bot]
      exact Nat.zero_le r
    · obtain ⟨⟨x₀, hx₀⟩, hdir_dim, _⟩ := hnonempty hv_orth
      have hsub : Submodule.span ℝ
          (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) ≤
            (eigenspaceOrthDirections A μ v).direction ⊔ (ℝ ∙ x₀) := by
        rw [Submodule.span_le]
        intro x hx
        have hmem_dir : x - x₀ ∈ (eigenspaceOrthDirections A μ v).direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀
        have hx_eq : x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
        rw [hx_eq]
        exact Submodule.add_mem_sup hmem_dir (Submodule.mem_span_singleton_self x₀)
      have hgrass_sub :=
        Submodule.finrank_sup_add_finrank_inf_eq (eigenspaceOrthDirections A μ v).direction (ℝ ∙ x₀)
      have hspan1 : Module.finrank ℝ (ℝ ∙ x₀) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({x₀} : Set (EuclideanSpace ℝ (Fin d)))
      calc Module.finrank ℝ
            (Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))))
          ≤ Module.finrank ℝ
              ((eigenspaceOrthDirections A μ v).direction ⊔ (ℝ ∙ x₀) :
                Submodule ℝ (EuclideanSpace ℝ (Fin d))) := Submodule.finrank_mono hsub
        _ ≤ Module.finrank ℝ (eigenspaceOrthDirections A μ v).direction +
              Module.finrank ℝ (ℝ ∙ x₀) := by omega
        _ ≤ (r - 1) + 1 := by omega
        _ = r := by omega
  exact ⟨hempty, hnonempty, hspan_le, hspan_finrank⟩

/-- Sharp characterization of the affine set of orthogonal directions `x ∈ {v}⊥` with
`v + x ∈ eigenspace (gramOp A) (σ ^ 2)`: it is empty when `v` is orthogonal to the eigenspace, has
affine dimension `r - 1` otherwise, and in all cases spans a subspace of `(ℝ ∙ v)ᗮ` of dimension
at most `r`. -/
theorem dimension_directions_repaired
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (hμ : Module.End.HasEigenvalue (gramOp A).toLinearMap (σ ^ 2))
    (hr : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)) < d)
    {v : EuclideanSpace ℝ (Fin d)}
    (hvE : v ∉ Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)) :
    let E := Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)
    let r := Module.finrank ℝ E
    (v ∈ Eᗮ → (eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))) = ∅) ∧
      (v ∉ Eᗮ → (eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        Module.finrank ℝ (eigenspaceOrthDirections A (σ ^ 2) v).direction = r - 1 ∧ 1 ≤ r) ∧
      Submodule.span ℝ (eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))) ≤
        (ℝ ∙ v)ᗮ ∧
      Module.finrank ℝ
        (Submodule.span ℝ
          (eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d)))) ≤ r := by
  have hv0 : v ≠ 0 := fun h0 ↦ hvE (h0 ▸ Submodule.zero_mem _)
  exact eigenspaceOrthDirections_dichotomy_aux A hμ hr hv0

/-- Affine-dimension classification for `eigenspaceOrthDirections A (σ ^ 2) v`: for an eigenvalue
`σ ^ 2` of `gramOp A` with multiplicity `r < d` and a unit vector `v` outside the
`σ ^ 2`-eigenspace, the affine set `eigenspaceOrthDirections A (σ ^ 2) v` is either empty or
nonempty of affine dimension `r` or `r - 1`. -/
theorem dimension_directions
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (hμ : Module.End.HasEigenvalue (gramOp A).toLinearMap (σ ^ 2))
    (hr : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)) < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hvE : v ∉ Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)) :
    let E := Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)
    let r := Module.finrank ℝ E
    (eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))) = ∅ ∨
      ((eigenspaceOrthDirections A (σ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        (Module.finrank ℝ (eigenspaceOrthDirections A (σ ^ 2) v).direction = r ∨
          Module.finrank ℝ (eigenspaceOrthDirections A (σ ^ 2) v).direction = r - 1)) := by
  dsimp only
  by_cases hv_orth : v ∈ (Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2))ᗮ
  · refine Or.inl ?_
    ext x
    simp only [SetLike.mem_coe, mem_eigenspaceOrthDirections_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxv, hvxE⟩
    have horth : ⟪v + x, v⟫_ℝ = 0 :=
      ((Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)).mem_orthogonal v).mp hv_orth
        (v + x) hvxE
    rw [inner_add_left, hxv, add_zero, real_inner_self_eq_norm_sq, hv, one_pow] at horth
    exact one_ne_zero horth
  · obtain ⟨hne, hdim, _⟩ := (dimension_directions_repaired A σ hμ hr hvE).2.1 hv_orth
    exact Or.inr ⟨hne, Or.inr hdim⟩

private noncomputable def diagFourOp :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (fun i ↦ (![3, 3, 1, 0] i : ℝ) * x.ofLp i)
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp [mul_left_comm] }

private theorem diagFourOp_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (diagFourOp x).ofLp i = (![3, 3, 1, 0] i : ℝ) * x.ofLp i := rfl

private theorem gramOp_diagFourOp_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (gramOp diagFourOp x).ofLp i = ((![3, 3, 1, 0] i : ℝ) ^ 2) * x.ofLp i := by
  suffices h : gramOp diagFourOp x =
      WithLp.toLp 2 (fun j ↦ ((![3, 3, 1, 0] j : ℝ) ^ 2) * x.ofLp j) by
    exact congrFun (congrArg WithLp.ofLp h) i
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gramOp_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diagFourOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem finrank_eigenspace_diagFourOp_nine :
    Module.finrank ℝ (Module.End.eigenspace (gramOp diagFourOp).toLinearMap 9) = 2 := by
  let e : Module.End.eigenspace (gramOp diagFourOp).toLinearMap 9 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun u := fun j ↦ u.1.ofLp ⟨j.1, by omega⟩
      map_add' u w := rfl
      map_smul' c u := rfl
      invFun p := ⟨WithLp.toLp 2 ![p 0, p 1, 0, 0], by
        rw [Module.End.mem_eigenspace_iff]
        ext i
        change (gramOp diagFourOp _).ofLp i = 9 * _
        rw [gramOp_diagFourOp_apply]
        fin_cases i <;> norm_num⟩
      left_inv u := by
        have hu := Module.End.mem_eigenspace_iff.mp u.2
        have h2 : u.1.ofLp 2 = 0 := by
          have hc := congrFun (congrArg WithLp.ofLp hu) 2
          change (gramOp diagFourOp u.1).ofLp 2 = 9 * u.1.ofLp 2 at hc
          rw [gramOp_diagFourOp_apply] at hc
          norm_num at hc
          linarith
        have h3 : u.1.ofLp 3 = 0 := by
          have hc := congrFun (congrArg WithLp.ofLp hu) 3
          change (gramOp diagFourOp u.1).ofLp 3 = 9 * u.1.ofLp 3 at hc
          rw [gramOp_diagFourOp_apply] at hc
          norm_num at hc
          linarith
        ext i
        fin_cases i <;> simp [h2, h3]
      right_inv p := by ext j; fin_cases j <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private theorem noHighMultSingularValue_diagFourOp :
    NoHighMultSingularValue diagFourOp := by
  have hle1 : ∀ μ : ℝ, μ ≠ 9 →
      Module.finrank ℝ (Module.End.eigenspace (gramOp diagFourOp).toLinearMap μ) ≤ 1 := by
    intro μ hμ9
    by_cases hμ1 : μ = 1
    · subst hμ1
      let f : Module.End.eigenspace (gramOp diagFourOp).toLinearMap 1 →ₗ[ℝ] ℝ :=
        { toFun u := u.1.ofLp 2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      have hinj : Function.Injective f := fun u w h ↦ by
        have hu := Module.End.mem_eigenspace_iff.mp u.2
        have hw := Module.End.mem_eigenspace_iff.mp w.2
        ext i
        have hcu := congrFun (congrArg WithLp.ofLp hu) i
        have hcw := congrFun (congrArg WithLp.ofLp hw) i
        change (gramOp diagFourOp u.1).ofLp i = 1 * u.1.ofLp i at hcu
        change (gramOp diagFourOp w.1).ofLp i = 1 * w.1.ofLp i at hcw
        rw [gramOp_diagFourOp_apply] at hcu hcw
        fin_cases i
        · norm_num at hcu hcw; linarith
        · norm_num at hcu hcw; linarith
        · exact h
        · norm_num at hcu hcw; linarith
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    · let f : Module.End.eigenspace (gramOp diagFourOp).toLinearMap μ →ₗ[ℝ] ℝ :=
        { toFun u := u.1.ofLp 3, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      have hinj : Function.Injective f := fun u w h ↦ by
        have hu := Module.End.mem_eigenspace_iff.mp u.2
        have hw := Module.End.mem_eigenspace_iff.mp w.2
        ext i
        have hcu := congrFun (congrArg WithLp.ofLp hu) i
        have hcw := congrFun (congrArg WithLp.ofLp hw) i
        change (gramOp diagFourOp u.1).ofLp i = μ * u.1.ofLp i at hcu
        change (gramOp diagFourOp w.1).ofLp i = μ * w.1.ofLp i at hcw
        rw [gramOp_diagFourOp_apply] at hcu hcw
        fin_cases i <;> dsimp only at hcu hcw
        · norm_num at hcu hcw
          rcases hcu with rfl | hu0
          · exact absurd rfl hμ9
          · rcases hcw with rfl | hw0
            · exact absurd rfl hμ9
            · exact hu0.trans hw0.symm
        · norm_num at hcu hcw
          rcases hcu with rfl | hu0
          · exact absurd rfl hμ9
          · rcases hcw with rfl | hw0
            · exact absurd rfl hμ9
            · exact hu0.trans hw0.symm
        · norm_num at hcu hcw
          have hsub : (1 - μ) * (u.1.ofLp 2 - w.1.ofLp 2) = 0 := by linarith
          exact sub_eq_zero.mp
            ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hμ1)))
        · exact h
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
  rw [noHighMultSingularValue_def]
  intro μ _
  by_cases h9 : μ = 9
  · rw [h9, finrank_eigenspace_diagFourOp_nine]; omega
  · have hle := hle1 μ h9; omega

private theorem hasEigenvalue_diagFourOp_nine :
    Module.End.HasEigenvalue (gramOp diagFourOp).toLinearMap (3 ^ 2) := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.one_le_finrank_iff,
    show (3 : ℝ) ^ 2 = 9 by norm_num, finrank_eigenspace_diagFourOp_nine]
  omega

/-- Four-dimensional witness showing that in `arXiv:2410.08297v3`, the empty branch of
`lem:dimension-directions` (`dimension_directions`) genuinely occurs even when
`NoHighMultSingularValue A` holds, `‖v‖ = 1`, `¬ IsRightSingularVector A v`,
`v ∉ Module.End.eigenspace (gramOp A).toLinearMap (σ ^ 2)`, and `σ ^ 2` is an eigenvalue of
`gramOp A` of multiplicity strictly less than `d`. -/
theorem dimension_directions_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4)),
      NoHighMultSingularValue A ∧
      ‖v‖ = 1 ∧
      ¬ IsRightSingularVector A v ∧
      v ∉ Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2) ∧
      Module.End.HasEigenvalue (gramOp A).toLinearMap (3 ^ 2) ∧
      Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2)) = 2 ∧
      (eigenspaceOrthDirections A (3 ^ 2) v : Set (EuclideanSpace ℝ (Fin 4))) = ∅ := by
  let A := diagFourOp
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, (√2)⁻¹, (√2)⁻¹]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg v]
  have hv_not_sing : ¬ IsRightSingularVector A v := by
    rw [isRightSingularVector_def]
    rintro ⟨_, μ, hμ⟩
    have h2 := congrFun (congrArg WithLp.ofLp hμ) 2
    have h3 := congrFun (congrArg WithLp.ofLp hμ) 3
    simp only [PiLp.smul_apply, smul_eq_mul] at h2 h3
    rw [← gramOp_apply, gramOp_diagFourOp_apply] at h2 h3
    have hv2 : v.ofLp 2 = (√2 : ℝ)⁻¹ := rfl
    have hv3 : v.ofLp 3 = (√2 : ℝ)⁻¹ := rfl
    have hc2 : (![3, 3, 1, 0] 2 : ℝ) = 1 := by norm_num
    have hc3 : (![3, 3, 1, 0] 3 : ℝ) = 0 := by norm_num
    rw [hv2, hc2, one_pow, one_mul] at h2
    rw [hv3, hc3, sq, zero_mul, zero_mul] at h3
    have hsqrt_ne : (√2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hμ_eq : μ = 1 := mul_right_cancel₀ hsqrt_ne (h2.symm.trans (one_mul _).symm)
    rw [hμ_eq, one_mul] at h3
    exact hsqrt_ne h3.symm
  have h3sq : (3 : ℝ) ^ 2 = 9 := by norm_num
  have hv_not_eig : v ∉ Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2) := by
    intro hmem
    rw [Module.End.mem_eigenspace_iff] at hmem
    change gramOp A v = (3 ^ 2) • v at hmem
    rw [gramOp_apply] at hmem
    exact hv_not_sing ((isRightSingularVector_def A v).mpr ⟨hv_norm, 3 ^ 2, hmem⟩)
  have hv_orth : v ∈ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [h3sq, Module.End.mem_eigenspace_iff] at hu
    have h2 : u.ofLp 2 = 0 := by
      have hc := congrFun (congrArg WithLp.ofLp hu) 2
      change (gramOp diagFourOp u).ofLp 2 = 9 * u.ofLp 2 at hc
      rw [gramOp_diagFourOp_apply] at hc
      norm_num at hc; linarith
    have h3 : u.ofLp 3 = 0 := by
      have hc := congrFun (congrArg WithLp.ofLp hu) 3
      change (gramOp diagFourOp u).ofLp 3 = 9 * u.ofLp 3 at hc
      rw [gramOp_diagFourOp_apply] at hc
      norm_num at hc; linarith
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, dotProduct, Fin.sum_univ_four, h2, h3]
  have hfin_eq : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2)) = 2 := by
    rw [h3sq, finrank_eigenspace_diagFourOp_nine]
  have hempty : (eigenspaceOrthDirections A (3 ^ 2) v : Set (EuclideanSpace ℝ (Fin 4))) = ∅ :=
    (dimension_directions_repaired A 3 hasEigenvalue_diagFourOp_nine (by omega) hv_not_eig).1
      hv_orth
  exact ⟨A, v, noHighMultSingularValue_diagFourOp, hv_norm, hv_not_sing, hv_not_eig,
    hasEigenvalue_diagFourOp_nine, hfin_eq, hempty⟩

/-- Four-dimensional witness showing that the nonempty `(r - 1)`-dimensional branch of
`dimension_directions` and `dimension_directions_repaired` genuinely occurs, with `r = 2`,
`v ∉ Eᗮ`, and direction dimension `1`. -/
theorem dimension_directions_nonempty_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (v : EuclideanSpace ℝ (Fin 4)),
      NoHighMultSingularValue A ∧
      ‖v‖ = 1 ∧
      ¬ IsRightSingularVector A v ∧
      v ∉ Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2) ∧
      v ∉ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2))ᗮ ∧
      Module.End.HasEigenvalue (gramOp A).toLinearMap (3 ^ 2) ∧
      Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2)) = 2 ∧
      (eigenspaceOrthDirections A (3 ^ 2) v : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
      Module.finrank ℝ (eigenspaceOrthDirections A (3 ^ 2) v).direction = 1 := by
  let A := diagFourOp
  let v' : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(√2)⁻¹, 0, (√2)⁻¹, 0]
  have hv_norm : ‖v'‖ = 1 := by
    have hsq : ‖v'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v', Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg v']
  have hv_not_sing : ¬ IsRightSingularVector A v' := by
    rw [isRightSingularVector_def]
    rintro ⟨_, μ, hμ⟩
    have h0 := congrFun (congrArg WithLp.ofLp hμ) 0
    have h2 := congrFun (congrArg WithLp.ofLp hμ) 2
    simp only [PiLp.smul_apply, smul_eq_mul] at h0 h2
    rw [← gramOp_apply, gramOp_diagFourOp_apply] at h0 h2
    have hv0 : v'.ofLp 0 = (√2 : ℝ)⁻¹ := rfl
    have hv2 : v'.ofLp 2 = (√2 : ℝ)⁻¹ := rfl
    have hc0 : (![3, 3, 1, 0] 0 : ℝ) = 3 := by norm_num
    have hc2 : (![3, 3, 1, 0] 2 : ℝ) = 1 := by norm_num
    rw [hv0, hc0] at h0
    rw [hv2, hc2] at h2
    norm_num at h0 h2
    linarith
  have hv_not_eig : v' ∉ Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2) := by
    intro hmem
    rw [Module.End.mem_eigenspace_iff] at hmem
    change gramOp A v' = (3 ^ 2) • v' at hmem
    rw [gramOp_apply] at hmem
    exact hv_not_sing ((isRightSingularVector_def A v').mpr ⟨hv_norm, 3 ^ 2, hmem⟩)
  have hv_not_orth : v' ∉ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2))ᗮ := by
    intro horth
    let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    have he₀ : e₀ ∈ Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2) := by
      rw [Module.End.mem_eigenspace_iff]
      ext i
      change (gramOp diagFourOp e₀).ofLp i = (3 ^ 2) * e₀.ofLp i
      rw [gramOp_diagFourOp_apply]
      fin_cases i <;> norm_num [e₀]
    have hinner : ⟪e₀, v'⟫_ℝ = 0 := (Submodule.mem_orthogonal _ v').mp horth e₀ he₀
    have hinner_val : ⟪e₀, v'⟫_ℝ = (√2 : ℝ)⁻¹ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, v', dotProduct, Fin.sum_univ_four]
    rw [hinner_val] at hinner
    exact inv_ne_zero (by positivity) hinner
  have hfin_eq : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap (3 ^ 2)) = 2 := by
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num, finrank_eigenspace_diagFourOp_nine]
  obtain ⟨hne, hdir, _⟩ :=
    (dimension_directions_repaired A 3 hasEigenvalue_diagFourOp_nine (by omega) hv_not_eig).2.1
      hv_not_orth
  have hdir_eq : Module.finrank ℝ (eigenspaceOrthDirections A (3 ^ 2) v').direction = 1 := by
    rw [hdir, hfin_eq]
  exact ⟨A, v', noHighMultSingularValue_diagFourOp, hv_norm, hv_not_sing, hv_not_eig,
    hv_not_orth, hasEigenvalue_diagFourOp_nine, hfin_eq, hne, hdir_eq⟩

end EigenspaceDirections

/-! ### Avoidance of right singular vectors along the iteration -/

section TrajectoryAvoidance

variable {d m : ℕ}

private theorem finite_hasEigenvalue_gramOp
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    {μ : ℝ | Module.End.HasEigenvalue (gramOp A).toLinearMap μ}.Finite := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := (isSymmetric_gramOp A).eigenvectorBasis hn
  let ev := (isSymmetric_gramOp A).eigenvalues hn
  refine (Set.finite_range ev).subset fun μ hμ ↦ ?_
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hu_mem
  have hex : ∃ i : Fin d, ⟪b i, u⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    refine b.repr.injective ?_
    ext i
    simp [OrthonormalBasis.repr_apply_apply, hall i]
  obtain ⟨i, hi⟩ := hex
  have h1 : ⟪(gramOp A).toLinearMap (b i), u⟫_ℝ = ev i * ⟪b i, u⟫_ℝ := by
    have h := (isSymmetric_gramOp A).apply_eigenvectorBasis hn i
    change (gramOp A).toLinearMap (b i) = (ev i : ℝ) • b i at h
    rw [h, real_inner_smul_left]
  have h2 : ⟪b i, (gramOp A).toLinearMap u⟫_ℝ = μ * ⟪b i, u⟫_ℝ := by
    rw [hu_mem, real_inner_smul_right]
  have hsym : ⟪(gramOp A).toLinearMap (b i), u⟫_ℝ = ⟪b i, (gramOp A).toLinearMap u⟫_ℝ :=
    isSymmetric_gramOp A (b i) u
  have hmul : ev i * ⟪b i, u⟫_ℝ = μ * ⟪b i, u⟫_ℝ := h1.symm.trans (hsym.trans h2)
  exact ⟨i, mul_right_cancel₀ hi hmul⟩

private theorem measurableSet_isRightSingularVector
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    MeasurableSet {v : EuclideanSpace ℝ (Fin d) | IsRightSingularVector A v} := by
  have heq : {v : EuclideanSpace ℝ (Fin d) | IsRightSingularVector A v} =
      {v | ‖v‖ = 1} ∩ {v | eigenvectorResidual A v = 0} := by
    ext v
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.norm_eq_one, (eigenvectorResidual_eq_zero_iff h.norm_eq_one).mpr h⟩,
      fun ⟨hv, hr⟩ ↦ (eigenvectorResidual_eq_zero_iff hv).mp hr⟩
  rw [heq]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_eq (continuous_eigenvectorResidual A) continuous_const).measurableSet

private theorem not_isRightSingularVector_gaussUpdate_ae_aux
    (hd : 2 ≤ d) {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : NoHighMultSingularValue A) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hns : ¬ IsRightSingularVector A v) :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
      ¬ IsRightSingularVector A (gaussUpdate A v y) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  let incl : Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hincl : Measurable incl := continuous_subtype_val.comp continuous_subtype_val |>.measurable
  have hae_avoid : ∀ μ ∈ {μ : ℝ | Module.End.HasEigenvalue (gramOp A).toLinearMap μ},
      ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
        orthSearchDir v y ∉
          Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) := by
    intro μ hμ
    rw [noHighMultSingularValue_def] at hA
    have hlt_d1 : Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) + 1 < d :=
      hA μ hμ
    have hdich := eigenspaceOrthDirections_dichotomy_aux A hμ (by omega) hv0
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d)))
    let W' : Submodule ℝ (ℝ ∙ v)ᗮ := W.comap (ℝ ∙ v)ᗮ.subtype
    have hW'_ne_top : W' ≠ ⊤ := by
      intro htop
      have hsub_W : (ℝ ∙ v)ᗮ ≤ W := fun u hu ↦ by
        have hmem : (⟨u, hu⟩ : (ℝ ∙ v)ᗮ) ∈ W' := htop ▸ Submodule.mem_top
        exact hmem
      have h1 : Module.finrank ℝ (ℝ ∙ v)ᗮ ≤ Module.finrank ℝ W := Submodule.finrank_mono hsub_W
      have h2 : Module.finrank ℝ W ≤
          Module.finrank ℝ (Module.End.eigenspace (gramOp A).toLinearMap μ) := hdich.2.2.2
      have h3 : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := finrank_orthogonal_span_singleton hv
      omega
    have hW_meas : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin d))) :=
      W.isClosed_of_finiteDimensional.measurableSet
    rw [ae_iff]
    simp only [not_not]
    have hmeas_sd : Measurable (orthSearchDir v) :=
      measurable_orthSearchDir measurable_const measurable_id
    change stdGaussian (EuclideanSpace ℝ (Fin d)) (orthSearchDir v ⁻¹' (W : Set _)) = 0
    rw [← Measure.map_apply hmeas_sd hW_meas, map_orthSearchDir_stdGaussian hd hv]
    change ((TauCeti.Probability.uniformSphereMeasure (ℝ ∙ v)ᗮ).map incl) (W : Set _) = 0
    rw [Measure.map_apply hincl hW_meas]
    exact uniformSphereMeasure_submodule_eq_zero hW'_ne_top
  have hae_all : ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
      ∀ μ ∈ {μ : ℝ | Module.End.HasEigenvalue (gramOp A).toLinearMap μ},
        orthSearchDir v y ∉
          Submodule.span ℝ (eigenspaceOrthDirections A μ v : Set (EuclideanSpace ℝ (Fin d))) :=
    (finite_hasEigenvalue_gramOp A).eventually_all.mpr hae_avoid
  filter_upwards [hae_all] with y hy hsing
  let u := gaussUpdate A v y
  let x := orthSearchDir v y
  let τ := stepSize A v x
  have hμ : Module.End.HasEigenvalue (gramOp A).toLinearMap (‖A u‖ ^ 2) :=
    hsing.hasEigenvalue_norm_sq
  have hu_eig : u ∈ Module.End.eigenspace (gramOp A).toLinearMap (‖A u‖ ^ 2) := by
    rw [Module.End.mem_eigenspace_iff]
    change gramOp A u = (‖A u‖ ^ 2) • u
    rw [gramOp_apply]
    exact ((isRightSingularVector_iff A u).mp hsing).2
  have hv_tau_eig : v + τ • x ∈ Module.End.eigenspace (gramOp A).toLinearMap (‖A u‖ ^ 2) := by
    have hpos : (√(1 + τ ^ 2) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu_eq : u = (√(1 + τ ^ 2))⁻¹ • (v + τ • x) := by
      change gaussUpdate A v y = _
      rw [gaussUpdate_apply, stepUpdate_apply]
    have hsmul := (Module.End.eigenspace (gramOp A).toLinearMap (‖A u‖ ^ 2)).smul_mem
      (√(1 + τ ^ 2)) hu_eig
    have hv_tau_eq : √(1 + τ ^ 2) • u = v + τ • x := by
      rw [hu_eq, smul_inv_smul₀ hpos]
    rw [hv_tau_eq] at hsmul
    exact hsmul
  have htau_ne : τ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero, Module.End.mem_eigenspace_iff] at hv_tau_eig
    change gramOp A v = (‖A u‖ ^ 2) • v at hv_tau_eig
    rw [gramOp_apply] at hv_tau_eig
    exact hns ((isRightSingularVector_def A v).mpr ⟨hv, ‖A u‖ ^ 2, hv_tau_eig⟩)
  have hmem_aff : τ • x ∈ eigenspaceOrthDirections A (‖A u‖ ^ 2) v := by
    rw [mem_eigenspaceOrthDirections_iff]
    exact ⟨by rw [real_inner_smul_left, inner_orthSearchDir_right hv y, mul_zero], hv_tau_eig⟩
  have hx_span : x ∈ Submodule.span ℝ
      (eigenspaceOrthDirections A (‖A u‖ ^ 2) v : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [inv_smul_smul₀ htau_ne] using Submodule.smul_mem _ τ⁻¹ (Submodule.subset_span hmem_aff)
  exact hy (‖A u‖ ^ 2) hμ hx_span

/-- Under `NoHighMultSingularValue A`, if `v` is a unit vector that is not a right singular vector
of `A`, then `gaussUpdate A v y` is almost surely not a right singular vector under the standard
Gaussian measure. -/
theorem not_isRightSingularVector_gaussUpdate_ae
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : NoHighMultSingularValue A) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hns : ¬ IsRightSingularVector A v) :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
      ¬ IsRightSingularVector A (gaussUpdate A v y) :=
  not_isRightSingularVector_gaussUpdate_ae_aux
    (two_le_of_not_isRightSingularVector hv hns) hA hv hns

private theorem norm_apply_lt_stepUpdate
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v x : EuclideanSpace ℝ (Fin d)} (ha : stepA A v x ≠ 0) :
    ‖A v‖ < ‖A (stepUpdate A v x)‖ := by
  set a := stepA A v x
  set b := stepB A v x
  set τ := stepSize A v x
  have hden_pos : 0 < 1 + τ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + τ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hnorm_sq : ‖A (stepUpdate A v x)‖ ^ 2 =
      (‖A v‖ ^ 2 + 2 * τ * a + τ ^ 2 * ‖A x‖ ^ 2) / (1 + τ ^ 2) := by
    rw [stepUpdate_apply, map_smul, map_add, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsqrt_pos, mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, div_eq_inv_mul]
    congr 1
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have ha_def : a = ⟪A v, A x⟫_ℝ := stepA_apply A v x
    rw [← ha_def]
    ring
  have hsign_sq : Real.sign a ^ 2 = 1 := by
    rcases lt_trichotomy a 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · exact absurd h ha
    · simp [Real.sign_of_pos h]
  have hsign_mul : Real.sign a * a = |a| := by
    rcases lt_trichotomy a 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · exact absurd h ha
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  set rad := √(b ^ 2 / (4 * a ^ 2) + 1)
  have hrad_sq : rad ^ 2 = b ^ 2 / (4 * a ^ 2) + 1 := Real.sq_sqrt (by positivity)
  have htau_eq : τ = Real.sign a * (b / (2 * |a|) + rad) := stepSize_apply A v x
  have hquad : a * τ ^ 2 - b * τ - a = 0 := by
    have htau_a : a * τ = b / 2 + |a| * rad := by
      calc a * τ = (Real.sign a * a) * (b / (2 * |a|) + rad) := by rw [htau_eq]; ring
        _ = |a| * (b / (2 * |a|) + rad) := by rw [hsign_mul]
        _ = b / 2 + |a| * rad := by field_simp [habs_pos.ne']
    have hsq1 : (a * τ - b / 2) ^ 2 = a ^ 2 * rad ^ 2 := by
      have : a * τ - b / 2 = |a| * rad := by linarith
      rw [this, mul_pow, sq_abs]
    rw [hrad_sq] at hsq1
    have hsq2 : (a * τ - b / 2) ^ 2 = b ^ 2 / 4 + a ^ 2 := by
      calc (a * τ - b / 2) ^ 2 = a ^ 2 * (b ^ 2 / (4 * a ^ 2) + 1) := hsq1
        _ = b ^ 2 / 4 + a ^ 2 := by field_simp [ha]
    have hmul : a * (a * τ ^ 2 - b * τ - a) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha
  have hdiff : ‖A (stepUpdate A v x)‖ ^ 2 - ‖A v‖ ^ 2 = τ * a := by
    have hb_def : b = ‖A x‖ ^ 2 - ‖A v‖ ^ 2 := stepB_apply A v x
    rw [hnorm_sq, div_sub' hden_pos.ne']
    have hnum : ‖A v‖ ^ 2 + 2 * τ * a + τ ^ 2 * ‖A x‖ ^ 2 - (1 + τ ^ 2) * ‖A v‖ ^ 2 =
        τ * a * (1 + τ ^ 2) := by
      calc ‖A v‖ ^ 2 + 2 * τ * a + τ ^ 2 * ‖A x‖ ^ 2 - (1 + τ ^ 2) * ‖A v‖ ^ 2
          = 2 * τ * a + τ ^ 2 * b := by rw [hb_def]; ring
        _ = τ * a * (1 + τ ^ 2) - τ * (a * τ ^ 2 - b * τ - a) := by ring
        _ = τ * a * (1 + τ ^ 2) := by rw [hquad, mul_zero, sub_zero]
    rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
  have htau_a_pos : 0 < τ * a := by
    have hrad_gt : b ^ 2 / (4 * a ^ 2) < rad ^ 2 := by linarith
    have habs_rad : |b| / (2 * |a|) < rad := by
      have hlhs : (|b| / (2 * |a|)) ^ 2 = b ^ 2 / (4 * a ^ 2) := by
        rw [div_pow, sq_abs, mul_pow, sq_abs]; ring
      nlinarith [Real.sqrt_nonneg (b ^ 2 / (4 * a ^ 2) + 1),
        div_nonneg (abs_nonneg b) (mul_nonneg zero_le_two (abs_nonneg a))]
    have hsum_pos : 0 < b / (2 * |a|) + rad := by
      have hneg_le : -(|b| / (2 * |a|)) ≤ b / (2 * |a|) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_abs_le b) (by positivity)
      linarith
    calc 0 < |a| * (b / (2 * |a|) + rad) := mul_pos habs_pos hsum_pos
      _ = (Real.sign a * a) * (b / (2 * |a|) + rad) := by rw [hsign_mul]
      _ = τ * a := by rw [htau_eq]; ring
  have hsq_lt : ‖A v‖ ^ 2 < ‖A (stepUpdate A v x)‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (A v), norm_nonneg (A (stepUpdate A v x))]

/-- Under `2 < d` and `NoHighMultSingularValue A`, if `algV A v₀ y k` is almost surely not a
right singular vector of `A`, then `algV A v₀ y (k + 1)` is almost surely not a right singular
vector of `A`. -/
theorem not_isRightSingularVector_algV_succ_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 < d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) {k : ℕ}
    (hns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y k ω)) :
    ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y (k + 1) ω) := by
  have hnorm_k : ∀ᵐ ω ∂P, ‖algV A v₀ y k ω‖ = 1 := by
    filter_upwards [hv₀] with ω hω
    clear hns
    induction k with
    | zero => rw [algV_zero]; exact hω
    | succ j ih => rw [algV_succ]; exact norm_gaussUpdate ih (y j ω)
  have hmeasQ : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ¬ IsRightSingularVector A (gaussUpdate A p.1 p.2)} :=
    (measurableSet_isRightSingularVector A).compl.preimage
      (measurable_gaussUpdate A measurable_fst measurable_snd)
  have hsucc : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A
      (gaussUpdate A (algV A v₀ y k ω) (y k ω)) := by
    refine ae_of_indepFun_hasLaw
      (Q := fun v₁ y₁ ↦ ¬ IsRightSingularVector A (gaussUpdate A v₁ y₁))
      (measurable_algV hv₀_meas hy_meas k) (hy_meas k)
      (indepFun_algV_y A hv₀_meas hy_meas hy_indep hv₀_indep k) (hy_law k) hmeasQ ?_
    filter_upwards [hnorm_k, hns] with ω hnorm hnot_sing
    exact not_isRightSingularVector_gaussUpdate_ae_aux (by omega) hA hnorm hnot_sing
  filter_upwards [hsucc] with ω hω
  rw [algV_succ]
  exact hω

/-- Under `NoHighMultSingularValue A` and initial non-singularity almost surely, the stochastic
iterates `algV A v₀ y k` almost surely never hit a right singular vector, have nonzero `algA` at
every step, and produce a strictly increasing convergent sequence `‖A (algV A v₀ y k ω)‖`. -/
theorem no_sing_vectors_during_iteration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    (∀ᵐ ω ∂P, ∀ k : ℕ, ¬ IsRightSingularVector A (algV A v₀ y k ω) ∧ algA A v₀ y k ω ≠ 0) ∧
      (∀ᵐ ω ∂P, StrictMono (fun k ↦ ‖A (algV A v₀ y k ω)‖) ∧
        ∃ L : ℝ, Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖) atTop (𝓝 L)) := by
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have huniv : (Set.univ : Set Ω) = ∅ := by
      ext ω
      simp only [mem_univ, mem_empty_iff_false, iff_false]
      have h0 : v₀ ω = 0 := by
        ext i
        exact Fin.elim0 (hd_eq ▸ i)
      have h1 := hv₀ ω
      simp [h0] at h1
    have h01 : (0 : ℝ≥0∞) = 1 := by
      rw [← measure_empty (μ := P), ← huniv, measure_univ]
    exact zero_ne_one h01
  have hd2 : 2 < d := by
    have hd3 := hA.three_le_of_pos hd1
    omega
  have hns_each : ∀ k : ℕ, ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y k ω) := by
    intro k
    induction k with
    | zero =>
        filter_upwards [hv₀_ns] with ω hω
        rw [algV_zero]
        exact hω
    | succ k ih =>
        exact not_isRightSingularVector_algV_succ_ae hd2 A hA
          (Filter.Eventually.of_forall hv₀) hv₀_meas hy_meas hy_indep hv₀_indep hy_law ih
  have ha_each : ∀ k : ℕ, ∀ᵐ ω ∂P, algA A v₀ y k ω ≠ 0 := fun k ↦
    algA_ne_zero_ae_of_not_isRightSingularVector A (Filter.Eventually.of_forall hv₀)
      hv₀_meas hy_meas hy_indep hv₀_indep hy_law (hns_each k)
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ¬ IsRightSingularVector A (algV A v₀ y k ω) ∧ algA A v₀ y k ω ≠ 0 :=
    ae_all_iff.mpr fun k ↦ (hns_each k).and (ha_each k)
  refine ⟨hall, ?_⟩
  filter_upwards [hall] with ω hω
  have hmono : StrictMono (fun k ↦ ‖A (algV A v₀ y k ω)‖) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have ha_ne : algA A v₀ y k ω ≠ 0 := (hω k).2
    rw [algA_apply] at ha_ne
    rw [algV_succ_eq_stepUpdate]
    exact norm_apply_lt_stepUpdate ha_ne
  have hbdd : BddAbove (range fun k ↦ ‖A (algV A v₀ y k ω)‖) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ‖A (algV A v₀ y k ω)‖ ≤ ‖A‖ * ‖algV A v₀ y k ω‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [norm_algV hv₀ k ω, mul_one]
  exact ⟨hmono, ⨆ k, ‖A (algV A v₀ y k ω)‖, tendsto_atTop_ciSup hmono.monotone hbdd⟩

end TrajectoryAvoidance

/-! ### Uniform spherical initialization and detection of scalar Gram operators -/

section UniformInit

variable {d m : ℕ}

/-- In positive source dimension, `leadingSingularSpace A = ⊤` if and only if `gramOp A` is a
nonnegative scalar multiple of the identity operator. -/
theorem leadingSingularSpace_eq_top_iff (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    leadingSingularSpace A = ⊤ ↔
      ∃ c ≥ (0 : ℝ), gramOp A = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  constructor
  · intro htop
    refine ⟨‖A‖ ^ 2, sq_nonneg _, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv : v ∈ leadingSingularSpace A := htop ▸ Submodule.mem_top
    rw [mem_leadingSingularSpace_iff] at hv
    simpa [gramOp_apply] using hv
  · rintro ⟨c, _, hc⟩
    obtain ⟨v, hv1, hv_lead⟩ := exists_unit_mem_leadingSingularSpace hd A
    rw [mem_leadingSingularSpace_iff] at hv_lead
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; exact one_ne_zero)
    have hcv : c • v = (‖A‖ ^ 2) • v := by
      have h := congrArg (fun T ↦ T v) hc
      simpa [gramOp_apply, hv_lead] using h.symm
    have hc_eq : c = ‖A‖ ^ 2 := smul_left_injective ℝ hv_ne hcv
    rw [eq_top_iff]
    intro w _
    rw [mem_leadingSingularSpace_iff]
    have hw := congrArg (fun T ↦ T w) hc
    simpa [gramOp_apply, hc_eq] using hw

/-- Normalizing a standard normal vector $\hat{v} \sim \mathcal{N}(0, I_d)$ in dimension $d \ge 1$
produces a unit vector almost surely whose distribution is the uniform measure on the unit sphere
in $\mathbb{R}^d$. -/
theorem hasLaw_normalize_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 1 ≤ d)
    {vhat : Ω → EuclideanSpace ℝ (Fin d)}
    (hvhat : HasLaw vhat (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (fun ω ↦ (‖vhat ω‖)⁻¹ • vhat ω)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P ∧
      ∀ᵐ ω ∂P, ‖(‖vhat ω‖)⁻¹ • vhat ω‖ = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨e, he⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (1 : ℝ))).mpr
      zero_le_one
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨e, he⟩
  have hnull :
      stdGaussian (EuclideanSpace ℝ (Fin d)) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa using stdGaussian_submodule_eq_zero
      (bot_ne_top : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
  have hmeas0 : MeasurableSet ({0} : Set (EuclideanSpace ℝ (Fin d))) := measurableSet_singleton 0
  have hvhat_ne : ∀ᵐ ω ∂P, vhat ω ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change P (vhat ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d)))) = 0
    rw [← Measure.map_apply_of_aemeasurable hvhat.aemeasurable hmeas0, hvhat.map_eq]
    exact hnull
  have hae_eq : (fun ω ↦ (‖vhat ω‖)⁻¹ • vhat ω) =ᵐ[P]
      fun ω ↦ (TauCeti.sphereDirection e₀ (vhat ω) : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [hvhat_ne] with ω hω
    rw [TauCeti.coe_sphereDirection_of_ne_zero e₀ hω, NormedSpace.normalize]
  have hsphere : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (vhat ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P :=
    hvhat.sphereDirection_stdGaussian e₀
  have hval : HasLaw (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        EuclideanSpace ℝ (Fin d))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    ⟨continuous_subtype_val.measurable.aemeasurable, rfl⟩
  have hnorm : ∀ᵐ ω ∂P, ‖(‖vhat ω‖)⁻¹ • vhat ω‖ = 1 := by
    filter_upwards [hvhat_ne] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hω)]
  exact ⟨(hval.comp hsphere).congr hae_eq, hnorm⟩

/-- When `2 ≤ d` and `leadingSingularSpace A ≠ ⊤`, a vector `v₀` uniformly distributed on the unit
sphere in $\mathbb{R}^d$ is almost surely not a right singular vector of `A`. -/
theorem ae_not_isRightSingularVector_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hne : leadingSingularSpace A ≠ ⊤) {v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω) := by
  have hd1 : 1 ≤ d := by omega
  have hae_sphere : ∀ μ ∈ {μ : ℝ | Module.End.HasEigenvalue (gramOp A).toLinearMap μ},
      ∀ᵐ x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
        x.1 ∉ Module.End.eigenspace (gramOp A).toLinearMap μ := by
    intro μ _
    have heig_ne_top : Module.End.eigenspace (gramOp A).toLinearMap μ ≠ ⊤ := by
      intro htop
      apply hne
      rw [leadingSingularSpace_eq_top_iff hd1 A]
      have hnonneg : 0 ≤ μ := by
        obtain ⟨v, hv1, _⟩ := exists_unit_mem_leadingSingularSpace hd1 A
        have hv_eig : v ∈ Module.End.eigenspace (gramOp A).toLinearMap μ := htop ▸ Submodule.mem_top
        rw [Module.End.mem_eigenspace_iff] at hv_eig
        have hinner : ⟪v, (gramOp A).toLinearMap v⟫_ℝ = μ := by
          rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]
        change ⟪v, gramOp A v⟫_ℝ = μ at hinner
        rw [inner_gramOp_self] at hinner
        linarith [sq_nonneg ‖A v‖]
      refine ⟨μ, hnonneg, ContinuousLinearMap.ext fun w ↦ ?_⟩
      have hw : w ∈ Module.End.eigenspace (gramOp A).toLinearMap μ := htop ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hw
      simpa using hw
    rw [ae_iff]
    simp only [not_not]
    exact uniformSphereMeasure_submodule_eq_zero heig_ne_top
  have hae_all : ∀ᵐ x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      ∀ μ ∈ {μ : ℝ | Module.End.HasEigenvalue (gramOp A).toLinearMap μ},
        x.1 ∉ Module.End.eigenspace (gramOp A).toLinearMap μ :=
    (finite_hasEigenvalue_gramOp A).eventually_all.mpr hae_sphere
  have hae_not_sing_sphere :
      ∀ᵐ x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
        ¬ IsRightSingularVector A x.1 := by
    filter_upwards [hae_all] with x hx hsing
    have hsing' := ((isRightSingularVector_iff A x.1).mp hsing).2
    rw [← gramOp_apply] at hsing'
    exact hx (‖A x.1‖ ^ 2) hsing.hasEigenvalue_norm_sq (Module.End.mem_eigenspace_iff.mpr hsing')
  have hmeas_sing := measurableSet_isRightSingularVector A
  rw [ae_iff]
  simp only [not_not]
  change P (v₀ ⁻¹' {v | IsRightSingularVector A v}) = 0
  rw [← Measure.map_apply_of_aemeasurable hv₀_law.aemeasurable hmeas_sing, hv₀_law.map_eq,
    Measure.map_apply continuous_subtype_val.measurable hmeas_sing]
  simpa [ae_iff] using hae_not_sing_sphere

/-- Under uniform spherical initialization independent of the Gaussian sequence `y` in dimension
$d \ge 2$, the initial cross-term `algA A v₀ y 0` vanishes with nonzero probability if and only if
`gramOp A = c • id` for some $c \ge 0$. -/
theorem prob_algA_zero_eq_zero_ne_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    P {ω | algA A v₀ y 0 ω = 0} ≠ 0 ↔
      ∃ c ≥ (0 : ℝ), gramOp A = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hd1 : 1 ≤ d := by omega
  have hv₀_norm : ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1 := by
    have hmeas_s : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet.compl
    rw [ae_iff]
    change P (v₀ ⁻¹' {v | ‖v‖ ≠ 1}) = 0
    rw [← Measure.map_apply hv₀_meas hmeas_s, hv₀_law.map_eq,
      Measure.map_apply continuous_subtype_val.measurable hmeas_s]
    have hempty : (Subtype.val ⁻¹' {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ∅ := by
      ext x
      simp
    rw [hempty, measure_empty]
  constructor
  · intro hprob
    rw [← leadingSingularSpace_eq_top_iff hd1 A]
    by_contra hne
    have hns := ae_not_isRightSingularVector_of_hasLaw_uniformSphere hd hne hv₀_law
    have hns0 : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (algV A v₀ y 0 ω) := by
      filter_upwards [hns] with ω hω
      rw [algV_zero]
      exact hω
    have ha_ne := algA_ne_zero_ae_of_not_isRightSingularVector A hv₀_norm hv₀_meas hy_meas
      hy_indep hv₀_indep hy_law (k := 0) hns0
    rw [ae_iff] at ha_ne
    simp only [not_ne_iff] at ha_ne
    exact hprob ha_ne
  · rintro ⟨c, _, hc⟩
    have hae_zero : ∀ᵐ ω ∂P, algA A v₀ y 0 ω = 0 := by
      filter_upwards [hv₀_norm] with ω hω
      rw [algA_apply, algV_zero, algX_apply, algV_zero, stepA_eq_inner_gramOp, hc,
        smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        inner_orthSearchDir_left hω (y 0 ω), mul_zero]
    have hprob1 : P {ω | algA A v₀ y 0 ω = 0} = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (ae_eq_univ.mpr hae_zero)
    rw [hprob1]
    exact one_ne_zero

/-- For a nonzero operator `A` in dimension $d \ge 2$ under uniform spherical initialization,
`algA A v₀ y 0 = 0` occurs with nonzero probability if and only if `gramOp A = c • id` for some
strictly positive scalar $c > 0$. -/
theorem prob_algA_zero_eq_zero_ne_zero_iff_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : A ≠ 0)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    P {ω | algA A v₀ y 0 ω = 0} ≠ 0 ↔
      ∃ c > (0 : ℝ), gramOp A = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [prob_algA_zero_eq_zero_ne_zero_iff hd A hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_law]
  refine ⟨?_, fun ⟨c, hc, heq⟩ ↦ ⟨c, hc.le, heq⟩⟩
  rintro ⟨c, hc_nonneg, hc_eq⟩
  refine ⟨c, lt_of_le_of_ne hc_nonneg fun hc0 ↦ hA ?_, hc_eq⟩
  rw [← hc0] at hc_eq
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h0 : ‖A v‖ ^ 2 = 0 := by
    rw [← inner_gramOp_self A v, hc_eq, smul_apply, ContinuousLinearMap.id_apply, zero_smul ℝ v,
      inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

end UniformInit

end Papers.arxiv_2410_08297
end
