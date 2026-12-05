module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2407_11228.Defs
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Linearized Elliptic Step Operator $S_1$, Rellich--Kondrachov Compactness, and $L^\infty$ Bound

Formalizes the linearized regularized elliptic step operator $S_1$, coordinate-free
Rellich--Kondrachov compactness of `W^{1,2}(\Omega) \hookrightarrow L^2(\Omega)` on bounded
Lipschitz domains, and the Stampacchia truncation `L^\infty(\Omega)` bound on the entropy variable
for the volume-filling cell invasion model of Crossley, Pietschmann, and Schmidtchen
(`arXiv:2407.11228`), under standard Lean axioms.

## Main declarations

* Coordinate-free Rellich--Kondrachov compactness:
  `Papers.«arxiv-2407.11228».isCompactOperator_w1p_valueL_of_isLipschitzDomain`.
* Linearized elliptic step operator $S_1$:
  `Papers.«arxiv-2407.11228».operatorS1H1`, `Papers.«arxiv-2407.11228».operatorS1`,
  `Papers.«arxiv-2407.11228».operatorS1_def`, `Papers.«arxiv-2407.11228».operatorS1_apply`,
  `Papers.«arxiv-2407.11228».operatorS1H1_spec`, `Papers.«arxiv-2407.11228».operatorS1H1_unique`,
  `Papers.«arxiv-2407.11228».existsUnique_linearizedStep`,
  `Papers.«arxiv-2407.11228».norm_operatorS1H1_le`,
  `Papers.«arxiv-2407.11228».continuousOn_operatorS1H1`,
  `Papers.«arxiv-2407.11228».continuousOn_operatorS1`,
  `Papers.«arxiv-2407.11228».isFiniteMeasure_restrict_of_isBounded`,
  `Papers.«arxiv-2407.11228».isCompact_closure_image_operatorS1`.
* Stampacchia truncation $L^\infty$ estimate:
  `Papers.«arxiv-2407.11228».abs_operatorS1H1_ae_le`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Lemma 2.1 (`\label{lem:s1}`, Eqs. `\label{eq:discrete_linearized}`,
    `\label{eq:discrete_linearized_a_priori}`): `operatorS1H1`, `operatorS1`,
    `operatorS1H1_spec`, `operatorS1H1_unique`, `existsUnique_linearizedStep`,
    `norm_operatorS1H1_le`, `continuousOn_operatorS1H1`, `continuousOn_operatorS1`,
    `isCompact_closure_image_operatorS1`.
  * Theorem 2.4 (`\label{thm:strict_bounds}`, Eq. `\label{eq:w-k-ell1}` truncation step):
    `abs_operatorS1H1_ae_le`.

## Formalization notes

In `arXiv:2407.11228`, Lemma `\label{lem:s1}` states continuity and compactness of $S_1$ on
$\mathcal{A}$ equipped with $(L^\infty(\Omega))^2$, whereas Lemma `\label{lem:s2}` requires the
$L^2(\Omega) \times L^2(\Omega)$ topology on $\mathcal{A}$ for continuity of $S_2$; here we prove
the stronger result that $S_1$ is already continuous and compact on `admissibleSet Ω` with respect
to the $L^2(\Omega) \times L^2(\Omega)$ topology (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section RellichKondrachov

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Coordinate-free Rellich--Kondrachov theorem on bounded Lipschitz domains in a nontrivial
finite-dimensional real inner product space: the embedding `W^{1,2}(Ω) →L[ℝ] L²(Ω)` is a compact
operator. -/
theorem isCompactOperator_w1p_valueL_of_isLipschitzDomain [Nontrivial E]
    {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [BorelSpace E₀] {Ω : Opens E}
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  rcases (frontier (Ω : Set E)).eq_empty_or_nonempty with hfr | ⟨x₀, hx₀⟩
  · rcases frontier_eq_empty_iff.mp hfr with hemp | huniv
    · have hzero : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) = 0 := by
        ext1 u; refine Lp.ext ?_
        have hae : ae (volume.restrict (Ω : Set E)) = ⊥ := by simp [hemp]
        simp [Filter.EventuallyEq, hae]
      exact hzero ▸ isCompactOperator_zero
    · exact False.elim (NormedSpace.unbounded_univ ℝ E (huniv ▸ hBounded))
  · rcases (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hLip) x₀ hx₀
      with ⟨_, hAt⟩
    rcases (Set.isLipschitzDomainAtWith_iff (Ω : Set E) _ x₀).mp hAt with ⟨e, _, _, _, _, _⟩
    let Ω' : Opens (WithLp 2 (ℝ × E₀)) := ⟨e '' (Ω : Set E), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E₀))) :=
      e.lipschitzWith.isBounded_image hBounded
    obtain ⟨L, hLipW⟩ := (hLip.image e).exists_isLipschitzDomainWith
      (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hb'.closure.subset frontier_subset_closure))
    have hK' := W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (p := 2) hLipW hb'
    have hpre1 : (Ω' : Set (WithLp 2 (ℝ × E₀))) = e.symm ⁻¹' (Ω : Set E) := by
      ext y; change y ∈ e '' (Ω : Set E) ↔ e.symm y ∈ (Ω : Set E)
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    have hpre2 : (Ω : Set E) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E₀))) :=
      Set.ext fun _ ↦ e.injective.mem_set_image.symm
    have hmp : MeasurePreserving e (volume.restrict (Ω : Set E))
        (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E₀)))) :=
      hpre2 ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL e.symm hpre1
    let valL' := W1p.valueL (mu := volume) (Omega := Ω') (p := 2)
    let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
    have hfac : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
        backL.comp (valL'.comp pullL) := by
      ext1 u; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving (valL' (pullL u)) hmp,
        hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hpre1 u)]
        with x hx1 hx2
      rw [W1p.valueL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change (W1p.value u : E → ℝ) x = (Lp.compMeasurePreserving e hmp (valL' (pullL u))) x
      rw [hx1, Function.comp_apply, W1p.valueL_apply (pullL u), hx2]
      change (W1p.value u : E → ℝ) x = (W1p.value u : E → ℝ) (e.symm (e x))
      rw [e.symm_apply_apply]
    exact hfac ▸ (hK'.comp_clm pullL).clm_comp backL

end RellichKondrachov

section LinearizedStep

private def clampedMobility (u m : ℝ) : ℝ := max 0 (min 1 (u * (1 - (u + m))))
private lemma clampedMobility_nonneg (u m : ℝ) : 0 ≤ clampedMobility u m := le_max_left 0 _
private lemma clampedMobility_le_one (u m : ℝ) : clampedMobility u m ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)
private lemma continuous_clampedMobility : Continuous (fun z : ℝ × ℝ ↦ clampedMobility z.1 z.2) :=
  continuous_const.max (continuous_const.min
    (continuous_fst.mul (continuous_const.sub (continuous_fst.add continuous_snd))))

private lemma clampedMobility_eq_of_box {u m : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hρ : u + m ≤ 1) :
    clampedMobility u m = u * (1 - (u + m)) := by
  have h1ρ : 0 ≤ 1 - (u + m) := sub_nonneg.mpr hρ
  have hle1 : u * (1 - (u + m)) ≤ 1 := by
    nlinarith [mul_le_mul (by linarith : u ≤ 1) (by linarith : 1 - (u + m) ≤ 1) h1ρ zero_le_one]
  rw [clampedMobility, min_eq_right hle1, max_eq_right (mul_nonneg hu h1ρ)]

private lemma abs_clampedMobility_sub_le_of_box {u₁ m₁ u₂ m₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hm₁ : 0 ≤ m₁) (hρ₁ : u₁ + m₁ ≤ 1)
    (hu₂ : 0 ≤ u₂) (hm₂ : 0 ≤ m₂) (hρ₂ : u₂ + m₂ ≤ 1) :
    |clampedMobility u₁ m₁ - clampedMobility u₂ m₂| ≤ 2 * |u₁ - u₂| + |m₁ - m₂| := by
  rw [clampedMobility_eq_of_box hu₁ hm₁ hρ₁, clampedMobility_eq_of_box hu₂ hm₂ hρ₂,
    show u₁ * (1 - (u₁ + m₁)) - u₂ * (1 - (u₂ + m₂)) =
      (1 - (u₁ + m₁) - u₂) * (u₁ - u₂) - u₂ * (m₁ - m₂) by ring]
  have hc1 : |1 - (u₁ + m₁) - u₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |u₂| ≤ 1 := by rw [abs_of_nonneg hu₂]; linarith
  calc |(1 - (u₁ + m₁) - u₂) * (u₁ - u₂) - u₂ * (m₁ - m₂)|
      ≤ |1 - (u₁ + m₁) - u₂| * |u₁ - u₂| + |u₂| * |m₁ - m₂| := by
        simpa only [abs_mul] using abs_sub ((1 - (u₁ + m₁) - u₂) * (u₁ - u₂)) (u₂ * (m₁ - m₂))
    _ ≤ 2 * |u₁ - u₂| + 1 * |m₁ - m₂| := add_le_add
        (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _))
    _ = 2 * |u₁ - u₂| + |m₁ - m₂| := by ring

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private noncomputable local instance instNormedAddCommGroupW1pLocal {Ω : Opens E} :
    NormedAddCommGroup (W1p volume Ω 2) := inferInstance
private noncomputable local instance instInnerProductSpaceW1pLocal {Ω : Opens E} :
    InnerProductSpace ℝ (W1p volume Ω 2) := inferInstance

/-- Every bounded open set in a finite-dimensional real inner product space has finite restricted
Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBounded {Ω : Opens E}
    (hBounded : Bornology.IsBounded (Ω : Set E)) :
    IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hBounded.measure_lt_top⟩

private lemma norm_toLp_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have hsq := hf.norm_toLp_sq
  have hcongr : (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫ x, (f x) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hcongr] at hsq; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma integral_mul_le_norm_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, norm_toLp_eq_sqrt_integral_sq hf, norm_toLp_eq_sqrt_integral_sq hg] at hcs
  have heq : (∫ x, ⟪(hf.toLp f) x, (hg.toLp g) x⟫_ℝ ∂μ) = ∫ x, f x * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  exact heq ▸ (le_abs_self _).trans hcs

private lemma integral_norm_mul_norm_le {α F₁ F₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] (u : Lp F₁ 2 μ) (v : Lp F₂ 2 μ) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  have h := integral_mul_le_norm_mul_norm (Lp.memLp u).norm (Lp.memLp v).norm
  rwa [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)] at h

private lemma aestronglyMeasurable_clampedMobility {Ω : Opens E}
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    AEStronglyMeasurable (fun x ↦ clampedMobility (p.1 x) (p.2 x))
      (volume.restrict (Ω : Set E)) :=
  continuous_clampedMobility.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable p.1).prodMk (Lp.aestronglyMeasurable p.2))

private lemma memLp_clampedMobility {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    MemLp (fun x ↦ clampedMobility (p.1 x) (p.2 x)) 2 (volume.restrict (Ω : Set E)) :=
  MemLp.of_bound (aestronglyMeasurable_clampedMobility p) 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (clampedMobility_nonneg _ _)]; exact clampedMobility_le_one _ _)

private lemma abs_tau_add_clampedMobility_le (τ u m : ℝ) :
    |τ + clampedMobility u m| ≤ |τ| + 1 := by
  calc |τ + clampedMobility u m| ≤ |τ| + |clampedMobility u m| := abs_add_le _ _
    _ = |τ| + clampedMobility u m := by rw [abs_of_nonneg (clampedMobility_nonneg u m)]
    _ ≤ |τ| + 1 := by linarith [clampedMobility_le_one u m]

private lemma integrable_bilinear_grad {Ω : Opens E} (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦
      (τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set E)) := by
  have hinner : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set E)) := L2.integrable_inner (W1p.gradient u) (W1p.gradient v)
  refine Integrable.mono' (hinner.norm.const_mul (|τ| + 1))
    ((aestronglyMeasurable_const.add (aestronglyMeasurable_clampedMobility p)).mul
      hinner.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tau_add_clampedMobility_le τ _ _) (norm_nonneg _)

private lemma integrable_bilinear_mass {Ω : Opens E} (τ : ℝ) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ τ * W1p.value u x * W1p.value v x) (volume.restrict (Ω : Set E)) :=
  (((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))).const_mul τ).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.mul_apply]; ring)

private lemma integrable_bilinear {Ω : Opens E} (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦
      (τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        τ * W1p.value u x * W1p.value v x) (volume.restrict (Ω : Set E)) :=
  (integrable_bilinear_grad τ p u v).add (integrable_bilinear_mass τ u v)

private def stepBilinLM (Ω : Opens E) (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in (Ω : Set E),
        ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
          τ * W1p.value u x * W1p.value v x)
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_bilinear τ p u v₁) (integrable_bilinear τ p u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (W1p.gradient v₁) (W1p.gradient v₂),
          W1p.value_add_ae v₁ v₂] with x hg hv
        rw [W1p.gradient_add, hg, Pi.add_apply, hv, Pi.add_apply, inner_add_right]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
        refine integral_congr_ae ?_
        have hgs : W1p.gradient (c • v) = c • W1p.gradient v := by
          rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        filter_upwards [Lp.coeFn_smul c (W1p.gradient v), W1p.value_smul_ae c v] with x hg hv
        rw [hgs, hg, Pi.smul_apply, hv, Pi.smul_apply, smul_eq_mul, real_inner_smul_right]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_add (integrable_bilinear τ p u₁ v) (integrable_bilinear τ p u₂ v)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (W1p.gradient u₁) (W1p.gradient u₂),
      W1p.value_add_ae u₁ u₂] with x hg hv
    rw [W1p.gradient_add, hg, Pi.add_apply, hv, Pi.add_apply, inner_add_left]; ring
  map_smul' c u := by
    ext v; simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul]; rw [← integral_const_mul]; refine integral_congr_ae ?_
    have hgs : W1p.gradient (c • u) = c • W1p.gradient u := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    filter_upwards [Lp.coeFn_smul c (W1p.gradient u), W1p.value_smul_ae c u] with x hg hv
    rw [hgs, hg, Pi.smul_apply, hv, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]; ring

private lemma stepBilinLM_norm_le {Ω : Opens E} (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u v : W1p volume Ω 2) :
    ‖stepBilinLM Ω τ p u v‖ ≤ (2 * (|τ| + 1)) * ‖u‖ * ‖v‖ := by
  have hg_dom : Integrable (fun x ↦ (|τ| + 1) * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖))
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).const_mul (|τ| + 1)
  have hm_dom : Integrable (fun x ↦ (|τ| + 1) * (‖W1p.value u x‖ * ‖W1p.value v x‖))
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).const_mul (|τ| + 1)
  have hpoint : ∀ x,
      ‖(τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
          τ * W1p.value u x * W1p.value v x‖ ≤
        (|τ| + 1) * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) +
          (|τ| + 1) * (‖W1p.value u x‖ * ‖W1p.value v x‖) := fun x ↦ by
    have h1 : ‖(τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
        (|τ| + 1) * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (abs_tau_add_clampedMobility_le τ _ _) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) (by positivity)
    have h2 : ‖τ * W1p.value u x * W1p.value v x‖ ≤
        (|τ| + 1) * (‖W1p.value u x‖ * ‖W1p.value v x‖) := by
      rw [mul_assoc, norm_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hgu : ‖W1p.gradient u‖ * ‖W1p.gradient v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (W1p.norm_gradient_le u) (W1p.norm_gradient_le v) (norm_nonneg _) (norm_nonneg _)
  have hvu : ‖W1p.value u‖ * ‖W1p.value v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (W1p.norm_value_le u) (W1p.norm_value_le v) (norm_nonneg _) (norm_nonneg _)
  calc ‖stepBilinLM Ω τ p u v‖
      ≤ ∫ x in (Ω : Set E),
          ((|τ| + 1) * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) +
            (|τ| + 1) * (‖W1p.value u x‖ * ‖W1p.value v x‖)) :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono (integrable_bilinear τ p u v).norm (hg_dom.add hm_dom) hpoint)
    _ = (|τ| + 1) * (∫ x in (Ω : Set E), ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) +
          (|τ| + 1) * (∫ x in (Ω : Set E), ‖W1p.value u x‖ * ‖W1p.value v x‖) := by
        rw [integral_add hg_dom hm_dom, integral_const_mul, integral_const_mul]
    _ ≤ (|τ| + 1) * (‖u‖ * ‖v‖) + (|τ| + 1) * (‖u‖ * ‖v‖) := add_le_add
        (mul_le_mul_of_nonneg_left
          ((integral_norm_mul_norm_le (W1p.gradient u) (W1p.gradient v)).trans hgu)
          (by positivity))
        (mul_le_mul_of_nonneg_left
          ((integral_norm_mul_norm_le (W1p.value u) (W1p.value v)).trans hvu) (by positivity))
    _ = (2 * (|τ| + 1)) * ‖u‖ * ‖v‖ := by ring

private def stepBilin (Ω : Opens E) (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (stepBilinLM Ω τ p).mkContinuous₂ (2 * (|τ| + 1)) (stepBilinLM_norm_le τ p)

private lemma stepBilin_apply (Ω : Opens E) (τ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u v : W1p volume Ω 2) :
    stepBilin Ω τ p u v = ∫ x in (Ω : Set E),
      ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        τ * W1p.value u x * W1p.value v x) := rfl

private lemma integrable_tau_value_sq {Ω : Opens E} (τ : ℝ) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ τ * (W1p.value u x) ^ 2) (volume.restrict (Ω : Set E)) :=
  (((memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.value u)).aestronglyMeasurable).1
    (Lp.memLp (W1p.value u))).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul τ

private lemma stepBilin_coercive_bound (Ω : Opens E) {τ : ℝ} (hτ : 0 < τ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u : W1p volume Ω 2) : τ * ‖u‖ * ‖u‖ ≤ stepBilin Ω τ p u u := by
  rw [stepBilin_apply]
  have hint1 := (Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul τ
  have hint2 := integrable_tau_value_sq τ u
  have _ := hτ
  calc τ * ‖u‖ * ‖u‖
      = τ * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
        rw [← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring
    _ = ∫ x in (Ω : Set E), (τ * ‖W1p.gradient u x‖ ^ 2 + τ * (W1p.value u x) ^ 2) := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          W1p.integral_value_sq_eq_norm_value_sq]; ring
    _ ≤ ∫ x in (Ω : Set E),
          ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ +
            τ * W1p.value u x * W1p.value u x) :=
        integral_mono (hint1.add hint2) (integrable_bilinear τ p u u) fun x ↦ by
          rw [real_inner_self_eq_norm_sq]
          nlinarith [clampedMobility_nonneg (p.1 x) (p.2 x), sq_nonneg ‖W1p.gradient u x‖]

private lemma isCoercive_stepBilin (Ω : Opens E) {τ : ℝ} (hτ : 0 < τ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsCoercive (stepBilin Ω τ p) := ⟨τ, hτ, stepBilin_coercive_bound Ω hτ p⟩

private def stepRHS (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] (τ : ℝ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x)) - τ⁻¹ • (p.1 - u_prev)

private lemma stepRHS_ae (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] (τ : ℝ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      stepRHS Ω τ u_prev p x = clampedMobility (p.1 x) (p.2 x) - (p.1 x - u_prev x) / τ := by
  let mobLp := (memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x))
  filter_upwards [Lp.coeFn_sub mobLp (τ⁻¹ • (p.1 - u_prev)),
    (memLp_clampedMobility p).coeFn_toLp, Lp.coeFn_smul τ⁻¹ (p.1 - u_prev),
    Lp.coeFn_sub p.1 u_prev] with x hsub hmob hsmul hsub2
  change (mobLp - τ⁻¹ • (p.1 - u_prev)) x = _
  rw [hsub, Pi.sub_apply, hmob, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply, smul_eq_mul,
    div_eq_inv_mul]

private def stepFunctional (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] (τ : ℝ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    StrongDual ℝ (W1p volume Ω 2) :=
  (innerSL ℝ (stepRHS Ω τ u_prev p)).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

private lemma stepFunctional_eq_inner (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (τ : ℝ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (φ : W1p volume Ω 2) :
    stepFunctional Ω τ u_prev p φ = ⟪stepRHS Ω τ u_prev p, W1p.value φ⟫_ℝ := by
  simp [stepFunctional, W1p.valueL_apply]

private lemma stepFunctional_apply (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (τ : ℝ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (φ : W1p volume Ω 2) :
    stepFunctional Ω τ u_prev p φ = ∫ x in (Ω : Set E),
      (clampedMobility (p.1 x) (p.2 x) - (p.1 x - u_prev x) / τ) * W1p.value φ x := by
  rw [stepFunctional_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [stepRHS_ae Ω τ u_prev p] with x hx
  rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- Lax--Milgram solution operator mapping `(u_prev, p)` to the unique weak solution
`w ∈ W^{1,2}(Ω)` of the regularized linearized elliptic equation. -/
def operatorS1H1 (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    W1p volume Ω 2 :=
  (isCoercive_stepBilin Ω hτ p).solutionOfFunctional (stepFunctional Ω τ u_prev p)

/-- Linearized step operator $S_1$ mapping `(u_prev, p)` to `W1p.value (operatorS1H1 Ω hτ u_prev p)`
in `L²(Ω)`. -/
def operatorS1 (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  W1p.value (operatorS1H1 Ω hτ u_prev p)

/-- Unapplied unfolding lemma for `operatorS1`. -/
theorem operatorS1_def (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    operatorS1 Ω hτ u_prev = fun p ↦ W1p.value (operatorS1H1 Ω hτ u_prev p) := by rfl

/-- Evaluation formula for `operatorS1`. -/
@[simp]
theorem operatorS1_apply (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    operatorS1 Ω hτ u_prev p = W1p.value (operatorS1H1 Ω hτ u_prev p) := by rfl

private lemma stepBilin_operatorS1H1_eq_inner (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ} (hτ : 0 < τ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (φ : W1p volume Ω 2) :
    stepBilin Ω τ p (operatorS1H1 Ω hτ u_prev p) φ =
      ⟪stepRHS Ω τ u_prev p, W1p.value φ⟫_ℝ := by
  have h := (isCoercive_stepBilin Ω hτ p).apply_solutionOfFunctional_eq
    (stepFunctional Ω τ u_prev p) φ
  rwa [stepFunctional_eq_inner] at h

private lemma clampedMobility_ae_eq_of_mem {Ω : Opens E}
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      clampedMobility (p.1 x) (p.2 x) = p.1 x * (1 - (p.1 x + p.2 x)) :=
  ((inAdmissibleBox_def Ω p.1 p.2).mp ((mem_admissibleSet_iff Ω p).mp hp)).mono fun _ hx ↦
    clampedMobility_eq_of_box hx.1 hx.2.1 hx.2.2

/-- Weak variational identity satisfied by `operatorS1H1 Ω hτ u_prev p` for every admissible pair
`p ∈ admissibleSet Ω`. -/
theorem operatorS1H1_spec (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) (φ : W1p volume Ω 2) :
    (∫ x in (Ω : Set E),
        ((τ + p.1 x * (1 - (p.1 x + p.2 x))) *
            ⟪W1p.gradient (operatorS1H1 Ω hτ u_prev p) x, W1p.gradient φ x⟫_ℝ +
          τ * W1p.value (operatorS1H1 Ω hτ u_prev p) x * W1p.value φ x)) =
      ∫ x in (Ω : Set E),
        (p.1 x * (1 - (p.1 x + p.2 x)) - (p.1 x - u_prev x) / τ) * W1p.value φ x := by
  have hbox := clampedMobility_ae_eq_of_mem hp
  have hspec := (isCoercive_stepBilin Ω hτ p).apply_solutionOfFunctional_eq
    (stepFunctional Ω τ u_prev p) φ
  rw [stepBilin_apply, stepFunctional_apply] at hspec
  have hlhs : (∫ x in (Ω : Set E),
      ((τ + p.1 x * (1 - (p.1 x + p.2 x))) *
          ⟪W1p.gradient (operatorS1H1 Ω hτ u_prev p) x, W1p.gradient φ x⟫_ℝ +
        τ * W1p.value (operatorS1H1 Ω hτ u_prev p) x * W1p.value φ x)) =
      ∫ x in (Ω : Set E),
        ((τ + clampedMobility (p.1 x) (p.2 x)) *
            ⟪W1p.gradient (operatorS1H1 Ω hτ u_prev p) x, W1p.gradient φ x⟫_ℝ +
          τ * W1p.value (operatorS1H1 Ω hτ u_prev p) x * W1p.value φ x) :=
    integral_congr_ae (hbox.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hrhs : (∫ x in (Ω : Set E),
      (clampedMobility (p.1 x) (p.2 x) - (p.1 x - u_prev x) / τ) * W1p.value φ x) =
      ∫ x in (Ω : Set E),
        (p.1 x * (1 - (p.1 x + p.2 x)) - (p.1 x - u_prev x) / τ) * W1p.value φ x :=
    integral_congr_ae (hbox.mono fun _ hx ↦ by dsimp only; rw [hx])
  exact hlhs.trans (hspec.trans hrhs)

/-- Uniqueness of the weak solution to the linearized regularized step equation on
`admissibleSet Ω`. -/
theorem operatorS1H1_unique (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ}
    (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) {w : W1p volume Ω 2}
    (hw : ∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + p.1 x * (1 - (p.1 x + p.2 x))) *
              ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w x * W1p.value φ x)) =
        ∫ x in (Ω : Set E),
          (p.1 x * (1 - (p.1 x + p.2 x)) - (p.1 x - u_prev x) / τ) * W1p.value φ x) :
    w = operatorS1H1 Ω hτ u_prev p := by
  have hbox := clampedMobility_ae_eq_of_mem hp
  refine (isCoercive_stepBilin Ω hτ p).eq_solutionOfFunctional fun φ ↦ ?_
  rw [stepBilin_apply, stepFunctional_apply]
  have hlhs : (∫ x in (Ω : Set E),
      ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
        τ * W1p.value w x * W1p.value φ x)) =
      ∫ x in (Ω : Set E),
        ((τ + p.1 x * (1 - (p.1 x + p.2 x))) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
          τ * W1p.value w x * W1p.value φ x) :=
    integral_congr_ae (hbox.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hrhs : (∫ x in (Ω : Set E),
      (p.1 x * (1 - (p.1 x + p.2 x)) - (p.1 x - u_prev x) / τ) * W1p.value φ x) =
      ∫ x in (Ω : Set E),
        (clampedMobility (p.1 x) (p.2 x) - (p.1 x - u_prev x) / τ) * W1p.value φ x :=
    integral_congr_ae (hbox.mono fun _ hx ↦ by dsimp only; rw [hx])
  exact hlhs.trans ((hw φ).trans hrhs)

/-- Existence and uniqueness of the weak solution `w ∈ H¹(Ω)` to the linearized elliptic step
equation for every `p ∈ admissibleSet Ω`. -/
theorem existsUnique_linearizedStep (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ : ℝ} (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) :
    ∃! w : W1p volume Ω 2, ∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + p.1 x * (1 - (p.1 x + p.2 x))) *
              ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w x * W1p.value φ x)) =
        ∫ x in (Ω : Set E),
          (p.1 x * (1 - (p.1 x + p.2 x)) - (p.1 x - u_prev x) / τ) * W1p.value φ x :=
  ⟨operatorS1H1 Ω hτ u_prev p, operatorS1H1_spec Ω hτ u_prev hp,
    fun _ hw ↦ operatorS1H1_unique Ω hτ u_prev hp hw⟩

private lemma norm_toLp_clampedMobility_le {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖(memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x))‖ ≤
      Real.sqrt (volume.real (Ω : Set E)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [(memLp_clampedMobility p).norm_toLp_sq]
  exact (integral_mono (memLp_clampedMobility p).norm.integrable_sq (integrable_const 1) fun x ↦ by
    rw [Real.norm_of_nonneg (clampedMobility_nonneg _ _)]
    nlinarith [clampedMobility_nonneg (p.1 x) (p.2 x), clampedMobility_le_one (p.1 x) (p.2 x)])
    |>.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])

/-- Uniform $H^1(\Omega)$ a priori bound on `operatorS1H1 Ω hτ u_prev p` depending only on `τ`,
`Ω`, and `u_prev` for `p ∈ admissibleSet Ω`. -/
theorem norm_operatorS1H1_le (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ : ℝ} (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) :
    ‖operatorS1H1 Ω hτ u_prev p‖ ≤
      ((1 + 1 / τ) * Real.sqrt (volume.real (Ω : Set E)) + ‖u_prev‖ / τ) / τ := by
  let w := operatorS1H1 Ω hτ u_prev p
  have hrhs_le : ⟪stepRHS Ω τ u_prev p, W1p.value w⟫_ℝ ≤ ‖stepRHS Ω τ u_prev p‖ * ‖w‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le w) (norm_nonneg _)))
  have hp1 := (norm_le_of_inAdmissibleBox Ω ((mem_admissibleSet_iff Ω p).mp hp)).1
  have hnorm_rhs : ‖stepRHS Ω τ u_prev p‖ ≤
      (1 + 1 / τ) * Real.sqrt (volume.real (Ω : Set E)) + ‖u_prev‖ / τ := by
    calc ‖stepRHS Ω τ u_prev p‖
        ≤ Real.sqrt (volume.real (Ω : Set E)) + τ⁻¹ * (‖p.1‖ + ‖u_prev‖) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
          exact add_le_add (norm_toLp_clampedMobility_le p)
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hτ.le))
      _ ≤ Real.sqrt (volume.real (Ω : Set E)) +
            τ⁻¹ * (Real.sqrt (volume.real (Ω : Set E)) + ‖u_prev‖) := by gcongr
      _ = (1 + 1 / τ) * Real.sqrt (volume.real (Ω : Set E)) + ‖u_prev‖ / τ := by
          rw [one_div, div_eq_mul_inv]; ring
  have hmul : τ * ‖w‖ ≤ ‖stepRHS Ω τ u_prev p‖ := by
    rcases (norm_nonneg w).eq_or_lt with hw0 | hw_pos
    · rw [← hw0, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right ((stepBilin_coercive_bound Ω hτ p w).trans
        ((stepBilin_operatorS1H1_eq_inner Ω hτ u_prev p w).trans_le hrhs_le)) hw_pos
  rw [le_div_iff₀ hτ, mul_comm]; exact hmul.trans hnorm_rhs

private lemma tendsto_integral_clampedMobility_diff_sq_grad {Ω : Opens E}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hq_lim : Tendsto q atTop (𝓝 p)) (w : W1p volume Ω 2) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set E),
      (clampedMobility ((q n).1 x) ((q n).2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
        ‖W1p.gradient w x‖ ^ 2) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_fst.tendsto p).comp hq_lim).comp hns)).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((((continuous_snd.tendsto p).comp hq_lim).comp hns).comp
      hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨φ₁ ∘ φ₂, ?_⟩
  have hmeas : ∀ k, AEStronglyMeasurable (fun x ↦
      (clampedMobility ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x) -
          clampedMobility (p.1 x) (p.2 x)) ^ 2 * ‖W1p.gradient w x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := fun k ↦
    (((aestronglyMeasurable_clampedMobility (q (ns (φ₁ (φ₂ k))))).sub
      (aestronglyMeasurable_clampedMobility p)).pow 2).mul
      (Lp.memLp (W1p.gradient w)).norm.integrable_sq.aestronglyMeasurable
  have hdom : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖(clampedMobility ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x) -
          clampedMobility (p.1 x) (p.2 x)) ^ 2 * ‖W1p.gradient w x‖ ^ 2‖ ≤
        4 * ‖W1p.gradient w x‖ ^ 2 := fun k ↦ Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [clampedMobility_nonneg ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x),
      clampedMobility_le_one ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x),
      clampedMobility_nonneg (p.1 x) (p.2 x), clampedMobility_le_one (p.1 x) (p.2 x)]
  have hae_zero : ∀ᵐ x ∂volume.restrict (Ω : Set E), Tendsto (fun k ↦
      (clampedMobility ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x) -
          clampedMobility (p.1 x) (p.2 x)) ^ 2 * ‖W1p.gradient w x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hφ₁_ae, hφ₂_ae] with x hx1 hx2
    have hcm := (continuous_clampedMobility.tendsto (p.1 x, p.2 x)).comp
      ((hx1.comp hφ₂_mono.tendsto_atTop).prodMk_nhds hx2)
    have hsub : Tendsto (fun k ↦
        clampedMobility ((q (ns (φ₁ (φ₂ k)))).1 x) ((q (ns (φ₁ (φ₂ k)))).2 x) -
          clampedMobility (p.1 x) (p.2 x)) atTop (𝓝 0) := by
      simpa [sub_self] using hcm.sub (tendsto_const_nhds (x := clampedMobility (p.1 x) (p.2 x)))
    simpa [zero_pow two_ne_zero, zero_mul] using
      (hsub.pow 2).mul (tendsto_const_nhds (x := ‖W1p.gradient w x‖ ^ 2))
  have hconv := tendsto_integral_of_dominated_convergence
    (fun x ↦ 4 * ‖W1p.gradient w x‖ ^ 2) hmeas
    ((Lp.memLp (W1p.gradient w)).norm.integrable_sq.const_mul 4) hdom hae_zero
  rwa [integral_zero] at hconv

private lemma norm_toLp_clampedMobility_sub_le_of_box {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {q p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hq : q ∈ admissibleSet Ω) (hp : p ∈ admissibleSet Ω) :
    ‖(memLp_clampedMobility q).toLp (fun x ↦ clampedMobility (q.1 x) (q.2 x)) -
        (memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x))‖ ≤
      2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := by
  let mq := (memLp_clampedMobility q).toLp (fun x ↦ clampedMobility (q.1 x) (q.2 x))
  let mp := (memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x))
  let n₁ := (Lp.memLp (q.1 - p.1)).norm.toLp
  let n₂ := (Lp.memLp (q.2 - p.2)).norm.toLp
  let rhs : Lp ℝ 2 (volume.restrict (Ω : Set E)) := (2 : ℝ) • n₁ + n₂
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖(mq - mp) x‖ ≤ ‖rhs x‖ := by
    filter_upwards [(inAdmissibleBox_def Ω q.1 q.2).mp ((mem_admissibleSet_iff Ω q).mp hq),
      (inAdmissibleBox_def Ω p.1 p.2).mp ((mem_admissibleSet_iff Ω p).mp hp),
      Lp.coeFn_sub mq mp, (memLp_clampedMobility q).coeFn_toLp,
      (memLp_clampedMobility p).coeFn_toLp, Lp.coeFn_add ((2 : ℝ) • n₁) n₂,
      Lp.coeFn_smul (2 : ℝ) n₁, (Lp.memLp (q.1 - p.1)).norm.coeFn_toLp,
      (Lp.memLp (q.2 - p.2)).norm.coeFn_toLp, Lp.coeFn_sub q.1 p.1, Lp.coeFn_sub q.2 p.2]
      with x hqx hpx hsub hmq hmp hrhs hsmul hn1 hn2 hs1 hs2
    have hdiff := abs_clampedMobility_sub_le_of_box hqx.1 hqx.2.1 hqx.2.2 hpx.1 hpx.2.1 hpx.2.2
    have hr : rhs x = 2 * |q.1 x - p.1 x| + |q.2 x - p.2 x| := by
      change ((2 : ℝ) • n₁ + n₂) x = _
      rw [hrhs, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hn1, hn2, hs1, hs2,
        Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hsub, Pi.sub_apply, hmq, hmp, Real.norm_eq_abs, hr, Real.norm_of_nonneg (by positivity)]
    exact hdiff
  have hsq : ‖mq - mp‖ ^ 2 ≤ ‖rhs‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_mono_ae (Lp.memLp (mq - mp)).norm.integrable_sq (Lp.memLp rhs).norm.integrable_sq
      (hae.mono fun x _ ↦ by nlinarith [norm_nonneg ((mq - mp) x)])
  have hn : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set E)), ‖(Lp.memLp f).norm.toLp‖ = ‖f‖ := fun f ↦ by
    rw [norm_toLp_eq_sqrt_integral_sq (Lp.memLp f).norm, Lp.integral_norm_sq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg f)]
  calc ‖mq - mp‖ ≤ ‖rhs‖ := by nlinarith [norm_nonneg (mq - mp), norm_nonneg rhs]
    _ ≤ ‖(2 : ℝ) • n₁‖ + ‖n₂‖ := norm_add_le _ _
    _ = 2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hn (q.1 - p.1), hn (q.2 - p.2)]

private lemma operatorS1H1_sub_norm_le {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ : ℝ} (hτ : 0 < τ)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {q p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hq : q ∈ admissibleSet Ω) (hp : p ∈ admissibleSet Ω) :
    ‖operatorS1H1 Ω hτ u_prev q - operatorS1H1 Ω hτ u_prev p‖ ≤
      (Real.sqrt (∫ x in (Ω : Set E),
          (clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
            ‖W1p.gradient (operatorS1H1 Ω hτ u_prev p) x‖ ^ 2) +
        (2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ + ‖q.1 - p.1‖ / τ)) / τ := by
  let w := operatorS1H1 Ω hτ u_prev p
  let wq := operatorS1H1 Ω hτ u_prev q
  let φ := wq - w
  have hbilin_sub : stepBilin Ω τ q φ φ =
      (stepBilin Ω τ p w φ - stepBilin Ω τ q w φ) +
        ⟪stepRHS Ω τ u_prev q - stepRHS Ω τ u_prev p, W1p.value φ⟫_ℝ := by
    have hlin : stepBilin Ω τ q φ φ = stepBilin Ω τ q wq φ - stepBilin Ω τ q w φ := by
      rw [(stepBilin Ω τ q).map_sub wq w, sub_apply]
    change stepBilin Ω τ q φ φ =
      (stepBilin Ω τ p (operatorS1H1 Ω hτ u_prev p) φ - stepBilin Ω τ q w φ) + _
    rw [hlin]
    change stepBilin Ω τ q (operatorS1H1 Ω hτ u_prev q) φ - stepBilin Ω τ q w φ = _
    rw [stepBilin_operatorS1H1_eq_inner, stepBilin_operatorS1H1_eq_inner, inner_sub_left]; ring
  have hg_mem : MemLp (fun x ↦
      |clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)| * ‖W1p.gradient w x‖)
      2 (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.gradient w)).norm.const_mul 2).mono'
      ((continuous_abs.comp_aestronglyMeasurable
        ((aestronglyMeasurable_clampedMobility q).sub (aestronglyMeasurable_clampedMobility p))).mul
        (Lp.memLp (W1p.gradient w)).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (norm_nonneg _)
        · linarith [clampedMobility_nonneg (q.1 x) (q.2 x), clampedMobility_le_one (p.1 x) (p.2 x)]
        · linarith [clampedMobility_le_one (q.1 x) (q.2 x), clampedMobility_nonneg (p.1 x) (p.2 x)])
  have hgrad_diff_le : stepBilin Ω τ p w φ - stepBilin Ω τ q w φ ≤
      Real.sqrt (∫ x in (Ω : Set E),
        (clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
          ‖W1p.gradient w x‖ ^ 2) * ‖φ‖ := by
    have hgrad_eq : stepBilin Ω τ p w φ - stepBilin Ω τ q w φ = ∫ x in (Ω : Set E),
        (clampedMobility (p.1 x) (p.2 x) - clampedMobility (q.1 x) (q.2 x)) *
          ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ := by
      rw [stepBilin_apply, stepBilin_apply,
        ← integral_sub (integrable_bilinear τ p w φ) (integrable_bilinear τ q w φ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [hgrad_eq]
    have hint_sub : Integrable (fun x ↦
        (clampedMobility (p.1 x) (p.2 x) - clampedMobility (q.1 x) (q.2 x)) *
          ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ) (volume.restrict (Ω : Set E)) :=
      ((integrable_bilinear τ p w φ).sub (integrable_bilinear τ q w φ)).congr
        (Filter.Eventually.of_forall fun x ↦ by rw [Pi.sub_apply]; ring)
    have hint_dom : Integrable (fun x ↦
        (|clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)| *
          ‖W1p.gradient w x‖) * ‖W1p.gradient φ x‖) (volume.restrict (Ω : Set E)) :=
      hg_mem.integrable_mul (Lp.memLp (W1p.gradient φ)).norm
    have hcs := integral_mul_le_norm_mul_norm hg_mem (Lp.memLp (W1p.gradient φ)).norm
    have hsq1 : (∫ x in (Ω : Set E),
        (|clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)| *
          ‖W1p.gradient w x‖) ^ 2) = ∫ x in (Ω : Set E),
        (clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
          ‖W1p.gradient w x‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_pow, sq_abs])
    have hsq2 : Real.sqrt (∫ x in (Ω : Set E), ‖W1p.gradient φ x‖ ^ 2) = ‖W1p.gradient φ‖ := by
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        Real.sqrt_sq (norm_nonneg (W1p.gradient φ))]
    rw [hsq1, hsq2] at hcs
    refine (integral_mono hint_sub hint_dom fun x ↦ ?_).trans
      (hcs.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le φ) (Real.sqrt_nonneg _)))
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_sub_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hrhs_diff_le :
      ⟪stepRHS Ω τ u_prev q - stepRHS Ω τ u_prev p, W1p.value φ⟫_ℝ ≤
        (2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ + ‖q.1 - p.1‖ / τ) * ‖φ‖ := by
    have hnorm_diff : ‖stepRHS Ω τ u_prev q - stepRHS Ω τ u_prev p‖ ≤
        2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ + ‖q.1 - p.1‖ / τ := by
      rw [show stepRHS Ω τ u_prev q - stepRHS Ω τ u_prev p =
          ((memLp_clampedMobility q).toLp (fun x ↦ clampedMobility (q.1 x) (q.2 x)) -
            (memLp_clampedMobility p).toLp (fun x ↦ clampedMobility (p.1 x) (p.2 x))) -
          τ⁻¹ • (q.1 - p.1) by simp only [stepRHS]; module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), inv_mul_eq_div]
      exact add_le_add (norm_toLp_clampedMobility_sub_le_of_box hq hp) le_rfl
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hnorm_diff (W1p.norm_value_le φ) (norm_nonneg _) (by positivity)))
  have hcomb : τ * ‖φ‖ * ‖φ‖ ≤
      (Real.sqrt (∫ x in (Ω : Set E),
          (clampedMobility (q.1 x) (q.2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
            ‖W1p.gradient w x‖ ^ 2) +
        (2 * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ + ‖q.1 - p.1‖ / τ)) * ‖φ‖ := by
    linarith [stepBilin_coercive_bound Ω hτ q φ, hbilin_sub, hgrad_diff_le, hrhs_diff_le]
  rw [le_div_iff₀ hτ, mul_comm]
  rcases (norm_nonneg φ).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · exact le_of_mul_le_mul_right hcomb hpos

/-- Continuity of `operatorS1H1 Ω hτ u_prev` on `admissibleSet Ω` in the `L²(Ω) × L²(Ω)`
topology. -/
theorem continuousOn_operatorS1H1 (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ : ℝ} (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ContinuousOn (operatorS1H1 Ω hτ u_prev) (admissibleSet Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun qSeq pSub hlim ↦ ?_
  let p := pSub.1
  let q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
    fun n ↦ (qSeq n).1
  have hq_lim : Tendsto q atTop (𝓝 p) := (continuous_subtype_val.tendsto pSub).comp hlim
  let w := operatorS1H1 Ω hτ u_prev p
  have htend_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ x in (Ω : Set E),
      (clampedMobility ((q n).1 x) ((q n).2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
        ‖W1p.gradient w x‖ ^ 2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_integral_clampedMobility_diff_sq_grad hq_lim w)
    rwa [Real.sqrt_zero] at h
  have htend1 := tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto p).comp hq_lim)
  have htend2 := tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto p).comp hq_lim)
  have htend_rhs : Tendsto (fun n ↦
      (Real.sqrt (∫ x in (Ω : Set E),
          (clampedMobility ((q n).1 x) ((q n).2 x) - clampedMobility (p.1 x) (p.2 x)) ^ 2 *
            ‖W1p.gradient w x‖ ^ 2) +
        (2 * ‖(q n).1 - p.1‖ + ‖(q n).2 - p.2‖ + ‖(q n).1 - p.1‖ / τ)) / τ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ((0 : ℝ) + (2 * 0 + 0 + 0 / τ)) / τ by ring]
    exact (htend_sqrt.add
      (((htend1.const_mul 2).add htend2).add (htend1.div_const τ))).div_const τ
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ operatorS1H1_sub_norm_le hτ u_prev (qSeq n).2 pSub.2) htend_rhs)

/-- Continuity of `operatorS1 Ω hτ u_prev` on `admissibleSet Ω` in the `L²(Ω) × L²(Ω)`
topology. -/
theorem continuousOn_operatorS1 (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ : ℝ} (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ContinuousOn (operatorS1 Ω hτ u_prev) (admissibleSet Ω) := by
  have heq : operatorS1 Ω hτ u_prev =
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) ∘ operatorS1H1 Ω hτ u_prev :=
    funext fun p ↦ by rw [operatorS1_apply, Function.comp_apply, W1p.valueL_apply]
  exact heq ▸ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
    (continuousOn_operatorS1H1 Ω hτ u_prev)

/-- Precompactness of the image `operatorS1 Ω hτ u_prev '' admissibleSet Ω` in `L²(Ω)` on any
bounded Lipschitz domain `Ω` in a nontrivial ambient space `E`. -/
theorem isCompact_closure_image_operatorS1 [Nontrivial E]
    {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [BorelSpace E₀] (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (hLip : (Ω : Set E).IsLipschitzDomain E₀) (hBounded : Bornology.IsBounded (Ω : Set E))
    {τ : ℝ} (hτ : 0 < τ) (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsCompact (closure (operatorS1 Ω hτ u_prev '' admissibleSet Ω)) := by
  have hbdd_H1 : Bornology.IsBounded (operatorS1H1 Ω hτ u_prev '' admissibleSet Ω) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨((1 + 1 / τ) * Real.sqrt (volume.real (Ω : Set E)) + ‖u_prev‖ / τ) / τ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_operatorS1H1_le Ω hτ u_prev hp
  refine ((isCompactOperator_w1p_valueL_of_isLipschitzDomain hLip
    hBounded).isCompact_closure_image_of_bounded hbdd_H1).of_isClosed_subset isClosed_closure
    (closure_mono ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨operatorS1H1 Ω hτ u_prev p, ⟨p, hp, rfl⟩,
    (W1p.valueL_apply _).trans (operatorS1_apply Ω hτ u_prev p).symm⟩

end LinearizedStep

section StampacchiaBound

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma operatorS1H1_ae_le_of_rhs_le (Ω : Opens E) {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {g : Lp ℝ 2 (volume.restrict (Ω : Set E))} {w : W1p volume Ω 2}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set E), g x ≤ M)
    (hw : ∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w x * W1p.value φ x)) =
        ∫ x in (Ω : Set E), g x * W1p.value φ x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value w x ≤ M / τ := by
  let K : ℝ := M / τ
  have hK : 0 ≤ K := div_nonneg hM hτ.le
  let φ : W1p volume Ω 2 := W1p.posPartAbove (p := 2) ENNReal.ofNat_ne_top hK w
  have hint_lhs := integrable_bilinear τ p w φ
  have hint_rhs : Integrable (fun x ↦ g x * W1p.value φ x) (volume.restrict (Ω : Set E)) :=
    (Lp.memLp g).integrable_mul (Lp.memLp (W1p.value φ))
  have hmono : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ * (W1p.value φ x) ^ 2 ≤
        ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
          τ * W1p.value w x * W1p.value φ x) - g x * W1p.value φ x := by
    filter_upwards [W1p.value_posPartAbove_ae (p := 2) ENNReal.ofNat_ne_top hK w,
      W1p.gradient_posPartAbove_ae (p := 2) ENNReal.ofNat_ne_top hK w, hg_le]
      with x hvφ hgφ hgx
    rw [hvφ, hgφ]
    by_cases hgt : K < W1p.value w x
    · rw [max_eq_left (sub_pos.mpr hgt).le, indicator_of_mem hgt, real_inner_self_eq_norm_sq]
      nlinarith [sub_pos.mpr hgt, mul_div_cancel₀ M hτ.ne',
        mul_nonneg (by linarith [clampedMobility_nonneg (p.1 x) (p.2 x)] :
          0 ≤ τ + clampedMobility (p.1 x) (p.2 x)) (sq_nonneg ‖W1p.gradient w x‖)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt)), indicator_of_notMem hgt,
        inner_zero_right]; ring_nf; exact le_rfl
  have hint_le : ∫ x in (Ω : Set E), τ * (W1p.value φ x) ^ 2 ≤ 0 :=
    (integral_mono_ae (integrable_tau_value_sq τ φ) (hint_lhs.sub hint_rhs) hmono).trans_eq
      ((integral_sub hint_lhs hint_rhs).trans (sub_eq_zero.mpr (hw φ)))
  rw [integral_const_mul, W1p.integral_value_sq_eq_norm_value_sq] at hint_le
  have hφ0 : W1p.value φ = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  filter_upwards [W1p.value_posPartAbove_ae (p := 2) ENNReal.ofNat_ne_top hK w,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hvφ hz
  rw [hφ0] at hvφ
  have hmax : max (W1p.value w x - K) 0 = 0 := hvφ.symm.trans hz
  linarith [le_max_left (W1p.value w x - K) 0]

/-- Stampacchia truncation $L^\infty(\Omega)$ bound on the linearized step solution: if
`0 ≤ u_prev ≤ 1` a.e. on `Ω` and `p ∈ admissibleSet Ω`, then
`|W1p.value (operatorS1H1 Ω hτ u_prev p) x| ≤ (1 + 1 / τ) / τ` almost everywhere on `Ω`. -/
theorem abs_operatorS1H1_ae_le (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ : ℝ} (hτ : 0 < τ) {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu_prev : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u_prev x ∧ u_prev x ≤ 1)
    {p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hp : p ∈ admissibleSet Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |W1p.value (operatorS1H1 Ω hτ u_prev p) x| ≤ (1 + 1 / τ) / τ := by
  let w := operatorS1H1 Ω hτ u_prev p
  let g := stepRHS Ω τ u_prev p
  have hM : 0 ≤ 1 + 1 / τ := by positivity
  have hg_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ 1 + 1 / τ := by
    filter_upwards [stepRHS_ae Ω τ u_prev p, hu_prev,
      (inAdmissibleBox_def Ω p.1 p.2).mp ((mem_admissibleSet_iff Ω p).mp hp)] with x hgx hux hpx
    rw [hgx]
    have hdiv_lo : -(1 / τ) ≤ (p.1 x - u_prev x) / τ := by
      rw [show -(1 / τ) = (-1) / τ by ring, div_le_div_iff_of_pos_right hτ]; linarith [hpx.1, hux.2]
    have hdiv_hi : (p.1 x - u_prev x) / τ ≤ 1 / τ := by
      rw [div_le_div_iff_of_pos_right hτ]; linarith [hpx.2.1, hpx.2.2, hux.1]
    exact abs_le.mpr ⟨by linarith [clampedMobility_nonneg (p.1 x) (p.2 x)],
      by linarith [clampedMobility_le_one (p.1 x) (p.2 x)]⟩
  have hw_pos : ∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w x * W1p.value φ x)) =
        ∫ x in (Ω : Set E), g x * W1p.value φ x := fun φ ↦ by
    refine (stepBilin_operatorS1H1_eq_inner Ω hτ u_prev p φ).trans ?_
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm])
  have hw_neg : ∀ φ : W1p volume Ω 2,
      (∫ x in (Ω : Set E),
          ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient (-w) x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value (-w) x * W1p.value φ x)) =
        ∫ x in (Ω : Set E), (-g) x * W1p.value φ x := fun φ ↦ by
    have hlhs : (∫ x in (Ω : Set E),
        ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient (-w) x, W1p.gradient φ x⟫_ℝ +
          τ * W1p.value (-w) x * W1p.value φ x)) = -∫ x in (Ω : Set E),
          ((τ + clampedMobility (p.1 x) (p.2 x)) * ⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ +
            τ * W1p.value w x * W1p.value φ x) := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (W1p.gradient w), W1p.value_neg_ae w] with x hg hv
      rw [W1p.gradient_neg, hg, Pi.neg_apply, hv, Pi.neg_apply, inner_neg_left]; ring
    have hrhs : (∫ x in (Ω : Set E), (-g) x * W1p.value φ x) =
        -∫ x in (Ω : Set E), g x * W1p.value φ x := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg g] with x hgn; rw [hgn, Pi.neg_apply, neg_mul]
    rw [hlhs, hrhs, hw_pos φ]
  have hup := operatorS1H1_ae_le_of_rhs_le Ω hτ hM
    (hg_abs.mono fun _ hx ↦ (le_abs_self _).trans hx) hw_pos
  have hlo := operatorS1H1_ae_le_of_rhs_le Ω hτ hM
    (by filter_upwards [hg_abs, Lp.coeFn_neg g] with x hx hgn
        rw [hgn, Pi.neg_apply]; exact (neg_le_abs _).trans hx) hw_neg
  filter_upwards [hup, hlo, W1p.value_neg_ae w] with x h1 h2 hvn
  rw [hvn, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end StampacchiaBound

end Papers.arxiv_2407_11228

end
