module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.GaussianSchemes
public import Papers.arxiv_2406_08938.KalmanWasserstein
public import Papers.arxiv_2406_08938.VariationalDuality
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Barycenter
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Covariance

/-!
# Counterexamples for Source Discrepancies (`arXiv:2406.08938`)

Machine-checked counterexamples on canonical carriers satisfying all standing and local
assumptions of the paper (`arXiv:2406.08938`, `arXiv:2406.08938`), paired with
the sharp repaired statements proved across the formalization
(`README.md#formalization-notes` #1–#7):

1. **`prop_ot_map_finite_convex_counterexample`** (`README.md#formalization-notes` #1;
   `appendix/mirror_descent.tex:32`, `prop:ot_map` item 2): for the normalized Lebesgue measure
   $\nu = \frac{1}{2}\mathrm{Leb}|_{[-1, 1]} \ll \mathrm{Leb}$ (`ν ∈ P₂,ac(ℝ)`) and standard
   Gaussian $\mu = \mathcal{N}(0, 1) \ll \mathrm{Leb}$ (`μ ∈ P₂,ac(ℝ)`) with invertible identity
   mirror map $\nabla_{\mathcal{W}_2}\phi(\mu) = \mathrm{id}$, no everywhere-real-valued convex
   function $v : \mathbb{R} \to \mathbb{R}$ differentiable `ν`-almost everywhere satisfies
   $\nu.\mathrm{map}(\nabla v) = \mu$: monotonicity of $v'$ bounds $v'(x)$ on $(-1, 1)$ by the
   finite one-sided slopes at $\pm 1$, whereas $\mathcal{N}(0, 1)$ assigns positive mass to every
   complement $[-B, B]^c$. The sharp Brenier statement with extended-real potentials
   $u, v : E \to \overline{\mathbb{R}}$ (`EReal`) is proved in
   `exists_unique_bregmanOptimalCoupling`.
2. **`uncentered_interaction_not_supercoercive`** (`README.md#formalization-notes` #2;
   `appendix/relative_convexity.tex:84–96`): for
   $\mu = \mathcal{N}(0, 1) \in \mathcal{P}_2(\mathbb{R})$ and the $1$-strongly convex, even,
   smooth kernel $W(z) = \frac{1}{2} z^2$, the uncentered interaction functional
   $\phi_\mu^W(T) = \iint W(T(x) - T(y))\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(y)$ vanishes identically
   along nonzero constant maps $T_c(x) = c$, refuting supercoercivity on the full space $L^2(\mu)$.
   Supercoercivity holds on the centered subspace `centeredLpSubmodule`
   (`isSupercoercive_integral_interaction_centered`).
3. **`compact_support_ring_three_M_counterexample`** (`README.md#formalization-notes` #4;
   `appendix/applications.tex:74–77`): for the
   two-point probability measure $\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{1}$ supported
   in $\{x \in \mathbb{R} : x^2 \le M\}$ with $M = 1$ and the ring interaction kernel
   $W(z) = \frac{1}{4}z^4 - \frac{1}{2}z^2$ vs. $K_2(z) = \frac{1}{2}z^2$, both the pairwise
   Hessian inequality $v^\top \nabla^2 W(x - x') v \le 3 M \|v\|^2$ and the lifted $L^2(\mu)$
   interaction Bregman bound
   $\mathsf{D}_{\phi_\mu^W}(T, S) \le 3 M \mathsf{D}_{\phi_\mu^{K_2}}(T, S)$ fail because
   $\|x - x'\|^2 \le 4 M$ rather than $M$. The sharp constant $12 M$ (and $3 R^2$ on
   $\|z\| \le R$) is proved in `Applications.lean`.
4. **`precond_quartic_minus_sign_not_relSmooth_four`** (`README.md#formalization-notes` #5;
   `appendix/applications.tex:85` vs. `main.tex:392`): with $\Sigma = I_1$, writing $K_4^\Sigma(z)$
   with a minus sign $\frac{1}{4}(z^\top \Sigma^{-1} z)^2 - \frac{1}{2} z^\top \Sigma^{-1} z$
   makes $K_4^\Sigma$ non-convex and violates $4$-relative smoothness of $W^\Sigma$ on
   $\mathbb{R}$, confirming that the plus sign in `main.tex:392` (`precondQuarticKernel`) is the
   intended reference potential.
5. **`kalman_wasserstein_bregman_triangle_counterexample`** (`README.md#formalization-notes` #7;
   `appendix/mirror_descent.tex:303`): the state-dependent Kalman–Wasserstein functional
   $\phi(\eta)(T) = \phi_\eta^{C(\eta)}(T)$ with $C(\eta) = \mathrm{Cov}(\eta)^{-1}$ fails
   `assumption:min` (`SatisfiesBregmanTriangle`) on $\mu = \mathcal{N}(0, 4)$,
   $\rho = \mathcal{N}(0, 1)$, $\nu = \mathcal{N}(0, 9)$, where
   $\mathsf{D}_{\phi_\mu}(T_{\mathrm{opt}}, S) = \frac{1}{2} < 2 =
   \mathsf{D}_{\phi_\rho}(U_{\mathrm{opt}}, \mathrm{id})$. For a fixed SPD matrix $C$,
   `satisfiesBregmanTriangle_kalmanWasserstein_const` holds in `KalmanWasserstein.lean`.
6. See also `relative_smoothness_half_factor_counterexample` (`README.md#formalization-notes` #3;
   `appendix/proofs.tex:463,476,490`) and `pfbForward_noncommuting_transpose_witness`
   (`README.md#formalization-notes` #6; `appendix/proximal_gradient.tex:110,123,138`) in
   `GaussianSchemes.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section BrenierDomainCounterexample

/-- Normalized Lebesgue probability measure `(1 / 2) • volume.restrict (Icc (-1) 1)` on `ℝ`. -/
def uniformIccOne : Measure ℝ :=
  (ENNReal.ofReal (1 / 2 : ℝ)) • volume.restrict (Icc (-1 : ℝ) 1)

/-- `uniformIccOne` is a probability measure on `ℝ` absolutely continuous with respect to `volume`
and having finite second moment (`MemLp id 2 uniformIccOne`). -/
theorem uniformIccOne_properties :
    IsProbabilityMeasure uniformIccOne ∧
      uniformIccOne ≪ volume ∧
      MemLp id 2 uniformIccOne := by
  have huniv : uniformIccOne Set.univ = 1 := by
    simp only [uniformIccOne, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure uniformIccOne := ⟨huniv⟩
  have hac : uniformIccOne ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    simp only [uniformIccOne, smul_apply, smul_eq_mul]
    have hle : (volume.restrict (Icc (-1 : ℝ) 1)) s ≤ volume s := Measure.restrict_le_self s
    rw [hs0] at hle
    rw [nonpos_iff_eq_zero.1 hle, mul_zero]
  have hmem : MemLp id 2 uniformIccOne := by
    refine memLp_of_bounded (a := -1) (b := 1) ?_ aestronglyMeasurable_id 2
    rw [ae_iff]
    have hsub : {x : ℝ | x ∉ Icc (-1 : ℝ) 1} = (Icc (-1 : ℝ) 1)ᶜ := rfl
    simp only [id_eq, hsub, uniformIccOne, smul_apply,
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, smul_zero]
  exact ⟨hprob, hac, hmem⟩

/-- **Counterexample 1 (`appendix/mirror_descent.tex:32`, `prop:ot_map` item 2)**:
With `μ = gaussianReal 0 1` (`μ ≪ volume`, `MemLp id 2 μ`), `ν = uniformIccOne` (`ν ≪ volume`,
`MemLp id 2 ν`), and invertible mirror map `∇_{W_2} φ(μ) = id` (for `φ(ρ) = (1/2) ∫ x^2 dρ`),
there is **no** everywhere-real-valued convex function `v : ℝ → ℝ` differentiable `ν`-almost
everywhere whose gradient `deriv v` pushes `ν` forward to `μ`. Every optimal Brenier potential
from bounded-support `ν` to full-support `μ` must take the value `+∞` outside `[-1, 1]`
(`v : ℝ → EReal`, as in `exists_unique_bregmanOptimalCoupling`). -/
theorem prop_ot_map_finite_convex_counterexample :
    (gaussianReal 0 1 ≪ volume ∧ MemLp id 2 (gaussianReal 0 1)) ∧
    (IsProbabilityMeasure uniformIccOne ∧ uniformIccOne ≪ volume ∧ MemLp id 2 uniformIccOne) ∧
    ¬ ∃ v : ℝ → ℝ, ConvexOn ℝ Set.univ v ∧
        (∀ᵐ x ∂uniformIccOne, DifferentiableAt ℝ v x) ∧
        uniformIccOne.map (deriv v) = gaussianReal 0 1 := by
  refine ⟨⟨gaussianReal_absolutelyContinuous 0 one_ne_zero, memLp_id_gaussianReal 2⟩,
    uniformIccOne_properties, ?_⟩
  rintro ⟨v, hv_conv, hv_diff, hmap⟩
  set B : ℝ := max (|v (-1) - v (-2)|) (|v 2 - v 1|)
  have hae_Ioo : ∀ᵐ x ∂uniformIccOne, x ∈ Ioo (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {x : ℝ | x ∉ Ioo (-1 : ℝ) 1} = (Ioo (-1 : ℝ) 1)ᶜ := rfl
    have hcompl : (Ioo (-1 : ℝ) 1)ᶜ ∩ Icc (-1 : ℝ) 1 = {-1, 1} := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm h3 (not_lt.1 fun hlt2 ↦ h1 ⟨hlt, hlt2⟩))
      · rintro (rfl | rfl) <;> norm_num
    rw [hset]
    simp only [uniformIccOne, smul_apply, Measure.restrict_apply isOpen_Ioo.measurableSet.compl,
      hcompl, ((Set.countable_singleton (1 : ℝ)).insert (-1)).measure_zero volume, smul_zero]
  have hae_bound : ∀ᵐ x ∂uniformIccOne, deriv v x ∈ Icc (-B) B := by
    filter_upwards [hv_diff, hae_Ioo] with x hxd hx
    have h_low : v (-1) - v (-2) ≤ deriv v x := by
      have hs1 := hv_conv.slope_le_deriv (mem_univ (-1)) (mem_univ x) hx.1 hxd
      have hs2 := hv_conv.slope_mono (mem_univ (-1))
        ⟨mem_univ (-2), by simp⟩
        ⟨mem_univ x, by simp; linarith [hx.1]⟩
        (by linarith [hx.1])
      rw [slope_comm v (-1) (-2), slope_def_field, slope_def_field] at hs2
      rw [slope_def_field] at hs1
      linarith [hs2.trans hs1]
    have h_high : deriv v x ≤ v 2 - v 1 := by
      have hs1 := hv_conv.deriv_le_slope (mem_univ x) (mem_univ 1) hx.2 hxd
      have hs2 := hv_conv.slope_mono (mem_univ 1)
        ⟨mem_univ x, by simp; linarith [hx.2]⟩
        ⟨mem_univ 2, by simp⟩
        (by linarith [hx.2])
      rw [slope_comm v 1 x, slope_def_field, slope_def_field] at hs2
      rw [slope_def_field] at hs1
      linarith [hs1.trans hs2]
    refine ⟨?_, ?_⟩
    · have := neg_abs_le (v (-1) - v (-2))
      have := le_max_left (|v (-1) - v (-2)|) (|v 2 - v 1|)
      linarith
    · have := le_abs_self (v 2 - v 1)
      have := le_max_right (|v (-1) - v (-2)|) (|v 2 - v 1|)
      linarith
  have hcompl_zero : (uniformIccOne.map (deriv v)) (Ioi B) = 0 := by
    rw [Measure.map_apply (measurable_deriv v) measurableSet_Ioi]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae_bound)
    intro hmem
    exact not_le_of_gt hx hmem.2
  rw [hmap] at hcompl_zero
  have hvol_zero : volume (Ioi B) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hcompl_zero
  have h1 : volume (Ioc B (B + 1)) = 0 := measure_mono_null Ioc_subset_Ioi_self hvol_zero
  rw [Real.volume_Ioc, add_sub_cancel_left] at h1
  norm_num at h1

end BrenierDomainCounterexample

section UncenteredInteractionSupercoercivity

/-- **Counterexample 2 (`appendix/relative_convexity.tex:84–96`)**:
For `μ = gaussianReal 0 1` and the `1`-strongly convex, even, differentiable kernel
`W(z) = (1 / 2) * z ^ 2`, the uncentered interaction functional
`φ_μ^W(T) = ∫ z, W (T z.1 - T z.2) ∂(μ.prod μ)` vanishes on every constant map `T_c(x) = c` while
`‖T_c‖ = |c| → ∞`, so `φ_μ^W` is **not** supercoercive on `Lp ℝ 2 μ` (unlike its restriction to
`centeredLpSubmodule` in `isSupercoercive_integral_interaction_centered`). -/
theorem uncentered_interaction_not_supercoercive :
    let μ : Measure ℝ := gaussianReal 0 1
    let W : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    IsProbabilityMeasure μ ∧
    StrongConvexOn Set.univ 1 W ∧
    (∀ z : ℝ, W (-z) = W z) ∧
    Differentiable ℝ W ∧
    ¬ VariationalAnalysis.IsSupercoercive
        (fun T : Lp ℝ 2 μ ↦ ((∫ z : ℝ × ℝ, W (T z.1 - T z.2) ∂(μ.prod μ) : ℝ) : EReal)) := by
  intro μ W
  have hW_sc : StrongConvexOn Set.univ 1 W := by
    rw [strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) convex_univ using 1
    ext x
    simp only [W, Real.norm_eq_abs, sq_abs]
    ring
  have hW_even : ∀ z : ℝ, W (-z) = W z := fun z ↦ by simp [W]
  have hW_diff : Differentiable ℝ W := by fun_prop
  refine ⟨inferInstance, hW_sc, hW_even, hW_diff, fun hsuper ↦ ?_⟩
  obtain ⟨R, hR⟩ := (VariationalAnalysis.isSupercoercive_iff.1 hsuper) 1
  set c : ℝ := max R 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  set Tc : Lp ℝ 2 μ := (memLp_const (p := 2) (μ := μ) c).toLp (fun _ ↦ c)
  have hμ_ne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hTc_norm : ‖Tc‖ = c := by
    rw [Lp.norm_toLp, eLpNorm_const c (by norm_num) hμ_ne]
    simp [Real.eNorm_eq_ofReal hc_pos.le, ENNReal.toReal_ofReal hc_pos.le]
  have hle := hR Tc (hTc_norm ▸ le_max_left R 1)
  have hval_zero : ∫ z : ℝ × ℝ, W (Tc z.1 - Tc z.2) ∂(μ.prod μ) = 0 := by
    have hae1 : (Tc : ℝ → ℝ) =ᵐ[μ] fun _ ↦ c := (memLp_const c).coeFn_toLp
    have hae_prod : (fun z : ℝ × ℝ ↦ W (Tc z.1 - Tc z.2)) =ᵐ[μ.prod μ] fun _ ↦ 0 := by
      filter_upwards [
        Measure.quasiMeasurePreserving_fst.ae_eq_comp hae1,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hae1]
        with z hz1 hz2
      dsimp only [Function.comp_apply] at hz1 hz2
      simp [hz1, hz2, W]
    rw [integral_congr_ae hae_prod, integral_zero]
  rw [hval_zero, hTc_norm, one_mul, EReal.coe_le_coe_iff] at hle
  linarith

end UncenteredInteractionSupercoercivity

section CompactSupportRingBoundCounterexample

/-- Symmetric two-point probability measure `(1 / 2) • dirac (-1) + (1 / 2) • dirac 1` on `ℝ`,
supported on `{-1, 1} ⊆ {x | x ^ 2 ≤ 1}`. -/
def twoPointSymMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac (-1 : ℝ) +
    (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac (1 : ℝ)

private lemma integrable_and_integral_dirac (f : ℝ → ℝ) (a : ℝ) :
    Integrable f (Measure.dirac a) ∧ ∫ x, f x ∂Measure.dirac a = f a := by
  have hae : f =ᵐ[Measure.dirac a] fun _ ↦ f a := by
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {x : ℝ | ¬ f x = f a} ⊆ ({a} : Set ℝ)ᶜ := fun x hx hmem ↦ hx (by simp_all)
    refine measure_mono_null hset ?_
    rw [Measure.dirac_apply' a (isClosed_singleton (x := a)).measurableSet.compl,
      Set.indicator_of_notMem (by simp)]
  exact ⟨(integrable_const (f a)).congr hae.symm,
    (integral_congr_ae hae).trans (by simp [integral_const])⟩

private lemma integral_twoPointSymMeasure (f : ℝ → ℝ) :
    Integrable f twoPointSymMeasure ∧
      ∫ x, f x ∂twoPointSymMeasure = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  obtain ⟨hd1, hi1⟩ := integrable_and_integral_dirac f (-1)
  obtain ⟨hd2, hi2⟩ := integrable_and_integral_dirac f 1
  have hc : ENNReal.ofReal (1 / 2 : ℝ) < ⊤ := ENNReal.ofReal_lt_top
  have hint : Integrable f twoPointSymMeasure :=
    (hd1.smul_measure hc.ne).add_measure (hd2.smul_measure hc.ne)
  refine ⟨hint, ?_⟩
  dsimp only [twoPointSymMeasure]
  rw [integral_add_measure (hd1.smul_measure hc.ne) (hd2.smul_measure hc.ne),
    integral_smul_measure, integral_smul_measure, hi1, hi2]
  simp [smul_eq_mul]

/-- **Counterexample 3 (`appendix/applications.tex:74–77`)**:
Let `M = 1`, `W(z) = (1 / 4) * z ^ 4 - (1 / 2) * z ^ 2`, `K₂(z) = (1 / 2) * z ^ 2`, and
`μ = twoPointSymMeasure`. Every `x` in the support of `μ` satisfies `x ^ 2 ≤ M`, yet:
1. For `x = 1`, `x' = -1`, `z = x - x' = 2`, and `v = 1`, the second derivative quadratic form
   `2 * (z * v) ^ 2 + (z ^ 2 - 1) * v ^ 2 = 11` strictly exceeds `3 * M * v ^ 2 = 3` (whereas
   `12 * M * v ^ 2 = 12` holds).
2. For the identity and scaled maps `S(x) = x` and `T(x) = (9 / 10) * x` (both bounded in square
   by `M = 1`), the interaction Bregman divergence
   `(1 / 2) * ∬ D_W(T x - T x', S x - S x') d(μ ⊗ μ)` strictly exceeds `3 * M` times
   `(1 / 2) * ∬ D_{K₂}(T x - T x', S x - S x') d(μ ⊗ μ)`. -/
theorem compact_support_ring_three_M_counterexample :
    let M : ℝ := 1
    let W : ℝ → ℝ := fun z ↦ (1 / 4 : ℝ) * z ^ 4 - (1 / 2 : ℝ) * z ^ 2
    let K₂ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let dW : ℝ → ℝ → ℝ := fun z w ↦ W z - W w - ((w ^ 2 - 1) * w) * (z - w)
    let dK₂ : ℝ → ℝ → ℝ := fun z w ↦ K₂ z - K₂ w - w * (z - w)
    IsProbabilityMeasure twoPointSymMeasure ∧
    (∀ᵐ x ∂twoPointSymMeasure, x ^ 2 ≤ M) ∧
    (let x : ℝ := 1; let x' : ℝ := -1; let z : ℝ := x - x'; let v : ℝ := 1
     x ^ 2 ≤ M ∧ x' ^ 2 ≤ M ∧ 3 * M * v ^ 2 < 2 * (z * v) ^ 2 + (z ^ 2 - 1) * v ^ 2) ∧
    (let S : ℝ → ℝ := fun x ↦ x
     let T : ℝ → ℝ := fun x ↦ (9 / 10 : ℝ) * x
     (∀ᵐ x ∂twoPointSymMeasure, (S x) ^ 2 ≤ M ∧ (T x) ^ 2 ≤ M) ∧
     3 * M * ((1 / 2 : ℝ) * ∫ p : ℝ × ℝ, dK₂ (T p.1 - T p.2) (S p.1 - S p.2)
       ∂(twoPointSymMeasure.prod twoPointSymMeasure)) <
       (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, dW (T p.1 - T p.2) (S p.1 - S p.2)
         ∂(twoPointSymMeasure.prod twoPointSymMeasure)) := by
  intro M W K₂ dW dK₂
  have hprob : IsProbabilityMeasure twoPointSymMeasure := by
    refine ⟨?_⟩
    simp only [twoPointSymMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hae_twoPoint : ∀ {P : ℝ → Prop}, MeasurableSet {x | P x} →
      P (-1) → P 1 → ∀ᵐ x ∂twoPointSymMeasure, P x := by
    intro P hmeas hm1 hp1
    rw [ae_iff]
    have hm_compl : MeasurableSet {x : ℝ | ¬ P x} := hmeas.compl
    have hi1 : ({a : ℝ | ¬ P a}.indicator (1 : ℝ → ℝ≥0∞)) (-1) = 0 :=
      Set.indicator_of_notMem (by simp [hm1]) _
    have hi2 : ({a : ℝ | ¬ P a}.indicator (1 : ℝ → ℝ≥0∞)) 1 = 0 :=
      Set.indicator_of_notMem (by simp [hp1]) _
    simp only [twoPointSymMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ hm_compl, hi1, hi2, smul_zero, add_zero]
  have hae_M : ∀ᵐ x ∂twoPointSymMeasure, x ^ 2 ≤ M := by
    refine hae_twoPoint ?_ (by norm_num [M]) (by norm_num [M])
    exact measurableSet_le (continuous_pow 2).measurable measurable_const
  refine ⟨hprob, hae_M, ⟨by norm_num [M], by norm_num [M], by norm_num [M]⟩, ?_⟩
  intro S T
  have hae_ST : ∀ᵐ x ∂twoPointSymMeasure, (S x) ^ 2 ≤ M ∧ (T x) ^ 2 ≤ M := by
    refine hae_twoPoint ?_ (by norm_num [S, T, M]) (by norm_num [S, T, M])
    exact (measurableSet_le (continuous_pow 2).measurable measurable_const).inter
      (measurableSet_le ((continuous_pow 2).comp (continuous_const.mul continuous_id)).measurable
        measurable_const)
  refine ⟨hae_ST, ?_⟩
  have eval_prod : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ∫ p : ℝ × ℝ, f p ∂(twoPointSymMeasure.prod twoPointSymMeasure) =
        (1 / 4 : ℝ) * (f (-1, -1) + f (-1, 1) + f (1, -1) + f (1, 1)) := by
    intro f hf
    have : IsProbabilityMeasure twoPointSymMeasure := hprob
    have hint_prod : Integrable f (twoPointSymMeasure.prod twoPointSymMeasure) := by
      set C : ℝ := max (max ‖f (-1, -1)‖ ‖f (-1, 1)‖) (max ‖f (1, -1)‖ ‖f (1, 1)‖)
      have hae_bdd : ∀ᵐ p ∂(twoPointSymMeasure.prod twoPointSymMeasure), ‖f p‖ ≤ C := by
        have h1 : ∀ᵐ x ∂twoPointSymMeasure, x = -1 ∨ x = 1 := by
          refine hae_twoPoint ?_ (Or.inl rfl) (Or.inr rfl)
          exact (measurableSet_singleton (-1)).union (measurableSet_singleton 1)
        have hfst : ∀ᵐ p ∂(twoPointSymMeasure.prod twoPointSymMeasure), p.1 = -1 ∨ p.1 = 1 :=
          Measure.quasiMeasurePreserving_fst.tendsto_ae h1
        have hsnd : ∀ᵐ p ∂(twoPointSymMeasure.prod twoPointSymMeasure), p.2 = -1 ∨ p.2 = 1 :=
          Measure.quasiMeasurePreserving_snd.tendsto_ae h1
        filter_upwards [hfst, hsnd] with ⟨x, y⟩ hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      exact Integrable.of_bound hf.aestronglyMeasurable C hae_bdd
    rw [integral_prod _ hint_prod]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, f (x, y) ∂twoPointSymMeasure =
        (1 / 2 : ℝ) * f (x, -1) + (1 / 2 : ℝ) * f (x, 1) := fun x ↦
      (integral_twoPointSymMeasure (fun y ↦ f (x, y))).2
    simp_rw [hinner]
    rw [(integral_twoPointSymMeasure
      (fun x ↦ (1 / 2 : ℝ) * f (x, -1) + (1 / 2 : ℝ) * f (x, 1))).2]
    ring
  rw [eval_prod _ (by fun_prop), eval_prod _ (by fun_prop)]
  dsimp only [dK₂, K₂, dW, W, T, S, M]
  norm_num

end CompactSupportRingBoundCounterexample

section PreconditionedQuarticSignCounterexample

/-- **Counterexample 4 (`appendix/applications.tex:85` vs. `main.tex:392`)**:
In 1D with `Σ = 1`, writing `K₄^Σ(z) = (1 / 4) * z ^ 4 - (1 / 2) * z ^ 2` (with a minus sign as in
`applications.tex:85`, instead of `(1 / 4) * z ^ 4 + (1 / 2) * z ^ 2` as in `main.tex:392`) makes
`K₄^Σ` **non-convex** on `ℝ` (`D_{K₄^Σ}(1 / 2, 0) < 0`), and
`W^Σ(z) = (1 / 4) * z ^ 4 - (1 / 2) * z ^ 2` fails to be `4`-smooth relative to it
(`D_{W^Σ}(1 / 2, 0) > 4 * D_{K₄^Σ}(1 / 2, 0)`). -/
theorem precond_quartic_minus_sign_not_relSmooth_four :
    let K4_minus : ℝ → ℝ := fun z ↦ (1 / 4 : ℝ) * z ^ 4 - (1 / 2 : ℝ) * z ^ 2
    ¬ ConvexOn ℝ Set.univ K4_minus ∧
      ¬ IsRelSmoothOn Set.univ 4 K4_minus K4_minus := by
  intro K4_minus
  have hd0 : HasGateauxDerivAt K4_minus (innerSL ℝ (0 : ℝ)) 0 := by
    have hf : HasDerivAt K4_minus 0 0 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 4 - (1 / 2 : ℝ) * z ^ 2)
          ((1 / 4 : ℝ) * (4 * (0 : ℝ) ^ 3) - (1 / 2 : ℝ) * (2 * (0 : ℝ) ^ 1)) 0 :=
        (((hasDerivAt_pow 4 (0 : ℝ)).const_mul (1 / 4 : ℝ)).sub
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)))
      exact h1.congr_deriv (by norm_num)
    have hfd : HasFDerivAt K4_minus (innerSL ℝ (0 : ℝ)) 0 := by
      convert hf.hasFDerivAt using 1
      ext
      simp
    exact hfd.hasGateauxDerivAt
  have hdiv_neg : gateauxBregmanDiv K4_minus (1 / 2 : ℝ) 0 = -7 / 64 := by
    rw [gateauxBregmanDiv_eq_of_hasGateauxDerivAt hd0]
    simp only [K4_minus, inner_zero_left, sub_zero]
    norm_num
  have hdiff : ∀ z : ℝ, GateauxDifferentiableAt ℝ K4_minus z := fun z ↦
    ((by fun_prop : DifferentiableAt ℝ K4_minus z)).hasFDerivAt.hasGateauxDerivAt
      |>.gateauxDifferentiableAt
  refine ⟨fun hconv ↦ ?_, fun hsmooth ↦ ?_⟩
  · have hnn := (convexOn_iff_gateauxBregmanDiv_nonneg hdiff).1 hconv (1 / 2 : ℝ) 0
    linarith
  · have hs := hsmooth (1 / 2 : ℝ) (mem_univ _) 0 (mem_univ _)
    linarith

end PreconditionedQuarticSignCounterexample

section KalmanWassersteinTriangleCounterexample

open TauCeti TauCeti.Probability
open scoped MatrixOrder

private lemma kalmanCovInv_gaussianWassersteinLaw_smul_one {c : ℝ} (hc : 0 < c) :
    kalmanCovInv (gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin 1))
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hS : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  rw [kalmanCovInv_def, gaussianWassersteinLaw_coe,
    covMatrix_multivariateGaussian 0 hS.posSemidef]
  exact Matrix.inv_eq_left_inv
    (by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc.ne', one_smul])

private lemma pushforwardMeasure_smul_idLp_gaussianWassersteinLaw
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosSemidef) (c : ℝ) :
    pushforwardMeasure (gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin 1)) S)
      (c • idLp (gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin 1)) S)) =
      gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin 1)) (c ^ 2 • S) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let η := gaussianWassersteinLaw (0 : E) S
  have hae : ((c • idLp η : Lp E 2 ((η : ProbabilityMeasure E) : Measure E)) : E → E) =ᵐ[
      ((η : ProbabilityMeasure E) : Measure E)] fun z ↦ (0 : E) + c • z := by
    filter_upwards [Lp.coeFn_smul c (idLp η), idLp_ae_eq η] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, id_eq, zero_add]
  apply WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardMeasure, Measure.map_congr hae, gaussianWassersteinLaw_coe,
    gaussianWassersteinLaw_coe, map_add_smul_multivariateGaussian 0 hS 0 c, smul_zero, add_zero]

private lemma norm_sq_idLp_gaussianWassersteinLaw_smul_one {c : ℝ} (hc : 0 ≤ c) :
    ‖idLp (gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin 1))
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))‖ ^ 2 = c := by
  let E := EuclideanSpace ℝ (Fin 1)
  let S : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let η := gaussianWassersteinLaw (0 : E) S
  have hS : S.PosSemidef := Matrix.PosDef.one.posSemidef.smul hc
  have h1 : ∫ x : E, ⟪x, x⟫_ℝ ∂(multivariateGaussian 0 S) =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * S).trace := by
    have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (multivariateGaussian 0 S) IsGaussian.memLp_two_id (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian 0 hS] at h
    simpa only [sub_zero, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_comm] using h
  have h2 : ‖idLp η‖ ^ 2 = ∫ x : E, ⟪x, x⟫_ℝ ∂(multivariateGaussian 0 S) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← gaussianWassersteinLaw_coe (0 : E) S]
    exact integral_congr_ae ((idLp_ae_eq η).mono fun x hx ↦ by dsimp only; rw [hx, id_eq])
  rw [h2, h1, Matrix.one_mul]
  simp [S, Matrix.trace_smul]

private lemma norm_sq_eq_norm_sq_idLp_of_pushforward
    {α β : WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))}
    {T : Lp (EuclideanSpace ℝ (Fin 1)) 2
      ((α : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))}
    (hT : pushforwardMeasure α T = β) : ‖T‖ ^ 2 = ‖idLp β‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 1)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  have hmap : ((β : ProbabilityMeasure E) : Measure E) =
      ((α : ProbabilityMeasure E) : Measure E).map T := by
    rw [← hT, coe_pushforwardMeasure]
  have hid : ∫ y : E, ⟪(idLp β) y, (idLp β) y⟫_ℝ ∂((β : ProbabilityMeasure E) : Measure E) =
      ∫ y : E, ⟪y, y⟫_ℝ ∂((β : ProbabilityMeasure E) : Measure E) :=
    integral_congr_ae ((idLp_ae_eq β).mono fun y hy ↦ by dsimp only; rw [hy, id_eq])
  rw [hid, hmap, integral_map (Lp.aestronglyMeasurable T).aemeasurable
    (continuous_id.inner continuous_id).aestronglyMeasurable]

private lemma gateauxBregmanDiv_kalmanEnergy_smul_one (a : ℝ)
    (η : WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
    (T S : Lp (EuclideanSpace ℝ (Fin 1)) 2
      ((η : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))) :
    gateauxBregmanDiv (kalmanEnergy (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) η) T S =
      (1 / 2 : ℝ) * a * ‖T - S‖ ^ 2 := by
  have hH : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (isSelfAdjoint_iff.2 (star_trivial a))
  rw [gateauxBregmanDiv_kalmanWasserstein hH]
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 1),
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v = a • v := fun v ↦ by simp
  simp_rw [hlin, real_inner_smul_right]
  rw [integral_const_mul]
  have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪T x - S x, T x - S x⟫_ℝ) =ᵐ[
      ((η : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ ⟪(T - S : Lp (EuclideanSpace ℝ (Fin 1)) 2
        ((η : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))) x,
        (T - S : Lp (EuclideanSpace ℝ (Fin 1)) 2
          ((η : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub T S] with x hx
    rw [hx, Pi.sub_apply]
  rw [integral_congr_ae hae, ← L2.inner_def, real_inner_self_eq_norm_sq, mul_assoc]

/-- **Counterexample 5 (`README.md#formalization-notes` #7; `appendix/mirror_descent.tex:303`)**:
For the state-dependent Kalman–Wasserstein functional `φ(η) := kalmanEnergy (kalmanCovInv η) η`
on `E = EuclideanSpace ℝ (Fin 1)`, taking `μ = N(0, 4)`, `ρ = N(0, 1)`, `ν = N(0, 9)` (all
absolutely continuous wrt `volume` with positive-definite inverse covariances), `S = (1 / 2) • id`
pushes `μ` to `ρ`, `T_opt = (3 / 2) • id` is Bregman-optimal from `μ` to `ν`, and
`U_opt = 3 • id` is Bregman-optimal from `ρ` to `ν`, yet
`D_{φ μ}(T_opt, S) = 1 / 2 < 2 = D_{φ ρ}(U_opt, id)`, refuting `SatisfiesBregmanTriangle φ`. -/
theorem kalman_wasserstein_bregman_triangle_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : ∀ η : WassersteinSpace 2 E,
        Lp E 2 ((η : ProbabilityMeasure E) : Measure E) → ℝ :=
      fun η ↦ kalmanEnergy (kalmanCovInv η) η
    let μ : WassersteinSpace 2 E :=
      gaussianWassersteinLaw (0 : E) ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let ρ : WassersteinSpace 2 E :=
      gaussianWassersteinLaw (0 : E) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let ν : WassersteinSpace 2 E :=
      gaussianWassersteinLaw (0 : E) ((9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) := (1 / 2 : ℝ) • idLp μ
    let T_opt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) := (3 / 2 : ℝ) • idLp μ
    let U_opt : Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E) := (3 : ℝ) • idLp ρ
    ((μ : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 ((4 : ℝ) • 1) ∧
    ((ρ : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 1 ∧
    ((ν : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 ((9 : ℝ) • 1) ∧
    ((μ : ProbabilityMeasure E) : Measure E) ≪ volume ∧
    ((ρ : ProbabilityMeasure E) : Measure E) ≪ volume ∧
    ((ν : ProbabilityMeasure E) : Measure E) ≪ volume ∧
    (kalmanCovInv μ).PosDef ∧ (kalmanCovInv ρ).PosDef ∧ (kalmanCovInv ν).PosDef ∧
    pushforwardMeasure μ S = ρ ∧
    IsBregmanTransportMin φ μ ν T_opt ∧
    IsBregmanTransportMin φ ρ ν U_opt ∧
    gateauxBregmanDiv (φ ρ) U_opt (idLp ρ) = 2 ∧
    gateauxBregmanDiv (φ μ) T_opt S = 1 / 2 ∧
    ¬ SatisfiesBregmanTriangle φ := by
  intro E φ μ ρ ν S T_opt U_opt
  have hS4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hS1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hS9 : ((9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hμ_eq : ((μ : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 ((4 : ℝ) • 1) :=
    gaussianWassersteinLaw_coe 0 ((4 : ℝ) • 1)
  have hρ_eq : ((ρ : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 1 :=
    gaussianWassersteinLaw_coe 0 1
  have hν_eq : ((ν : ProbabilityMeasure E) : Measure E) = multivariateGaussian 0 ((9 : ℝ) • 1) :=
    gaussianWassersteinLaw_coe 0 ((9 : ℝ) • 1)
  have hμ_ac : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume := by
    rw [hμ_eq, multivariateGaussian_eq_withDensity hS4 0]
    exact withDensity_absolutelyContinuous volume _
  have hρ_ac : ((ρ : ProbabilityMeasure E) : Measure E) ≪ volume := by
    rw [hρ_eq, multivariateGaussian_eq_withDensity hS1 0]
    exact withDensity_absolutelyContinuous volume _
  have hν_ac : ((ν : ProbabilityMeasure E) : Measure E) ≪ volume := by
    rw [hν_eq, multivariateGaussian_eq_withDensity hS9 0]
    exact withDensity_absolutelyContinuous volume _
  have hCμ_pos : (kalmanCovInv μ).PosDef := posDef_kalmanCovInv_of_absolutelyContinuous hμ_ac
  have hCρ_pos : (kalmanCovInv ρ).PosDef := posDef_kalmanCovInv_of_absolutelyContinuous hρ_ac
  have hCν_pos : (kalmanCovInv ν).PosDef := posDef_kalmanCovInv_of_absolutelyContinuous hν_ac
  have hCμ : kalmanCovInv μ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simpa [one_div] using kalmanCovInv_gaussianWassersteinLaw_smul_one (c := 4) (by norm_num)
  have hCρ : kalmanCovInv ρ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := kalmanCovInv_gaussianWassersteinLaw_smul_one (c := 1) one_pos
    simpa using h
  have hS_push : pushforwardMeasure μ S = ρ := by
    have h := pushforwardMeasure_smul_idLp_gaussianWassersteinLaw hS4.posSemidef (1 / 2 : ℝ)
    have hcov : (1 / 2 : ℝ) ^ 2 • ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      rw [smul_smul]; norm_num
    simpa only [μ, ρ, S, hcov] using h
  have hT_push : pushforwardMeasure μ T_opt = ν := by
    have h := pushforwardMeasure_smul_idLp_gaussianWassersteinLaw hS4.posSemidef (3 / 2 : ℝ)
    have hcov : (3 / 2 : ℝ) ^ 2 • ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (9 : ℝ) • 1 := by
      rw [smul_smul]; norm_num
    simpa only [μ, ν, T_opt, hcov] using h
  have hU_push : pushforwardMeasure ρ U_opt = ν := by
    have h := pushforwardMeasure_smul_idLp_gaussianWassersteinLaw hS1.posSemidef (3 : ℝ)
    have hcov : (3 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (9 : ℝ) • 1 := by norm_num
    simpa only [ρ, ν, U_opt, hcov] using h
  have hnμ : ‖idLp μ‖ ^ 2 = 4 := norm_sq_idLp_gaussianWassersteinLaw_smul_one (c := 4) (by norm_num)
  have hnρ : ‖idLp ρ‖ ^ 2 = 1 := by
    have h := norm_sq_idLp_gaussianWassersteinLaw_smul_one (c := 1) zero_le_one
    rwa [one_smul] at h
  have hnν : ‖idLp ν‖ ^ 2 = 9 := norm_sq_idLp_gaussianWassersteinLaw_smul_one (c := 9) (by norm_num)
  have hnorm_idμ : ‖idLp μ‖ = 2 := by nlinarith [norm_nonneg (idLp μ)]
  have hnorm_idρ : ‖idLp ρ‖ = 1 := by nlinarith [norm_nonneg (idLp ρ)]
  have hdivμ (T Q : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
      gateauxBregmanDiv (φ μ) T Q = (1 / 8 : ℝ) * ‖T - Q‖ ^ 2 := by
    dsimp only [φ]
    rw [hCμ, gateauxBregmanDiv_kalmanEnergy_smul_one (1 / 4 : ℝ) μ T Q]
    ring
  have hdivρ (U Q : Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E)) :
      gateauxBregmanDiv (φ ρ) U Q = (1 / 2 : ℝ) * ‖U - Q‖ ^ 2 := by
    dsimp only [φ]
    rw [hCρ, gateauxBregmanDiv_kalmanEnergy_smul_one (1 : ℝ) ρ U Q]
    ring
  have hT_div_val : gateauxBregmanDiv (φ μ) T_opt (idLp μ) = 1 / 8 := by
    rw [hdivμ, show T_opt - idLp μ = (1 / 2 : ℝ) • idLp μ by
      dsimp only [T_opt]; module]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hnμ]
    norm_num
  have hT_min : IsBregmanTransportMin φ μ ν T_opt := by
    refine ⟨hT_push, fun T hT ↦ ?_⟩
    have hnT2 : ‖T‖ ^ 2 = 9 := (norm_sq_eq_norm_sq_idLp_of_pushforward hT).trans hnν
    have hnT : ‖T‖ = 3 := by nlinarith [norm_nonneg T]
    have hcs : ⟪T, idLp μ⟫_ℝ ≤ ‖T‖ * ‖idLp μ‖ := real_inner_le_norm T (idLp μ)
    rw [hnT, hnorm_idμ] at hcs
    have hsq_lb : 1 ≤ ‖T - idLp μ‖ ^ 2 := by
      rw [norm_sub_sq_real, hnT2, hnμ]
      linarith
    rw [hT_div_val, hdivμ]
    linarith
  have hU_div_val : gateauxBregmanDiv (φ ρ) U_opt (idLp ρ) = 2 := by
    rw [hdivρ, show U_opt - idLp ρ = (2 : ℝ) • idLp ρ by
      dsimp only [U_opt]; module]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hnρ]
    norm_num
  have hU_min : IsBregmanTransportMin φ ρ ν U_opt := by
    refine ⟨hU_push, fun U hU ↦ ?_⟩
    have hnU2 : ‖U‖ ^ 2 = 9 := (norm_sq_eq_norm_sq_idLp_of_pushforward hU).trans hnν
    have hnU : ‖U‖ = 3 := by nlinarith [norm_nonneg U]
    have hcs : ⟪U, idLp ρ⟫_ℝ ≤ ‖U‖ * ‖idLp ρ‖ := real_inner_le_norm U (idLp ρ)
    rw [hnU, hnorm_idρ] at hcs
    have hsq_lb : 4 ≤ ‖U - idLp ρ‖ ^ 2 := by
      rw [norm_sub_sq_real, hnU2, hnρ]
      linarith
    rw [hU_div_val, hdivρ]
    linarith
  have hTS_div_val : gateauxBregmanDiv (φ μ) T_opt S = 1 / 2 := by
    rw [hdivμ, show T_opt - S = idLp μ by dsimp only [T_opt, S]; module, hnμ]
    norm_num
  refine ⟨hμ_eq, hρ_eq, hν_eq, hμ_ac, hρ_ac, hν_ac, hCμ_pos, hCρ_pos, hCν_pos,
    hS_push, hT_min, hU_min, hU_div_val, hTS_div_val, fun htri ↦ ?_⟩
  have hle := htri μ ρ ν T_opt U_opt S hμ_ac hρ_ac hT_min hU_min hS_push
  linarith

end KalmanWassersteinTriangleCounterexample

end Papers.arxiv_2406_08938
