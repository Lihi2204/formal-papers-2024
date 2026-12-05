module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2409_09334.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Averaged Moment Generating Function (AMGF)

This module formalizes the Averaged Moment Generating Function (AMGF) $\Phi_{n,\lambda}(x)$
introduced in `arXiv:2409.09334v1` (`def: salf`, `lemma: AMGF_properties`, and the Haar-orthogonal
bridge for `lemma: salf to sg`), proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_09334.amgf`: the sphere-averaged exponential moment
  $\Phi_{n,\lambda}(x) = \mathbb{E}_{\ell \sim \mathbb{S}^{n-1}}[e^{\lambda \langle \ell, x
  \rangle}]$, with `amgf_def`, `amgf_apply`, positivity, trivial evaluations, evenness in
  $\lambda$, continuity, and measurability.
- `Papers.arxiv_2409_09334.amgf_linearIsometryEquiv`,
  `Papers.arxiv_2409_09334.amgf_mulVec_of_mem_orthogonal`: orthogonal rotation invariance.
- `Papers.arxiv_2409_09334.one_le_amgf`, `Papers.arxiv_2409_09334.amgf_le_amgf_of_norm_le`,
  `Papers.arxiv_2409_09334.amgf_mono_norm`: unit lower bound and radial monotonicity in $\|x\|$.
- `Papers.arxiv_2409_09334.integral_amgf_add_le`: sub-Gaussian decoupling inequality for
  $\mathbb{E}_w[\Phi_{n,\lambda}(x + w)]$.
- `Papers.arxiv_2409_09334.map_orthogonalHaarMeasure_toHomeomorphSphere`,
  `Papers.arxiv_2409_09334.map_inv_orthogonalHaarMeasure`,
  `Papers.arxiv_2409_09334.integral_exp_inner_orthogonalHaarMeasure`: pushforward of normalized
  Haar measure on $O(E)$ to the uniform sphere law and Haar representation of the AMGF.
- `Papers.arxiv_2409_09334.isSubGaussianVec_haar_prod_of_amgf_le`: Haar-rotation product
  sub-Gaussianity from an AMGF upper bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`):
- `\label{def: salf}`, `\label{eq: AMGF}`: `amgf`.
- `\label{lemma: AMGF_properties}`, `\label{app: lemma 4.1}`: `amgf_linearIsometryEquiv`,
  `amgf_mulVec_of_mem_orthogonal`, `one_le_amgf`, `amgf_le_amgf_of_norm_le`, `amgf_mono_norm`,
  `integral_amgf_add_le`.
- `\label{lemma: salf to sg}`, `\label{app: lemma 4.2}`:
  `map_orthogonalHaarMeasure_toHomeomorphSphere`, `integral_exp_inner_orthogonalHaarMeasure`,
  `isSubGaussianVec_haar_prod_of_amgf_le`.

## Formalization Notes

None (note that `one_le_amgf` carries `[Nontrivial E]` corresponding to $n \in \mathbb{N}_{>0}$ in
`def: salf`, since the uniform measure on $\mathbb{S}^{-1} = \emptyset$ has total mass $0$).
-/

public section

namespace Papers.arxiv_2409_09334

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Convex Topology Matrix

/-! ### 1. Definition and Basic Properties (`def: salf`) -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Averaged Moment Generating Function (AMGF):
$\Phi_{n,\lambda}(x) = \mathbb{E}_{\ell \sim \mathbb{S}(0,1)}[e^{\lambda \langle \ell, x
\rangle}]$. -/
noncomputable def amgf (lam : ℝ) (x : E) : ℝ :=
  ∫ l : Metric.sphere (0 : E) 1, Real.exp (lam * inner ℝ (l : E) x)
    ∂TauCeti.Probability.uniformSphereMeasure E

theorem amgf_def (lam : ℝ) (x : E) :
    amgf lam x =
      ∫ l : Metric.sphere (0 : E) 1, Real.exp (lam * inner ℝ (l : E) x)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [amgf]

@[simp, grind =]
theorem amgf_apply (lam : ℝ) (x : E) :
    amgf lam x =
      ∫ l : Metric.sphere (0 : E) 1, Real.exp (lam * inner ℝ (l : E) x)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [amgf]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exp_mul_inner_eq (lam : ℝ) (x l : E) :
    Real.exp (lam * inner ℝ l x) = Real.exp (inner ℝ (lam • x) l) := by
  rw [real_inner_smul_left, real_inner_comm]

private lemma integrable_exp_mul_inner (lam : ℝ) (x : E) :
    Integrable (fun l : Metric.sphere (0 : E) 1 ↦ Real.exp (lam * inner ℝ (l : E) x))
      (TauCeti.Probability.uniformSphereMeasure E) := by
  simpa only [exp_mul_inner_eq] using
    TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (lam • x)

private lemma integrable_cosh_mul_inner (lam : ℝ) (x : E) :
    Integrable (fun l : Metric.sphere (0 : E) 1 ↦ Real.cosh (lam * inner ℝ (l : E) x))
      (TauCeti.Probability.uniformSphereMeasure E) := by
  have h : (fun l : Metric.sphere (0 : E) 1 ↦ Real.cosh (lam * inner ℝ (l : E) x)) =
      fun l : Metric.sphere (0 : E) 1 ↦
        (Real.exp (lam * inner ℝ (l : E) x) + Real.exp ((-lam) * inner ℝ (l : E) x)) / 2 := by
    ext l
    rw [Real.cosh_eq, neg_mul]
  rw [h]
  exact ((integrable_exp_mul_inner lam x).add (integrable_exp_mul_inner (-lam) x)).div_const 2

/-- Nonnegativity of the AMGF: `0 ≤ amgf lam x` for all `lam : ℝ` and `x : E`. -/
theorem amgf_nonneg (lam : ℝ) (x : E) : 0 ≤ amgf lam x := by
  rw [amgf_def]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Strict positivity of the AMGF on any nontrivial finite-dimensional inner product space. -/
theorem amgf_pos [Nontrivial E] (lam : ℝ) (x : E) : 0 < amgf lam x := by
  rw [amgf_def]
  simpa only [exp_mul_inner_eq] using
    TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos (lam • x)

/-- Evaluation at `lam = 0`: `amgf 0 x = 1` on any nontrivial finite-dimensional inner product
space. -/
theorem amgf_zero_lam [Nontrivial E] (x : E) : amgf 0 x = 1 := by
  rw [amgf_def]
  simp

/-- Evaluation at `x = 0`: `amgf lam 0 = 1` on any nontrivial finite-dimensional inner product
space. -/
theorem amgf_zero_vec [Nontrivial E] (lam : ℝ) : amgf lam (0 : E) = 1 := by
  rw [amgf_def]
  simp

/-- Evenness of the AMGF in the scalar parameter: `amgf (-lam) x = amgf lam x`. -/
theorem amgf_neg (lam : ℝ) (x : E) : amgf (-lam) x = amgf lam x := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map f fun l hl ↦ by simpa using hl
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hcont : Continuous (fun l : Metric.sphere (0 : E) 1 ↦
      Real.exp (lam * inner ℝ (l : E) x)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    hg_meas.aemeasurable hcont.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  rw [amgf_def, amgf_def, hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l ↦ ?_)
  dsimp only
  have hcoe : (g l : E) = -(l : E) := rfl
  rw [hcoe, inner_neg_left, mul_neg, neg_mul]

/-- Antipodal symmetry expresses `amgf lam x` as the spherical integral of
`Real.cosh (lam * inner ℝ (l : E) x)`. -/
theorem amgf_eq_integral_cosh (lam : ℝ) (x : E) :
    amgf lam x =
      ∫ l : Metric.sphere (0 : E) 1, Real.cosh (lam * inner ℝ (l : E) x)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have h1 := integrable_exp_mul_inner lam x
  have h2 := integrable_exp_mul_inner (-lam) x
  have hcosh : (fun l : Metric.sphere (0 : E) 1 ↦ Real.cosh (lam * inner ℝ (l : E) x)) =
      fun l : Metric.sphere (0 : E) 1 ↦
        (Real.exp (lam * inner ℝ (l : E) x) + Real.exp ((-lam) * inner ℝ (l : E) x)) / 2 := by
    ext l
    rw [Real.cosh_eq, neg_mul]
  rw [hcosh, integral_div, integral_add h1 h2, ← amgf_def, ← amgf_def, amgf_neg]
  ring

/-- Joint continuity of `(lam, x) ↦ amgf lam x` on `ℝ × E`. -/
theorem continuous_amgf_prod : Continuous (fun p : ℝ × E ↦ amgf p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let C : ℝ := Real.exp ((|p₀.1| + 1) * (‖p₀.2‖ + 1))
  have hcont_p : ∀ l : Metric.sphere (0 : E) 1,
      Continuous (fun p : ℝ × E ↦ Real.exp (p.1 * inner ℝ (l : E) p.2)) := fun l ↦
    Real.continuous_exp.comp
      (continuous_fst.mul (continuous_const.inner continuous_snd))
  refine continuousAt_of_dominated (bound := fun _ : Metric.sphere (0 : E) 1 ↦ C) ?_ ?_
    (integrable_const C) (Filter.Eventually.of_forall fun l ↦ (hcont_p l).continuousAt)
  · exact Filter.Eventually.of_forall fun p ↦ (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))).aestronglyMeasurable
  · have hnhds : Metric.ball p₀.1 1 ×ˢ Metric.ball p₀.2 1 ∈ 𝓝 p₀ :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩
    refine Filter.eventually_of_mem hnhds fun p hp ↦ Filter.Eventually.of_forall fun l ↦ ?_
    have hp1 : |p.1| ≤ |p₀.1| + 1 := by
      have hd : |p.1 - p₀.1| < 1 := by simpa [Real.dist_eq] using hp.1
      calc |p.1| = |(p.1 - p₀.1) + p₀.1| := by ring_nf
        _ ≤ |p.1 - p₀.1| + |p₀.1| := abs_add_le _ _
        _ ≤ |p₀.1| + 1 := by linarith
    have hp2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      have hd : ‖p.2 - p₀.2‖ < 1 := by simpa [dist_eq_norm] using hp.2
      calc ‖p.2‖ = ‖(p.2 - p₀.2) + p₀.2‖ := by abel_nf
        _ ≤ ‖p.2 - p₀.2‖ + ‖p₀.2‖ := norm_add_le _ _
        _ ≤ ‖p₀.2‖ + 1 := by linarith
    have hl_norm : ‖(l : E)‖ = 1 := mem_sphere_zero_iff_norm.mp l.2
    have hinner : |inner ℝ (l : E) p.2| ≤ ‖p₀.2‖ + 1 := by
      calc |inner ℝ (l : E) p.2| ≤ ‖(l : E)‖ * ‖p.2‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2‖ := by rw [hl_norm, one_mul]
        _ ≤ ‖p₀.2‖ + 1 := hp2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc p.1 * inner ℝ (l : E) p.2 ≤ |p.1 * inner ℝ (l : E) p.2| := le_abs_self _
      _ = |p.1| * |inner ℝ (l : E) p.2| := abs_mul _ _
      _ ≤ (|p₀.1| + 1) * (‖p₀.2‖ + 1) :=
        mul_le_mul hp1 hinner (abs_nonneg _) (by positivity)

/-- Continuity of `x ↦ amgf lam x` for fixed `lam : ℝ`. -/
theorem continuous_amgf (lam : ℝ) : Continuous (amgf (E := E) lam) :=
  continuous_amgf_prod.comp (continuous_const.prodMk continuous_id)

/-- Borel measurability of `x ↦ amgf lam x` for fixed `lam : ℝ`. -/
theorem measurable_amgf (lam : ℝ) : Measurable (amgf (E := E) lam) :=
  (continuous_amgf (E := E) lam).measurable

end Definition

/-! ### 2. Properties of the AMGF (`lemma: AMGF_properties`, `app: lemma 4.1`) -/

section Properties

/-- Orthogonal (linear isometry) invariance of the AMGF: `amgf lam (Q x) = amgf lam x`. -/
theorem amgf_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (lam : ℝ) (Q : E ≃ₗᵢ[ℝ] F) (x : E) :
    amgf lam (Q x) = amgf lam x := by
  let qS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1 :=
    Subtype.map Q fun l hl ↦ by simpa using hl
  have hqS_meas : Measurable qS := Q.continuous.measurable.subtype_map _
  have hcont : Continuous (fun u : Metric.sphere (0 : F) 1 ↦
      Real.exp (lam * inner ℝ (u : F) (Q x))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    hqS_meas.aemeasurable hcont.aestronglyMeasurable
  rw [Q.map_uniformSphereMeasure] at hmap
  rw [amgf_def, amgf_def, hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l ↦ ?_)
  dsimp only
  have hcoe : (qS l : F) = Q (l : E) := rfl
  rw [hcoe, Q.inner_map_map]

/-- Euclidean orthogonal matrix invariance of the AMGF. -/
theorem amgf_mulVec_of_mem_orthogonal {n : ℕ} (lam : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    amgf lam (WithLp.toLp 2 (Q *ᵥ x.ofLp)) = amgf lam x := by
  let u : Matrix.unitaryGroup (Fin n) ℝ := ⟨Q, hQ⟩
  have h : WithLp.toLp 2 (Q *ᵥ x.ofLp) = Matrix.UnitaryGroup.toLinearIsometryEquiv u x :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply u x).symm
  rw [h]
  exact amgf_linearIsometryEquiv lam (Matrix.UnitaryGroup.toLinearIsometryEquiv u) x

section Monotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unit lower bound `1 ≤ amgf lam x` on any nontrivial finite-dimensional inner product space. -/
theorem one_le_amgf [Nontrivial E] (lam : ℝ) (x : E) : 1 ≤ amgf lam x := by
  rw [amgf_eq_integral_cosh]
  calc (1 : ℝ) = ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure E := by simp
    _ ≤ ∫ l : Metric.sphere (0 : E) 1, Real.cosh (lam * inner ℝ (l : E) x)
        ∂TauCeti.Probability.uniformSphereMeasure E :=
      integral_mono (integrable_const 1) (integrable_cosh_mul_inner lam x)
        fun l ↦ Real.one_le_cosh _

private lemma amgf_eq_integral_cosh_norm [Nontrivial E] (lam : ℝ) (z : E) :
    amgf lam z =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        Real.cosh (lam * (‖z‖ * (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          ⟨0, Module.finrank_pos⟩))
        ∂TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let d := Module.finrank ℝ E
  let i₀ : Fin d := ⟨0, Module.finrank_pos⟩
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval z i₀
  rw [← amgf_linearIsometryEquiv lam f z, amgf_eq_integral_cosh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hinner : inner ℝ (u : EuclideanSpace ℝ (Fin d)) (f z) =
      ‖z‖ * (u : EuclideanSpace ℝ (Fin d)) i₀ := by
    calc inner ℝ (u : EuclideanSpace ℝ (Fin d)) (f z)
        = inner ℝ (f (f.symm (u : EuclideanSpace ℝ (Fin d)))) (f z) := by
          rw [f.apply_symm_apply]
      _ = inner ℝ (f.symm (u : EuclideanSpace ℝ (Fin d))) z := f.inner_map_map _ _
      _ = inner ℝ z (f.symm (u : EuclideanSpace ℝ (Fin d))) := real_inner_comm _ _
      _ = ‖z‖ * f (f.symm (u : EuclideanSpace ℝ (Fin d))) i₀ := hf _
      _ = ‖z‖ * (u : EuclideanSpace ℝ (Fin d)) i₀ := by rw [f.apply_symm_apply]
  rw [hinner]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_cosh_norm_coord [Nontrivial E] (lam : ℝ) (z : E) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
        Real.cosh (lam * (‖z‖ * (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          ⟨0, Module.finrank_pos⟩)))
      (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  let d := Module.finrank ℝ E
  let i₀ : Fin d := ⟨0, Module.finrank_pos⟩
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval z i₀
  have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.cosh (lam * (‖z‖ * (u : EuclideanSpace ℝ (Fin d)) i₀))) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.cosh (lam * inner ℝ (u : EuclideanSpace ℝ (Fin d)) (f z)) := by
    ext u
    have hinner : inner ℝ (u : EuclideanSpace ℝ (Fin d)) (f z) =
        ‖z‖ * (u : EuclideanSpace ℝ (Fin d)) i₀ := by
      calc inner ℝ (u : EuclideanSpace ℝ (Fin d)) (f z)
          = inner ℝ (f (f.symm (u : EuclideanSpace ℝ (Fin d)))) (f z) := by
            rw [f.apply_symm_apply]
        _ = inner ℝ (f.symm (u : EuclideanSpace ℝ (Fin d))) z := f.inner_map_map _ _
        _ = inner ℝ z (f.symm (u : EuclideanSpace ℝ (Fin d))) := real_inner_comm _ _
        _ = ‖z‖ * f (f.symm (u : EuclideanSpace ℝ (Fin d))) i₀ := hf _
        _ = ‖z‖ * (u : EuclideanSpace ℝ (Fin d)) i₀ := by rw [f.apply_symm_apply]
    rw [hinner]
  rw [heq]
  exact integrable_cosh_mul_inner lam (f z)

/-- Radial monotonicity of the AMGF: if `‖x‖ ≤ ‖y‖`, then `amgf lam x ≤ amgf lam y`. -/
theorem amgf_le_amgf_of_norm_le (lam : ℝ) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    amgf lam x ≤ amgf lam y := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hempty : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun l ↦ by
      have hl : (l : E) = 0 := Subsingleton.elim _ _
      have hd : dist (l : E) 0 = 1 := mem_sphere.mp l.2
      rw [hl, dist_self] at hd
      exact zero_ne_one hd⟩
    rw [amgf_def, amgf_def, integral_of_isEmpty, integral_of_isEmpty]
  · let d := Module.finrank ℝ E
    let i₀ : Fin d := ⟨0, Module.finrank_pos⟩
    rw [amgf_eq_integral_cosh_norm lam x, amgf_eq_integral_cosh_norm lam y]
    refine integral_mono (integrable_cosh_norm_coord lam x) (integrable_cosh_norm_coord lam y)
      fun u ↦ Real.cosh_le_cosh.mpr ?_
    let t := (u : EuclideanSpace ℝ (Fin d)) i₀
    change |lam * (‖x‖ * t)| ≤ |lam * (‖y‖ * t)|
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg x),
      abs_of_nonneg (norm_nonneg y)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hxy (abs_nonneg t)) (abs_nonneg lam)

/-- Combined lower bound and radial monotonicity of the AMGF. -/
theorem amgf_mono_norm [Nontrivial E] (lam : ℝ) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    1 ≤ amgf lam x ∧ amgf lam x ≤ amgf lam y :=
  ⟨one_le_amgf lam x, amgf_le_amgf_of_norm_le lam hxy⟩

end Monotonicity

section Decoupling

private lemma integrable_and_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {B : ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nonneg : ∀ a, 0 ≤ f a) (hB : 0 ≤ B)
    (hlint : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ a, f a ∂μ ≤ B := by
  have hfin : HasFiniteIntegral f μ := by
    rw [HasFiniteIntegral]
    have heq : (fun a ↦ ‖f a‖ₑ) = fun a ↦ ENNReal.ofReal (f a) := by
      ext a
      exact Real.eNorm_of_nonneg (hf_nonneg a)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable f μ := ⟨hf_meas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ hf_nonneg)]
  exact hlint

/-- Sub-Gaussian decoupling property of the AMGF: for any sub-Gaussian random vector `w ~ subG(σ²)`
and deterministic vector `x`, `amgf lam (x + w ω)` is `P`-integrable and satisfies
$\mathbb{E}_w[\Phi_{n,\lambda}(x + w)] \le e^{\lambda^2 \sigma^2 / 2} \Phi_{n,\lambda}(x)$. -/
theorem integral_amgf_add_le {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (lam σ : ℝ) (x : E) {w : Ω → E}
    (hw_meas : AEMeasurable w P) (hw_subG : IsSubGaussianVec w σ P) :
    Integrable (fun ω ↦ amgf lam (x + w ω)) P ∧
      ∫ ω, amgf lam (x + w ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2) * amgf lam x := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let F : Ω × Metric.sphere (0 : E) 1 → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (lam * inner ℝ (p.2 : E) (x + w p.1)))
  have hF_meas : AEMeasurable F (P.prod μ) := by
    let g : E × Metric.sphere (0 : E) 1 → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (Real.exp (lam * inner ℝ (q.2 : E) (x + q.1)))
    have hg_cont : Continuous g :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        (continuous_inner.comp ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_const.add continuous_fst)))))
    have hpair : AEMeasurable (fun p : Ω × Metric.sphere (0 : E) 1 ↦ (w p.1, p.2))
        (P.prod μ) :=
      hw_meas.comp_fst.prodMk measurable_snd.aemeasurable
    exact hg_cont.measurable.comp_aemeasurable hpair
  have hamgf_ofReal : ∀ ω : Ω,
      ENNReal.ofReal (amgf lam (x + w ω)) = ∫⁻ l, F (ω, l) ∂μ := fun ω ↦ by
    rw [amgf_def]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_inner lam (x + w ω))
      (ae_of_all μ fun l ↦ (Real.exp_pos _).le)
  have hlint : ∫⁻ ω, ENNReal.ofReal (amgf lam (x + w ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2) * amgf lam x) := by
    calc ∫⁻ ω, ENNReal.ofReal (amgf lam (x + w ω)) ∂P
        = ∫⁻ ω, ∫⁻ l, F (ω, l) ∂μ ∂P := by
          refine lintegral_congr fun ω ↦ hamgf_ofReal ω
      _ = ∫⁻ z, F z ∂(P.prod μ) := (lintegral_prod F hF_meas).symm
      _ = ∫⁻ l, ∫⁻ ω, F (ω, l) ∂P ∂μ := lintegral_prod_symm F hF_meas
      _ = ∫⁻ l, ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) x)) *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) (w ω))) ∂P ∂μ := by
          refine lintegral_congr fun l ↦ ?_
          have hsplit : (fun ω ↦ F (ω, l)) = fun ω ↦
              ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) x)) *
                ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) (w ω))) := by
            ext ω
            dsimp [F]
            rw [inner_add_right, mul_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [hsplit]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ l, ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) x)) *
            ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) ∂μ := by
          refine lintegral_mono fun l ↦ ?_
          have hw_l := hw_subG.2.2 lam (l : E) l.2
          have hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) (w ω))) ∂P ≤
              ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hw_l.1
              (ae_of_all P fun ω ↦ (Real.exp_pos _).le)]
            exact ENNReal.ofReal_le_ofReal hw_l.2
          gcongr
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) *
            ∫⁻ l, ENNReal.ofReal (Real.exp (lam * inner ℝ (l : E) x)) ∂μ := by
          simp_rw [mul_comm (ENNReal.ofReal (Real.exp (lam * inner ℝ _ x)))
            (ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)))]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) * ENNReal.ofReal (amgf lam x) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_inner lam x)
            (ae_of_all μ fun l ↦ (Real.exp_pos _).le), ← amgf_def]
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2) * amgf lam x) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hf_meas : AEStronglyMeasurable (fun ω ↦ amgf lam (x + w ω)) P :=
    ((measurable_amgf (E := E) lam).comp_aemeasurable
      (hw_meas.const_add x)).aestronglyMeasurable
  exact integrable_and_integral_le_of_lintegral_le hf_meas
    (fun ω ↦ amgf_nonneg lam (x + w ω))
    (mul_nonneg (Real.exp_pos _).le (amgf_nonneg lam x))
    hlint

end Decoupling

end Properties

/-! ### 3. Haar-Orthogonal Pushforward and Sub-Gaussian Bridge (`lemma: salf to sg`) -/

section HaarSphereBridge

/-- The normalized Haar probability measure on $O(E)$ is invariant under inversion. -/
theorem map_inv_orthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (Convex.orthogonalHaarMeasure E).map Inv.inv = Convex.orthogonalHaarMeasure E := by
  have hhaar : (Convex.orthogonalHaarMeasure E).IsHaarMeasure := ⟨⟩
  have hinv : (Convex.orthogonalHaarMeasure E).IsInvInvariant :=
    Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (Convex.orthogonalHaarMeasure E)
  exact Measure.map_inv_eq_self (Convex.orthogonalHaarMeasure E)

/-- For any unit vector `η` on the unit sphere, pushing forward `Convex.orthogonalHaarMeasure E`
along the orbit map `Q ↦ Convex.toHomeomorphSphere Q η` yields
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem map_orthogonalHaarMeasure_toHomeomorphSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (η : Metric.sphere (0 : E) 1) :
    (Convex.orthogonalHaarMeasure E).map
        (fun Q : E ≃ₗᵢ[ℝ] E ↦ Convex.toHomeomorphSphere Q η) =
      TauCeti.Probability.uniformSphereMeasure E := by
  let φ : (E ≃ₗᵢ[ℝ] E) → Metric.sphere (0 : E) 1 := fun Q ↦ Convex.toHomeomorphSphere Q η
  have hφ_cont : Continuous φ :=
    Convex.continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let μ₁ : Measure (Metric.sphere (0 : E) 1) := (Convex.orthogonalHaarMeasure E).map φ
  let μ₂ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hinv₁ : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) μ₁ := by
    intro g _
    have hcomp : Convex.toHomeomorphSphere g ∘ φ = φ ∘ (g * ·) := by
      ext Q
      simp [φ]
    have hmul_meas : Measurable (fun Q : E ≃ₗᵢ[ℝ] E ↦ g * Q) :=
      (continuous_const.mul continuous_id).measurable
    rw [show μ₁ = (Convex.orthogonalHaarMeasure E).map φ from rfl,
      Measure.map_map (Convex.measurable_toHomeomorphSphere g) hφ_meas, hcomp,
      ← Measure.map_map hφ_meas hmul_meas, map_mul_left_eq_self]
  have hinv₂ : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) μ₂ := by
    intro g _
    have hcoe : (Convex.toHomeomorphSphere g :
          Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) =
        Subtype.map g fun x hx ↦ by simpa using hx := rfl
    change μ₂.map (Convex.toHomeomorphSphere g) = μ₂
    rw [hcoe]
    exact g.map_uniformSphereMeasure
  rw [show μ₁ = (Convex.orthogonalHaarMeasure E).map φ from rfl] at hinv₁ hprob₁
  change μ₁ = μ₂
  refine (Convex.IsClosedOrthogonalSubgroup.measure_eq_iff_forall_isGroupInvariantSphereFun
    (Convex.isClosedOrthogonalSubgroup_top (E := E)) hinv₁ hinv₂).mpr fun f hf ↦ ?_
  have hconst : ∀ u : Metric.sphere (0 : E) 1, f u = f η := fun u ↦ by
    have hnorm : ‖(η : E)‖ = 1 := mem_sphere_zero_iff_norm.mp η.2
    have hunorm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    let g : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((η : E) - (u : E)))ᗮ
    have hgu : Convex.toHomeomorphSphere g η = u :=
      Subtype.ext (Submodule.reflection_sub (hnorm.trans hunorm.symm))
    rw [← hgu]
    exact hf g (Subgroup.mem_top g) η
  simp [hconst]

/-- Haar representation of the AMGF: for every unit vector `η` and `x : E`,
$\int_{O(E)} e^{\lambda \langle \eta, Q x \rangle} \, d\mu_{O(E)}(Q) = \Phi_{n,\lambda}(x)$. -/
theorem integral_exp_inner_orthogonalHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (lam : ℝ) (η : Metric.sphere (0 : E) 1) (x : E) :
    ∫ Q : E ≃ₗᵢ[ℝ] E, Real.exp (lam * inner ℝ (η : E) (Q x))
        ∂Convex.orthogonalHaarMeasure E =
      amgf lam x := by
  have hcont_Q : Continuous (fun Q : E ≃ₗᵢ[ℝ] E ↦ Real.exp (lam * inner ℝ (η : E) (Q x))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner
      (Convex.continuous_linearIsometryEquiv_apply_prod.comp
        (continuous_id.prodMk continuous_const))))
  have hinv := integral_map (μ := Convex.orthogonalHaarMeasure E)
    continuous_inv.measurable.aemeasurable hcont_Q.aestronglyMeasurable
  rw [map_inv_orthogonalHaarMeasure] at hinv
  have hcont_l : Continuous (fun l : Metric.sphere (0 : E) 1 ↦
      Real.exp (lam * inner ℝ (l : E) x)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have hφ_meas : Measurable (fun Q : E ≃ₗᵢ[ℝ] E ↦ Convex.toHomeomorphSphere Q η) :=
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hsphere := integral_map (μ := Convex.orthogonalHaarMeasure E)
    hφ_meas.aemeasurable hcont_l.aestronglyMeasurable
  rw [map_orthogonalHaarMeasure_toHomeomorphSphere η] at hsphere
  rw [hinv, amgf_def, hsphere]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
  dsimp only
  have hinner : inner ℝ (η : E) ((Q⁻¹ : E ≃ₗᵢ[ℝ] E) x) =
      inner ℝ ((Convex.toHomeomorphSphere Q η : Metric.sphere (0 : E) 1) : E) x := by
    calc inner ℝ (η : E) (Q.symm x)
        = inner ℝ (Q (η : E)) (Q (Q.symm x)) := (Q.inner_map_map _ _).symm
      _ = inner ℝ (Q (η : E)) x := by rw [Q.apply_symm_apply]
      _ = inner ℝ ((Convex.toHomeomorphSphere Q η : Metric.sphere (0 : E) 1) : E) x := rfl
  rw [hinner]

/-- Haar-rotation sub-Gaussian bridge: if a random vector `X` satisfies the global AMGF bound
$\mathbb{E}[\Phi_{n,\lambda}(X)] \le e^{\lambda^2 \sigma^2 / 2}$ for all $\lambda \in \mathbb{R}$,
then on the product probability space $O(E) \times \Omega$, the randomly rotated vector
$(Q, \omega) \mapsto Q(X(\omega))$ is a zero-mean sub-Gaussian random vector (`IsSubGaussianVec`)
with variance proxy $\sigma^2$. -/
theorem isSubGaussianVec_haar_prod_of_amgf_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → E) (hX_meas : AEMeasurable X P) (σ : ℝ) (hσ : 0 ≤ σ)
    (h_amgf : ∀ lam : ℝ, Integrable (fun ω ↦ amgf lam (X ω)) P ∧
      ∫ ω, amgf lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) :
    IsSubGaussianVec (fun p : (E ≃ₗᵢ[ℝ] E) × Ω ↦ p.1 (X p.2)) σ
      ((Convex.orthogonalHaarMeasure E).prod P) := by
  let μO := Convex.orthogonalHaarMeasure E
  let μProd : Measure ((E ≃ₗᵢ[ℝ] E) × Ω) := μO.prod P
  let Xtilde : (E ≃ₗᵢ[ℝ] E) × Ω → E := fun p ↦ p.1 (X p.2)
  have hmean : ∫ p, Xtilde p ∂μProd = 0 := by
    have hmul_pres : MeasurePreserving (fun Q : E ≃ₗᵢ[ℝ] E ↦ LinearIsometryEquiv.neg ℝ * Q)
        μO μO :=
      ⟨(continuous_const.mul continuous_id).measurable, map_mul_left_eq_self μO _⟩
    have hprod_pres : MeasurePreserving
        (fun p : (E ≃ₗᵢ[ℝ] E) × Ω ↦ (LinearIsometryEquiv.neg ℝ * p.1, p.2))
        μProd μProd :=
      hmul_pres.prod (MeasurePreserving.id P)
    let e : ((E ≃ₗᵢ[ℝ] E) × Ω) ≃ᵐ ((E ≃ₗᵢ[ℝ] E) × Ω) :=
      (Homeomorph.mulLeft (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)).toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl Ω)
    have hmap : μProd.map e = μProd := hprod_pres.map_eq
    have he_int : ∫ p, Xtilde p ∂μProd = ∫ p, Xtilde (e p) ∂μProd := by
      nth_rw 1 [← hmap]
      exact integral_map_equiv e Xtilde
    have hneg : (fun p ↦ Xtilde (e p)) = fun p ↦ -Xtilde p := by
      ext p
      rfl
    rw [hneg, integral_neg] at he_int
    have h2 : (2 : ℝ) • ∫ p, Xtilde p ∂μProd = 0 := by
      rw [two_smul]
      nth_rw 1 [he_int]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨hσ, hmean, fun lam l hl ↦ ?_⟩
  let η : Metric.sphere (0 : E) 1 := ⟨l, hl⟩
  let f : (E ≃ₗᵢ[ℝ] E) × Ω → ℝ := fun p ↦ Real.exp (lam * inner ℝ (η : E) (Xtilde p))
  have hf_meas : AEStronglyMeasurable f μProd := by
    let g : (E ≃ₗᵢ[ℝ] E) × E → ℝ := fun q ↦ Real.exp (lam * inner ℝ (η : E) (q.1 q.2))
    have hg_cont : Continuous g :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner
        Convex.continuous_linearIsometryEquiv_apply_prod))
    have hpair : AEMeasurable (fun p : (E ≃ₗᵢ[ℝ] E) × Ω ↦ (p.1, X p.2)) μProd :=
      measurable_fst.aemeasurable.prodMk hX_meas.comp_snd
    exact (hg_cont.measurable.comp_aemeasurable hpair).aestronglyMeasurable
  have hf_lint_meas : AEMeasurable (fun p ↦ ENNReal.ofReal (f p)) μProd :=
    hf_meas.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ p, ENNReal.ofReal (f p) ∂μProd ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
    calc ∫⁻ p, ENNReal.ofReal (f p) ∂μProd
        = ∫⁻ ω, ∫⁻ Q, ENNReal.ofReal (Real.exp (lam * inner ℝ (η : E) (Q (X ω)))) ∂μO ∂P :=
          lintegral_prod_symm _ hf_lint_meas
      _ = ∫⁻ ω, ENNReal.ofReal (amgf lam (X ω)) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          have hcont_Q : Continuous (fun Q : E ≃ₗᵢ[ℝ] E ↦
              Real.exp (lam * inner ℝ (η : E) (Q (X ω)))) :=
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner
              (Convex.continuous_linearIsometryEquiv_apply_prod.comp
                (continuous_id.prodMk continuous_const))))
          have hint_Q : Integrable (fun Q : E ≃ₗᵢ[ℝ] E ↦
              Real.exp (lam * inner ℝ (η : E) (Q (X ω)))) μO :=
            hcont_Q.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Q
            (ae_of_all μO fun _ ↦ (Real.exp_pos _).le),
            integral_exp_inner_orthogonalHaarMeasure lam η (X ω)]
      _ = ENNReal.ofReal (∫ ω, amgf lam (X ω) ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal (h_amgf lam).1
            (ae_of_all P fun ω ↦ amgf_nonneg lam (X ω))]
      _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2 / 2)) :=
          ENNReal.ofReal_le_ofReal (h_amgf lam).2
  exact integrable_and_integral_le_of_lintegral_le hf_meas
    (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le hlint

end HaarSphereBridge

end Papers.arxiv_2409_09334
