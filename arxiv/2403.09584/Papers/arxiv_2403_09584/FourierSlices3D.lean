module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.FourierSlices2D
public import Papers.arxiv_2403_09584.OscillatoryIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2403_09584.Fourier2D
import Papers.arxiv_2403_09584.OscillatoryZeroBounds
import Papers.arxiv_2403_09584.PotentialCalculus

/-!
# Three-Dimensional Fourier Slice and Plane Transforms (`\label{normal4}`, `\label{normal4quasi}`)

Formalization of Lemmas `normal4` (`\label{normal4}`) and `normal4quasi` (`\label{normal4quasi}`)
from Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`),
proved under standard Lean axioms:

* One-variable 3D Fourier slice transforms `fourierSliceA3`, `fourierSliceB3`, `fourierSliceC3`
  ($A(k_1, y, z)$, $B(x, k_2, z)$, $C(x, y, k_3)$), their improper-integral convergence, joint
  continuity, and cubic decay (`IsModerateDecreaseN2DC 3 ∅`), and
* Two-variable 3D Fourier plane transforms `fourierPlaneF3`, `fourierPlaneG3`, `fourierPlaneH3`
  ($F(k_1, k_2, z)$, $G(k_1, y, k_3)$, $H(x, k_2, k_3)$), their joint symmetric-rectangle
  convergence, quadratic decay (`IsModerateDecrease1DC`), and all six iterated-slice identities
  connecting $\{A, B, C\}$ with $\{F, G, H\}$ for 3D normal, quasi-normal, and quasi-split normal
  functions on $\mathbb{R}^3$.

## Main declarations

* `Papers.«arxiv-2403.09584».fourierSliceA3`, `Papers.«arxiv-2403.09584».fourierSliceB3`,
  `Papers.«arxiv-2403.09584».fourierSliceC3`: 1D slice transforms $A, B, C$.
* `Papers.«arxiv-2403.09584».fourierPlaneF3`, `Papers.«arxiv-2403.09584».fourierPlaneG3`,
  `Papers.«arxiv-2403.09584».fourierPlaneH3`: 2D plane transforms $F, G, H$.
* `Papers.«arxiv-2403.09584».fourierSlices3D_of_isNormal3D`: Lemma `normal4`.
* `Papers.«arxiv-2403.09584».fourierSlices3D_of_isQuasiNormal3D`,
  `Papers.«arxiv-2403.09584».fourierSlices3D_of_isQuasiSplitNormal3D`: Lemma `normal4quasi`.

## Source correspondence

* `\label{normal4}`: `fourierSlices3D_of_isNormal3D`.
* `\label{normal4quasi}`: `fourierSlices3D_of_isQuasiNormal3D`,
  `fourierSlices3D_of_isQuasiSplitNormal3D`.

## Formalization notes

None.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Definitions of $A, B, C$ and $F, G, H$ -/

/-- One-variable 3D Fourier slice transform $A(k_1, y, z) = \lim_{r \to \infty} \int_{-r}^r
f(x, y, z) e^{-i k_1 x}\,dx$, evaluated at `q = (y, z) : Euclid2`. -/
@[expose] noncomputable def fourierSliceA3 (f : Euclid3 → ℝ) (k₁ : ℝ) (q : Euclid2) : ℂ :=
  fourierSliceX2 (sliceZ3 f (q 1)) k₁ (q 0)

/-- One-variable 3D Fourier slice transform $B(x, k_2, z) = \lim_{r \to \infty} \int_{-r}^r
f(x, y, z) e^{-i k_2 y}\,dy$, evaluated at `q = (x, z) : Euclid2`. -/
@[expose] noncomputable def fourierSliceB3 (f : Euclid3 → ℝ) (k₂ : ℝ) (q : Euclid2) : ℂ :=
  fourierSliceY2 (sliceZ3 f (q 1)) (q 0) k₂

/-- One-variable 3D Fourier slice transform $C(x, y, k_3) = \lim_{r \to \infty} \int_{-r}^r
f(x, y, z) e^{-i k_3 z}\,dz$, evaluated at `q = (x, y) : Euclid2`. -/
@[expose] noncomputable def fourierSliceC3 (f : Euclid3 → ℝ) (k₃ : ℝ) (q : Euclid2) : ℂ :=
  fourierSliceY2 (sliceX3 f (q 0)) (q 1) k₃

/-- Two-variable 3D Fourier plane transform $F(k_1, k_2, z) = \lim_{r,s \to \infty} \int_{-s}^s
\int_{-r}^r f(x, y, z) e^{-i k_1 x} e^{-i k_2 y}\,dx\,dy$. -/
@[expose] noncomputable def fourierPlaneF3 (f : Euclid3 → ℝ) (k₁ k₂ z : ℝ) : ℂ :=
  fourier2D_X (sliceZ3 f z) k₁ k₂

/-- Two-variable 3D Fourier plane transform $G(k_1, y, k_3) = \lim_{r,s \to \infty} \int_{-s}^s
\int_{-r}^r f(x, y, z) e^{-i k_1 x} e^{-i k_3 z}\,dx\,dz$. -/
@[expose] noncomputable def fourierPlaneG3 (f : Euclid3 → ℝ) (k₁ k₃ y : ℝ) : ℂ :=
  fourier2D_X (sliceY3 f y) k₁ k₃

/-- Two-variable 3D Fourier plane transform $H(x, k_2, k_3) = \lim_{r,s \to \infty} \int_{-s}^s
\int_{-r}^r f(x, y, z) e^{-i k_2 y} e^{-i k_3 z}\,dy\,dz$. -/
@[expose] noncomputable def fourierPlaneH3 (f : Euclid3 → ℝ) (k₂ k₃ x : ℝ) : ℂ :=
  fourier2D_X (sliceX3 f x) k₂ k₃

/-! ### 2. Axis-Generic Calculus, Second Integration by Parts, and Moderate Decrease `3` -/

/-- Union of two `InBoundedIntervals` covers. -/
lemma inBoundedIntervals_union {S₁ S₂ : ℕ} {R₁ R₂ : ℝ} {Z₁ Z₂ : Set ℝ}
    (h₁ : InBoundedIntervals S₁ R₁ Z₁) (h₂ : InBoundedIntervals S₂ R₂ Z₂) :
    InBoundedIntervals (S₁ + S₂) (R₁ + R₂) (Z₁ ∪ Z₂) := by
  obtain ⟨n₁, a₁, b₁, hn₁, hab₁, hsum₁, hcov₁⟩ := h₁
  obtain ⟨n₂, a₂, b₂, hn₂, hab₂, hsum₂, hcov₂⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, Nat.add_le_add hn₁ hn₂,
    fun i ↦ Fin.addCases (fun i₁ ↦ by simpa using hab₁ i₁) (fun i₂ ↦ by simpa using hab₂ i₂) i,
    ?_, fun x hx ↦ ?_⟩
  · rw [Fin.sum_univ_add]
    have hs1 : (∑ i : Fin n₁, (Fin.append b₁ b₂ (Fin.castAdd n₂ i) -
        Fin.append a₁ a₂ (Fin.castAdd n₂ i))) = ∑ i : Fin n₁, (b₁ i - a₁ i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    have hs2 : (∑ i : Fin n₂, (Fin.append b₁ b₂ (Fin.natAdd n₁ i) -
        Fin.append a₁ a₂ (Fin.natAdd n₁ i))) = ∑ i : Fin n₂, (b₂ i - a₂ i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hs1, hs2]; exact add_le_add hsum₁ hsum₂
  · rcases hx with hx1 | hx2
    · obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hcov₁ hx1)
      exact mem_iUnion.mpr ⟨Fin.castAdd n₂ i₁, by simpa using hi₁⟩
    · obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp (hcov₂ hx2)
      exact mem_iUnion.mpr ⟨Fin.natAdd n₁ i₂, by simpa using hi₂⟩

private lemma contDiff_of_contDiffOn_empty3 {f : Euclid3 → ℝ} (hf : ContDiffOn ℝ ∞ f ∅ᶜ) :
    ContDiff ℝ ∞ f := by
  rw [compl_empty] at hf; exact contDiffOn_univ.mp hf

private lemma vec3_eq_smul' (x y z : ℝ) : vec3 x y z = x • e30 + y • e31 + z • e32 := by
  ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]

private lemma extend_decay2D_to_gt_one (n : ℕ) {Φ : Euclid2 → ℂ} (hcont : Continuous Φ)
    {R D : ℝ} (hD : 0 < D) (hdec : ∀ q : Euclid2, R < ‖q‖ → ‖Φ q‖ ≤ D / ‖q‖ ^ n) :
    IsModerateDecreaseN2DC n ∅ Φ := by
  let R' : ℝ := max R 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euclid2) R').exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max D (max B 0 * R' ^ n) + 1, by positivity, fun q _ hq1 ↦ ?_⟩
  by_cases hqR : R' < ‖q‖
  · exact (hdec q ((le_max_left R 1).trans_lt hqR)).trans
      (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  · push Not at hqR
    have hqB : ‖Φ q‖ ≤ max B 0 :=
      (hB q (by simpa [Metric.mem_closedBall, dist_zero_right] using hqR)).trans (le_max_left _ _)
    rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hq1) n)]
    calc ‖Φ q‖ * ‖q‖ ^ n ≤ max B 0 * R' ^ n :=
          mul_le_mul hqB (pow_le_pow_left₀ (norm_nonneg _) hqR n) (by positivity)
            (le_max_right _ _)
      _ ≤ max D (max B 0 * R' ^ n) + 1 :=
          (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

/-- Axis-generic continuity, second-IBP formula, and `IsModerateDecreaseN2DC 3 ∅` engine for a 1D
oscillatory slice `q ↦ -(I / k) * ∫ t, fderiv ℝ f (emb t q) v * oscKernel k t`. -/
private structure AxisEmbed3 where
  emb : ℝ → Euclid2 → Euclid3
  v : Euclid3
  emb_smooth : ContDiff ℝ ∞ (Function.uncurry emb)
  hasDeriv_t : ∀ (t : ℝ) (q : Euclid2), HasDerivAt (fun s ↦ emb s q) v t
  norm_sq : ∀ (t : ℝ) (q : Euclid2), ‖emb t q‖ ^ 2 = t ^ 2 + ‖q‖ ^ 2

private noncomputable def axisX3 : AxisEmbed3 where
  emb t q := vec3 t (q 0) (q 1)
  v := e30
  emb_smooth := by
    let p0 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have h : Function.uncurry (fun t (q : Euclid2) ↦ vec3 t (q 0) (q 1)) =
        fun p : ℝ × Euclid2 ↦ p.1 • e30 + (p0 p.2) • e31 + (p1 p.2) • e32 :=
      funext fun p ↦ vec3_eq_smul' p.1 (p.2 0) (p.2 1)
    rw [h]
    exact ((contDiff_fst.smul contDiff_const).add
      ((p0.contDiff.comp contDiff_snd).smul contDiff_const)).add
      ((p1.contDiff.comp contDiff_snd).smul contDiff_const)
  hasDeriv_t t q := by
    rw [show (fun s : ℝ ↦ vec3 s (q 0) (q 1)) = fun s ↦ s • e30 + (q 0 • e31 + q 1 • e32) from
      funext fun s ↦ by rw [vec3_eq_smul', add_assoc]]
    have hd := ((hasDerivAt_id t).smul_const e30).add_const (q 0 • e31 + q 1 • e32)
    rwa [one_smul] at hd
  norm_sq t q := by rw [norm_vec3_sq, ← vec2_eta q, norm_vec2_sq]; simp; ring

private noncomputable def axisY3 : AxisEmbed3 where
  emb t q := vec3 (q 0) t (q 1)
  v := e31
  emb_smooth := by
    let p0 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have h : Function.uncurry (fun t (q : Euclid2) ↦ vec3 (q 0) t (q 1)) =
        fun p : ℝ × Euclid2 ↦ (p0 p.2) • e30 + p.1 • e31 + (p1 p.2) • e32 :=
      funext fun p ↦ vec3_eq_smul' (p.2 0) p.1 (p.2 1)
    rw [h]
    exact (((p0.contDiff.comp contDiff_snd).smul contDiff_const).add
      (contDiff_fst.smul contDiff_const)).add
      ((p1.contDiff.comp contDiff_snd).smul contDiff_const)
  hasDeriv_t t q := by
    rw [show (fun s : ℝ ↦ vec3 (q 0) s (q 1)) = fun s ↦ s • e31 + (q 0 • e30 + q 1 • e32) from
      funext fun s ↦ by rw [vec3_eq_smul']; abel]
    have hd := ((hasDerivAt_id t).smul_const e31).add_const (q 0 • e30 + q 1 • e32)
    rwa [one_smul] at hd
  norm_sq t q := by rw [norm_vec3_sq, ← vec2_eta q, norm_vec2_sq]; simp; ring

private noncomputable def axisZ3 : AxisEmbed3 where
  emb t q := vec3 (q 0) (q 1) t
  v := e32
  emb_smooth := by
    let p0 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : Euclid2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have h : Function.uncurry (fun t (q : Euclid2) ↦ vec3 (q 0) (q 1) t) =
        fun p : ℝ × Euclid2 ↦ (p0 p.2) • e30 + (p1 p.2) • e31 + p.1 • e32 :=
      funext fun p ↦ vec3_eq_smul' (p.2 0) (p.2 1) p.1
    rw [h]
    exact (((p0.contDiff.comp contDiff_snd).smul contDiff_const).add
      ((p1.contDiff.comp contDiff_snd).smul contDiff_const)).add
      (contDiff_fst.smul contDiff_const)
  hasDeriv_t t q := by
    rw [show (fun s : ℝ ↦ vec3 (q 0) (q 1) s) = fun s ↦ (q 0 • e30 + q 1 • e31) + s • e32 from
      funext fun s ↦ vec3_eq_smul' (q 0) (q 1) s]
    have hd := ((hasDerivAt_id t).smul_const e32).const_add (q 0 • e30 + q 1 • e31)
    rwa [one_smul] at hd
  norm_sq t q := by rw [norm_vec3_sq, ← vec2_eta q, norm_vec2_sq]; simp; ring

private lemma axisEmbed_norm_ge (A : AxisEmbed3) (t : ℝ) (q : Euclid2) :
    |t| ≤ ‖A.emb t q‖ ∧ ‖q‖ ≤ ‖A.emb t q‖ := by
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, A.norm_sq]
    linarith [sq_nonneg ‖q‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), A.norm_sq]
    linarith [sq_nonneg t]

private noncomputable def axisFourierSlice (A : AxisEmbed3) (f : Euclid3 → ℝ) (k : ℝ)
    (q : Euclid2) : ℂ :=
  -(Complex.I / (k : ℂ)) * ∫ t : ℝ, ((fderiv ℝ f (A.emb t q) A.v : ℝ) : ℂ) * oscKernel k t

private lemma fourierSliceA3_eq_axis (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (k₁ : ℝ)
    (q : Euclid2) : fourierSliceA3 f k₁ q = axisFourierSlice axisX3 f k₁ q := by
  dsimp [fourierSliceA3, fourierSliceX2_def, axisFourierSlice, axisX3]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hd : HasDerivAt (fun t ↦ f (vec3 t (q 0) (q 1))) (fderiv ℝ f (vec3 x (q 0) (q 1)) e30) x :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (axisX3.hasDeriv_t x q)
  have hsmZ : ContDiff ℝ ∞ (sliceZ3 f (q 1)) :=
    hf.comp (axisZ3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hd2 := hasDerivAt_sliceY2 isClosed_empty hsmZ.contDiffOn (x := x) (y := q 0) (by simp)
  rw [← hd2.deriv, show sliceY2 (sliceZ3 f (q 1)) (q 0) = fun t ↦ f (vec3 t (q 0) (q 1)) from rfl,
    hd.deriv]

private lemma fourierSliceB3_eq_axis (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (k₂ : ℝ)
    (q : Euclid2) : fourierSliceB3 f k₂ q = axisFourierSlice axisY3 f k₂ q := by
  dsimp [fourierSliceB3, fourierSliceY2_def, axisFourierSlice, axisY3]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hd : HasDerivAt (fun t ↦ f (vec3 (q 0) t (q 1))) (fderiv ℝ f (vec3 (q 0) y (q 1)) e31) y :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y (axisY3.hasDeriv_t y q)
  have hsmZ : ContDiff ℝ ∞ (sliceZ3 f (q 1)) :=
    hf.comp (axisZ3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hd2 : HasDerivAt (fun t ↦ sliceZ3 f (q 1) (vec2 (q 0) t))
      (fderiv ℝ (sliceZ3 f (q 1)) (vec2 (q 0) y) e21) y :=
    (hsmZ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vec2_right (q 0) y)
  rw [← hd2.deriv, show (fun t ↦ sliceZ3 f (q 1) (vec2 (q 0) t)) =
    fun t ↦ f (vec3 (q 0) t (q 1)) from rfl, hd.deriv]

private lemma fourierSliceC3_eq_axis (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (k₃ : ℝ)
    (q : Euclid2) : fourierSliceC3 f k₃ q = axisFourierSlice axisZ3 f k₃ q := by
  dsimp [fourierSliceC3, fourierSliceY2_def, axisFourierSlice, axisZ3]
  congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hd : HasDerivAt (fun t ↦ f (vec3 (q 0) (q 1) t)) (fderiv ℝ f (vec3 (q 0) (q 1) z) e32) z :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z (axisZ3.hasDeriv_t z q)
  have hsmX : ContDiff ℝ ∞ (sliceX3 f (q 0)) :=
    hf.comp (axisX3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hd2 : HasDerivAt (fun t ↦ sliceX3 f (q 0) (vec2 (q 1) t))
      (fderiv ℝ (sliceX3 f (q 0)) (vec2 (q 1) z) e21) z :=
    (hsmX.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_vec2_right (q 1) z)
  rw [← hd2.deriv, show (fun t ↦ sliceX3 f (q 0) (vec2 (q 1) t)) =
    fun t ↦ f (vec3 (q 0) (q 1) t) from rfl, hd.deriv]

private lemma continuous_axisFourierSlice (A : AxisEmbed3) {f : Euclid3 → ℝ} {k : ℝ}
    (hf_sm : ContDiff ℝ ∞ f) (hd1_md : IsModerateDecreaseN3D 2 ∅ (fun p ↦ fderiv ℝ f p A.v)) :
    Continuous (axisFourierSlice A f k) := by
  let d1 : Euclid3 → ℝ := fun p ↦ fderiv ℝ f p A.v
  have hd1_cont : Continuous d1 :=
    (ContinuousLinearMap.apply ℝ ℝ A.v).continuous.comp (hf_sm.continuous_fderiv (by simp))
  obtain ⟨C, hC, hdec⟩ := hd1_md
  rw [continuous_iff_continuousAt]; intro q₀
  let K : Set Euclid2 := Metric.closedBall q₀ 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall q₀ 1) :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ K)).exists_bound_of_continuousOn
    (hd1_cont.comp A.emb_smooth.continuous).continuousOn
  let M : ℝ := max (2 * max M₀ 0) (2 * C) + 1
  have hdom : ∀ q ∈ K, ∀ t : ℝ, |d1 (A.emb t q)| ≤ M * (1 + t ^ 2)⁻¹ := fun q hq t ↦ by
    by_cases ht1 : |t| ≤ 1
    · have hb : |d1 (A.emb t q)| ≤ max M₀ 0 := by
        have h := hM₀ (t, q) ⟨abs_le.mp ht1, hq⟩
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have hinv : (1 : ℝ) / 2 ≤ (1 + t ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by nlinarith [(abs_le.mp ht1).1, (abs_le.mp ht1).2])
      calc |d1 (A.emb t q)| ≤ 2 * max M₀ 0 * (1 / 2) := by linarith
        _ ≤ 2 * max M₀ 0 * (1 + t ^ 2)⁻¹ := by gcongr
        _ ≤ M * (1 + t ^ 2)⁻¹ := by
            gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · push Not at ht1
      have h1x : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith [one_lt_pow₀ ht1 two_ne_zero, sq_abs t]
      have ht_norm : 1 < ‖A.emb t q‖ := ht1.trans_le (axisEmbed_norm_ge A t q).1
      calc |d1 (A.emb t q)| ≤ C / ‖A.emb t q‖ ^ 2 := hdec _ (notMem_empty _) ht_norm
        _ ≤ C / t ^ 2 := div_le_div_of_nonneg_left hC.le (by nlinarith [sq_abs t])
            (by rw [A.norm_sq]; linarith [sq_nonneg ‖q‖])
        _ = 2 * C * (2 * t ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * C * (1 + t ^ 2)⁻¹ := by gcongr
        _ ≤ M * (1 + t ^ 2)⁻¹ := by
            gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hcon : ContinuousOn (fun q : Euclid2 ↦ ∫ t : ℝ, (d1 (A.emb t q) : ℂ) * oscKernel k t) K :=
    continuousOn_of_dominated (bound := fun t ↦ M * (1 + t ^ 2)⁻¹)
      (fun q _ ↦ ((Complex.continuous_ofReal.comp
        (hd1_cont.comp (A.emb_smooth.continuous.comp (continuous_id.prodMk continuous_const)))).mul
        (continuous_oscKernel k)).aestronglyMeasurable)
      (fun q hq ↦ Filter.Eventually.of_forall fun t ↦ by
        simpa [norm_oscKernel, Real.norm_eq_abs] using hdom q hq t)
      (Integrable.const_mul integrable_inv_one_add_sq M)
      (Filter.Eventually.of_forall fun t ↦ ((Complex.continuous_ofReal.comp
        (hd1_cont.comp (A.emb_smooth.continuous.comp
          (continuous_const.prodMk continuous_id)))).mul continuous_const).continuousOn)
  exact continuousAt_const.mul (hcon.continuousAt (Metric.closedBall_mem_nhds q₀ zero_lt_one))

private lemma axis_iteratedDeriv_eq (A : AxisEmbed3) {f : Euclid3 → ℝ} {W : Set Euclid3}
    (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ) {q : Euclid2}
    (hcompl : ∀ t : ℝ, A.emb t q ∈ Wᶜ) :
    let d1 : Euclid3 → ℝ := fun p ↦ fderiv ℝ f p A.v
    let d2 : Euclid3 → ℝ := fun p ↦ fderiv ℝ d1 p A.v
    (∀ t : ℝ, HasDerivAt (fun s ↦ d1 (A.emb s q)) (d2 (A.emb t q)) t) ∧
    (∀ t : ℝ, iteratedDeriv 2 (fun s ↦ f (A.emb s q)) t = d2 (A.emb t q)) ∧
    (∀ t : ℝ, iteratedDeriv 3 (fun s ↦ f (A.emb s q)) t = deriv (fun s ↦ d2 (A.emb s q)) t) := by
  intro d1 d2
  have hd1_sm : ContDiffOn ℝ ∞ d1 Wᶜ :=
    (hf_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd_f : ∀ t : ℝ, deriv (fun s ↦ f (A.emb s q)) t = d1 (A.emb t q) := fun t ↦
    (((hf_sm.differentiableOn (by simp)).differentiableAt
      (hWc.isOpen_compl.mem_nhds (hcompl t))).hasFDerivAt.comp_hasDerivAt t
      (A.hasDeriv_t t q)).deriv
  have hd_d1 : ∀ t : ℝ, HasDerivAt (fun s ↦ d1 (A.emb s q)) (d2 (A.emb t q)) t := fun t ↦ by
    have h1 : DifferentiableAt ℝ d1 (A.emb t q) :=
      (hd1_sm.differentiableOn (by simp)).differentiableAt (hWc.isOpen_compl.mem_nhds (hcompl t))
    exact h1.hasFDerivAt.comp_hasDerivAt t (A.hasDeriv_t t q)
  have hit2 : ∀ t : ℝ, iteratedDeriv 2 (fun s ↦ f (A.emb s q)) t = d2 (A.emb t q) := fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv (fun s ↦ f (A.emb s q)) =
      fun s ↦ d1 (A.emb s q) from funext hd_f, (hd_d1 t).deriv]
  have hit3 : ∀ t : ℝ, iteratedDeriv 3 (fun s ↦ f (A.emb s q)) t =
      deriv (fun s ↦ d2 (A.emb s q)) t := fun t ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 (fun s ↦ f (A.emb s q)) =
      fun s ↦ d2 (A.emb s q) from funext hit2]
  exact ⟨hd_d1, hit2, hit3⟩

private lemma axisFourierSlice_ibp2 (A : AxisEmbed3) {f : Euclid3 → ℝ} {W : Set Euclid3}
    {R_W k : ℝ} (hk : k ≠ 0) (hW_sub : W ⊆ Metric.closedBall 0 R_W) (hWc : IsClosed W)
    (hf_sm : ContDiffOn ℝ ∞ f Wᶜ)
    (hd1_md : IsModerateDecreaseN3D 2 W (fun p ↦ fderiv ℝ f p A.v))
    (hd2_md : IsModerateDecreaseN3D 3 W (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) p A.v))
    {q : Euclid2} (hq : max 1 R_W < ‖q‖) :
    Integrable (fun t : ℝ ↦ fderiv ℝ f (A.emb t q) A.v) ∧
    Integrable (fun t : ℝ ↦ fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) (A.emb t q) A.v) ∧
    axisFourierSlice A f k q = -(1 / (k : ℂ) ^ 2) * ∫ t : ℝ,
      ((fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) (A.emb t q) A.v : ℝ) : ℂ) * oscKernel k t := by
  let d1 : Euclid3 → ℝ := fun p ↦ fderiv ℝ f p A.v
  let d2 : Euclid3 → ℝ := fun p ↦ fderiv ℝ d1 p A.v
  have hq1 : 1 < ‖q‖ := (le_max_left 1 R_W).trans_lt hq
  have hqRW : R_W < ‖q‖ := (le_max_right 1 R_W).trans_lt hq
  have hcompl : ∀ t : ℝ, A.emb t q ∈ Wᶜ := fun t htW ↦ by
    have h1 : ‖A.emb t q‖ ≤ R_W := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub htW
    linarith [(axisEmbed_norm_ge A t q).2]
  obtain ⟨C1, hC1, hb1⟩ := hd1_md
  obtain ⟨C2, hC2, hb2⟩ := hd2_md
  have hd1_sm : ContDiffOn ℝ ∞ d1 Wᶜ :=
    (hf_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2_sm : ContDiffOn ℝ ∞ d2 Wᶜ :=
    (hd1_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hg1_cont : Continuous (fun t : ℝ ↦ d1 (A.emb t q)) := by
    rw [← continuousOn_univ]
    exact hd1_sm.continuousOn.comp
      (A.emb_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t _ ↦ hcompl t
  have hg2_cont : Continuous (fun t : ℝ ↦ d2 (A.emb t q)) := by
    rw [← continuousOn_univ]
    exact hd2_sm.continuousOn.comp
      (A.emb_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t _ ↦ hcompl t
  have hint1 : Integrable (fun t : ℝ ↦ d1 (A.emb t q)) :=
    (Integrable.const_mul integrable_inv_one_add_sq C1).mono' hg1_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        have h1 : 1 + t ^ 2 ≤ ‖A.emb t q‖ ^ 2 := by
          rw [A.norm_sq]; nlinarith [one_lt_pow₀ hq1 two_ne_zero]
        exact (hb1 _ (hcompl t) (hq1.trans_le (axisEmbed_norm_ge A t q).2)).trans
          ((div_le_div_of_nonneg_left hC1.le (by positivity) h1).trans_eq (div_eq_mul_inv _ _)))
  have hint2 : Integrable (fun t : ℝ ↦ d2 (A.emb t q)) :=
    (Integrable.const_mul integrable_inv_one_add_sq C2).mono' hg2_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        have hn1 : 1 < ‖A.emb t q‖ := hq1.trans_le (axisEmbed_norm_ge A t q).2
        have h1 : 1 + t ^ 2 ≤ ‖A.emb t q‖ ^ 3 := by
          calc 1 + t ^ 2 ≤ ‖A.emb t q‖ ^ 2 := by
                rw [A.norm_sq]; nlinarith [one_lt_pow₀ hq1 two_ne_zero]
            _ ≤ ‖A.emb t q‖ ^ 3 := by nlinarith [sq_nonneg ‖A.emb t q‖]
        exact (hb2 _ (hcompl t) hn1).trans
          ((div_le_div_of_nonneg_left hC2.le (by positivity) h1).trans_eq (div_eq_mul_inv _ _)))
  have htop : Tendsto (fun r : ℝ ↦ (d1 (A.emb r q) : ℂ) * oscKernel k r) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C1))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hn : 1 < ‖A.emb r q‖ := hr.trans_le ((le_abs_self r).trans (axisEmbed_norm_ge A r q).1)
    exact (hb1 _ (hcompl r) hn).trans ((div_le_div_of_nonneg_left hC1.le (zero_lt_one.trans hr)
      (by calc r ≤ ‖A.emb r q‖ := (le_abs_self r).trans (axisEmbed_norm_ge A r q).1
            _ ≤ ‖A.emb r q‖ ^ 2 := by nlinarith)).trans_eq (div_eq_mul_inv _ _))
  have hbot : Tendsto (fun r : ℝ ↦ (d1 (A.emb (-r) q) : ℂ) * oscKernel k (-r)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C1))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have habs : r ≤ |-r| := by rw [abs_neg, abs_of_pos (zero_lt_one.trans hr)]
    have hn : 1 < ‖A.emb (-r) q‖ := hr.trans_le (habs.trans (axisEmbed_norm_ge A (-r) q).1)
    exact (hb1 _ (hcompl (-r)) hn).trans ((div_le_div_of_nonneg_left hC1.le (zero_lt_one.trans hr)
      (by calc r ≤ ‖A.emb (-r) q‖ := habs.trans (axisEmbed_norm_ge A (-r) q).1
            _ ≤ ‖A.emb (-r) q‖ ^ 2 := by nlinarith)).trans_eq (div_eq_mul_inv _ _))
  obtain ⟨hd_d1, _, _⟩ := axis_iteratedDeriv_eq A hWc hf_sm hcompl
  have hlim1 := intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel hint1 k)
    tendsto_neg_atTop_atBot tendsto_id
  have hlim2 := (((htop.sub hbot).const_mul (Complex.I / (k : ℂ))).sub
    ((intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel hint2 k)
      tendsto_neg_atTop_atBot tendsto_id).const_mul (Complex.I / (k : ℂ)))).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact (integral_oscKernel_ibp hk (by linarith : -r ≤ r) (fun t _ ↦ hd_d1 t)
          hg2_cont.continuousOn).symm)
  have heq_int := tendsto_nhds_unique hlim1 hlim2
  refine ⟨hint1, hint2, ?_⟩
  dsimp [axisFourierSlice, d1, d2] at heq_int ⊢
  rw [heq_int]
  have hI2 : -(Complex.I / (k : ℂ)) * ((Complex.I / (k : ℂ)) * (0 - 0) -
      (Complex.I / (k : ℂ)) * ∫ t : ℝ, ((d2 (A.emb t q) : ℝ) : ℂ) * oscKernel k t) =
      -(1 / (k : ℂ) ^ 2) * ∫ t : ℝ, ((d2 (A.emb t q) : ℝ) : ℂ) * oscKernel k t := by
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    field_simp [hkC]; simp [Complex.I_sq]
  exact hI2

private lemma isModerateDecreaseN2DC3_axis_of_ncard (A : AxisEmbed3) {f : Euclid3 → ℝ} {k : ℝ}
    {val : ℕ} (hk : k ≠ 0) (hf_sm : ContDiff ℝ ∞ f)
    (hd1_md : IsModerateDecreaseN3D 2 ∅ (fun p ↦ fderiv ℝ f p A.v))
    (hd2_md : IsModerateDecreaseN3D 3 ∅ (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) p A.v))
    (hz : ∀ q : Euclid2, ∀ m ≤ 4,
      {t : ℝ | iteratedDeriv m (fun s ↦ f (A.emb s q)) t = 0}.Finite ∧
      {t : ℝ | iteratedDeriv m (fun s ↦ f (A.emb s q)) t = 0}.ncard ≤ val) :
    IsModerateDecreaseN2DC 3 ∅ (axisFourierSlice A f k) := by
  obtain ⟨C2, hC2, hb2⟩ := hd2_md
  let D : ℝ := (1 / |k| ^ 2) * (((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * C2 / |k|))
  refine ⟨D, by positivity, fun q _ hq1 ↦ ?_⟩
  have hq_max : max 1 (0 : ℝ) < ‖q‖ := by simpa using hq1
  obtain ⟨_, hint2, hibp2⟩ := axisFourierSlice_ibp2 A hk (empty_subset _) isClosed_empty
    hf_sm.contDiffOn hd1_md ⟨C2, hC2, hb2⟩ hq_max
  obtain ⟨_, hit2, hit3⟩ := axis_iteratedDeriv_eq A isClosed_empty hf_sm.contDiffOn
    (q := q) (fun _ ↦ notMem_empty _)
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) (A.emb t q) A.v
  have hg_cd : ContDiff ℝ 2 g :=
    (((((hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const).comp
      (A.emb_smooth.comp (contDiff_id.prodMk contDiff_const))).of_le (by simp)
  have hz2 : {t : ℝ | g t = 0} = {t : ℝ | iteratedDeriv 2 (fun s ↦ f (A.emb s q)) t = 0} := by
    ext t; simp [g, hit2 t]
  have hz3 : {t : ℝ | deriv g t = 0} =
      {t : ℝ | iteratedDeriv 3 (fun s ↦ f (A.emb s q)) t = 0} := by
    ext t; simp [g, hit3 t]
  have hosc := norm_integral_oscKernel_le_of_ncard_zeros (g := g) (M := C2 / ‖q‖ ^ 3) hk
    (by positivity) hg_cd hint2
    (fun t ↦ (hb2 _ (notMem_empty _) (hq1.trans_le (axisEmbed_norm_ge A t q).2)).trans
      (div_le_div_of_nonneg_left hC2.le (pow_pos (zero_lt_one.trans hq1) 3)
        (pow_le_pow_left₀ (norm_nonneg _) (axisEmbed_norm_ge A t q).2 3)))
    (hz2 ▸ (hz q 2 (by omega)).1) (hz2 ▸ (hz q 2 (by omega)).2)
    (hz3 ▸ (hz q 3 (by omega)).1) (hz3 ▸ (hz q 3 (by omega)).2)
  rw [hibp2, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans_eq (by dsimp [D]; ring)

private lemma axisFourierSlice_decay_outside_of_intervals (A : AxisEmbed3) {f : Euclid3 → ℝ}
    {W : Set Euclid3} {R_W R₀ R_len k : ℝ} {S : ℕ} (hk : k ≠ 0) (hR_len : 0 < R_len)
    (hW_sub : W ⊆ Metric.closedBall 0 R_W) (hWc : IsClosed W) (hf_sm : ContDiffOn ℝ ∞ f Wᶜ)
    (hd1_md : IsModerateDecreaseN3D 2 W (fun p ↦ fderiv ℝ f p A.v))
    (hd2_md : IsModerateDecreaseN3D 3 W (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ f r A.v) p A.v))
    (hz : ∀ q : Euclid2, R₀ < ‖q‖ → ∀ m ≤ 4,
      InBoundedIntervals S R_len {t ∈ {s | A.emb s q ∈ W}ᶜ |
        iteratedDeriv m (fun s ↦ f (A.emb s q)) t = 0}) :
    ∃ R_th ≥ 1, ∃ D > 0, ∀ q : Euclid2, R_th < ‖q‖ →
      ‖axisFourierSlice A f k q‖ ≤ D / ‖q‖ ^ 3 := by
  obtain ⟨C2, hC2, hb2⟩ := hd2_md
  let R_th : ℝ := max (max 1 R_W) R₀
  let D : ℝ :=
    (1 / |k| ^ 2) * ((((S + S + 1 : ℕ) : ℝ) * (4 * Real.pi / |k|) + (R_len + R_len)) * C2)
  refine ⟨R_th, (le_max_left 1 R_W).trans (le_max_left _ _), D, by positivity, fun q hq ↦ ?_⟩
  have hq1RW : max 1 R_W < ‖q‖ := (le_max_left _ _).trans_lt hq
  have hq1 : 1 < ‖q‖ := (le_max_left 1 R_W).trans_lt hq1RW
  have hqR₀ : R₀ < ‖q‖ := (le_max_right _ _).trans_lt hq
  have hcompl : ∀ t : ℝ, A.emb t q ∈ Wᶜ := fun t htW ↦ by
    have h1 : ‖A.emb t q‖ ≤ R_W := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub htW
    linarith [(le_max_right 1 R_W).trans_lt hq1RW, (axisEmbed_norm_ge A t q).2]
  obtain ⟨_, hint2, hibp2⟩ := axisFourierSlice_ibp2 A hk hW_sub hWc hf_sm hd1_md ⟨C2, hC2, hb2⟩
    hq1RW
  obtain ⟨_, hit2, hit3⟩ := axis_iteratedDeriv_eq A hWc hf_sm hcompl
  let d1 : Euclid3 → ℝ := fun p ↦ fderiv ℝ f p A.v
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ d1 (A.emb t q) A.v
  have hd1_sm : ContDiffOn ℝ ∞ d1 Wᶜ :=
    (hf_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hd2_sm : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ d1 p A.v) Wᶜ :=
    (hd1_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hg_cd : ContDiff ℝ 2 g := by
    rw [← contDiffOn_univ]
    exact (hd2_sm.comp (A.emb_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun t _ ↦ hcompl t).of_le (by simp)
  obtain ⟨n, u, v, hnS, huv, hlen, hcov⟩ :=
    inBoundedIntervals_union (hz q hqR₀ 2 (by omega)) (hz q hqR₀ 3 (by omega))
  have hosc := norm_integral_oscKernel_le_of_inBoundedIntervals (g := g) (M := C2 / ‖q‖ ^ 3)
    (L := R_len + R_len) (S := S + S) hk (by positivity) (by positivity) hg_cd hint2
    (fun t ↦ (hb2 _ (hcompl t) (hq1.trans_le (axisEmbed_norm_ge A t q).2)).trans
      (div_le_div_of_nonneg_left hC2.le (pow_pos (zero_lt_one.trans hq1) 3)
        (pow_le_pow_left₀ (norm_nonneg _) (axisEmbed_norm_ge A t q).2 3)))
    ⟨n, u, v, hnS, huv, hlen, fun t ht ↦ ht.elim
      (fun h ↦ hcov (Or.inl ⟨hcompl t, by simpa [g, d1, hit2 t] using h⟩))
      (fun h ↦ hcov (Or.inr ⟨hcompl t, by simpa [g, d1, hit3 t] using h⟩))⟩
  rw [hibp2, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans_eq (by dsimp [D]; ring)

private lemma fderiv_split_of_ball3 (v : Euclid3) {f f₁ f₂ : Euclid3 → ℝ} {R₀ : ℝ}
    (hf₁_sm : ContDiffOn ℝ ∞ f₁ (Metric.closedBall 0 R₀)ᶜ)
    (hf₂_sm : ContDiffOn ℝ ∞ f₂ (Metric.closedBall 0 R₀)ᶜ)
    (hsplit : ∀ p : Euclid3, R₀ < ‖p‖ → f p = f₁ p + f₂ p)
    {p : Euclid3} (hp : R₀ < ‖p‖) :
    fderiv ℝ f p v = fderiv ℝ f₁ p v + fderiv ℝ f₂ p v := by
  have hcompl : p ∈ (Metric.closedBall (0 : Euclid3) R₀)ᶜ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hev : f =ᶠ[𝓝 p] (fun q ↦ f₁ q + f₂ q) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    exact hsplit q hq
  have h1 := (hf₁_sm.differentiableOn (by simp)).differentiableAt
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hcompl)
  have h2 := (hf₂_sm.differentiableOn (by simp)).differentiableAt
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hcompl)
  rw [hev.fderiv_eq, fderiv_fun_add h1 h2]; rfl

/-- Integrating a continuous `IsModerateDecreaseN2DC 3 ∅` function against `oscKernel` yields a
continuous `IsModerateDecrease1DC` function in either variable. -/
lemma continuous_and_isModerateDecrease1DC_of_md3 {Φ : Euclid2 → ℂ}
    (hcont : Continuous Φ) (hmd : IsModerateDecreaseN2DC 3 ∅ Φ) (k : ℝ) :
    (Continuous (fun z : ℝ ↦ ∫ y : ℝ, Φ (vec2 y z) * oscKernel k y) ∧
     IsModerateDecrease1DC (fun z : ℝ ↦ ∫ y : ℝ, Φ (vec2 y z) * oscKernel k y)) ∧
    (Continuous (fun y : ℝ ↦ ∫ z : ℝ, Φ (vec2 y z) * oscKernel k z) ∧
     IsModerateDecrease1DC (fun y : ℝ ↦ ∫ z : ℝ, Φ (vec2 y z) * oscKernel k z)) := by
  have aux : ∀ Ψ : Euclid2 → ℂ, Continuous Ψ → IsModerateDecreaseN2DC 3 ∅ Ψ →
      Continuous (fun z : ℝ ↦ ∫ y : ℝ, Ψ (vec2 y z) * oscKernel k y) ∧
      IsModerateDecrease1DC (fun z : ℝ ↦ ∫ y : ℝ, Ψ (vec2 y z) * oscKernel k y) := by
    intro Ψ hΨc ⟨C, hC, hΨb⟩
    have hc_z : Continuous (fun z : ℝ ↦ ∫ y : ℝ, Ψ (vec2 y z) * oscKernel k y) := by
      rw [continuous_iff_continuousAt]; intro z₀
      let R : ℝ := |z₀| + 1
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
        (hΨc.comp continuous_vec2_prod).continuousOn
      let M : ℝ := max (2 * max M₀ 0) (2 * C) + 1
      have hdom : ∀ z ∈ Icc (-R) R, ∀ y : ℝ, ‖Ψ (vec2 y z)‖ ≤ M * (1 + y ^ 2)⁻¹ := fun z hz y ↦ by
        by_cases hy1 : |y| ≤ 1
        · have hb : ‖Ψ (vec2 y z)‖ ≤ max M₀ 0 :=
            (hM₀ (y, z) ⟨abs_le.mp hy1, hz⟩).trans (le_max_left _ _)
          have hinv : (1 : ℝ) / 2 ≤ (1 + y ^ 2)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (by positivity) (by nlinarith [(abs_le.mp hy1).1, (abs_le.mp hy1).2])
          calc ‖Ψ (vec2 y z)‖ ≤ 2 * max M₀ 0 * (1 / 2) := by linarith
            _ ≤ 2 * max M₀ 0 * (1 + y ^ 2)⁻¹ := by gcongr
            _ ≤ M * (1 + y ^ 2)⁻¹ := by
                gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
        · push Not at hy1
          have h1y : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith [one_lt_pow₀ hy1 two_ne_zero, sq_abs y]
          have hn : 1 < ‖vec2 y z‖ := hy1.trans_le (abs_fst_le_norm_vec2 y z)
          have hpow : y ^ 2 ≤ ‖vec2 y z‖ ^ 3 := by
            calc y ^ 2 ≤ ‖vec2 y z‖ ^ 2 := by rw [norm_vec2_sq]; linarith [sq_nonneg z]
              _ ≤ ‖vec2 y z‖ ^ 3 := by nlinarith
          calc ‖Ψ (vec2 y z)‖ ≤ C / ‖vec2 y z‖ ^ 3 := hΨb _ (notMem_empty _) hn
            _ ≤ C / y ^ 2 := div_le_div_of_nonneg_left hC.le (by nlinarith [sq_abs y]) hpow
            _ = 2 * C * (2 * y ^ 2)⁻¹ := by field_simp
            _ ≤ 2 * C * (1 + y ^ 2)⁻¹ := by gcongr
            _ ≤ M * (1 + y ^ 2)⁻¹ := by
                gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      exact (continuousOn_of_dominated (bound := fun y ↦ M * (1 + y ^ 2)⁻¹)
        (fun z _ ↦ ((hΨc.comp (contDiff_vec2_left z).continuous).mul
          (continuous_oscKernel k)).aestronglyMeasurable)
        (fun z hz ↦ Filter.Eventually.of_forall fun y ↦ by simpa [norm_oscKernel] using hdom z hz y)
        (Integrable.const_mul integrable_inv_one_add_sq M)
        (Filter.Eventually.of_forall fun y ↦ ((hΨc.comp (continuous_vec2_prod.comp
          (continuous_const.prodMk continuous_id))).mul
          continuous_const).continuousOn)).continuousAt
        (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le z₀])
          (by dsimp [R]; linarith [le_abs_self z₀]))
    refine ⟨hc_z, ⟨C * Real.pi, by positivity, fun z hz1 ↦ ?_⟩⟩
    have hz_pos : 0 < |z| := zero_lt_one.trans hz1
    have hpt : ∀ y : ℝ, ‖Ψ (vec2 y z) * oscKernel k y‖ ≤ (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹ :=
      fun y ↦ by
        rw [norm_mul, norm_oscKernel, mul_one]
        have hn : 1 < ‖vec2 y z‖ := hz1.trans_le (abs_snd_le_norm_vec2 y z)
        have hden : |z| * (y ^ 2 + |z| ^ 2) ≤ ‖vec2 y z‖ ^ 3 := by
          have h1 : |z| ≤ ‖vec2 y z‖ := abs_snd_le_norm_vec2 y z
          have h2 : y ^ 2 + |z| ^ 2 = ‖vec2 y z‖ ^ 2 := by rw [sq_abs, norm_vec2_sq]
          calc |z| * (y ^ 2 + |z| ^ 2) = |z| * ‖vec2 y z‖ ^ 2 := by rw [h2]
            _ ≤ ‖vec2 y z‖ * ‖vec2 y z‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = ‖vec2 y z‖ ^ 3 := by ring
        exact (hΨb _ (notMem_empty _) hn).trans
          ((div_le_div_of_nonneg_left hC.le (by positivity) hden).trans_eq
            (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
    have hint_dom : Integrable (fun y : ℝ ↦ (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹) :=
      (integrable_inv_sq_add_sq hz_pos).const_mul (C / |z|)
    have hint_Ψ : Integrable (fun y : ℝ ↦ Ψ (vec2 y z) * oscKernel k y) :=
      hint_dom.mono' ((hΨc.comp (contDiff_vec2_left z).continuous).mul
        (continuous_oscKernel k)).aestronglyMeasurable (ae_of_all _ hpt)
    calc ‖∫ y : ℝ, Ψ (vec2 y z) * oscKernel k y‖
        ≤ ∫ y : ℝ, ‖Ψ (vec2 y z) * oscKernel k y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹ := integral_mono hint_Ψ.norm hint_dom hpt
      _ = (C / |z|) * ∫ y : ℝ, (y ^ 2 + |z| ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ (C / |z|) * (Real.pi / |z|) :=
          mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hz_pos) (by positivity)
      _ = C * Real.pi / |z| ^ 2 := by ring
  refine ⟨aux Φ hcont hmd, ?_⟩
  obtain ⟨C, hC, hb⟩ := hmd
  have hswap : Continuous (Φ ∘ swap2) := hcont.comp swap2.continuous
  have hmd_swap : IsModerateDecreaseN2DC 3 ∅ (Φ ∘ swap2) :=
    ⟨C, hC, fun q _ hq1 ↦ by
      simpa [swap2.norm_map] using hb (swap2 q) (notMem_empty _) (by rwa [swap2.norm_map])⟩
  have hres := aux (Φ ∘ swap2) hswap hmd_swap
  simpa only [Function.comp_apply, swap2_vec2] using hres

/-! ### 3. Bundled Statement and Proofs of Lemmas `normal4` and `normal4quasi` -/

/-- Complete conclusion of Lemmas `\label{normal4}` and `\label{normal4quasi}` for a smooth
function $f : \mathbb{R}^3 \to \mathbb{R}$ and nonzero frequencies $k_1, k_2, k_3 \neq 0$:
improper convergence, continuity, and cubic decay (`IsModerateDecreaseN2DC 3 ∅`) of $A, B, C$,
together with joint symmetric-rectangle convergence, continuity, quadratic decay
(`IsModerateDecrease1DC`), and all six iterated-slice identities for $F, G, H$. -/
@[expose] def FourierSlices3DConclusion (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : Prop :=
  (∀ y z : ℝ, Tendsto (fun r : ℝ ↦ ∫ x in (-r)..r, (f (vec3 x y z) : ℂ) * oscKernel k₁ x)
    atTop (𝓝 (fourierSliceA3 f k₁ (vec2 y z)))) ∧
  (∀ x z : ℝ, Tendsto (fun r : ℝ ↦ ∫ y in (-r)..r, (f (vec3 x y z) : ℂ) * oscKernel k₂ y)
    atTop (𝓝 (fourierSliceB3 f k₂ (vec2 x z)))) ∧
  (∀ x y : ℝ, Tendsto (fun r : ℝ ↦ ∫ z in (-r)..r, (f (vec3 x y z) : ℂ) * oscKernel k₃ z)
    atTop (𝓝 (fourierSliceC3 f k₃ (vec2 x y)))) ∧
  Continuous (fourierSliceA3 f k₁) ∧
  Continuous (fourierSliceB3 f k₂) ∧
  Continuous (fourierSliceC3 f k₃) ∧
  IsModerateDecreaseN2DC 3 ∅ (fourierSliceA3 f k₁) ∧
  IsModerateDecreaseN2DC 3 ∅ (fourierSliceB3 f k₂) ∧
  IsModerateDecreaseN2DC 3 ∅ (fourierSliceC3 f k₃) ∧
  (∀ z : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
    (atTop ×ˢ atTop) (𝓝 (fourierPlaneF3 f k₁ k₂ z))) ∧
  (∀ y : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ z in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₃ z)
    (atTop ×ˢ atTop) (𝓝 (fourierPlaneG3 f k₁ k₃ y))) ∧
  (∀ x : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ z in (-p.1)..p.1,
      (∫ y in (-p.2)..p.2, (f (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z)
    (atTop ×ˢ atTop) (𝓝 (fourierPlaneH3 f k₂ k₃ x))) ∧
  Continuous (fourierPlaneF3 f k₁ k₂) ∧
  Continuous (fourierPlaneG3 f k₁ k₃) ∧
  Continuous (fourierPlaneH3 f k₂ k₃) ∧
  IsModerateDecrease1DC (fourierPlaneF3 f k₁ k₂) ∧
  IsModerateDecrease1DC (fourierPlaneG3 f k₁ k₃) ∧
  IsModerateDecrease1DC (fourierPlaneH3 f k₂ k₃) ∧
  (∀ z : ℝ, fourierPlaneF3 f k₁ k₂ z = ∫ y : ℝ, fourierSliceA3 f k₁ (vec2 y z) * oscKernel k₂ y ∧
    fourierPlaneF3 f k₁ k₂ z = ∫ x : ℝ, fourierSliceB3 f k₂ (vec2 x z) * oscKernel k₁ x) ∧
  (∀ y : ℝ, fourierPlaneG3 f k₁ k₃ y = ∫ z : ℝ, fourierSliceA3 f k₁ (vec2 y z) * oscKernel k₃ z ∧
    fourierPlaneG3 f k₁ k₃ y = ∫ x : ℝ, fourierSliceC3 f k₃ (vec2 x y) * oscKernel k₁ x) ∧
  (∀ x : ℝ, fourierPlaneH3 f k₂ k₃ x = ∫ z : ℝ, fourierSliceB3 f k₂ (vec2 x z) * oscKernel k₃ z ∧
    fourierPlaneH3 f k₂ k₃ x = ∫ y : ℝ, fourierSliceC3 f k₃ (vec2 x y) * oscKernel k₂ y)

private lemma fourierSlices3D_assemble {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (hf_sm : ContDiff ℝ ∞ f)
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k → IsModerateDecreaseN3D (i + j + k + 1) ∅
      (partialDeriv3 i j k f))
    (hmdA : IsModerateDecreaseN2DC 3 ∅ (fourierSliceA3 f k₁))
    (hmdB : IsModerateDecreaseN2DC 3 ∅ (fourierSliceB3 f k₂))
    (hmdC : IsModerateDecreaseN2DC 3 ∅ (fourierSliceC3 f k₃))
    (h2DZ : ∀ z : ℝ, (IsVeryModerateDecrease2D ∅ (sliceZ3 f z) ∧
      IsModerateDecrease2D ∅ (fun q ↦ fderiv ℝ (sliceZ3 f z) q e20) ∧
      IsModerateDecrease2D ∅ (fun q ↦ fderiv ℝ (sliceZ3 f z) q e21)) ∧
      fourier2D_X (sliceZ3 f z) k₁ k₂ = fourier2D_Y (sliceZ3 f z) k₁ k₂ ∧
      Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
        (∫ x in (-p.2)..p.2, (sliceZ3 f z (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
        (atTop ×ˢ atTop) (𝓝 (fourier2D_X (sliceZ3 f z) k₁ k₂)))
    (h2DY : ∀ y : ℝ, fourier2D_X (sliceY3 f y) k₁ k₃ = fourier2D_Y (sliceY3 f y) k₁ k₃ ∧
      Tendsto (fun p : ℝ × ℝ ↦ ∫ z in (-p.1)..p.1,
        (∫ x in (-p.2)..p.2, (sliceY3 f y (vec2 x z) : ℂ) * oscKernel k₁ x) * oscKernel k₃ z)
        (atTop ×ˢ atTop) (𝓝 (fourier2D_X (sliceY3 f y) k₁ k₃)))
    (h2DX : ∀ x : ℝ, (IsVeryModerateDecrease2D ∅ (sliceX3 f x) ∧
      IsModerateDecrease2D ∅ (fun q ↦ fderiv ℝ (sliceX3 f x) q e21)) ∧
      fourier2D_X (sliceX3 f x) k₂ k₃ = fourier2D_Y (sliceX3 f x) k₂ k₃ ∧
      Tendsto (fun p : ℝ × ℝ ↦ ∫ z in (-p.1)..p.1,
        (∫ y in (-p.2)..p.2, (sliceX3 f x (vec2 y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z)
        (atTop ×ˢ atTop) (𝓝 (fourier2D_X (sliceX3 f x) k₂ k₃))) :
    FourierSlices3DConclusion f k₁ k₂ k₃ := by
  have hcA : Continuous (fourierSliceA3 f k₁) := by
    rw [show fourierSliceA3 f k₁ = axisFourierSlice axisX3 f k₁ from
      funext (fourierSliceA3_eq_axis f hf_sm k₁)]
    exact continuous_axisFourierSlice axisX3 hf_sm (by simpa [axisX3] using hpderiv 1 0 0 le_rfl)
  have hcB : Continuous (fourierSliceB3 f k₂) := by
    rw [show fourierSliceB3 f k₂ = axisFourierSlice axisY3 f k₂ from
      funext (fourierSliceB3_eq_axis f hf_sm k₂)]
    exact continuous_axisFourierSlice axisY3 hf_sm (by simpa [axisY3] using hpderiv 0 1 0 le_rfl)
  have hcC : Continuous (fourierSliceC3 f k₃) := by
    rw [show fourierSliceC3 f k₃ = axisFourierSlice axisZ3 f k₃ from
      funext (fourierSliceC3_eq_axis f hf_sm k₃)]
    exact continuous_axisFourierSlice axisZ3 hf_sm (by simpa [axisZ3] using hpderiv 0 0 1 le_rfl)
  have hY_X_eq_A : ∀ y z : ℝ, fourierSliceX2 (sliceY3 f y) k₁ z = fourierSliceA3 f k₁ (vec2 y z) :=
    fun y z ↦ by
      rw [fourierSliceA3_eq_axis f hf_sm k₁ (vec2 y z)]
      dsimp [fourierSliceX2_def, axisFourierSlice, axisX3]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hd1 : HasDerivAt (fun t ↦ f (vec3 t y z)) (fderiv ℝ f (vec3 x y z) e30) x :=
        (hf_sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
          (axisX3.hasDeriv_t x (vec2 y z))
      have hsmY : ContDiff ℝ ∞ (sliceY3 f y) :=
        hf_sm.comp (axisY3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
      have hd2 := hasDerivAt_sliceY2 isClosed_empty hsmY.contDiffOn (x := x) (y := z) (by simp)
      rw [← hd2.deriv, show sliceY2 (sliceY3 f y) z = fun t ↦ f (vec3 t y z) from rfl,
        hd1.deriv]
  have hY_Y_eq_C : ∀ y x : ℝ, fourierSliceY2 (sliceY3 f y) x k₃ = fourierSliceC3 f k₃ (vec2 x y) :=
    fun y x ↦ by
      rw [fourierSliceC3_eq_axis f hf_sm k₃ (vec2 x y)]
      dsimp [fourierSliceY2_def, axisFourierSlice, axisZ3]
      congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have hd1 : HasDerivAt (fun t ↦ f (vec3 x y t)) (fderiv ℝ f (vec3 x y z) e32) z :=
        (hf_sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
          (axisZ3.hasDeriv_t z (vec2 x y))
      have hsmY : ContDiff ℝ ∞ (sliceY3 f y) :=
        hf_sm.comp (axisY3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
      have hd2 : HasDerivAt (fun t ↦ sliceY3 f y (vec2 x t))
          (fderiv ℝ (sliceY3 f y) (vec2 x z) e21) z :=
        (hsmY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
          (hasDerivAt_vec2_right x z)
      rw [← hd2.deriv, show (fun t ↦ sliceY3 f y (vec2 x t)) = fun t ↦ f (vec3 x y t) from rfl,
        hd1.deriv]
  have hX_X_eq_B : ∀ x z : ℝ, fourierSliceX2 (sliceX3 f x) k₂ z = fourierSliceB3 f k₂ (vec2 x z) :=
    fun x z ↦ by
      rw [fourierSliceB3_eq_axis f hf_sm k₂ (vec2 x z)]
      dsimp [fourierSliceX2_def, axisFourierSlice, axisY3]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hd1 : HasDerivAt (fun t ↦ f (vec3 x t z)) (fderiv ℝ f (vec3 x y z) e31) y :=
        (hf_sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
          (axisY3.hasDeriv_t y (vec2 x z))
      have hsmX : ContDiff ℝ ∞ (sliceX3 f x) :=
        hf_sm.comp (axisX3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
      have hd2 := hasDerivAt_sliceY2 isClosed_empty hsmX.contDiffOn (x := y) (y := z) (by simp)
      rw [← hd2.deriv, show sliceY2 (sliceX3 f x) z = fun t ↦ f (vec3 x t z) from rfl,
        hd1.deriv]
  have hF_eq : fourierPlaneF3 f k₁ k₂ =
      fun z : ℝ ↦ ∫ y : ℝ, fourierSliceA3 f k₁ (vec2 y z) * oscKernel k₂ y :=
    funext fun z ↦ by simp [fourierPlaneF3, fourier2D_X_def, fourierSliceA3]
  have hG_eq : fourierPlaneG3 f k₁ k₃ =
      fun y : ℝ ↦ ∫ z : ℝ, fourierSliceA3 f k₁ (vec2 y z) * oscKernel k₃ z :=
    funext fun y ↦ by
      dsimp [fourierPlaneG3, fourier2D_X_def]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hY_X_eq_A y z])
  have hH_eq : fourierPlaneH3 f k₂ k₃ =
      fun x : ℝ ↦ ∫ z : ℝ, fourierSliceB3 f k₂ (vec2 x z) * oscKernel k₃ z :=
    funext fun x ↦ by
      dsimp [fourierPlaneH3, fourier2D_X_def]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hX_X_eq_B x z])
  obtain ⟨⟨hcF, hmdF⟩, _⟩ := continuous_and_isModerateDecrease1DC_of_md3 hcA hmdA k₂
  obtain ⟨_, ⟨hcG, hmdG⟩⟩ := continuous_and_isModerateDecrease1DC_of_md3 hcA hmdA k₃
  obtain ⟨_, ⟨hcH, hmdH⟩⟩ := continuous_and_isModerateDecrease1DC_of_md3 hcB hmdB k₃
  rw [← hF_eq] at hcF hmdF
  rw [← hG_eq] at hcG hmdG
  rw [← hH_eq] at hcH hmdH
  refine ⟨fun y z ↦ ?_, fun x z ↦ ?_, fun x y ↦ ?_, hcA, hcB, hcC, hmdA, hmdB, hmdC,
    fun z ↦ (h2DZ z).2.2, fun y ↦ (h2DY y).2, fun x ↦ (h2DX x).2.2,
    hcF, hcG, hcH, hmdF, hmdG, hmdH, fun z ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsmZ : ContDiff ℝ ∞ (sliceZ3 f z) :=
      hf_sm.comp (axisZ3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
    simpa [fourierSliceA3, sliceZ3_def] using
      (tendsto_fourierSliceX2_of_decay hk₁ hsmZ (h2DZ z).1.1 (h2DZ z).1.2.1 (y := y)).2
  · have hsmZ : ContDiff ℝ ∞ (sliceZ3 f z) :=
      hf_sm.comp (axisZ3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
    simpa [fourierSliceB3, sliceZ3_def] using
      (tendsto_fourierSliceY2_of_decay hk₂ hsmZ (h2DZ z).1.1 (h2DZ z).1.2.2 (x := x)).2
  · have hsmX : ContDiff ℝ ∞ (sliceX3 f x) :=
      hf_sm.comp (axisX3.emb_smooth.comp (contDiff_const.prodMk contDiff_id))
    simpa [fourierSliceC3, sliceX3_def] using
      (tendsto_fourierSliceY2_of_decay hk₃ hsmX (h2DX x).1.1 (h2DX x).1.2 (x := y)).2
  · exact ⟨congr_fun hF_eq z, (h2DZ z).2.1.trans (by simp [fourier2D_Y_def, fourierSliceB3])⟩
  · refine ⟨congr_fun hG_eq y, (h2DY y).1.trans ?_⟩
    dsimp [fourier2D_Y_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hY_Y_eq_C y x])
  · refine ⟨congr_fun hH_eq x, (h2DX x).2.1.trans ?_⟩
    simp [fourier2D_Y_def, fourierSliceC3]

/-- Lemma `\label{normal4}`: for `IsNormal3D ∅ f` and nonzero frequencies $k_1, k_2, k_3$, all
conclusions of `FourierSlices3DConclusion` hold. -/
theorem fourierSlices3D_of_isNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsNormal3D ∅ f) :
    FourierSlices3DConclusion f k₁ k₂ k₃ := by
  rcases hf with ⟨_, _, hf_sm, hX, hY, hZ, _, hpderiv, ⟨val, hzXY, hzXZ, hzYZ⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty3 hf_sm
  have hmdA : IsModerateDecreaseN2DC 3 ∅ (fourierSliceA3 f k₁) := by
    rw [show fourierSliceA3 f k₁ = axisFourierSlice axisX3 f k₁ from
      funext (fourierSliceA3_eq_axis f hf_all k₁)]
    refine isModerateDecreaseN2DC3_axis_of_ncard axisX3 (val := val) hk₁ hf_all
      (by simpa [axisX3] using hpderiv 1 0 0 le_rfl)
      (by simpa [axisX3] using hpderiv 2 0 0 (by omega)) fun q m hm ↦ ?_
    rw [show (fun s ↦ f (axisX3.emb s q)) = sliceYZ3 f (q 0) (q 1) from rfl]
    simpa [sliceSetYZ3_def] using hzYZ (q 0) (q 1) m hm
  have hmdB : IsModerateDecreaseN2DC 3 ∅ (fourierSliceB3 f k₂) := by
    rw [show fourierSliceB3 f k₂ = axisFourierSlice axisY3 f k₂ from
      funext (fourierSliceB3_eq_axis f hf_all k₂)]
    refine isModerateDecreaseN2DC3_axis_of_ncard axisY3 (val := val) hk₂ hf_all
      (by simpa [axisY3] using hpderiv 0 1 0 le_rfl)
      (by simpa [axisY3] using hpderiv 0 2 0 (by omega)) fun q m hm ↦ ?_
    rw [show (fun s ↦ f (axisY3.emb s q)) = sliceXZ3 f (q 0) (q 1) from rfl]
    simpa [sliceSetXZ3_def] using hzXZ (q 0) (q 1) m hm
  have hmdC : IsModerateDecreaseN2DC 3 ∅ (fourierSliceC3 f k₃) := by
    rw [show fourierSliceC3 f k₃ = axisFourierSlice axisZ3 f k₃ from
      funext (fourierSliceC3_eq_axis f hf_all k₃)]
    refine isModerateDecreaseN2DC3_axis_of_ncard axisZ3 (val := val) hk₃ hf_all
      (by simpa [axisZ3] using hpderiv 0 0 1 le_rfl)
      (by simpa [axisZ3] using hpderiv 0 0 2 (by omega)) fun q m hm ↦ ?_
    rw [show (fun s ↦ f (axisZ3.emb s q)) = sliceXY3 f (q 0) (q 1) from rfl]
    simpa [sliceSetXY3_def] using hzXY (q 0) (q 1) m hm
  refine fourierSlices3D_assemble hk₁ hk₂ hk₃ hf_all hpderiv hmdA hmdB hmdC
    (fun z ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_)
  · have hZz : IsNormal2D ∅ (sliceZ3 f z) := hZ z
    have hf2 := fourier2D_eq_of_isNormal2D hk₁ hk₂ hZz
    exact ⟨⟨hZz.2.2.2.2.2.1, hZz.2.2.2.2.2.2.1, hZz.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩
  · have hf2 := fourier2D_eq_of_isNormal2D hk₁ hk₃ (hY y)
    exact ⟨hf2.2.2.1, hf2.2.2.2⟩
  · have hXx : IsNormal2D ∅ (sliceX3 f x) := hX x
    have hf2 := fourier2D_eq_of_isNormal2D hk₂ hk₃ hXx
    exact ⟨⟨hXx.2.2.2.2.2.1, hXx.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩

/-- Lemma `\label{normal4quasi}` (quasi-normal case): for `IsQuasiNormal3D ∅ f` and nonzero
frequencies $k_1, k_2, k_3$, all conclusions of `FourierSlices3DConclusion` hold. -/
theorem fourierSlices3D_of_isQuasiNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsQuasiNormal3D ∅ f) :
    FourierSlices3DConclusion f k₁ k₂ k₃ := by
  rcases hf with ⟨_, _, hf_sm, hX, hY, hZ, _, hpderiv, ⟨R₀, _, S, R_len, hR_len,
    hzXY, hzXZ, hzYZ⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty3 hf_sm
  have hmdA : IsModerateDecreaseN2DC 3 ∅ (fourierSliceA3 f k₁) := by
    rw [show fourierSliceA3 f k₁ = axisFourierSlice axisX3 f k₁ from
      funext (fourierSliceA3_eq_axis f hf_all k₁)]
    obtain ⟨R_th, _, D, hD, hdec⟩ := axisFourierSlice_decay_outside_of_intervals axisX3
      (R_W := 0) (R₀ := R₀) hk₁ hR_len (empty_subset _) isClosed_empty hf_sm
      (by simpa [axisX3] using hpderiv 1 0 0 le_rfl)
      (by simpa [axisX3] using hpderiv 2 0 0 (by omega))
      fun q hq m hm ↦ by
        rw [show (fun s ↦ f (axisX3.emb s q)) = sliceYZ3 f (q 0) (q 1) from rfl]
        simpa [axisX3, sliceSetYZ3_def] using hzYZ (q 0) (q 1) (by simpa using hq) m hm
    exact extend_decay2D_to_gt_one 3
      (continuous_axisFourierSlice axisX3 hf_all (by simpa [axisX3] using hpderiv 1 0 0 le_rfl))
      hD hdec
  have hmdB : IsModerateDecreaseN2DC 3 ∅ (fourierSliceB3 f k₂) := by
    rw [show fourierSliceB3 f k₂ = axisFourierSlice axisY3 f k₂ from
      funext (fourierSliceB3_eq_axis f hf_all k₂)]
    obtain ⟨R_th, _, D, hD, hdec⟩ := axisFourierSlice_decay_outside_of_intervals axisY3
      (R_W := 0) (R₀ := R₀) hk₂ hR_len (empty_subset _) isClosed_empty hf_sm
      (by simpa [axisY3] using hpderiv 0 1 0 le_rfl)
      (by simpa [axisY3] using hpderiv 0 2 0 (by omega))
      fun q hq m hm ↦ by
        rw [show (fun s ↦ f (axisY3.emb s q)) = sliceXZ3 f (q 0) (q 1) from rfl]
        simpa [axisY3, sliceSetXZ3_def] using hzXZ (q 0) (q 1) (by simpa using hq) m hm
    exact extend_decay2D_to_gt_one 3
      (continuous_axisFourierSlice axisY3 hf_all (by simpa [axisY3] using hpderiv 0 1 0 le_rfl))
      hD hdec
  have hmdC : IsModerateDecreaseN2DC 3 ∅ (fourierSliceC3 f k₃) := by
    rw [show fourierSliceC3 f k₃ = axisFourierSlice axisZ3 f k₃ from
      funext (fourierSliceC3_eq_axis f hf_all k₃)]
    obtain ⟨R_th, _, D, hD, hdec⟩ := axisFourierSlice_decay_outside_of_intervals axisZ3
      (R_W := 0) (R₀ := R₀) hk₃ hR_len (empty_subset _) isClosed_empty hf_sm
      (by simpa [axisZ3] using hpderiv 0 0 1 le_rfl)
      (by simpa [axisZ3] using hpderiv 0 0 2 (by omega))
      fun q hq m hm ↦ by
        rw [show (fun s ↦ f (axisZ3.emb s q)) = sliceXY3 f (q 0) (q 1) from rfl]
        simpa [axisZ3, sliceSetXY3_def] using hzXY (q 0) (q 1) (by simpa using hq) m hm
    exact extend_decay2D_to_gt_one 3
      (continuous_axisFourierSlice axisZ3 hf_all (by simpa [axisZ3] using hpderiv 0 0 1 le_rfl))
      hD hdec
  refine fourierSlices3D_assemble hk₁ hk₂ hk₃ hf_all hpderiv hmdA hmdB hmdC
    (fun z ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_)
  · have hZz : IsQuasiNormal2D ∅ (sliceZ3 f z) := hZ z
    have hf2 := fourier2D_eq_of_isQuasiNormal2D hk₁ hk₂ hZz
    exact ⟨⟨hZz.2.2.2.2.2.1, hZz.2.2.2.2.2.2.1, hZz.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩
  · have hf2 := fourier2D_eq_of_isQuasiNormal2D hk₁ hk₃ (hY y)
    exact ⟨hf2.2.2.1, hf2.2.2.2⟩
  · have hXx : IsQuasiNormal2D ∅ (sliceX3 f x) := hX x
    have hf2 := fourier2D_eq_of_isQuasiNormal2D hk₂ hk₃ hXx
    exact ⟨⟨hXx.2.2.2.2.2.1, hXx.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩

private lemma isModerateDecreaseN2DC3_axis_of_split (A : AxisEmbed3) {f f₁ f₂ : Euclid3 → ℝ}
    {R₀ R₁ R₂ R_len₁ R_len₂ k : ℝ} {S₁ S₂ : ℕ} (hk : k ≠ 0)
    (hR_len₁ : 0 < R_len₁) (hR_len₂ : 0 < R_len₂)
    (hf_sm : ContDiff ℝ ∞ f)
    (hf₁_sm : ContDiffOn ℝ ∞ f₁ (Metric.closedBall 0 R₀)ᶜ)
    (hf₂_sm : ContDiffOn ℝ ∞ f₂ (Metric.closedBall 0 R₀)ᶜ)
    (hd1_md : IsModerateDecreaseN3D 2 ∅ (fun p ↦ fderiv ℝ f p A.v))
    (hd1_1 : IsModerateDecreaseN3D 2 (Metric.closedBall 0 R₀) (fun p ↦ fderiv ℝ f₁ p A.v))
    (hd2_1 : IsModerateDecreaseN3D 3 (Metric.closedBall 0 R₀)
      (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ f₁ r A.v) p A.v))
    (hd1_2 : IsModerateDecreaseN3D 2 (Metric.closedBall 0 R₀) (fun p ↦ fderiv ℝ f₂ p A.v))
    (hd2_2 : IsModerateDecreaseN3D 3 (Metric.closedBall 0 R₀)
      (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ f₂ r A.v) p A.v))
    (hz₁ : ∀ q : Euclid2, R₁ < ‖q‖ → ∀ m ≤ 4,
      InBoundedIntervals S₁ R_len₁ {t ∈ {s | A.emb s q ∈ Metric.closedBall 0 R₀}ᶜ |
        iteratedDeriv m (fun s ↦ f₁ (A.emb s q)) t = 0})
    (hz₂ : ∀ q : Euclid2, R₂ < ‖q‖ → ∀ m ≤ 4,
      InBoundedIntervals S₂ R_len₂ {t ∈ {s | A.emb s q ∈ Metric.closedBall 0 R₀}ᶜ |
        iteratedDeriv m (fun s ↦ f₂ (A.emb s q)) t = 0})
    (hsplit : ∀ p : Euclid3, R₀ < ‖p‖ → f p = f₁ p + f₂ p) :
    IsModerateDecreaseN2DC 3 ∅ (axisFourierSlice A f k) := by
  obtain ⟨Rt₁, _, D₁, hD₁, hdec₁⟩ := axisFourierSlice_decay_outside_of_intervals A
    (R_W := R₀) (R₀ := R₁) hk hR_len₁ Subset.rfl Metric.isClosed_closedBall hf₁_sm hd1_1 hd2_1 hz₁
  obtain ⟨Rt₂, _, D₂, hD₂, hdec₂⟩ := axisFourierSlice_decay_outside_of_intervals A
    (R_W := R₀) (R₀ := R₂) hk hR_len₂ Subset.rfl Metric.isClosed_closedBall hf₂_sm hd1_2 hd2_2 hz₂
  let R : ℝ := max (max 1 R₀) (max Rt₁ Rt₂)
  refine extend_decay2D_to_gt_one 3 (continuous_axisFourierSlice A hf_sm hd1_md)
    (R := R) (D := D₁ + D₂) (by positivity) fun q hq ↦ ?_
  have hq1R₀ : max 1 R₀ < ‖q‖ := (le_max_left _ _).trans_lt hq
  have hqR₀ : R₀ < ‖q‖ := (le_max_right 1 R₀).trans_lt hq1R₀
  have hqRt₁ : Rt₁ < ‖q‖ := ((le_max_left Rt₁ Rt₂).trans (le_max_right _ _)).trans_lt hq
  have hqRt₂ : Rt₂ < ‖q‖ := ((le_max_right Rt₁ Rt₂).trans (le_max_right _ _)).trans_lt hq
  obtain ⟨hint1_1, _, _⟩ := axisFourierSlice_ibp2 A hk Subset.rfl Metric.isClosed_closedBall
    hf₁_sm hd1_1 hd2_1 hq1R₀
  obtain ⟨hint1_2, _, _⟩ := axisFourierSlice_ibp2 A hk Subset.rfl Metric.isClosed_closedBall
    hf₂_sm hd1_2 hd2_2 hq1R₀
  have heq : axisFourierSlice A f k q =
      axisFourierSlice A f₁ k q + axisFourierSlice A f₂ k q := by
    dsimp [axisFourierSlice]
    have hfun : (fun t : ℝ ↦ ((fderiv ℝ f (A.emb t q) A.v : ℝ) : ℂ) * oscKernel k t) =
        fun t : ℝ ↦ ((fderiv ℝ f₁ (A.emb t q) A.v : ℝ) : ℂ) * oscKernel k t +
          ((fderiv ℝ f₂ (A.emb t q) A.v : ℝ) : ℂ) * oscKernel k t := funext fun t ↦ by
      rw [fderiv_split_of_ball3 A.v hf₁_sm hf₂_sm hsplit
        (hqR₀.trans_le (axisEmbed_norm_ge A t q).2), Complex.ofReal_add]; ring
    rw [hfun, integral_add (integrable_ofReal_mul_oscKernel hint1_1 k)
      (integrable_ofReal_mul_oscKernel hint1_2 k), mul_add]
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add (hdec₁ q hqRt₁) (hdec₂ q hqRt₂)).trans_eq (by ring))

/-- Lemma `\label{normal4quasi}` (quasi-split normal case): for `IsQuasiSplitNormal3D ∅ f` and
nonzero frequencies $k_1, k_2, k_3$, all conclusions of `FourierSlices3DConclusion` hold. -/
theorem fourierSlices3D_of_isQuasiSplitNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsQuasiSplitNormal3D ∅ f) :
    FourierSlices3DConclusion f k₁ k₂ k₃ := by
  rcases hf with ⟨_, _, hf_sm, hX, hY, hZ, _, hpderiv,
    ⟨R₀, _, f₁, f₂, hf₁, hf₂, hsplit⟩⟩
  rcases hf₁ with ⟨_, _, hf₁_sm, _, _, _, _, hp₁, ⟨R₁, _, S₁, Rl₁, hRl₁, hzXY₁, hzXZ₁, hzYZ₁⟩⟩
  rcases hf₂ with ⟨_, _, hf₂_sm, _, _, _, _, hp₂, ⟨R₂, _, S₂, Rl₂, hRl₂, hzXY₂, hzXZ₂, hzYZ₂⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty3 hf_sm
  have hmdA : IsModerateDecreaseN2DC 3 ∅ (fourierSliceA3 f k₁) := by
    rw [show fourierSliceA3 f k₁ = axisFourierSlice axisX3 f k₁ from
      funext (fourierSliceA3_eq_axis f hf_all k₁)]
    exact isModerateDecreaseN2DC3_axis_of_split axisX3 hk₁ hRl₁ hRl₂ hf_all hf₁_sm hf₂_sm
      (by simpa [axisX3] using hpderiv 1 0 0 le_rfl)
      (by simpa [axisX3] using hp₁ 1 0 0 le_rfl) (by simpa [axisX3] using hp₁ 2 0 0 (by omega))
      (by simpa [axisX3] using hp₂ 1 0 0 le_rfl) (by simpa [axisX3] using hp₂ 2 0 0 (by omega))
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₁ (axisX3.emb s q)) = sliceYZ3 f₁ (q 0) (q 1) from rfl]
        simpa [axisX3, sliceSetYZ3_def] using hzYZ₁ (q 0) (q 1) (by simpa using hq) m hm)
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₂ (axisX3.emb s q)) = sliceYZ3 f₂ (q 0) (q 1) from rfl]
        simpa [axisX3, sliceSetYZ3_def] using hzYZ₂ (q 0) (q 1) (by simpa using hq) m hm)
      hsplit
  have hmdB : IsModerateDecreaseN2DC 3 ∅ (fourierSliceB3 f k₂) := by
    rw [show fourierSliceB3 f k₂ = axisFourierSlice axisY3 f k₂ from
      funext (fourierSliceB3_eq_axis f hf_all k₂)]
    exact isModerateDecreaseN2DC3_axis_of_split axisY3 hk₂ hRl₁ hRl₂ hf_all hf₁_sm hf₂_sm
      (by simpa [axisY3] using hpderiv 0 1 0 le_rfl)
      (by simpa [axisY3] using hp₁ 0 1 0 le_rfl) (by simpa [axisY3] using hp₁ 0 2 0 (by omega))
      (by simpa [axisY3] using hp₂ 0 1 0 le_rfl) (by simpa [axisY3] using hp₂ 0 2 0 (by omega))
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₁ (axisY3.emb s q)) = sliceXZ3 f₁ (q 0) (q 1) from rfl]
        simpa [axisY3, sliceSetXZ3_def] using hzXZ₁ (q 0) (q 1) (by simpa using hq) m hm)
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₂ (axisY3.emb s q)) = sliceXZ3 f₂ (q 0) (q 1) from rfl]
        simpa [axisY3, sliceSetXZ3_def] using hzXZ₂ (q 0) (q 1) (by simpa using hq) m hm)
      hsplit
  have hmdC : IsModerateDecreaseN2DC 3 ∅ (fourierSliceC3 f k₃) := by
    rw [show fourierSliceC3 f k₃ = axisFourierSlice axisZ3 f k₃ from
      funext (fourierSliceC3_eq_axis f hf_all k₃)]
    exact isModerateDecreaseN2DC3_axis_of_split axisZ3 hk₃ hRl₁ hRl₂ hf_all hf₁_sm hf₂_sm
      (by simpa [axisZ3] using hpderiv 0 0 1 le_rfl)
      (by simpa [axisZ3] using hp₁ 0 0 1 le_rfl) (by simpa [axisZ3] using hp₁ 0 0 2 (by omega))
      (by simpa [axisZ3] using hp₂ 0 0 1 le_rfl) (by simpa [axisZ3] using hp₂ 0 0 2 (by omega))
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₁ (axisZ3.emb s q)) = sliceXY3 f₁ (q 0) (q 1) from rfl]
        simpa [axisZ3, sliceSetXY3_def] using hzXY₁ (q 0) (q 1) (by simpa using hq) m hm)
      (fun q hq m hm ↦ by
        rw [show (fun s ↦ f₂ (axisZ3.emb s q)) = sliceXY3 f₂ (q 0) (q 1) from rfl]
        simpa [axisZ3, sliceSetXY3_def] using hzXY₂ (q 0) (q 1) (by simpa using hq) m hm)
      hsplit
  refine fourierSlices3D_assemble hk₁ hk₂ hk₃ hf_all hpderiv hmdA hmdB hmdC
    (fun z ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_)
  · have hZz : IsQuasiSplitNormal2D ∅ (sliceZ3 f z) := hZ z
    have hf2 := fourier2D_eq_of_isQuasiSplitNormal2D hk₁ hk₂ hZz
    exact ⟨⟨hZz.2.2.2.2.2.1, hZz.2.2.2.2.2.2.1, hZz.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩
  · have hf2 := fourier2D_eq_of_isQuasiSplitNormal2D hk₁ hk₃ (hY y)
    exact ⟨hf2.2.2.1, hf2.2.2.2⟩
  · have hXx : IsQuasiSplitNormal2D ∅ (sliceX3 f x) := hX x
    have hf2 := fourier2D_eq_of_isQuasiSplitNormal2D hk₂ hk₃ hXx
    exact ⟨⟨hXx.2.2.2.2.2.1, hXx.2.2.2.2.2.2.2.1⟩, hf2.2.2.1, hf2.2.2.2⟩

end Papers.arxiv_2403_09584
