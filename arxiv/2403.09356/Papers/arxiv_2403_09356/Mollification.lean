module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.Commutator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Local Mollification Helpers and Symmetric Matrix Hölder Extensions

Local mollification operators (`mollifyScalar`, `mollifyVec`, `mollifyMat`) using the canonical
normalized radial bump `MeasureTheory.normalizedRadialBump` on `EuclideanSpace ℝ (Fin n)`,
together with smoothness, symmetry preservation, $C^0$/$C^{0,\beta}$/$C^1$/$C^2$ approximation
bounds, higher-order derivative blowup estimates, local quadratic mollifier commutator bounds, and
global McShane–Whitney Hölder extensions for bounded symmetric matrix fields.

## Main declarations

- **Mollification definitions and evaluation API**:
  `Papers.«arxiv-2403.09356».mollifyScalar`, `Papers.«arxiv-2403.09356».mollifyScalar_def`,
  `Papers.«arxiv-2403.09356».mollifyScalar_apply`, `Papers.«arxiv-2403.09356».mollifyVec`,
  `Papers.«arxiv-2403.09356».mollifyVec_def`, `Papers.«arxiv-2403.09356».mollifyVec_apply`,
  `Papers.«arxiv-2403.09356».mollifyMat`, `Papers.«arxiv-2403.09356».mollifyMat_def`,
  `Papers.«arxiv-2403.09356».mollifyMat_apply`.
- **Smoothness and symmetry**:
  `Papers.«arxiv-2403.09356».contDiff_mollifyScalar`,
  `Papers.«arxiv-2403.09356».contDiff_mollifyVec`,
  `Papers.«arxiv-2403.09356».contDiff_mollifyMat_entry`,
  `Papers.«arxiv-2403.09356».mollifyMat_isSymm`.
- **Local $C^0$, $C^{0,\beta}$, $C^1$, and $C^2$ mollification bounds**:
  `Papers.«arxiv-2403.09356».abs_mollifyScalar_le`,
  `Papers.«arxiv-2403.09356».abs_mollifyScalar_sub_le_of_holderOnWith`,
  `Papers.«arxiv-2403.09356».abs_mollifyMat_sub_le_of_holderOnWith`,
  `Papers.«arxiv-2403.09356».abs_mollifyScalar_sub_le_of_fderiv`,
  `Papers.«arxiv-2403.09356».abs_mollifyScalar_sub_le_of_d2`,
  `Papers.«arxiv-2403.09356».norm_mollifyVec_sub_le_of_fderiv`,
  `Papers.«arxiv-2403.09356».norm_mollifyVec_sub_le_of_d2`.
- **Derivatives, higher-order blowup, and quadratic commutators**:
  `Papers.«arxiv-2403.09356».fderiv_mollifyScalar_eq_mollify`,
  `Papers.«arxiv-2403.09356».fderiv_mollifyVec_eq_mollify`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_mollifyScalar_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_mollifyScalar_add_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_mollifyVec_add_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_mollifierCommutator_scalar_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_mollifierCommutator_scalar_le_of_contDiffOn`.
- **Global $C^{0,\beta}$ symmetric matrix extension**:
  `Papers.«arxiv-2403.09356».exists_global_holder_symm_extension`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`):

- Section 2.2 (`\label{phil3}`, `\label{phil1}`, `\label{phil2}`, lines 249–256):
  mollification operators, local approximation rates, higher-order derivative blowup bounds,
  and the Conti–De Lellis–Székelyhidi quadratic commutator estimates.
- Section 3 (`\label{thm1}`, lines 314–327) and Section 4, Step 1 (lines 907–946, 1082–1099):
  `Papers.«arxiv-2403.09356».exists_global_holder_symm_extension`, entrywise matrix mollification
  smoothness/symmetry/Hölder approximation, and local mollification estimates on balls.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open MeasureTheory Metric Set
open scoped ContDiff Convolution NNReal Topology

section MollifyHelpers

/-- Scalar radial mollification against `MeasureTheory.normalizedRadialBump` at scale `l`. -/
def mollifyScalar {n : ℕ} (l : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump l f

/-- Definitional formula for `Papers.«arxiv-2403.09356».mollifyScalar`. -/
theorem mollifyScalar_def {n : ℕ} (l : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollifyScalar l f =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump l f := by
  rw [mollifyScalar]

/-- Pointwise evaluation of `Papers.«arxiv-2403.09356».mollifyScalar`. -/
@[simp, grind =]
theorem mollifyScalar_apply {n : ℕ} (l : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollifyScalar l f x =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump l f x := by
  rw [mollifyScalar]

/-- Coordinatewise radial mollification of a vector field on `EuclideanSpace ℝ (Fin n)`. -/
def mollifyVec {n : ℕ} (l : ℝ) (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ mollifyScalar l (fun y ↦ w y i) x)

/-- Definitional formula for `Papers.«arxiv-2403.09356».mollifyVec`. -/
theorem mollifyVec_def {n : ℕ} (l : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mollifyVec l w = fun x ↦ WithLp.toLp 2 (fun i ↦ mollifyScalar l (fun y ↦ w y i) x) := by
  unfold mollifyVec
  rfl

/-- Coordinate evaluation of `Papers.«arxiv-2403.09356».mollifyVec`. -/
@[simp, grind =]
theorem mollifyVec_apply {n : ℕ} (l : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mollifyVec l w x i = mollifyScalar l (fun y ↦ w y i) x := by
  rw [mollifyVec]

/-- Entrywise radial mollification of a matrix field on `EuclideanSpace ℝ (Fin n)`. -/
def mollifyMat {n : ℕ} (l : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ mollifyScalar l (fun y ↦ A y i j) x)

/-- Definitional formula for `Papers.«arxiv-2403.09356».mollifyMat`. -/
theorem mollifyMat_def {n : ℕ} (l : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    mollifyMat l A =
      fun x ↦ Matrix.of (fun i j ↦ mollifyScalar l (fun y ↦ A y i j) x) := by
  unfold mollifyMat
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2403.09356».mollifyMat`. -/
@[simp, grind =]
theorem mollifyMat_apply {n : ℕ} (l : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mollifyMat l A x i j = mollifyScalar l (fun y ↦ A y i j) x := by
  rw [mollifyMat, Matrix.of_apply]

private lemma sub_mem_ball_add {E : Type*} [NormedAddCommGroup E]
    {x z y : E} {l ε : ℝ} (hz : z ∈ Metric.ball x ε) (hy : ‖y‖ < l) :
    z - y ∈ Metric.ball x (l + ε) := by
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖(z - y) - x‖ = ‖(z - x) - y‖ := by congr 1; abel
    _ ≤ ‖z - x‖ + ‖y‖ := norm_sub_le _ _
    _ < ε + l := add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hy
    _ = l + ε := add_comm _ _

private lemma sub_mem_closedBall_add {E : Type*} [NormedAddCommGroup E]
    {x z y : E} {l ε : ℝ} (hz : z ∈ Metric.ball x ε) (hy : ‖y‖ < l) :
    z - y ∈ Metric.closedBall x (l + ε) :=
  Metric.ball_subset_closedBall (sub_mem_ball_add hz hy)

private lemma locallyIntegrable_indicator_closedBall {n : ℕ} {V : Type*}
    [NormedAddCommGroup V]
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} {F : EuclideanSpace ℝ (Fin n) → V}
    (hF_cont : ContinuousOn F (Metric.closedBall x R)) :
    LocallyIntegrable ((Metric.closedBall x R).indicator F) volume :=
  ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (hF_cont.integrableOn_compact (isCompact_closedBall x R))).locallyIntegrable

private lemma continuousOn_iteratedFDeriv_of_contDiffOn {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → V}
    {r k : ℕ} (hΩ_open : IsOpen Ω) (hK_sub : K ⊆ Ω)
    (hF_cd : ContDiffOn ℝ r F Ω) (hkr : k ≤ r) :
    ContinuousOn (iteratedFDeriv ℝ k F) K :=
  ((hF_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hkr)
    hΩ_open.uniqueDiffOn).congr
    (fun w hw ↦ (iteratedFDerivWithin_of_isOpen _ hΩ_open hw).symm)).mono hK_sub

private lemma rescaledMollifier_eq_zero_of_le {n : ℕ} {l : ℝ} (hl : 0 < l)
    {y : EuclideanSpace ℝ (Fin n)} (hy : l ≤ ‖y‖) :
    MeasureTheory.rescaledMollifier
      (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l y = 0 :=
  MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy

private lemma hasCompactSupport_rescaledBump {n : ℕ} {l : ℝ} (hl : 0 < l) :
    HasCompactSupport
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l) :=
  MeasureTheory.hasCompactSupport_rescaledMollifier hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)

private lemma continuous_rescaledBump {n : ℕ} (l : ℝ) :
    Continuous
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l) :=
  (MeasureTheory.contDiff_rescaledMollifier l
    (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous

private lemma integrable_rescaledBump_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ℝ} (hl : 0 < l)
    {G : EuclideanSpace ℝ (Fin n) → V} (hG_loc : LocallyIntegrable G volume)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.rescaledMollifier
          (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l y • G (z - y))
      volume :=
  ((hasCompactSupport_rescaledBump hl).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (continuous_rescaledBump l) hG_loc z).integrable.congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [ContinuousLinearMap.lsmul_apply])

/-- Infinite smoothness of `mollifyScalar` for locally integrable functions. -/
theorem contDiff_mollifyScalar {n : ℕ} {l : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hl : 0 < l) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollifyScalar l f) :=
  MeasureTheory.contDiff_radialMollification hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump hf

/-- Infinite smoothness of `mollifyVec` for locally integrable vector fields. -/
theorem contDiff_mollifyVec {n : ℕ} {l : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hl : 0 < l) (hw : LocallyIntegrable w volume) :
    ContDiff ℝ ∞ (mollifyVec l w) := by
  rw [mollifyVec_def]
  have hcoord : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ mollifyScalar l (fun y ↦ w y i) x) :=
    fun i ↦ contDiff_mollifyScalar hl
      (locallyIntegrableOn_univ.mp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).locallyIntegrableOn_comp
          (hw.locallyIntegrableOn univ)))
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr hcoord)

/-- Entrywise infinite smoothness of `mollifyMat` when the `(i, j)`-entry of
`A` is locally integrable. -/
theorem contDiff_mollifyMat_entry {n : ℕ} {l : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hl : 0 < l) (hA : LocallyIntegrable (fun y ↦ A y i j) volume) :
    ContDiff ℝ ∞ (fun x ↦ mollifyMat l A x i j) := by
  simpa only [mollifyMat_apply] using contDiff_mollifyScalar hl hA

/-- Preservation of matrix symmetry by `Papers.«arxiv-2403.09356».mollifyMat`. -/
theorem mollifyMat_isSymm {n : ℕ} {l : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ y, (A y).IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    (mollifyMat l A x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [mollifyMat_apply]
  congr 1
  ext y
  exact (hA y).apply i j

/-- Local $L^\infty$ bound for `Papers.«arxiv-2403.09356».mollifyScalar`: if $|f| \le M$ on
$\overline{B_l(x)}$, then $|(f * \phi_l)(x)| \le M$. -/
theorem abs_mollifyScalar_le {n : ℕ} {l M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hl : 0 < l) (hf_bnd : ∀ y ∈ Metric.closedBall x l, |f y| ≤ M) :
    |mollifyScalar l f x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bnd x (Metric.mem_closedBall_self hl.le))
  have hint : Integrable
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l) volume :=
    MeasureTheory.integrable_rescaledMollifier hl MeasureTheory.integrable_normalizedRadialBump
  rw [mollifyScalar_apply, MeasureTheory.radialMollification_apply, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul M)
    (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, mul_zero, norm_zero]
    · push Not at hy
      have hmem : x - y ∈ Metric.closedBall x l := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
        (MeasureTheory.rescaledMollifier_nonneg hl.le
          MeasureTheory.normalizedRadialBump_nonneg y)]
      exact mul_le_mul (hf_bnd (x - y) hmem) le_rfl
        (MeasureTheory.rescaledMollifier_nonneg hl.le
          MeasureTheory.normalizedRadialBump_nonneg y) hM
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_rescaledMollifier hl,
      MeasureTheory.integral_normalizedRadialBump, mul_one]

/-- Quantitative $C^{0,\kappa}$ mollification error $|(f * \phi_l)(x) - f(x)| \le K l^\kappa$ when
$f$ is $(K, \kappa)$-Hölder on $\overline{B_l(x)}$. -/
theorem abs_mollifyScalar_sub_le_of_holderOnWith {n : ℕ} {l : ℝ} {K κ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hl : 0 < l) (hκ : 0 < κ) (hf : HolderOnWith K κ f (Metric.closedBall x l)) :
    |mollifyScalar l f x - f x| ≤ K * l ^ (κ : ℝ) :=
  MeasureTheory.abs_radialMollification_sub_le_of_holderOnWith hl hκ
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump hf

/-- Quantitative entrywise $C^{0,\beta}$ mollification error
$|(A * \phi_l)_{ij}(x) - A_{ij}(x)| \le K l^\beta$ when $A_{ij}$ is $(K, \beta)$-Hölder on
$\overline{B_l(x)}$. -/
theorem abs_mollifyMat_sub_le_of_holderOnWith {n : ℕ} {l : ℝ} {K β : ℝ≥0}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hl : 0 < l) (hβ : 0 < β)
    (hA : HolderOnWith K β (fun y ↦ A y i j) (Metric.closedBall x l)) :
    |mollifyMat l A x i j - A x i j| ≤ K * l ^ (β : ℝ) := by
  rw [mollifyMat_apply]
  exact abs_mollifyScalar_sub_le_of_holderOnWith hl hβ hA

/-- Quantitative $C^1$ mollification error $|(f * \phi_l)(x) - f(x)| \le M_1 l$ when
$\overline{B_l(x)} \subseteq \Omega$, $f \in C^1(\Omega)$, and $\|Df\| \le M_1$ on
$\overline{B_l(x)}$. -/
theorem abs_mollifyScalar_sub_le_of_fderiv {n : ℕ} {l M₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hf_bnd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ f z‖ ≤ M₁) :
    |mollifyScalar l f x - f x| ≤ M₁ * l :=
  MeasureTheory.abs_radialMollification_sub_le_of_norm_fderiv_le hl
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump
    (fun z hz ↦ (hf_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      one_ne_zero)
    hf_bnd

/-- Quantitative $C^2$ mollification error $|(f * \phi_l)(x) - f(x)| \le M_2 l^2$ when
$\overline{B_l(x)} \subseteq \Omega$, $f \in C^2(\Omega)$, and $\|D^2 f\| \le M_2$ on
$\overline{B_l(x)}$. -/
theorem abs_mollifyScalar_sub_le_of_d2 {n : ℕ} {l M₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hf_bnd : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    |mollifyScalar l f x - f x| ≤ M₂ * l ^ 2 :=
  MeasureTheory.abs_radialMollification_sub_le_of_norm_iteratedFDeriv_two_le hl
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump
    MeasureTheory.normalizedRadialBump_neg
    (fun z hz ↦ (hf_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      two_ne_zero)
    (fun z hz ↦ ((hf_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero)
    hf_bnd

private lemma mollifyVec_eq_convolution_indicator {n : ℕ} {l : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l)
    (hw_cont : ContinuousOn w (Metric.closedBall x l)) :
    mollifyVec l w x =
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x := by
  let K := Metric.closedBall x l
  let wK : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := K.indicator w
  have hint := integrable_rescaledBump_smul hl (locallyIntegrable_indicator_closedBall hw_cont) x
  have hconv_eq : mollifyVec l w x =
      (MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump l ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] wK) x := by
    ext i
    rw [mollifyVec_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
      MeasureTheory.convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply]
    rw [← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i (∫ y, _),
      ← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integral_comp_comm hint]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, zero_mul]
    · push Not at hy
      have hmem : x - y ∈ K := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy.le
      rw [Set.indicator_of_mem hmem, mul_comm]
  rw [hconv_eq, MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [ContinuousLinearMap.lsmul_apply]
  by_cases hy : l ≤ ‖y‖
  · rw [rescaledMollifier_eq_zero_of_le hl hy, zero_smul, zero_smul]
  · push Not at hy
    have hmem : x - y ∈ K := by
      simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy.le
    dsimp only [wK]
    rw [Set.indicator_of_mem hmem]

/-- Quantitative $C^1$ mollification error $\|(w * \phi_l)(x) - w(x)\| \le M_1 l$ for vector
fields when $\overline{B_l(x)} \subseteq \Omega$, $w \in C^1(\Omega)$, and $\|Dw\| \le M_1$ on
$\overline{B_l(x)}$. -/
theorem norm_mollifyVec_sub_le_of_fderiv {n : ℕ} {l M₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hw_cd : ContDiffOn ℝ 1 w Ω)
    (hw_bnd : ∀ z ∈ Metric.closedBall x l, ‖fderiv ℝ w z‖ ≤ M₁) :
    ‖mollifyVec l w x - w x‖ ≤ M₁ * l := by
  rw [mollifyVec_eq_convolution_indicator hl (hw_cd.continuousOn.mono hball)]
  exact MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_norm_fderiv_le hl
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump
    (fun z hz ↦ (hw_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      one_ne_zero)
    hw_bnd

/-- Quantitative $C^2$ mollification error $\|(w * \phi_l)(x) - w(x)\| \le M_2 l^2$ for vector
fields when $\overline{B_l(x)} \subseteq \Omega$, $w \in C^2(\Omega)$, and $\|D^2 w\| \le M_2$ on
$\overline{B_l(x)}$. -/
theorem norm_mollifyVec_sub_le_of_d2 {n : ℕ} {l M₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hw_bnd : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 w z‖ ≤ M₂) :
    ‖mollifyVec l w x - w x‖ ≤ M₂ * l ^ 2 := by
  rw [mollifyVec_eq_convolution_indicator hl (hw_cd.continuousOn.mono hball)]
  exact MeasureTheory.norm_convolution_rescaledMollifier_sub_le_of_norm_iteratedFDeriv_two_le hl
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump
    MeasureTheory.normalizedRadialBump_neg
    (fun z hz ↦ (hw_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      two_ne_zero)
    (fun z hz ↦ ((hw_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero)
    hw_bnd

private lemma exists_closedBall_add_subset_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Ω : Set E} {x : E} {l : ℝ} (hl : 0 ≤ l) (hΩ : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall x (l + ε) ⊆ Ω := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall x l).exists_thickening_subset_open hΩ hball
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ hthick ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  by_cases hyl : ‖y - x‖ ≤ l
  · exact Metric.self_subset_thickening hδ _
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyl)
  · push Not at hyl
    have hyx_pos : 0 < ‖y - x‖ := hl.trans_lt hyl
    let u : E := x + (l / ‖y - x‖) • (y - x)
    have hu_mem : u ∈ Metric.closedBall x l := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : u - x = (l / ‖y - x‖) • (y - x) := by simp [u]
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hl hyx_pos.le),
        div_mul_cancel₀ _ hyx_pos.ne']
    have hdu : dist y u < δ := by
      have hsub : y - u = (1 - l / ‖y - x‖) • (y - x) := by
        simp only [u]
        module
      rw [dist_eq_norm, hsub, norm_smul]
      have hnonneg : 0 ≤ 1 - l / ‖y - x‖ :=
        sub_nonneg.mpr ((div_le_one hyx_pos).mpr hyl.le)
      rw [Real.norm_of_nonneg hnonneg, sub_mul, one_mul, div_mul_cancel₀ _ hyx_pos.ne']
      linarith
    exact Metric.mem_thickening_iff.mpr ⟨u, hu_mem, hdu⟩

private lemma hasFDerivAt_indicator_sub {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → V}
    {x w y : EuclideanSpace ℝ (Fin n)} {l ε : ℝ}
    (hΩ_open : IsOpen Ω) (hK_sub : Metric.closedBall x (l + ε) ⊆ Ω)
    (hF_cd : ContDiffOn ℝ 1 F Ω) (hw : w ∈ Metric.ball x ε) (hy : ‖y‖ < l) :
    HasFDerivAt
      (fun u ↦ (Metric.closedBall x (l + ε)).indicator F (u - y))
      ((Metric.closedBall x (l + ε)).indicator (fderiv ℝ F) (w - y)) w := by
  have hmem_ball : w - y ∈ Metric.ball x (l + ε) := sub_mem_ball_add hw hy
  have hmem_K : w - y ∈ Metric.closedBall x (l + ε) := Metric.ball_subset_closedBall hmem_ball
  have hF_at : HasFDerivAt F (fderiv ℝ F (w - y)) (w - y) :=
    ((hF_cd.contDiffAt (hΩ_open.mem_nhds (hK_sub hmem_K))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun u ↦ F (u - y)) (fderiv ℝ F (w - y)) w := by
    rw [← ContinuousLinearMap.comp_id (fderiv ℝ F (w - y))]
    exact hF_at.comp w ((hasFDerivAt_id w).sub_const y)
  have hev : (fun u ↦ (Metric.closedBall x (l + ε)).indicator F (u - y)) =ᶠ[𝓝 w]
      (fun u ↦ F (u - y)) := by
    have hopen_ball : Metric.ball x (l + ε) ∈ 𝓝 (w - y) := isOpen_ball.mem_nhds hmem_ball
    have hpre : (fun u ↦ u - y) ⁻¹' Metric.ball x (l + ε) ∈ 𝓝 w :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hopen_ball
    filter_upwards [hpre] with u hu
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall (Set.mem_preimage.mp hu)) F
  rw [Set.indicator_of_mem hmem_K (fderiv ℝ F)]
  exact hcomp.congr_of_eventuallyEq hev

private lemma fderiv_convolution_rescaledMollifier_eq_on_ball {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} {l ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (hΩ_open : IsOpen Ω)
    (hK_sub : Metric.closedBall x (l + ε) ⊆ Ω) (hF_cd : ContDiffOn ℝ 1 F Ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.ball x ε) :
    HasFDerivAt
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (Metric.closedBall x (l + ε)).indicator F)
      ((MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Metric.closedBall x (l + ε)).indicator (fderiv ℝ F)) z) z := by
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  have hK_comp : IsCompact K := isCompact_closedBall x (l + ε)
  have hρ_int : Integrable ρ volume :=
    MeasureTheory.integrable_rescaledMollifier hl MeasureTheory.integrable_normalizedRadialBump
  have hF_cont : ContinuousOn F K := hF_cd.continuousOn.mono hK_sub
  have hDF_cont : ContinuousOn (fderiv ℝ F) K :=
    ((hF_cd.fderiv_of_isOpen hΩ_open (m := 0) le_rfl).continuousOn).mono hK_sub
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hDF_cont
  have hF_loc : LocallyIntegrable (K.indicator F) volume :=
    locallyIntegrable_indicator_closedBall hF_cont
  have hDF_loc : LocallyIntegrable (K.indicator (fderiv ℝ F)) volume :=
    locallyIntegrable_indicator_closedBall hDF_cont
  have h_eq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator F) =
      fun w ↦ ∫ y, ρ y • K.indicator F (w - y) := by
    ext w
    rw [MeasureTheory.convolution_def]
    rfl
  rw [h_eq]
  have h_deriv_eq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fderiv ℝ F)) z =
      ∫ y, ρ y • K.indicator (fderiv ℝ F) (z - y) := by
    rw [MeasureTheory.convolution_def]
    rfl
  rw [h_deriv_eq]
  have h_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable
      (fun y ↦ ρ y • K.indicator F (w - y)) volume :=
    Filter.Eventually.of_forall fun w ↦ (integrable_rescaledBump_smul hl hF_loc w).1
  have h_int : Integrable (fun y ↦ ρ y • K.indicator F (z - y)) volume :=
    integrable_rescaledBump_smul hl hF_loc z
  have h_deriv_meas : AEStronglyMeasurable
      (fun y ↦ ρ y • K.indicator (fderiv ℝ F) (z - y)) volume :=
    (integrable_rescaledBump_smul hl hDF_loc z).1
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun w y ↦ ρ y • K.indicator (fderiv ℝ F) (w - y))
    (isOpen_ball.mem_nhds hz) h_meas h_int h_deriv_meas ?_ (hρ_int.norm.mul_const B) ?_
  · refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    by_cases hy : l ≤ ‖y‖
    · have hρ0 : ρ y = 0 := rescaledMollifier_eq_zero_of_le hl hy
      rw [hρ0, zero_smul, norm_zero]
      have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ F x)).trans
        (hB x (Metric.mem_closedBall_self (by linarith)))
      exact mul_nonneg (norm_nonneg _) hB0
    · push Not at hy
      have hmem : w - y ∈ K := sub_mem_closedBall_add hw hy
      rw [Set.indicator_of_mem hmem, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (w - y) hmem) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun y w hw ↦ ?_
    by_cases hy : l ≤ ‖y‖
    · have hρ0 : ρ y = 0 := rescaledMollifier_eq_zero_of_le hl hy
      simp only [hρ0, zero_smul]
      exact hasFDerivAt_const (0 : V) w
    · push Not at hy
      exact (hasFDerivAt_indicator_sub hΩ_open hK_sub hF_cd hw hy).const_smul (ρ y)

private lemma iteratedFDeriv_mollifyScalar_eq_on_ball {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {l ε : ℝ} {r : ℕ}
    (hl : 0 < l) (hε : 0 < ε) (hΩ_open : IsOpen Ω)
    (hK_sub : Metric.closedBall x (l + ε) ⊆ Ω) (hf_cd : ContDiffOn ℝ r f Ω) :
    ∀ k ≤ r, ∀ z ∈ Metric.ball x ε,
      iteratedFDeriv ℝ k (mollifyScalar l f) z =
        (MeasureTheory.rescaledMollifier
          (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (Metric.closedBall x (l + ε)).indicator (iteratedFDeriv ℝ k f)) z := by
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  intro k
  induction k with
  | zero =>
    intro _ z hz
    ext m
    rw [iteratedFDeriv_zero_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
      MeasureTheory.convolution_def]
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
    have hf_cont : ContinuousOn f K := hf_cd.continuousOn.mono hK_sub
    have h0_cont : ContinuousOn (iteratedFDeriv ℝ 0 f) K := by
      have heq : iteratedFDeriv ℝ 0 f = fun w ↦ e0 (f w) := by
        ext w v; simp [e0]
      rw [heq]
      exact e0.continuous.comp_continuousOn hf_cont
    have hint := integrable_rescaledBump_smul hl (locallyIntegrable_indicator_closedBall h0_cont) z
    have heval := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) ℝ m).integral_comp_comm hint
    dsimp only [ContinuousMultilinearMap.apply_apply] at heval
    simp_rw [ContinuousLinearMap.lsmul_apply]
    rw [← heval]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, zero_smul, zero_apply]
    · push Not at hy
      have hmem : z - y ∈ K := sub_mem_closedBall_add hz hy
      rw [smul_apply, smul_eq_mul, Set.indicator_of_mem hmem, iteratedFDeriv_zero_apply, mul_comm]
  | succ k ih =>
    intro hkr z hz
    have hk_le : k ≤ r := Nat.le_of_succ_le hkr
    have hev : iteratedFDeriv ℝ k (mollifyScalar l f) =ᶠ[𝓝 z]
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (iteratedFDeriv ℝ k f)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (ih hk_le)
    have hFk_cd : ContDiffOn ℝ 1 (iteratedFDeriv ℝ k f) Ω := fun y hy ↦
      ((hf_cd.contDiffAt (hΩ_open.mem_nhds hy)).iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + k ≤ r))).contDiffWithinAt
    have hD := fderiv_convolution_rescaledMollifier_eq_on_ball hl hε hΩ_open hK_sub hFk_cd hz
    have hfderiv_eq := hev.fderiv_eq.trans hD.fderiv
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ).symm
    have heq_fderiv : ∀ w ∈ K, fderiv ℝ (iteratedFDeriv ℝ k f) w =
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ) (iteratedFDeriv ℝ (k + 1) f w) := by
      intro w _
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfderiv_eq]
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    dsimp only [ContinuousLinearMap.lsmul_apply]
    have hcomm := e.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
      (fun y ↦ ρ y • K.indicator (fderiv ℝ (iteratedFDeriv ℝ k f)) (z - y))
    dsimp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, e, ρ, K] at hcomm
    rw [← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hzy : z - y ∈ Metric.closedBall x (l + ε)
    · rw [Set.indicator_of_mem hzy, Set.indicator_of_mem hzy, heq_fderiv (z - y) hzy,
        map_smul, LinearIsometryEquiv.symm_apply_apply]
    · simp [Set.indicator_of_notMem hzy]

private lemma iteratedFDeriv_mollifyVec_eq_on_ball {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {l ε : ℝ} {r : ℕ}
    (hl : 0 < l) (hε : 0 < ε) (hΩ_open : IsOpen Ω)
    (hK_sub : Metric.closedBall x (l + ε) ⊆ Ω) (hw_cd : ContDiffOn ℝ r w Ω) :
    ∀ k ≤ r, ∀ z ∈ Metric.ball x ε,
      iteratedFDeriv ℝ k (mollifyVec l w) z =
        (MeasureTheory.rescaledMollifier
          (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (Metric.closedBall x (l + ε)).indicator (iteratedFDeriv ℝ k w)) z := by
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  intro k
  induction k with
  | zero =>
    intro _ z hz
    ext m i
    rw [iteratedFDeriv_zero_apply, mollifyVec_apply, mollifyScalar_apply,
      MeasureTheory.radialMollification_apply, MeasureTheory.convolution_def]
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).symm
    have hw_cont : ContinuousOn w K := hw_cd.continuousOn.mono hK_sub
    have h0_cont : ContinuousOn (iteratedFDeriv ℝ 0 w) K := by
      have heq : iteratedFDeriv ℝ 0 w = fun u ↦ e0 (w u) := by ext u v i; simp [e0]
      rw [heq]
      exact e0.continuous.comp_continuousOn hw_cont
    have hint := integrable_rescaledBump_smul hl (locallyIntegrable_indicator_closedBall h0_cont) z
    let eval_mi : (ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) m)
    have heval := eval_mi.integral_comp_comm hint
    simp only [eval_mi, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.apply_apply, PiLp.proj_apply] at heval
    simp_rw [ContinuousLinearMap.lsmul_apply]
    rw [← heval]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, zero_smul, zero_apply, PiLp.zero_apply]
    · push Not at hy
      have hmem : z - y ∈ Metric.closedBall x (l + ε) := sub_mem_closedBall_add hz hy
      rw [smul_apply, PiLp.smul_apply, smul_eq_mul, Set.indicator_of_mem hmem,
        iteratedFDeriv_zero_apply, mul_comm]
  | succ k ih =>
    intro hkr z hz
    have hk_le : k ≤ r := Nat.le_of_succ_le hkr
    have hev : iteratedFDeriv ℝ k (mollifyVec l w) =ᶠ[𝓝 z]
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (iteratedFDeriv ℝ k w)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (ih hk_le)
    have hFk_cd : ContDiffOn ℝ 1 (iteratedFDeriv ℝ k w) Ω := fun y hy ↦
      ((hw_cd.contDiffAt (hΩ_open.mem_nhds hy)).iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + k ≤ r))).contDiffWithinAt
    have hD := fderiv_convolution_rescaledMollifier_eq_on_ball hl hε hΩ_open hK_sub hFk_cd hz
    have hfderiv_eq := hev.fderiv_eq.trans hD.fderiv
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).symm
    have heq_fderiv : ∀ u ∈ K, fderiv ℝ (iteratedFDeriv ℝ k w) u =
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
          (iteratedFDeriv ℝ (k + 1) w u) := by
      intro u _
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfderiv_eq]
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    dsimp only [ContinuousLinearMap.lsmul_apply]
    have hcomm := e.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
      (fun y ↦ ρ y • K.indicator (fderiv ℝ (iteratedFDeriv ℝ k w)) (z - y))
    dsimp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, e, ρ, K] at hcomm
    rw [← hcomm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hzy : z - y ∈ Metric.closedBall x (l + ε)
    · rw [Set.indicator_of_mem hzy, Set.indicator_of_mem hzy, heq_fderiv (z - y) hzy,
        map_smul, LinearIsometryEquiv.symm_apply_apply]
    · simp [Set.indicator_of_notMem hzy]

/-- Commutation of Fréchet directional derivative with `Papers.«arxiv-2403.09356».mollifyScalar` on
$\overline{B_l(x)} \subseteq \Omega$ for $f \in C^1(\Omega)$. -/
theorem fderiv_mollifyScalar_eq_mollify {n : ℕ} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ 1 f Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mollifyScalar l f) x v = mollifyScalar l (fun y ↦ fderiv ℝ f y v) x := by
  obtain ⟨ε, hε, hK_sub⟩ := exists_closedBall_add_subset_open hl.le hΩ_open hball
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  have hDF_cont : ContinuousOn (fderiv ℝ f) K :=
    ((hf_cd.fderiv_of_isOpen hΩ_open (m := 0) le_rfl).continuousOn).mono hK_sub
  have hint := integrable_rescaledBump_smul hl (locallyIntegrable_indicator_closedBall hDF_cont) x
  have hev : mollifyScalar l f =ᶠ[𝓝 x]
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator f) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) fun z hz ↦ ?_
    rw [mollifyScalar_apply, MeasureTheory.radialMollification_apply,
      MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ρ]
    by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, zero_mul]
    · push Not at hy
      have hmem : z - y ∈ K := sub_mem_closedBall_add hz hy
      rw [Set.indicator_of_mem hmem, mul_comm]
  have hD := fderiv_convolution_rescaledMollifier_eq_on_ball hl hε hΩ_open hK_sub hf_cd
    (Metric.mem_ball_self hε)
  rw [hev.fderiv_eq, hD.fderiv, MeasureTheory.convolution_def]
  have heval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint
  dsimp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.apply_apply] at heval ⊢
  rw [← heval, mollifyScalar_apply, MeasureTheory.radialMollification_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [ρ]
  by_cases hy : l ≤ ‖y‖
  · rw [rescaledMollifier_eq_zero_of_le hl hy, zero_smul, zero_apply, mul_zero]
  · push Not at hy
    have hmem : x - y ∈ K := sub_mem_closedBall_add (Metric.mem_ball_self hε) hy
    rw [Set.indicator_of_mem hmem, smul_apply, smul_eq_mul, mul_comm]

/-- Commutation of Fréchet directional derivative with `Papers.«arxiv-2403.09356».mollifyVec` on
$\overline{B_l(x)} \subseteq \Omega$ for $w \in C^1(\Omega)$. -/
theorem fderiv_mollifyVec_eq_mollify {n : ℕ} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hw_cd : ContDiffOn ℝ 1 w Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mollifyVec l w) x v = mollifyVec l (fun y ↦ fderiv ℝ w y v) x := by
  obtain ⟨ε, hε, hK_sub⟩ := exists_closedBall_add_subset_open hl.le hΩ_open hball
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  have hDw_cont : ContinuousOn (fderiv ℝ w) K :=
    ((hw_cd.fderiv_of_isOpen hΩ_open (m := 0) le_rfl).continuousOn).mono hK_sub
  have hint := integrable_rescaledBump_smul hl (locallyIntegrable_indicator_closedBall hDw_cont) x
  have hev : mollifyVec l w =ᶠ[𝓝 x]
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator w) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) fun z hz ↦ ?_
    have hint_z := integrable_rescaledBump_smul hl
      (locallyIntegrable_indicator_closedBall (hw_cd.continuousOn.mono hK_sub)) z
    ext i
    rw [mollifyVec_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
      MeasureTheory.convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply]
    rw [← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i (∫ y, _),
      ← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integral_comp_comm hint_z]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hy : l ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, zero_mul]
    · push Not at hy
      have hmem : z - y ∈ K := sub_mem_closedBall_add hz hy
      rw [Set.indicator_of_mem hmem, mul_comm]
  have hD := fderiv_convolution_rescaledMollifier_eq_on_ball hl hε hΩ_open hK_sub hw_cd
    (Metric.mem_ball_self hε)
  rw [hev.fderiv_eq, hD.fderiv, MeasureTheory.convolution_def]
  have heval := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).integral_comp_comm hint
  dsimp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.apply_apply] at heval ⊢
  rw [← heval]
  have hint_v : Integrable (fun y ↦ ρ y • (K.indicator (fderiv ℝ w) (x - y)) v) volume :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).integrable_comp hint
  ext i
  simp_rw [smul_apply]
  rw [mollifyVec_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
    ← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i (∫ y, _),
    ← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integral_comp_comm hint_v]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [ρ]
  by_cases hy : l ≤ ‖y‖
  · rw [rescaledMollifier_eq_zero_of_le hl hy, zero_mul, mul_zero]
  · push Not at hy
    have hmem : x - y ∈ K := sub_mem_closedBall_add (Metric.mem_ball_self hε) hy
    rw [Set.indicator_of_mem hmem, mul_comm]

/-- Higher-order derivative blowup bound for `mollifyScalar` from local $C^0$
bound: $\|D^k(f * \phi_l)(x)\| \le C_k(\widetilde{\Phi}) M_0 l^{-k}$. -/
theorem norm_iteratedFDeriv_mollifyScalar_le {n : ℕ} {l M₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hl : 0 < l) (hf_loc : LocallyIntegrable f volume)
    (hf_bnd : ∀ y ∈ Metric.closedBall x l, |f y| ≤ M₀) :
    ‖iteratedFDeriv ℝ k (mollifyScalar l f) x‖ ≤
      MeasureTheory.mollifierDerivConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) k * M₀ *
        l ^ (-(k : ℝ)) :=
  MeasureTheory.norm_iteratedFDeriv_radialMollification_le hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump hf_loc hf_bnd

/-- Higher-order derivative blowup bound for `mollifyScalar` from local $C^r$
bound: if $\overline{B_l(x)} \subseteq \Omega$, $f \in C^r(\Omega)$, and $\|D^r f\| \le M_r$ on
$\overline{B_l(x)}$, then $\|D^{r+s}(f * \phi_l)(x)\| \le C_s(\widetilde{\Phi}) M_r l^{-s}$. -/
theorem norm_iteratedFDeriv_mollifyScalar_add_le {n : ℕ} {l M_r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (r s : ℕ) (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ r f Ω)
    (hf_bnd : ∀ y ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ r f y‖ ≤ M_r) :
    ‖iteratedFDeriv ℝ (r + s) (mollifyScalar l f) x‖ ≤
      MeasureTheory.mollifierDerivConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) s * M_r *
        l ^ (-(s : ℝ)) := by
  obtain ⟨ε, hε, hK_sub⟩ := exists_closedBall_add_subset_open hl.le hΩ_open hball
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  let g : EuclideanSpace ℝ (Fin n) → ContinuousMultilinearMap ℝ
      (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ := K.indicator (iteratedFDeriv ℝ r f)
  have hg_loc : LocallyIntegrable g volume :=
    locallyIntegrable_indicator_closedBall
      (continuousOn_iteratedFDeriv_of_contDiffOn hΩ_open hK_sub hf_cd le_rfl)
  have hev : iteratedFDeriv ℝ r (mollifyScalar l f) =ᶠ[𝓝 x]
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
      (iteratedFDeriv_mollifyScalar_eq_on_ball hl hε hΩ_open hK_sub hf_cd r le_rfl)
  rw [Nat.add_comm r s, ← TauCeti.norm_iteratedFDeriv_iteratedFDeriv (mollifyScalar l f) s r x,
    (hev.iteratedFDeriv ℝ s).eq_of_nhds]
  refine MeasureTheory.norm_iteratedFDeriv_convolution_rescaledMollifier_le hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump hg_loc fun y hy ↦ ?_
  have hyK : y ∈ K := Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.le) hy
  dsimp [g]
  rw [Set.indicator_of_mem hyK]
  exact hf_bnd y hy

/-- Higher-order derivative blowup bound for `Papers.«arxiv-2403.09356».mollifyVec` from local $C^r$
bound: if $\overline{B_l(x)} \subseteq \Omega$, $w \in C^r(\Omega)$, and $\|D^r w\| \le M_r$ on
$\overline{B_l(x)}$, then $\|D^{r+s}(w * \phi_l)(x)\| \le C_s(\widetilde{\Phi}) M_r l^{-s}$. -/
theorem norm_iteratedFDeriv_mollifyVec_add_le {n : ℕ} {l M_r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (r s : ℕ) (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hw_cd : ContDiffOn ℝ r w Ω)
    (hw_bnd : ∀ y ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ r w y‖ ≤ M_r) :
    ‖iteratedFDeriv ℝ (r + s) (mollifyVec l w) x‖ ≤
      MeasureTheory.mollifierDerivConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) s * M_r *
        l ^ (-(s : ℝ)) := by
  obtain ⟨ε, hε, hK_sub⟩ := exists_closedBall_add_subset_open hl.le hΩ_open hball
  let K := Metric.closedBall x (l + ε)
  let ρ := MeasureTheory.rescaledMollifier
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) l
  let g : EuclideanSpace ℝ (Fin n) → ContinuousMultilinearMap ℝ
      (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    K.indicator (iteratedFDeriv ℝ r w)
  have hg_loc : LocallyIntegrable g volume :=
    locallyIntegrable_indicator_closedBall
      (continuousOn_iteratedFDeriv_of_contDiffOn hΩ_open hK_sub hw_cd le_rfl)
  have hev : iteratedFDeriv ℝ r (mollifyVec l w) =ᶠ[𝓝 x]
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
      (iteratedFDeriv_mollifyVec_eq_on_ball hl hε hΩ_open hK_sub hw_cd r le_rfl)
  rw [Nat.add_comm r s, ← TauCeti.norm_iteratedFDeriv_iteratedFDeriv (mollifyVec l w) s r x,
    (hev.iteratedFDeriv ℝ s).eq_of_nhds]
  refine MeasureTheory.norm_iteratedFDeriv_convolution_rescaledMollifier_le hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump hg_loc fun y hy ↦ ?_
  have hyK : y ∈ K := Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.le) hy
  dsimp [g]
  rw [Set.indicator_of_mem hyK]
  exact hw_bnd y hy

/-- Quadratic mollifier commutator estimate for `Papers.«arxiv-2403.09356».mollifyScalar` (wrapping
`MeasureTheory.norm_iteratedFDeriv_mollifierCommutator_le` for `normalizedRadialBump`). -/
theorem norm_iteratedFDeriv_mollifierCommutator_scalar_le {n : ℕ} {m : ℕ} {l M₁ M₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hl : 0 < l)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hfg_loc : LocallyIntegrable (fun y ↦ f y * g y) volume)
    (hf_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ g z)
    (hf_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hg_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ g z‖ ≤ M₂) :
    ‖iteratedFDeriv ℝ m (fun x ↦
      mollifyScalar l (fun y ↦ f y * g y) x - mollifyScalar l f x * mollifyScalar l g x) x₀‖ ≤
      MeasureTheory.mollifierCommutatorConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m *
        M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
  have heq : (fun x ↦ mollifyScalar l (fun y ↦ f y * g y) x -
      mollifyScalar l f x * mollifyScalar l g x) =
      MeasureTheory.mollifierCommutator MeasureTheory.normalizedRadialBump l f g := by
    ext x
    simp [MeasureTheory.mollifierCommutator_apply, mollifyScalar_apply]
  rw [heq]
  exact MeasureTheory.norm_iteratedFDeriv_mollifierCommutator_le hl
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump MeasureTheory.integral_normalizedRadialBump
    hf_loc hg_loc hfg_loc hf_diff hg_diff hf_bnd hg_bnd

private lemma indicator_eventuallyEq_of_mem_ball {E V : Type*} [NormedAddCommGroup E] [Zero V]
    {x₀ z : E} {l ε : ℝ} (hε : 0 < ε) (hz : z ∈ Metric.closedBall x₀ l) (u : E → V) :
    (Metric.closedBall x₀ (l + ε)).indicator u =ᶠ[𝓝 z] u :=
  Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hz))
    fun _ hy ↦ Set.indicator_of_mem (Metric.ball_subset_closedBall hy) u

/-- Local quadratic mollifier commutator estimate for `Papers.«arxiv-2403.09356».mollifyScalar` on
$\overline{B_l(x_0)} \subseteq \Omega$ for $f, g \in C^1(\Omega)$ without requiring global
local integrability outside $\Omega$. -/
theorem norm_iteratedFDeriv_mollifierCommutator_scalar_le_of_contDiffOn {n : ℕ} {m : ℕ}
    {l M₁ M₂ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hl : 0 < l) (hΩ_open : IsOpen Ω) (hball : Metric.closedBall x₀ l ⊆ Ω)
    (hf_cd : ContDiffOn ℝ 1 f Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hf_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ f z‖ ≤ M₁)
    (hg_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ g z‖ ≤ M₂) :
    ‖iteratedFDeriv ℝ m (fun x ↦
      mollifyScalar l (fun y ↦ f y * g y) x - mollifyScalar l f x * mollifyScalar l g x) x₀‖ ≤
      MeasureTheory.mollifierCommutatorConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m *
        M₁ * M₂ * l ^ (2 - (m : ℝ)) := by
  obtain ⟨ε, hε, hK_sub⟩ := exists_closedBall_add_subset_open hl.le hΩ_open hball
  let K := Metric.closedBall x₀ (l + ε)
  let fK : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator f
  let gK : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator g
  have hfK_loc : LocallyIntegrable fK volume :=
    locallyIntegrable_indicator_closedBall (hf_cd.continuousOn.mono hK_sub)
  have hgK_loc : LocallyIntegrable gK volume :=
    locallyIntegrable_indicator_closedBall (hg_cd.continuousOn.mono hK_sub)
  have hfg_ind : (fun y ↦ fK y * gK y) = K.indicator (fun y ↦ f y * g y) := by
    ext y
    by_cases hy : y ∈ K <;> simp [fK, gK, hy]
  have hfgK_loc : LocallyIntegrable (fun y ↦ fK y * gK y) volume := by
    rw [hfg_ind]
    exact locallyIntegrable_indicator_closedBall
      ((hf_cd.continuousOn.mul hg_cd.continuousOn).mono hK_sub)
  have hev : (fun x ↦ mollifyScalar l (fun y ↦ f y * g y) x -
      mollifyScalar l f x * mollifyScalar l g x) =ᶠ[𝓝 x₀]
      (fun x ↦ mollifyScalar l (fun y ↦ fK y * gK y) x -
      mollifyScalar l fK x * mollifyScalar l gK x) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) fun x hx ↦ ?_
    have h_moll_eq : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        mollifyScalar l u x = mollifyScalar l (K.indicator u) x := fun u ↦ by
      rw [mollifyScalar_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
        MeasureTheory.radialMollification_apply]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : l ≤ ‖y‖
      · rw [rescaledMollifier_eq_zero_of_le hl hy, mul_zero, mul_zero]
      · push Not at hy
        have hmem : x - y ∈ K := sub_mem_closedBall_add hx hy
        rw [Set.indicator_of_mem hmem]
    dsimp only
    rw [h_moll_eq (fun y ↦ f y * g y), ← hfg_ind, h_moll_eq f, h_moll_eq g]
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have hfK_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ fK z := fun z hz ↦
    ((hf_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      one_ne_zero).congr_of_eventuallyEq (indicator_eventuallyEq_of_mem_ball hε hz f)
  have hgK_diff : ∀ z ∈ Metric.closedBall x₀ l, DifferentiableAt ℝ gK z := fun z hz ↦
    ((hg_cd.contDiffAt (x := z) (hΩ_open.mem_nhds (hball hz))).differentiableAt
      one_ne_zero).congr_of_eventuallyEq (indicator_eventuallyEq_of_mem_ball hε hz g)
  have hfK_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ fK z‖ ≤ M₁ := fun z hz ↦ by
    rw [(indicator_eventuallyEq_of_mem_ball hε hz f).fderiv_eq]
    exact hf_bnd z hz
  have hgK_bnd : ∀ z ∈ Metric.closedBall x₀ l, ‖fderiv ℝ gK z‖ ≤ M₂ := fun z hz ↦ by
    rw [(indicator_eventuallyEq_of_mem_ball hε hz g).fderiv_eq]
    exact hg_bnd z hz
  exact norm_iteratedFDeriv_mollifierCommutator_scalar_le hl hfK_loc hgK_loc hfgK_loc
    hfK_diff hgK_diff hfK_bnd hgK_bnd

end MollifyHelpers

section HolderExtension

/-- Global McShane–Whitney $C^{0,\beta}$ extension for bounded symmetric matrix fields
($0 < \beta \le 1$) from a nonempty set $S \subseteq \mathbb{R}^n$ to all of $\mathbb{R}^n$,
preserving symmetry, the entrywise $L^\infty$ bound, and the entrywise Hölder constant. -/
theorem exists_global_holder_symm_extension {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S.Nonempty) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {M : ℝ} (hM : 0 ≤ M) {K : ℝ≥0}
    (hA_symm : ∀ x ∈ S, (A x).IsSymm)
    (hA_bdd : ∀ x ∈ S, ∀ i j, |A x i j| ≤ M)
    (hA_hol : ∀ i j, HolderOnWith K β (fun x ↦ A x i j) S) :
    ∃ Aext : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
      (∀ x ∈ S, Aext x = A x) ∧
      (∀ x, (Aext x).IsSymm) ∧
      (∀ x i j, |Aext x i j| ≤ M) ∧
      (∀ i j, HolderWith K β (fun x ↦ Aext x i j)) := by
  let ext : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦
    Metric.clippedHolderSupEnvelope M K β S (fun y ↦ A y i j) x
  let Aext : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    Matrix.of fun i j ↦ (1 / 2 : ℝ) * (ext i j x + ext j i x)
  refine ⟨Aext, ?_, ?_, ?_, ?_⟩
  · intro x hx
    ext i j
    have hij : ext i j x = A x i j :=
      Metric.clippedHolderSupEnvelope_eq_of_mem hβ0 hβ1 (hA_hol i j) hx (hA_bdd x hx i j)
    have hji : ext j i x = A x j i :=
      Metric.clippedHolderSupEnvelope_eq_of_mem hβ0 hβ1 (hA_hol j i) hx (hA_bdd x hx j i)
    have hsymm : A x j i = A x i j := (hA_symm x hx).apply i j
    dsimp [Aext]
    rw [hij, hji, hsymm]
    ring
  · intro x
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    dsimp [Aext]
    ring
  · intro x i j
    have hij : |ext i j x| ≤ M :=
      Metric.abs_clippedHolderSupEnvelope_le hM K β S (fun y ↦ A y i j) x
    have hji : |ext j i x| ≤ M :=
      Metric.abs_clippedHolderSupEnvelope_le hM K β S (fun y ↦ A y j i) x
    dsimp [Aext]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |ext i j x + ext j i x|
        ≤ (1 / 2 : ℝ) * (|ext i j x| + |ext j i x|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (M + M) := mul_le_mul_of_nonneg_left (add_le_add hij hji) (by norm_num)
      _ = M := by ring
  · intro i j
    have hij : HolderWith K β (ext i j) :=
      Metric.holderWith_clippedHolderSupEnvelope M hS hβ1 (hA_hol i j)
    have hji : HolderWith K β (ext j i) :=
      Metric.holderWith_clippedHolderSupEnvelope M hS hβ1 (hA_hol j i)
    have hK_eq : (K + K) * ‖(1 / 2 : ℝ)‖₊ = K := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hf_eq : ((1 / 2 : ℝ) • (ext i j + ext j i)) = fun x ↦ Aext x i j := by
      ext x
      simp [Aext, smul_eq_mul]
    rw [← hK_eq, ← hf_eq]
    exact (hij.add hji).smul (1 / 2 : ℝ)

end HolderExtension

end Papers.arxiv_2403_09356

end
end
