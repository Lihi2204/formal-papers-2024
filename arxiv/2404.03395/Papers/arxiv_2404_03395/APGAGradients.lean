module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2404_03395.OptimizationFramework

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV-B Box Projection, Hermitian Pairing, and Corollary 1 Gradients

This module formalizes the geometric projection operator and first-order differential formulas
used in Algorithm 2 (Alternating Projected Gradient Ascent, APGA) in Section IV-B of
`arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers'
Instantaneous CSI*).

## Main declarations

- `Papers.arxiv_2404_03395.boxProj`, `boxProj_mem_movingRegion`, `boxProj_eq_self`,
  `boxProj_eq_hilbertProjection`, `inner_sub_boxProj_le_zero`, `norm_boxProj_sub_sq_add_le`,
  `lipschitzWith_one_boxProj`: coordinatewise box projection onto
  $\mathcal{C} = \prod_{i=1}^N [F_i, G_i]$ (Eq. (34)) instantiated on
  `BoxProjection.extendedEuclideanBoxProj`, variational inequality, Pythagorean distance bound,
  and 1-Lipschitz nonexpansiveness.
- `Papers.arxiv_2404_03395.apgaInner`, `Papers.arxiv_2404_03395.apgaInnerLM`: real Hermitian
  inner product $2 \mathrm{Re}(\mathbf{u}^H \mathbf{v})$ (repairing the transpose notation in
  Eq. (33) so it matches the complex Wirtinger gradient in Eq. (35)) and its continuous
  $\mathbb{R}$-linear functional wrapper.
- `Papers.arxiv_2404_03395.gradWBeamGain`, `Papers.arxiv_2404_03395.gradWFeasibility`,
  `hasFDerivAt_beamGain_wrt_w`, `hasFDerivAt_feasibilityObj_w`: closed-form beamforming gradient
  $\nabla_{\mathbf{w}} f_3(\mathbf{w}, \mathbf{x})$ (Corollary 1, Eq. (35)) and its Fréchet
  derivative certificate.
- `Papers.arxiv_2404_03395.reVec`, `imVec`, `symMatC`, `skewMatD`, `cosSteeringVec`,
  `negSinSteeringVec`, `diagSinMat`, `diagCosMat`, `gradXBeamGain`, `gradXFeasibility`,
  `hasGradientAt_beamGain_steeringVec_x`, `hasGradientAt_beamGain_mainChannel_x`,
  `hasGradientAt_feasibilityObj_x`: position gradient $\nabla_{\mathbf{x}} f_3(\mathbf{w},
  \mathbf{x})$ (Corollary 1, Eq. (36)) and its Euclidean gradient certificate.
- `Papers.arxiv_2404_03395.continuous_gradWFeasibility`,
  `Papers.arxiv_2404_03395.continuous_gradXFeasibility`: joint continuity in $(\mathbf{w},
  \mathbf{x})$.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV-B, Eq. (33): quadratic majorant pairing `apgaInner`.
  - Section IV-B, Eq. (34): coordinatewise box projection `boxProj`.
  - Section IV-B, Corollary 1, Eq. (35): beamforming gradient `gradWFeasibility`.
  - Section IV-B, Corollary 1, Eq. (36): antenna-position gradient `gradXFeasibility`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Filter InnerProductSpace Matrix Real Set
open scoped BigOperators Topology

/-! ### Box projection onto the movable-antenna region (Eq. (34)) -/

/-- Coordinatewise Euclidean projection $\mathcal{B}\{\mathbf{x}, \mathcal{C}\}$ onto the
partitioned box region `movingRegion L dMin` (Eq. (34)), instantiated via
`BoxProjection.extendedEuclideanBoxProj`. -/
def boxProj {N : ℕ} (L dMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  BoxProjection.extendedEuclideanBoxProj
    (fun i ↦ (movingLower L dMin i : EReal))
    (fun i ↦ (movingUpper L dMin i : EReal)) x

/-- Definitional unfolding of `boxProj`. -/
theorem boxProj_def {N : ℕ} (L dMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj L dMin x =
      BoxProjection.extendedEuclideanBoxProj
        (fun i ↦ (movingLower L dMin i : EReal))
        (fun i ↦ (movingUpper L dMin i : EReal)) x := rfl

/-- Coordinate evaluation of `boxProj`. -/
@[simp]
theorem boxProj_apply {N : ℕ} (L dMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    boxProj L dMin x i = max (min (x i) (movingUpper L dMin i)) (movingLower L dMin i) := by
  rw [boxProj_def, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

/-- Clamping characterization `max F_i (min x_i G_i)`. -/
theorem boxProj_apply_eq_max_min {N : ℕ} (L dMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    boxProj L dMin x i = max (movingLower L dMin i) (min (x i) (movingUpper L dMin i)) := by
  rw [boxProj_apply, max_comm]

private theorem mem_movingRegion_iff_mem_extendedBox {N : ℕ} {L dMin : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ movingRegion L dMin ↔
      x ∈ BoxProjection.extendedBox
        (fun i ↦ (movingLower L dMin i : EReal))
        (fun i ↦ (movingUpper L dMin i : EReal)) := by
  simp [mem_movingRegion_iff, BoxProjection.mem_extendedBox_iff]

private theorem isExtendedBox_of_le {N : ℕ} {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) :
    BoxProjection.IsExtendedBox
      (fun i : Fin N ↦ (movingLower L dMin i : EReal))
      (fun i : Fin N ↦ (movingUpper L dMin i : EReal)) :=
  fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (movingLower_le_movingUpper L dMin hL i),
    EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private theorem isExtendedBox_of_mem {N : ℕ} {L dMin : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ movingRegion L dMin) :
    BoxProjection.IsExtendedBox
      (fun i : Fin N ↦ (movingLower L dMin i : EReal))
      (fun i : Fin N ↦ (movingUpper L dMin i : EReal)) := by
  rw [mem_movingRegion_iff] at hy
  exact fun i ↦ ⟨EReal.coe_le_coe_iff.mpr ((hy i).1.trans (hy i).2),
    EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- `boxProj L dMin x` always lies in `movingRegion L dMin` when `(N - 1) * dMin ≤ L`. -/
theorem boxProj_mem_movingRegion {N : ℕ} {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj L dMin x ∈ movingRegion L dMin :=
  mem_movingRegion_iff_mem_extendedBox.mpr
    (BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_of_le hL) x)

/-- `boxProj L dMin x` lies in `movingRegion L dMin` whenever `movingRegion L dMin` is inhabited.
-/
theorem boxProj_mem_movingRegion_of_mem {N : ℕ} {L dMin : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ movingRegion L dMin)
    (x : EuclideanSpace ℝ (Fin N)) :
    boxProj L dMin x ∈ movingRegion L dMin :=
  mem_movingRegion_iff_mem_extendedBox.mpr
    (BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_of_mem hy) x)

/-- Points already in `movingRegion L dMin` are fixed by `boxProj`. -/
theorem boxProj_eq_self {N : ℕ} {L dMin : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin) : boxProj L dMin x = x :=
  BoxProjection.extendedEuclideanBoxProj_eq_self (mem_movingRegion_iff_mem_extendedBox.mp hx)

/-- `boxProj` is idempotent whenever `(N - 1) * dMin ≤ L`. -/
theorem boxProj_idem {N : ℕ} {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj L dMin (boxProj L dMin x) = boxProj L dMin x :=
  BoxProjection.extendedEuclideanBoxProj_idem (isExtendedBox_of_le hL) x

/-- Variational inequality characterizing the convex projection `boxProj`. -/
theorem inner_sub_boxProj_le_zero {N : ℕ} {L dMin : ℝ} (x : EuclideanSpace ℝ (Fin N))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ movingRegion L dMin) :
    inner ℝ (x - boxProj L dMin x) (y - boxProj L dMin x) ≤ 0 := by
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_of_mem hy) x).2 y (mem_movingRegion_iff_mem_extendedBox.mp hy)
  change 0 ≤ inner ℝ (boxProj L dMin x - x) (y - boxProj L dMin x) at hvi
  rwa [show boxProj L dMin x - x = -(x - boxProj L dMin x) by abel, inner_neg_left,
    neg_nonneg] at hvi

/-- Identification of `boxProj` with `GameTheory.hilbertProjection` onto `movingRegion L dMin`. -/
theorem boxProj_eq_hilbertProjection {N : ℕ} {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj L dMin x =
      GameTheory.hilbertProjection (movingRegion L dMin)
        (movingRegion_nonempty hL)
        (Optimization.isComplete_boxSet _ _)
        (convex_movingRegion L dMin) x :=
  (GameTheory.eq_hilbertProjection_iff (movingRegion_nonempty hL)
    (Optimization.isComplete_boxSet _ _) (convex_movingRegion L dMin)).mpr
    ⟨boxProj_mem_movingRegion hL x, fun _ hy ↦ inner_sub_boxProj_le_zero x hy⟩

/-- Firm nonexpansiveness / Pythagorean descent bound for `boxProj`:
$\|\mathcal{B}(\mathbf{x}) - \mathbf{x}\|^2 + \|\mathbf{y} - \mathcal{B}(\mathbf{x})\|^2
\le \|\mathbf{y} - \mathbf{x}\|^2$ for any $\mathbf{y} \in \mathcal{C}$. -/
theorem norm_boxProj_sub_sq_add_le {N : ℕ} {L dMin : ℝ} (x : EuclideanSpace ℝ (Fin N))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ movingRegion L dMin) :
    ‖boxProj L dMin x - x‖ ^ 2 + ‖y - boxProj L dMin x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  set p : EuclideanSpace ℝ (Fin N) := boxProj L dMin x
  have hinner : inner ℝ (x - p) (y - p) ≤ 0 := inner_sub_boxProj_le_zero x hy
  have hdecomp : y - x = (y - p) - (x - p) := by abel
  have hsq : ‖y - x‖ ^ 2 =
      ‖y - p‖ ^ 2 - 2 * inner ℝ (y - p) (x - p) + ‖x - p‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real]
  rw [real_inner_comm] at hsq
  rw [norm_sub_rev p x]
  linarith

/-- Nearest-point distance bound for `boxProj`. -/
theorem norm_boxProj_sub_le_of_mem {N : ℕ} {L dMin : ℝ} (x : EuclideanSpace ℝ (Fin N))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ movingRegion L dMin) :
    ‖boxProj L dMin x - x‖ ≤ ‖y - x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq := norm_boxProj_sub_sq_add_le x hy
  linarith [sq_nonneg ‖y - boxProj L dMin x‖]

/-- Nonexpansiveness of `boxProj` in Euclidean norm. -/
theorem norm_boxProj_sub_le {N : ℕ} (L dMin : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖boxProj L dMin x - boxProj L dMin y‖ ≤ ‖x - y‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ x y

/-- `boxProj L dMin` is `1`-Lipschitz. -/
theorem lipschitzWith_one_boxProj {N : ℕ} (L dMin : ℝ) :
    LipschitzWith 1 (boxProj (N := N) L dMin) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

/-- Continuity of `boxProj L dMin`. -/
theorem continuous_boxProj {N : ℕ} (L dMin : ℝ) :
    Continuous (boxProj (N := N) L dMin) :=
  BoxProjection.continuous_extendedEuclideanBoxProj _ _

/-! ### Hermitian APGA pairing and beamforming gradient w.r.t. `w` (Eq. (35)) -/

/-- Real Hermitian pairing $\langle \mathbf{u}, \mathbf{v} \rangle = 2 \mathrm{Re}(\mathbf{u}^H
\mathbf{v})$ used in the APGA quadratic model (Eq. (33)). -/
def apgaInner {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  2 * (inner ℂ u v).re

/-- Definitional unfolding of `apgaInner`. -/
theorem apgaInner_def {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    apgaInner u v = 2 * (inner ℂ u v).re := rfl

/-- `apgaInner` is symmetric. -/
theorem apgaInner_comm {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    apgaInner u v = apgaInner v u := by
  rw [apgaInner_def, apgaInner_def, ← inner_conj_symm u v, Complex.conj_re]

/-- Self-pairing identity `apgaInner u u = 2 * ‖u‖ ^ 2`. -/
theorem apgaInner_self {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    apgaInner u u = 2 * ‖u‖ ^ 2 := by
  rw [apgaInner_def, inner_self_eq_norm_sq_to_K]
  change 2 * ((‖u‖ : ℂ) ^ 2).re = 2 * ‖u‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Cauchy–Schwarz bound `|apgaInner u v| ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem abs_apgaInner_le {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    |apgaInner u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [apgaInner_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm u v)) (by norm_num)

/-- Continuous $\mathbb{R}$-linear functional `v ↦ apgaInner g v` for Fréchet derivatives with
respect to `w`. -/
def apgaInnerLM {N : ℕ} (g : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ))

/-- Definitional unfolding of `apgaInnerLM`. -/
theorem apgaInnerLM_def {N : ℕ} (g : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM g = (2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ)) := rfl

/-- Evaluation of `apgaInnerLM g` coincides with `apgaInner g`. -/
@[simp]
theorem apgaInnerLM_apply {N : ℕ} (g v : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM g v = apgaInner g v := by
  simp [apgaInnerLM_def, apgaInner_def]

@[simp]
theorem apgaInnerLM_zero {N : ℕ} : apgaInnerLM (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  ext v; simp [apgaInner_def]

theorem apgaInnerLM_add {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM (u + v) = apgaInnerLM u + apgaInnerLM v := by
  ext z; simp [apgaInner_def, inner_add_left, mul_add]

theorem apgaInnerLM_sub {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM (u - v) = apgaInnerLM u - apgaInnerLM v := by
  ext z; simp [apgaInner_def, inner_sub_left, mul_sub]

theorem apgaInnerLM_neg {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM (-u) = -apgaInnerLM u := by
  ext z; simp [apgaInner_def, inner_neg_left]

theorem apgaInnerLM_smul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM (c • u) = c • apgaInnerLM u := by
  ext z
  simp only [apgaInnerLM_apply, apgaInner_def, smul_apply, smul_eq_mul]
  have hreal : c • u = (c : ℂ) • u := rfl
  rw [hreal, inner_smul_left]
  simp [mul_left_comm]

theorem apgaInnerLM_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin N)) :
    apgaInnerLM (∑ i ∈ s, f i) = ∑ i ∈ s, apgaInnerLM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, apgaInnerLM_add, ih]

/-- Operator norm bound `‖apgaInnerLM g‖ ≤ 2 * ‖g‖`. -/
theorem norm_apgaInnerLM_le {N : ℕ} (g : EuclideanSpace ℂ (Fin N)) :
    ‖apgaInnerLM g‖ ≤ 2 * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [Real.norm_eq_abs, apgaInnerLM_apply] using abs_apgaInner_le g v

/-- Wirtinger gradient $\mathbf{h}^H \mathbf{h} \mathbf{w}$ of the quadratic beamforming gain
$|\mathbf{h}\mathbf{w}|^2$ with respect to $\mathbf{w}$. -/
def gradWBeamGain {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ star (h n) * (h ⬝ᵥ (w : Fin N → ℂ)))

/-- Definitional unfolding of `gradWBeamGain`. -/
theorem gradWBeamGain_def {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    gradWBeamGain h w = WithLp.toLp 2 (fun n ↦ star (h n) * (h ⬝ᵥ (w : Fin N → ℂ))) := rfl

/-- Coordinate evaluation of `gradWBeamGain`. -/
@[simp]
theorem gradWBeamGain_apply {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    gradWBeamGain h w n = star (h n) * (h ⬝ᵥ (w : Fin N → ℂ)) := rfl

/-- Real Fréchet derivative of `w' ↦ beamGain h w'` at `w` equals `apgaInnerLM (gradWBeamGain h
w)`, i.e., directional derivative `v ↦ apgaInner (gradWBeamGain h w) v`. -/
theorem hasFDerivAt_beamGain_wrt_w {N : ℕ} (h : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    HasFDerivAt (fun w' : EuclideanSpace ℂ (Fin N) ↦ beamGain h w')
      (apgaInnerLM (gradWBeamGain h w)) w := by
  let hStar : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun n ↦ star (h n))
  let L : EuclideanSpace ℂ (Fin N) →L[ℝ] ℂ := (innerSL ℂ hStar).restrictScalars ℝ
  have hL : ∀ v : EuclideanSpace ℂ (Fin N), L v = h ⬝ᵥ (v : Fin N → ℂ) := fun v ↦ by
    change inner ℂ hStar v = h ⬝ᵥ (v : Fin N → ℂ)
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change v n * star (star (h n)) = h n * v n
    rw [star_star, mul_comm]
  have hRe : HasFDerivAt (fun w' : EuclideanSpace ℂ (Fin N) ↦ (inner ℂ (L w') (L w')).re)
      (Complex.reCLM.comp ((fderivInnerCLM ℂ (L w, L w)).comp (L.prod L))) w :=
    Complex.reCLM.hasFDerivAt.comp w (L.hasFDerivAt.inner ℂ L.hasFDerivAt)
  have heq : (fun w' : EuclideanSpace ℂ (Fin N) ↦ (inner ℂ (L w') (L w')).re) =
      fun w' ↦ beamGain h w' := by
    ext w'
    rw [beamGain_def, ← hL w', inner_self_eq_norm_sq_to_K]
    change ((‖L w'‖ : ℂ) ^ 2).re = ‖L w'‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq] at hRe
  refine hRe.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    Complex.reCLM_apply, Complex.add_re, apgaInnerLM_apply, apgaInner_def]
  have hconj : (inner ℂ (L v) (L w)).re = (inner ℂ (L w) (L v)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hinner_eq : inner ℂ (gradWBeamGain h w) v = inner ℂ (L w) (L v) := by
    rw [PiLp.inner_apply, RCLike.inner_apply, hL w, hL v]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, gradWBeamGain_apply, star_mul', star_star]
    change ∑ n : Fin N, v n * (h n * star (h ⬝ᵥ (w : Fin N → ℂ))) =
      h ⬝ᵥ (v : Fin N → ℂ) * star (h ⬝ᵥ (w : Fin N → ℂ))
    rw [mul_comm (h ⬝ᵥ (v : Fin N → ℂ)),
      show h ⬝ᵥ (v : Fin N → ℂ) = ∑ n : Fin N, h n * v n from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hconj, hinner_eq]
  ring

private theorem outageThreshold_eq {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      (sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1) := rfl

private theorem hasFDerivAt_feasibilityObj_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs : ℝ) (K beta : Fin M → ℝ)
    {g : Fin M → E → ℝ} {L : Fin M → E →L[ℝ] ℝ} {g0 : E → ℝ} {L0 : E →L[ℝ] ℝ} {u : E}
    (hg : ∀ i : Fin M, HasFDerivAt (g i) (L i) u) (hg0 : HasFDerivAt g0 L0 u) :
    HasFDerivAt
      (fun u' ↦
        (∑ i : Fin M, beta i / (K i + 1) * (K i * g i u' + 1)) *
            ((sigmaSq / Pa) * (Pa * g0 u' / (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1)) -
          kappa * (∑ i : Fin M, beta i / (K i + 1) * (K i * g i u' + 1)) ^ 2 -
          rho * (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 * (2 * K i * g i u' + 1)))
      (((sigmaSq / Pa) * (Pa * g0 u / (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1)) •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) • L i) +
        ((∑ i : Fin M, beta i / (K i + 1) * (K i * g i u + 1)) / (2 : ℝ) ^ Rs) • L0 -
        (2 * kappa * ∑ i : Fin M, beta i / (K i + 1) * (K i * g i u + 1)) •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) • L i) -
        (2 * rho) • (∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) • L i))
      u := by
  let A : E → ℝ := fun u' ↦ ∑ i : Fin M, beta i / (K i + 1) * (K i * g i u' + 1)
  let dA : E →L[ℝ] ℝ := ∑ i : Fin M, (beta i / (K i + 1) * K i) • L i
  have hA : HasFDerivAt A dA u := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    simpa only [smul_smul, mul_assoc] using
      (((hg i).const_mul (K i)).add_const 1).const_mul (beta i / (K i + 1))
  let T : E → ℝ := fun u' ↦
    (sigmaSq / Pa) * (Pa * g0 u' / (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  have hT_eq : T =
      fun u' ↦ (1 / (2 : ℝ) ^ Rs) * g0 u' + (sigmaSq / Pa) * (1 / (2 : ℝ) ^ Rs - 1) := by
    ext u'; simp only [T]; field_simp [hPa.ne', hsig.ne', h2pos.ne']; ring
  have hT : HasFDerivAt T ((1 / (2 : ℝ) ^ Rs) • L0) u := by
    rw [hT_eq]
    exact (hg0.const_mul (1 / (2 : ℝ) ^ Rs)).add_const _
  let D : E → ℝ := fun u' ↦ ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 * (2 * K i * g i u' + 1)
  let dD : E →L[ℝ] ℝ := ∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * (2 * K i)) • L i
  have hD : HasFDerivAt D dD u := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    simpa only [smul_smul, mul_assoc] using
      (((hg i).const_mul (2 * K i)).add_const 1).const_mul ((beta i / (K i + 1)) ^ 2)
  have hAsq : HasFDerivAt (fun u' ↦ kappa * (A u') ^ 2) ((2 * kappa * A u) • dA) u := by
    have hpow : (fun u' ↦ kappa * (A u') ^ 2) = fun u' ↦ kappa * (A u' * A u') := by
      ext u'; rw [pow_two]
    rw [hpow]
    refine ((hA.fun_mul hA).const_mul kappa).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  have hAll := ((hA.fun_mul hT).fun_sub hAsq).fun_sub (hD.const_mul rho)
  refine hAll.congr_fderiv ?_
  have hAT : A u • ((1 / (2 : ℝ) ^ Rs) • L0) = (A u / (2 : ℝ) ^ Rs) • L0 := by
    simp only [smul_smul, div_eq_mul_inv, one_mul]
  have hrhoD : rho • dD = (2 * rho) • ∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) • L i := by
    simp only [dD, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring
  rw [hAT, hrhoD, add_comm ((A u / (2 : ℝ) ^ Rs) • L0)]

/-- Beamforming gradient $\nabla_{\mathbf{w}} f_3(\mathbf{w}, \mathbf{x})$ (Corollary 1,
Eq. (35)). -/
def gradWFeasibility {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x •
      (∑ i : Fin M, (beta i / (K i + 1) * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w) +
    ((∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) /
      (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w -
    (2 * kappa * ∑ i : Fin M,
        beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) •
      (∑ i : Fin M, (beta i / (K i + 1) * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w) -
    (2 * rho) • (∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
      gradWBeamGain (steeringVec lam (theta i) x) w)

/-- Definitional unfolding of `gradWFeasibility`. -/
theorem gradWFeasibility_def {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) •
            gradWBeamGain (steeringVec lam (theta i) x) w) +
        ((∑ i : Fin M, beta i / (K i + 1) *
            (K i * beamGain (steeringVec lam (theta i) x) w + 1)) / (2 : ℝ) ^ Rs) •
          gradWBeamGain (mainChannel beta0 lam theta0 x) w -
        (2 * kappa * ∑ i : Fin M,
            beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) •
            gradWBeamGain (steeringVec lam (theta i) x) w) -
        (2 * rho) • (∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
          gradWBeamGain (steeringVec lam (theta i) x) w) := rfl

/-- Fréchet derivative of `w' ↦ feasibilityObj ... w' x` at `w` equals
`apgaInnerLM (gradWFeasibility ... w x)` whenever `0 < Pa` and `0 < sigmaSq`. -/
theorem hasFDerivAt_feasibilityObj_w {N M : ℕ} {Pa sigmaSq : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt
      (fun w' : EuclideanSpace ℂ (Fin N) ↦
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x)
      (apgaInnerLM
        (gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x))
      w := by
  have haux := hasFDerivAt_feasibilityObj_aux hPa hsig kappa rho Rs K beta
    (g := fun i w' ↦ beamGain (steeringVec lam (theta i) x) w')
    (L := fun i ↦ apgaInnerLM (gradWBeamGain (steeringVec lam (theta i) x) w))
    (g0 := fun w' ↦ beamGain (mainChannel beta0 lam theta0 x) w')
    (L0 := apgaInnerLM (gradWBeamGain (mainChannel beta0 lam theta0 x) w))
    (fun i ↦ hasFDerivAt_beamGain_wrt_w (steeringVec lam (theta i) x) w)
    (hasFDerivAt_beamGain_wrt_w (mainChannel beta0 lam theta0 x) w)
  refine (haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)).congr_fderiv ?_
  · exact feasibilityObj_def kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x
  · rw [gradWFeasibility_def]
    simp only [outageThreshold_eq, apgaInnerLM_sub, apgaInnerLM_add, apgaInnerLM_smul,
      apgaInnerLM_sum]

/-! ### Auxiliary vectors/matrices and position gradient w.r.t. `x` (Eq. (36)) -/

/-- Real part vector $\mathbf{u} = \mathrm{Re}(\mathbf{w})$ in Corollary 1. -/
def reVec {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ := fun n ↦ (w n).re

/-- Definitional unfolding of `reVec`. -/
theorem reVec_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : reVec w = fun n ↦ (w n).re := rfl

/-- Coordinate evaluation of `reVec`. -/
@[simp]
theorem reVec_apply {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    reVec w n = (w n).re := rfl

/-- Imaginary part vector $\mathbf{z} = \mathrm{Im}(\mathbf{w})$ in Corollary 1. -/
def imVec {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ := fun n ↦ (w n).im

/-- Definitional unfolding of `imVec`. -/
theorem imVec_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : imVec w = fun n ↦ (w n).im := rfl

/-- Coordinate evaluation of `imVec`. -/
@[simp]
theorem imVec_apply {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    imVec w n = (w n).im := rfl

/-- Symmetric matrix $\mathbf{C} = \mathbf{u}\mathbf{u}^T + \mathbf{z}\mathbf{z}^T$ in
Corollary 1. -/
def symMatC {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec (reVec w) (reVec w) + Matrix.vecMulVec (imVec w) (imVec w)

/-- Definitional unfolding of `symMatC`. -/
theorem symMatC_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    symMatC w = Matrix.vecMulVec (reVec w) (reVec w) + Matrix.vecMulVec (imVec w) (imVec w) :=
  rfl

/-- Entrywise formula for `symMatC`. -/
@[simp]
theorem symMatC_apply {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (m n : Fin N) :
    symMatC w m n = reVec w m * reVec w n + imVec w m * imVec w n := rfl

/-- Skew-symmetric matrix $\mathbf{D} = \mathbf{u}\mathbf{z}^T - \mathbf{z}\mathbf{u}^T$ in
Corollary 1. -/
def skewMatD {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec (reVec w) (imVec w) - Matrix.vecMulVec (imVec w) (reVec w)

/-- Definitional unfolding of `skewMatD`. -/
theorem skewMatD_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    skewMatD w = Matrix.vecMulVec (reVec w) (imVec w) - Matrix.vecMulVec (imVec w) (reVec w) :=
  rfl

/-- Entrywise formula for `skewMatD`. -/
@[simp]
theorem skewMatD_apply {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (m n : Fin N) :
    skewMatD w m n = reVec w m * imVec w n - imVec w m * reVec w n := rfl

/-- Cosine steering vector $\mathbf{g}_i$ with entries $\cos(\frac{2\pi}{\lambda} x_n \sin
\theta_i)$ in Corollary 1. -/
def cosSteeringVec {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun n ↦ Real.cos (2 * Real.pi / lam * x n * Real.sin angle)

/-- Definitional unfolding of `cosSteeringVec`. -/
theorem cosSteeringVec_def {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    cosSteeringVec lam angle x =
      fun n ↦ Real.cos (2 * Real.pi / lam * x n * Real.sin angle) := rfl

/-- Coordinate evaluation of `cosSteeringVec`. -/
@[simp]
theorem cosSteeringVec_apply {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    cosSteeringVec lam angle x n = Real.cos (2 * Real.pi / lam * x n * Real.sin angle) := rfl

/-- Negative sine steering vector $\mathbf{q}_i$ with entries $-\sin(\frac{2\pi}{\lambda} x_n
\sin\theta_i)$ in Corollary 1. -/
def negSinSteeringVec {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun n ↦ -Real.sin (2 * Real.pi / lam * x n * Real.sin angle)

/-- Definitional unfolding of `negSinSteeringVec`. -/
theorem negSinSteeringVec_def {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    negSinSteeringVec lam angle x =
      fun n ↦ -Real.sin (2 * Real.pi / lam * x n * Real.sin angle) := rfl

/-- Coordinate evaluation of `negSinSteeringVec`. -/
@[simp]
theorem negSinSteeringVec_apply {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    negSinSteeringVec lam angle x n =
      -Real.sin (2 * Real.pi / lam * x n * Real.sin angle) := rfl

/-- Diagonal matrix $\mathbf{W}_i = \mathrm{diag}\bigl(\frac{2\pi}{\lambda}\sin\theta_i
\sin(\frac{2\pi}{\lambda} x_n \sin\theta_i)\bigr)$ in Corollary 1. -/
def diagSinMat {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal
    (fun n ↦ 2 * Real.pi / lam * Real.sin angle *
      Real.sin (2 * Real.pi / lam * x n * Real.sin angle))

/-- Definitional unfolding of `diagSinMat`. -/
theorem diagSinMat_def {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    diagSinMat lam angle x = Matrix.diagonal (fun n ↦
      2 * Real.pi / lam * Real.sin angle *
        Real.sin (2 * Real.pi / lam * x n * Real.sin angle)) := rfl

/-- Entrywise formula for `diagSinMat`. -/
@[simp]
theorem diagSinMat_apply {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) (m n : Fin N) :
    diagSinMat lam angle x m n =
      if m = n then
        2 * Real.pi / lam * Real.sin angle *
          Real.sin (2 * Real.pi / lam * x m * Real.sin angle)
      else 0 := by
  simp [diagSinMat_def, Matrix.diagonal_apply]

/-- Diagonal matrix $\mathbf{S}_i = \mathrm{diag}\bigl(\frac{2\pi}{\lambda}\sin\theta_i
\cos(\frac{2\pi}{\lambda} x_n \sin\theta_i)\bigr)$ in Corollary 1. -/
def diagCosMat {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal
    (fun n ↦ 2 * Real.pi / lam * Real.sin angle *
      Real.cos (2 * Real.pi / lam * x n * Real.sin angle))

/-- Definitional unfolding of `diagCosMat`. -/
theorem diagCosMat_def {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    diagCosMat lam angle x = Matrix.diagonal (fun n ↦
      2 * Real.pi / lam * Real.sin angle *
        Real.cos (2 * Real.pi / lam * x n * Real.sin angle)) := rfl

/-- Entrywise formula for `diagCosMat`. -/
@[simp]
theorem diagCosMat_apply {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N)) (m n : Fin N) :
    diagCosMat lam angle x m n =
      if m = n then
        2 * Real.pi / lam * Real.sin angle *
          Real.cos (2 * Real.pi / lam * x m * Real.sin angle)
      else 0 := by
  simp [diagCosMat_def, Matrix.diagonal_apply]

/-- Position gradient $-\mathbf{W}(2\mathbf{C}\mathbf{g} + 2\mathbf{D}\mathbf{q}) -
\mathbf{S}(2\mathbf{C}\mathbf{q} - 2\mathbf{D}\mathbf{g})$ of the steering-vector beamforming
gain $|\mathbf{a}(\theta, \mathbf{x})\mathbf{w}|^2$ with respect to $\mathbf{x}$. -/
def gradXBeamGain {N : ℕ} (lam angle : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2
    (-(diagSinMat lam angle x *ᵥ
        ((2 : ℝ) • (symMatC w *ᵥ cosSteeringVec lam angle x) +
          (2 : ℝ) • (skewMatD w *ᵥ negSinSteeringVec lam angle x))) -
      diagCosMat lam angle x *ᵥ
        ((2 : ℝ) • (symMatC w *ᵥ negSinSteeringVec lam angle x) -
          (2 : ℝ) • (skewMatD w *ᵥ cosSteeringVec lam angle x)))

/-- Definitional unfolding of `gradXBeamGain`. -/
theorem gradXBeamGain_def {N : ℕ} (lam angle : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    gradXBeamGain lam angle w x =
      WithLp.toLp 2
        (-(diagSinMat lam angle x *ᵥ
            ((2 : ℝ) • (symMatC w *ᵥ cosSteeringVec lam angle x) +
              (2 : ℝ) • (skewMatD w *ᵥ negSinSteeringVec lam angle x))) -
          diagCosMat lam angle x *ᵥ
            ((2 : ℝ) • (symMatC w *ᵥ negSinSteeringVec lam angle x) -
              (2 : ℝ) • (skewMatD w *ᵥ cosSteeringVec lam angle x))) := rfl

/-- Coordinate evaluation of `gradXBeamGain`. -/
@[simp]
theorem gradXBeamGain_apply {N : ℕ} (lam angle : ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    gradXBeamGain lam angle w x n =
      -(2 * Real.pi / lam * Real.sin angle *
          Real.sin (2 * Real.pi / lam * x n * Real.sin angle)) *
        (2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
          2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n) -
      (2 * Real.pi / lam * Real.sin angle *
          Real.cos (2 * Real.pi / lam * x n * Real.sin angle)) *
        (2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
          2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n) := by
  rw [gradXBeamGain_def]
  simp only [Pi.sub_apply, Pi.neg_apply, diagSinMat_def, diagCosMat_def,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real trigonometric expansion of `beamGain (steeringVec lam angle x) w` into squared real and
imaginary inner-product components. -/
theorem beamGain_steeringVec_eq {N : ℕ} (lam angle : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    beamGain (steeringVec lam angle x) w =
      (∑ n : Fin N,
          (cosSteeringVec lam angle x n * reVec w n +
            negSinSteeringVec lam angle x n * imVec w n)) ^ 2 +
        (∑ n : Fin N,
          (cosSteeringVec lam angle x n * imVec w n -
            negSinSteeringVec lam angle x n * reVec w n)) ^ 2 := by
  rw [beamGain_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  simp only [dotProduct, Complex.re_sum, Complex.im_sum]
  refine congrArg₂ (· + ·) (congrArg (· ^ 2) ?_) (congrArg (· ^ 2) ?_) <;>
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [steeringVec_apply, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      cosSteeringVec_apply, negSinSteeringVec_apply, reVec_apply, imVec_apply]
    ring

/-- Euclidean gradient of `x' ↦ beamGain (steeringVec lam angle x') w` at `x` equals
`gradXBeamGain lam angle w x`. -/
theorem hasGradientAt_beamGain_steeringVec_x {N : ℕ} (lam angle : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun x' : EuclideanSpace ℝ (Fin N) ↦ beamGain (steeringVec lam angle x') w)
      (gradXBeamGain lam angle w x) x := by
  let α : ℝ := 2 * Real.pi / lam * Real.sin angle
  let g : Fin N → ℝ := cosSteeringVec lam angle x
  let q : Fin N → ℝ := negSinSteeringVec lam angle x
  let u : Fin N → ℝ := reVec w
  let z : Fin N → ℝ := imVec w
  let R : EuclideanSpace ℝ (Fin N) → ℝ := fun x' ↦
    ∑ n : Fin N, (cosSteeringVec lam angle x' n * u n + negSinSteeringVec lam angle x' n * z n)
  let I : EuclideanSpace ℝ (Fin N) → ℝ := fun x' ↦
    ∑ n : Fin N, (cosSteeringVec lam angle x' n * z n - negSinSteeringVec lam angle x' n * u n)
  let wD : Fin N → ℝ := fun n ↦ α * Real.sin (α * x n)
  let sD : Fin N → ℝ := fun n ↦ α * Real.cos (α * x n)
  let p : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun n ↦ PiLp.proj 2 _ n
  have harg : ∀ n : Fin N,
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin N) ↦ α * x' n) (α • p n) x :=
    fun n ↦ (PiLp.hasFDerivAt_apply 2 x n).const_mul α
  have hcos : ∀ n : Fin N,
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin N) ↦ cosSteeringVec lam angle x' n)
        ((-wD n) • p n) x := fun n ↦ by
    have hmul_eq : (fun x' : EuclideanSpace ℝ (Fin N) ↦ Real.cos (α * x' n)) =
        fun x' ↦ cosSteeringVec lam angle x' n := by
      ext x'; simp only [cosSteeringVec_apply, α]; ring_nf
    rw [← hmul_eq]
    refine (harg n).cos.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, wD, α]; ring_nf
  have hq : ∀ n : Fin N,
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin N) ↦ negSinSteeringVec lam angle x' n)
        ((-sD n) • p n) x := fun n ↦ by
    have hmul_eq : (fun x' : EuclideanSpace ℝ (Fin N) ↦ -Real.sin (α * x' n)) =
        fun x' ↦ negSinSteeringVec lam angle x' n := by
      ext x'; simp only [negSinSteeringVec_apply, α]; ring_nf
    rw [← hmul_eq]
    refine (harg n).sin.neg.congr_fderiv ?_
    ext v; simp only [neg_apply, smul_apply, smul_eq_mul, sD, α]; ring_nf
  let dR : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ n : Fin N, (-(wD n * u n + sD n * z n)) • p n
  let dI : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ n : Fin N, (-(wD n * z n - sD n * u n)) • p n
  have hR : HasFDerivAt R dR x := HasFDerivAt.fun_sum fun n _ ↦ by
    refine (((hcos n).mul_const (u n)).fun_add ((hq n).mul_const (z n))).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hI : HasFDerivAt I dI x := HasFDerivAt.fun_sum fun n _ ↦ by
    refine (((hcos n).mul_const (z n)).fun_sub ((hq n).mul_const (u n))).congr_fderiv ?_
    ext v; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  have hR2 : HasFDerivAt (fun x' ↦ R x' ^ 2) ((2 * R x) • dR) x := by
    simpa only [pow_two, two_mul, add_smul] using hR.fun_mul hR
  have hI2 : HasFDerivAt (fun x' ↦ I x' ^ 2) ((2 * I x) • dI) x := by
    simpa only [pow_two, two_mul, add_smul] using hI.fun_mul hI
  have hsum_sq := hR2.fun_add hI2
  have hgain_eq : (fun x' ↦ R x' ^ 2 + I x' ^ 2) =
      fun x' ↦ beamGain (steeringVec lam angle x') w := by
    ext x'; exact (beamGain_steeringVec_eq lam angle x' w).symm
  rw [hgain_eq] at hsum_sq
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum_sq.congr_fderiv ?_
  ext v
  rw [toDual_apply_apply, PiLp.inner_apply]
  have hdR_v : dR v = ∑ n : Fin N, -(wD n * u n + sD n * z n) * v n := by
    simp only [dR, sum_apply, smul_apply, p, PiLp.proj_apply, smul_eq_mul]
  have hdI_v : dI v = ∑ n : Fin N, -(wD n * z n - sD n * u n) * v n := by
    simp only [dI, sum_apply, smul_apply, p, PiLp.proj_apply, smul_eq_mul]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hdR_v, hdI_v,
    Finset.mul_sum (a := 2 * R x), Finset.mul_sum (a := 2 * I x), ← Finset.sum_add_distrib]
  simp_rw [RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hC1 : (symMatC w *ᵥ g) n + (skewMatD w *ᵥ q) n = R x * u n + I x * z n := by
    simp only [Matrix.mulVec, dotProduct, symMatC_apply, skewMatD_apply, g, q, u, z, R, I]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hC2 : (symMatC w *ᵥ q) n - (skewMatD w *ᵥ g) n = R x * z n - I x * u n := by
    simp only [Matrix.mulVec, dotProduct, symMatC_apply, skewMatD_apply, g, q, u, z, R, I]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [gradXBeamGain_apply]
  have hwD : wD n = 2 * Real.pi / lam * Real.sin angle *
      Real.sin (2 * Real.pi / lam * x n * Real.sin angle) := by simp only [wD, α]; ring_nf
  have hsD : sD n = 2 * Real.pi / lam * Real.sin angle *
      Real.cos (2 * Real.pi / lam * x n * Real.sin angle) := by simp only [sD, α]; ring_nf
  rw [← hwD, ← hsD]
  have hlhs : 2 * R x * (-(wD n * u n + sD n * z n) * v n) +
      2 * I x * (-(wD n * z n - sD n * u n) * v n) =
      (-wD n * (2 * (R x * u n + I x * z n)) - sD n * (2 * (R x * z n - I x * u n))) * v n := by
    ring
  rw [hlhs, ← hC1, ← hC2, mul_comm (v n)]
  congr 1; simp only [g, q]; ring

/-- Factorization `beamGain (mainChannel beta0 lam theta0 x) w = beta0 * beamGain (steeringVec
lam theta0 x) w` for `0 ≤ beta0`. -/
theorem beamGain_mainChannel_eq {N : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) :
    beamGain (mainChannel beta0 lam theta0 x) w =
      beta0 * beamGain (steeringVec lam theta0 x) w := by
  rw [beamGain_def, beamGain_def]
  have hdot : mainChannel beta0 lam theta0 x ⬝ᵥ (w : Fin N → ℂ) =
      (Real.sqrt beta0 : ℂ) * (steeringVec lam theta0 x ⬝ᵥ (w : Fin N → ℂ)) := by
    simp only [dotProduct, mainChannel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  rw [hdot, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hb0]

/-- Euclidean gradient of `x' ↦ beamGain (mainChannel beta0 lam theta0 x') w` at `x` equals
`beta0 • gradXBeamGain lam theta0 w x` when `0 ≤ beta0`. -/
theorem hasGradientAt_beamGain_mainChannel_x {N : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (lam theta0 : ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt
      (fun x' : EuclideanSpace ℝ (Fin N) ↦ beamGain (mainChannel beta0 lam theta0 x') w)
      (beta0 • gradXBeamGain lam theta0 w x) x := by
  have heq : (fun x' : EuclideanSpace ℝ (Fin N) ↦ beamGain (mainChannel beta0 lam theta0 x') w) =
      fun x' ↦ beta0 * beamGain (steeringVec lam theta0 x') w := by
    ext x'; exact beamGain_mainChannel_eq hb0 lam theta0 x' w
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_smul]
  exact ((hasGradientAt_beamGain_steeringVec_x lam theta0 w x).hasFDerivAt).const_mul beta0

/-- Position gradient $\nabla_{\mathbf{x}} f_3(\mathbf{w}, \mathbf{x})$ (Corollary 1,
Eq. (36)). -/
def gradXFeasibility {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x •
      (∑ i : Fin M, (beta i / (K i + 1) * K i) • gradXBeamGain lam (theta i) w x) +
    ((∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
      beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x -
    (2 * kappa * ∑ i : Fin M,
        beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) •
      (∑ i : Fin M, (beta i / (K i + 1) * K i) • gradXBeamGain lam (theta i) w x) -
    (2 * rho) • (∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
      gradXBeamGain lam (theta i) w x)

/-- Definitional unfolding of `gradXFeasibility`. -/
theorem gradXFeasibility_def {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) • gradXBeamGain lam (theta i) w x) +
        ((∑ i : Fin M, beta i / (K i + 1) *
            (K i * beamGain (steeringVec lam (theta i) x) w + 1)) * beta0 / (2 : ℝ) ^ Rs) •
          gradXBeamGain lam theta0 w x -
        (2 * kappa * ∑ i : Fin M,
            beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) •
          (∑ i : Fin M, (beta i / (K i + 1) * K i) • gradXBeamGain lam (theta i) w x) -
        (2 * rho) • (∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
          gradXBeamGain lam (theta i) w x) := rfl

/-- Euclidean gradient of `x' ↦ feasibilityObj ... w x'` at `x` equals
`gradXFeasibility ... w x` whenever `0 < Pa`, `0 < sigmaSq`, and `0 ≤ beta0`. -/
theorem hasGradientAt_feasibilityObj_x {N M : ℕ} {Pa sigmaSq beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0)
    (kappa rho Rs theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt
      (fun x' : EuclideanSpace ℝ (Fin N) ↦
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x')
      (gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x)
      x := by
  have haux := hasFDerivAt_feasibilityObj_aux hPa hsig kappa rho Rs K beta
    (g := fun i x' ↦ beamGain (steeringVec lam (theta i) x') w)
    (L := fun i ↦ toDual ℝ _ (gradXBeamGain lam (theta i) w x))
    (g0 := fun x' ↦ beamGain (mainChannel beta0 lam theta0 x') w)
    (L0 := toDual ℝ _ (beta0 • gradXBeamGain lam theta0 w x))
    (fun i ↦ (hasGradientAt_beamGain_steeringVec_x lam (theta i) w x).hasFDerivAt)
    (hasGradientAt_beamGain_mainChannel_x hb0 lam theta0 w x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)).congr_fderiv ?_
  · exact feasibilityObj_def kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x'
  · rw [gradXFeasibility_def]
    simp only [outageThreshold_eq, map_sub, map_add, map_smul, map_sum, smul_smul,
      mul_div_right_comm]

/-! ### Joint continuity of gradients in `(w, x)` -/

private theorem continuous_beamGain_fun {N : ℕ}
    {h : EuclideanSpace ℝ (Fin N) → Fin N → ℂ} (hh : ∀ n, Continuous (fun x ↦ h x n)) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      beamGain (h p.2) p.1) := by
  simp_rw [beamGain_def, dotProduct]
  fun_prop

private theorem continuous_gradWBeamGain_fun {N : ℕ}
    {h : EuclideanSpace ℝ (Fin N) → Fin N → ℂ} (hh : ∀ n, Continuous (fun x ↦ h x n)) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradWBeamGain (h p.2) p.1) := by
  have heq : (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradWBeamGain (h p.2) p.1) =
      WithLp.toLp 2 ∘ fun p n ↦ star (h p.2 n) * ∑ m : Fin N, h p.2 m * p.1 m := by
    ext p n; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by fun_prop)

private theorem continuous_steeringVec_apply {N : ℕ} (lam angle : ℝ) (n : Fin N) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ steeringVec lam angle x n) := by
  simp_rw [steeringVec_apply]; fun_prop

private theorem continuous_mainChannel_apply {N : ℕ} (beta0 lam theta0 : ℝ) (n : Fin N) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ mainChannel beta0 lam theta0 x n) := by
  simp_rw [mainChannel_apply, steeringVec_apply]; fun_prop

private theorem continuous_outageThreshold {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 p.1 p.2) := by
  simp_rw [outageThreshold_eq]
  exact ((continuous_const.mul (continuous_beamGain_fun
    (continuous_mainChannel_apply beta0 lam theta0))).div_const _ |>.add continuous_const |>.sub
    continuous_const).const_mul _

/-- Joint continuity of `gradWFeasibility` on `EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin
N)`. -/
theorem continuous_gradWFeasibility {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) := by
  have hT := continuous_outageThreshold (N := N) Pa sigmaSq Rs beta0 lam theta0
  have hG : ∀ i, Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      beamGain (steeringVec lam (theta i) p.2) p.1) :=
    fun i ↦ continuous_beamGain_fun (continuous_steeringVec_apply lam (theta i))
  have hGW : ∀ i, Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradWBeamGain (steeringVec lam (theta i) p.2) p.1) :=
    fun i ↦ continuous_gradWBeamGain_fun (continuous_steeringVec_apply lam (theta i))
  have hGW0 : Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradWBeamGain (mainChannel beta0 lam theta0 p.2) p.1) :=
    continuous_gradWBeamGain_fun (continuous_mainChannel_apply beta0 lam theta0)
  simp_rw [gradWFeasibility_def]
  fun_prop

/-- Joint continuity of `gradXBeamGain lam angle w x` on `(w, x)`. -/
theorem continuous_gradXBeamGain {N : ℕ} (lam angle : ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradXBeamGain lam angle p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradXBeamGain lam angle p.1 p.2) =
      WithLp.toLp 2 ∘ fun p n ↦ gradXBeamGain lam angle p.1 p.2 n := by
    ext p n; rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ ?_)
  simp_rw [gradXBeamGain_apply, Matrix.mulVec, dotProduct, symMatC_apply, skewMatD_apply,
    cosSteeringVec_apply, negSinSteeringVec_apply, reVec_apply, imVec_apply]
  fun_prop

/-- Joint continuity of `gradXFeasibility` on `EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin
N)`. -/
theorem continuous_gradXFeasibility {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) := by
  have hT := continuous_outageThreshold (N := N) Pa sigmaSq Rs beta0 lam theta0
  have hG : ∀ i, Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      beamGain (steeringVec lam (theta i) p.2) p.1) :=
    fun i ↦ continuous_beamGain_fun (continuous_steeringVec_apply lam (theta i))
  have hGX : ∀ i, Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gradXBeamGain lam (theta i) p.1 p.2) :=
    fun i ↦ continuous_gradXBeamGain lam (theta i)
  have hGX0 := continuous_gradXBeamGain (N := N) lam theta0
  simp_rw [gradXFeasibility_def]
  fun_prop

end Papers.arxiv_2404_03395

end

end
