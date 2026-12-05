module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10378.MixedLaplacian
public import Papers.arxiv_2408_10378.SemilinearFTISS

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Sublinear Nemytskii Operator, Well-Posedness (`Proposition 1`), and Parabolic Control Flow

Formalizes the sublinear reaction nonlinearity, global mild solution existence (`Proposition 1`,
`\label{Prop.-well-posedness}`), dissipative uniqueness, and forward-complete `ControlFlow`
instantiation for the nonlinear parabolic PDE (`\eqref{sys}` / `\eqref{sys'}`) from Section 3 and
Section 3.1 of Sun, Zheng, and Zhu (`arXiv:2408.10378v1`) under standard Lean axioms:
$$w_t = w_{yy} - k |w|^{r - 1} w + f, \qquad w(0, t) = 0, \quad w_y(1, t) = 0,
  \quad w(\cdot, 0) = w_0,$$
for $k > 0$, $r \in (0, 1)$, $w_0 \in L^2(0, 1)$, and $f \in C(\mathbb{R}_{\ge 0}; L^2(0, 1))$.

## Main declarations

* `Papers.«arxiv-2408.10378».signedSublinearPow`, `Papers.«arxiv-2408.10378».sublinearNemytskii`:
  signed power $|s|^{r - 1} s$ and its Nemytskii map on `L2UnitInterval`, with $r$-Hölder bounds
  (`norm_sublinearNemytskii_sub_le`), non-Lipschitzness (`not_lipschitzWith_sublinearNemytskii`),
  monotonicity (`inner_sublinearNemytskii_sub_nonneg`), $L^{1 + r}$ pairing
  (`inner_sublinearNemytskii_self`), and Young growth bound (`norm_sublinearNemytskii_le`).
* `Papers.«arxiv-2408.10378».parabolicNonlinearity`,
  `Papers.«arxiv-2408.10378».exists_parabolicMildSolution_of_continuous`,
  `Papers.«arxiv-2408.10378».exists_parabolicMildSolution`: **Proposition 1**
  (`\label{Prop.-well-posedness}`).
* `Papers.«arxiv-2408.10378».parabolicMildSolution_unique`,
  `Papers.«arxiv-2408.10378».existsUnique_parabolicMildSolution`,
  `Papers.«arxiv-2408.10378».parabolicControlFlow`,
  `Papers.«arxiv-2408.10378».isMildFlow_parabolicControlFlow`: dissipative uniqueness and
  forward-complete `ControlFlow` realizing `IsMildFlow`.

## Source correspondence

Reference: `ftiss.tex`, Section 3 & Section 3.1 (lines 623–688,
1176–1183, 1412–1415): `\eqref{sys}`/`\eqref{sys'}` (`sublinearNemytskii`, `parabolicNonlinearity`),
**Proposition 1** (`\label{Prop.-well-posedness}`, `\eqref{struct-cond.}`,
`exists_parabolicMildSolution_of_continuous`, `parabolicControlFlow`), and `\eqref{t2}`
(`inner_sublinearNemytskii_self`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal BoundedContinuousFunction

namespace Papers.arxiv_2408_10378

/-! ### 1. Scalar Signed Sublinear Power `|s| ^ (r - 1) * s` -/

/-- Scalar signed sublinear power $|s|^{r - 1} s$ appearing in sublinear parabolic reactions. -/
def signedSublinearPow (r s : ℝ) : ℝ := |s| ^ (r - 1) * s
/-- Definitional expansion of `signedSublinearPow`. -/
theorem signedSublinearPow_def (r s : ℝ) : signedSublinearPow r s = |s| ^ (r - 1) * s := by rfl
/-- At `s = 0`, `signedSublinearPow r 0 = 0`. -/
@[simp] theorem signedSublinearPow_zero (r : ℝ) : signedSublinearPow r 0 = 0 := by
  simp [signedSublinearPow_def]
/-- Odd symmetry `signedSublinearPow r (-s) = -signedSublinearPow r s`. -/
@[simp] theorem signedSublinearPow_neg (r s : ℝ) :
    signedSublinearPow r (-s) = -signedSublinearPow r s := by simp [signedSublinearPow_def]
/-- For `0 < r` and `0 ≤ s`, `signedSublinearPow r s = s ^ r`. -/
theorem signedSublinearPow_of_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    signedSublinearPow r s = s ^ r := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [signedSublinearPow_zero, Real.zero_rpow hr.ne']
  · rw [signedSublinearPow_def, abs_of_pos hs_pos]
    conv_lhs => arg 2; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs_pos, sub_add_cancel]
/-- For `0 < r` and `s ≤ 0`, `signedSublinearPow r s = -((-s) ^ r)`. -/
theorem signedSublinearPow_of_nonpos {r s : ℝ} (hr : 0 < r) (hs : s ≤ 0) :
    signedSublinearPow r s = -((-s) ^ r) := by
  rw [← signedSublinearPow_of_nonneg hr (neg_nonneg.mpr hs), signedSublinearPow_neg, neg_neg]
/-- Magnitude identity `|signedSublinearPow r s| = |s| ^ r` for `0 < r`. -/
theorem abs_signedSublinearPow {r : ℝ} (hr : 0 < r) (s : ℝ) :
    |signedSublinearPow r s| = |s| ^ r := by
  rcases le_total 0 s with hs | hs
  · rw [signedSublinearPow_of_nonneg hr hs, abs_of_nonneg hs,
      abs_of_nonneg (Real.rpow_nonneg hs r)]
  · rw [signedSublinearPow_of_nonpos hr hs, abs_neg, abs_of_nonpos hs,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hs) r)]
/-- Pointwise dissipative pairing `signedSublinearPow r s * s = |s| ^ (1 + r)` for `0 < r`. -/
theorem signedSublinearPow_mul_self {r : ℝ} (hr : 0 < r) (s : ℝ) :
    signedSublinearPow r s * s = |s| ^ (1 + r) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [signedSublinearPow_zero, zero_mul, abs_zero, Real.zero_rpow (by positivity)]
  · have hsq : s * s = |s| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
    rw [signedSublinearPow_def, mul_assoc, hsq, ← Real.rpow_add (abs_pos.mpr hs)]; ring_nf
/-- Monotonicity of `s ↦ signedSublinearPow r s` for `0 < r`. -/
theorem monotone_signedSublinearPow {r : ℝ} (hr : 0 < r) : Monotone (signedSublinearPow r) := by
  intro a b hab; rcases le_total 0 a with ha | ha
  · rw [signedSublinearPow_of_nonneg hr ha, signedSublinearPow_of_nonneg hr (ha.trans hab)]
    exact Real.rpow_le_rpow ha hab hr.le
  · rcases le_total b 0 with hb | hb
    · rw [signedSublinearPow_of_nonpos hr ha, signedSublinearPow_of_nonpos hr hb, neg_le_neg_iff]
      exact Real.rpow_le_rpow (neg_nonneg.mpr hb) (neg_le_neg hab) hr.le
    · rw [signedSublinearPow_of_nonpos hr ha, signedSublinearPow_of_nonneg hr hb]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr ha) r)).trans (Real.rpow_nonneg hb r)
/-- Monotonicity product `0 ≤ (signedSublinearPow r a - signedSublinearPow r b) * (a - b)`. -/
theorem sub_signedSublinearPow_mul_sub_nonneg {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    0 ≤ (signedSublinearPow r a - signedSublinearPow r b) * (a - b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (monotone_signedSublinearPow hr hab)) (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (monotone_signedSublinearPow hr hba)) (sub_nonneg.mpr hba)
private theorem self_le_rpow_of_mem_Icc {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : t ≤ t ^ r := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [Real.zero_rpow hr.1.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hr.2.le
private theorem rpow_sub_le_sub_rpow {r a b : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : 0 ≤ b) (hba : b ≤ a) : a ^ r - b ^ r ≤ (a - b) ^ r := by
  rcases (hb.trans hba).eq_or_lt with ha0 | ha_pos
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb; subst ha0 hb0; simp [Real.zero_rpow hr.1.ne']
  · have h1 : (a - b) / a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hba) ha_pos.le, (div_le_one ha_pos).mpr (sub_le_self a hb)⟩
    have h2 : b / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hb ha_pos.le, (div_le_one ha_pos).mpr hba⟩
    have hsum : 1 ≤ ((a - b) / a) ^ r + (b / a) ^ r := by
      calc (1 : ℝ) = (a - b) / a + b / a := by field_simp [ha_pos.ne']; ring
        _ ≤ ((a - b) / a) ^ r + (b / a) ^ r :=
            add_le_add (self_le_rpow_of_mem_Icc hr h1) (self_le_rpow_of_mem_Icc hr h2)
    rw [Real.div_rpow (sub_nonneg.mpr hba) ha_pos.le, Real.div_rpow hb ha_pos.le, ← add_div] at hsum
    linarith [(le_div_iff₀ (Real.rpow_pos_of_pos ha_pos r)).mp hsum]
/-- Global $r$-Hölder inequality `|signedSublinearPow r a - signedSublinearPow r b| ≤ 2 * |a - b|^r`
for `r ∈ (0, 1)`. -/
theorem abs_signedSublinearPow_sub_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    |signedSublinearPow r a - signedSublinearPow r b| ≤ 2 * |a - b| ^ r := by
  have nonneg_case : ∀ x y : ℝ, y ≤ x →
      |signedSublinearPow r x - signedSublinearPow r y| ≤ 2 * |x - y| ^ r := by
    intro x y hyx; have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_signedSublinearPow hr.1 hyx)), abs_of_nonneg hxy_nn]
    rcases le_total 0 y with hy0 | hy0
    · rw [signedSublinearPow_of_nonneg hr.1 (hy0.trans hyx), signedSublinearPow_of_nonneg hr.1 hy0]
      linarith [rpow_sub_le_sub_rpow hr hy0 hyx, Real.rpow_nonneg hxy_nn r]
    · rcases le_total x 0 with hx0 | hx0
      · rw [signedSublinearPow_of_nonpos hr.1 hx0, signedSublinearPow_of_nonpos hr.1 hy0]
        have hstep := rpow_sub_le_sub_rpow hr (neg_nonneg.mpr hx0) (neg_le_neg hyx)
        rw [show -y - -x = x - y by ring] at hstep; linarith [Real.rpow_nonneg hxy_nn r]
      · rw [signedSublinearPow_of_nonneg hr.1 hx0, signedSublinearPow_of_nonpos hr.1 hy0,
          sub_neg_eq_add]
        linarith [Real.rpow_le_rpow hx0 (by linarith : x ≤ x - y) hr.1.le,
          Real.rpow_le_rpow (neg_nonneg.mpr hy0) (by linarith : -y ≤ x - y) hr.1.le]
  rcases le_total b a with hba | hab
  · exact nonneg_case a b hba
  · rw [abs_sub_comm, abs_sub_comm a b]; exact nonneg_case b a hab
/-- Continuity of `s ↦ signedSublinearPow r s` for `0 < r`. -/
theorem continuous_signedSublinearPow {r : ℝ} (hr : 0 < r) :
    Continuous (signedSublinearPow r) := by
  rw [continuous_iff_continuousAt]; intro s; rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, signedSublinearPow_zero, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ by rw [sub_zero, Real.norm_eq_abs, abs_signedSublinearPow hr x]) ?_
    simpa [Function.comp_def, Real.zero_rpow hr.ne'] using
      ((Real.continuous_rpow_const hr.le).comp continuous_abs).tendsto 0
  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hs))).mul continuousAt_id
private theorem rpow_le_add_one_sub {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    s ^ r ≤ s + (1 - r) := by
  have hw := Real.geom_mean_le_arith_mean2_weighted hr.1.le (sub_nonneg.mpr hr.2.le) hs
    zero_le_one (by ring)
  calc s ^ r ≤ r * s + (1 - r) := by simpa using hw
    _ ≤ 1 * s + (1 - r) := by gcongr; exact hr.2.le
    _ = s + (1 - r) := by ring

/-! ### 2. Sublinear Nemytskii Operator on `L2UnitInterval` -/

private abbrev μ01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
private theorem μ01_univ : μ01 univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
private theorem μ01_ne_zero : μ01 ≠ 0 := fun h0 ↦ by have h1 := μ01_univ; simp [h0] at h1
private instance instIsFiniteMeasureμ01 : IsFiniteMeasure μ01 :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Pointwise superposition `y ↦ signedSublinearPow r (w y)` belongs to $L^2(0, 1)$ for
`r ∈ (0, 1)`. -/
theorem memLp_signedSublinearPow {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    MemLp (fun y ↦ signedSublinearPow r (w y)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have haesm : AEStronglyMeasurable (fun y ↦ signedSublinearPow r (w y)) μ01 :=
    (continuous_signedSublinearPow hr.1).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
  refine ((Lp.memLp w).norm.add (memLp_const (1 : ℝ))).mono' haesm (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_signedSublinearPow hr.1, Real.norm_eq_abs]
  linarith [rpow_le_add_one_sub hr (abs_nonneg (w y)), hr.1]

/-- Sublinear Nemytskii superposition operator $w \mapsto |w|^{r - 1} w$ on `L2UnitInterval` for
`r ∈ (0, 1)`, extended by `0` outside `(0, 1)`. -/
def sublinearNemytskii (r : ℝ) (w : L2UnitInterval) : L2UnitInterval := by
  classical
  exact if hr : r ∈ Ioo (0 : ℝ) 1 then
    (memLp_signedSublinearPow hr w).toLp (fun y ↦ signedSublinearPow r (w y))
  else 0
/-- Representation of `sublinearNemytskii r w` as `MemLp.toLp` for `r ∈ (0, 1)`. -/
theorem sublinearNemytskii_eq_toLp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    sublinearNemytskii r w =
      (memLp_signedSublinearPow hr w).toLp (fun y ↦ signedSublinearPow r (w y)) := by
  classical dsimp only [sublinearNemytskii]; simp only [hr, ↓reduceDIte]
/-- Almost-everywhere evaluation of `sublinearNemytskii r w` on `(0, 1)` for `r ∈ (0, 1)`. -/
theorem sublinearNemytskii_coeFn {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    (sublinearNemytskii r w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y ↦ signedSublinearPow r (w y) := by
  rw [sublinearNemytskii_eq_toLp hr w]; exact (memLp_signedSublinearPow hr w).coeFn_toLp
/-- Outside `Ioo 0 1`, `sublinearNemytskii r` evaluates to `0`. -/
theorem sublinearNemytskii_of_notMem {r : ℝ} (hr : r ∉ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    sublinearNemytskii r w = 0 := by
  classical dsimp only [sublinearNemytskii]; simp only [hr, ↓reduceDIte]
/-- At `w = 0`, `sublinearNemytskii r 0 = 0`. -/
@[simp] theorem sublinearNemytskii_zero (r : ℝ) : sublinearNemytskii r 0 = 0 := by
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · apply Lp.ext
    filter_upwards [sublinearNemytskii_coeFn hr 0, Lp.coeFn_zero ℝ 2 μ01] with y hy h0
    rw [hy, h0, Pi.zero_apply, signedSublinearPow_zero]
  · exact sublinearNemytskii_of_notMem hr 0
/-- Odd symmetry `sublinearNemytskii r (-w) = -sublinearNemytskii r w`. -/
@[simp] theorem sublinearNemytskii_neg (r : ℝ) (w : L2UnitInterval) :
    sublinearNemytskii r (-w) = -sublinearNemytskii r w := by
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · apply Lp.ext
    filter_upwards [sublinearNemytskii_coeFn hr (-w), Lp.coeFn_neg w,
      Lp.coeFn_neg (sublinearNemytskii r w), sublinearNemytskii_coeFn hr w] with y h1 h2 h3 h4
    rw [h1, h2, Pi.neg_apply, signedSublinearPow_neg, h3, Pi.neg_apply, h4]
  · rw [sublinearNemytskii_of_notMem hr (-w), sublinearNemytskii_of_notMem hr w, neg_zero]

private theorem norm_l2_le_mul_norm_rpow_of_ae_le {r C : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C)
    (g z : L2UnitInterval) (h : ∀ᵐ y ∂μ01, |g y| ≤ C * |z y| ^ r) :
    ‖g‖ ≤ C * ‖z‖ ^ r := by
  have hr_nn : 0 ≤ r := hr.1.le
  have hpq : (2 : ℝ≥0∞) * ENNReal.ofReal r ≤ 2 := by
    calc (2 : ℝ≥0∞) * ENNReal.ofReal r ≤ 2 * 1 := by gcongr; exact ENNReal.ofReal_le_one.mpr hr.2.le
      _ = 2 := mul_one 2
  have hcomp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    (Lp.aestronglyMeasurable z)
  rw [μ01_univ, ENNReal.one_rpow, mul_one] at hcomp
  have hmono : eLpNorm g 2 μ01 ≤ eLpNorm (C • fun y ↦ ‖z y‖ ^ r) 2 μ01 :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable g) (h.mono fun y hy ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        using hy)
  have heLp_le : eLpNorm g 2 μ01 ≤ ENNReal.ofReal C * (eLpNorm z 2 μ01) ^ r := by
    calc eLpNorm g 2 μ01
        ≤ ‖C‖ₑ * eLpNorm (fun y ↦ ‖z y‖ ^ r) 2 μ01 := hmono.trans_eq (eLpNorm_const_smul _ _ _ _)
      _ = ENNReal.ofReal C * (eLpNorm z (2 * ENNReal.ofReal r) μ01) ^ r := by
          rw [Real.eNorm_eq_ofReal hC, eLpNorm_norm_rpow z (Lp.aestronglyMeasurable z) hr.1]
      _ ≤ ENNReal.ofReal C * (eLpNorm z 2 μ01) ^ r := by gcongr
  have hrhs_ne_top : ENNReal.ofReal C * (eLpNorm z 2 μ01) ^ r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr_nn (Lp.eLpNorm_lt_top z).ne)
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm g 2 μ01).toReal
      ≤ (ENNReal.ofReal C * (eLpNorm z 2 μ01) ^ r).toReal := ENNReal.toReal_mono hrhs_ne_top heLp_le
    _ = C * (eLpNorm z 2 μ01).toReal ^ r := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_rpow]
/-- Global $r$-Hölder continuity of `sublinearNemytskii r` on `L2UnitInterval` for `r ∈ (0, 1)`. -/
theorem norm_sublinearNemytskii_sub_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u v : L2UnitInterval) :
    ‖sublinearNemytskii r u - sublinearNemytskii r v‖ ≤ 2 * ‖u - v‖ ^ r := by
  refine norm_l2_le_mul_norm_rpow_of_ae_le hr zero_le_two _ _ ?_
  filter_upwards [Lp.coeFn_sub (sublinearNemytskii r u) (sublinearNemytskii r v),
    sublinearNemytskii_coeFn hr u, sublinearNemytskii_coeFn hr v, Lp.coeFn_sub u v]
    with y hsub hu hv huv
  rw [hsub, Pi.sub_apply, hu, hv, huv, Pi.sub_apply]; exact abs_signedSublinearPow_sub_le hr _ _
/-- Continuity of `sublinearNemytskii r : L2UnitInterval → L2UnitInterval` for `r ∈ (0, 1)`. -/
theorem continuous_sublinearNemytskii {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (sublinearNemytskii r) := by
  rw [continuous_iff_continuousAt]; intro u; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ norm_sublinearNemytskii_sub_le hr v u) ?_
  have hnorm : Tendsto (fun v : L2UnitInterval ↦ ‖v - u‖) (𝓝 u) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have ht : Tendsto (fun v : L2UnitInterval ↦ 2 * ‖v - u‖ ^ r) (𝓝 u) (𝓝 (2 * (0 : ℝ) ^ r)) :=
    tendsto_const_nhds.mul ((Real.continuous_rpow_const hr.1.le).continuousAt.tendsto.comp hnorm)
  simpa only [Real.zero_rpow hr.1.ne', mul_zero] using ht
/-- Non-Lipschitzness of `sublinearNemytskii r` on `L2UnitInterval` for `r ∈ (0, 1)`. -/
theorem not_lipschitzWith_sublinearNemytskii {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (sublinearNemytskii r) := by
  rintro ⟨K, hLip⟩; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  let c : ℝ := 1 / ((K : ℝ) + 2); have hc_pos : 0 < c := by dsimp only [c]; positivity
  let a : ℝ := c ^ (1 / (1 - r)); have ha_pos : 0 < a := Real.rpow_pos_of_pos hc_pos _
  let w_a : L2UnitInterval := (memLp_const a).toLp (fun _ ↦ a)
  have hnorm_const : ∀ b : ℝ, 0 ≤ b →
      ‖((memLp_const b).toLp (fun _ ↦ b) : L2UnitInterval)‖ = b := fun b hb ↦ by
    rw [Lp.norm_toLp, eLpNorm_const b two_ne_zero μ01_ne_zero, μ01_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hb, ENNReal.toReal_ofReal hb]
  have hnw_eq : sublinearNemytskii r w_a = (memLp_const (a ^ r)).toLp (fun _ ↦ a ^ r) := by
    apply Lp.ext
    filter_upwards [sublinearNemytskii_coeFn hr w_a, (memLp_const a).coeFn_toLp,
      (memLp_const (a ^ r)).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, signedSublinearPow_of_nonneg hr.1 ha_pos.le]
  have hdist := hLip.dist_le_mul w_a 0
  rw [sublinearNemytskii_zero, dist_zero_right, dist_zero_right, hnw_eq,
    hnorm_const (a ^ r) (Real.rpow_nonneg ha_pos.le r), hnorm_const a ha_pos.le] at hdist
  have ha1r : a ^ (1 - r) = c := by
    dsimp only [a]; rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel h1r.ne', Real.rpow_one]
  have ha_eq : a = a ^ r * c := by
    calc a = a ^ (r + (1 - r)) := by rw [add_sub_cancel, Real.rpow_one]
      _ = a ^ r * a ^ (1 - r) := Real.rpow_add ha_pos r (1 - r)
      _ = a ^ r * c := by rw [ha1r]
  have hmul : a ^ r * 1 ≤ a ^ r * ((K : ℝ) * c) := by
    calc a ^ r * 1 = a ^ r := mul_one _
      _ ≤ (K : ℝ) * a := hdist
      _ = (K : ℝ) * (a ^ r * c) := congrArg ((K : ℝ) * ·) ha_eq
      _ = a ^ r * ((K : ℝ) * c) := by ring
  have h1le : 1 ≤ (K : ℝ) * c := le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos ha_pos r)
  have hKc_lt : (K : ℝ) * c < 1 := by
    dsimp only [c]; rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith [NNReal.coe_nonneg K])
  linarith
/-- Monotonicity `0 ≤ ⟪sublinearNemytskii r u - sublinearNemytskii r v, u - v⟫_ℝ`. -/
theorem inner_sublinearNemytskii_sub_nonneg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (u v : L2UnitInterval) : 0 ≤ ⟪sublinearNemytskii r u - sublinearNemytskii r v, u - v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub (sublinearNemytskii r u) (sublinearNemytskii r v),
    sublinearNemytskii_coeFn hr u, sublinearNemytskii_coeFn hr v, Lp.coeFn_sub u v]
    with y hsub hu hv huv
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hu, hv, huv, Pi.sub_apply, mul_comm]
  exact sub_signedSublinearPow_mul_sub_nonneg hr.1 (u y) (v y)
/-- Unconditional $L^1(0, 1)$ integrability of `y ↦ |w y| ^ (1 + r)` for `r ∈ (0, 1)`. -/
theorem integrableOn_abs_rpow_one_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    IntegrableOn (fun y ↦ |w y| ^ (1 + r)) (Ioo (0 : ℝ) 1) volume := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (sublinearNemytskii r w) w).congr ?_
  filter_upwards [sublinearNemytskii_coeFn hr w] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy, mul_comm, signedSublinearPow_mul_self hr.1]
/-- $L^{1 + r}$ pairing `⟪sublinearNemytskii r w, w⟫_ℝ = ∫ |w y|^(1 + r)` on `(0, 1)`. -/
theorem inner_sublinearNemytskii_self {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    ⟪sublinearNemytskii r w, w⟫_ℝ = ∫ y in Ioo (0 : ℝ) 1, |w y| ^ (1 + r) := by
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [sublinearNemytskii_coeFn hr w] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy, mul_comm, signedSublinearPow_mul_self hr.1]
/-- Sublinear $L^2$ norm bound `‖sublinearNemytskii r w‖ ≤ ‖w‖ ^ r` for `r ∈ (0, 1)`. -/
theorem norm_sublinearNemytskii_le_rpow {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    ‖sublinearNemytskii r w‖ ≤ ‖w‖ ^ r := by
  simpa only [one_mul] using norm_l2_le_mul_norm_rpow_of_ae_le hr zero_le_one
    (sublinearNemytskii r w) w (by
      filter_upwards [sublinearNemytskii_coeFn hr w] with y hy
      rw [hy, abs_signedSublinearPow hr.1, one_mul])
/-- Young linear-growth bound `‖sublinearNemytskii r w‖ ≤ ‖w‖ + (1 - r)` for `r ∈ (0, 1)`. -/
theorem norm_sublinearNemytskii_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (w : L2UnitInterval) :
    ‖sublinearNemytskii r w‖ ≤ ‖w‖ + (1 - r) :=
  (norm_sublinearNemytskii_le_rpow hr w).trans (rpow_le_add_one_sub hr (norm_nonneg w))

/-! ### 3. Parabolic Nonlinearity, Well-Posedness, Uniqueness, and `parabolicControlFlow` -/

/-- Parabolic reaction nonlinearity $\Xi(t, w, v) = -k |w|^{r - 1} w + v$ on `L2UnitInterval`. -/
def parabolicNonlinearity (k r : ℝ) (_ : ℝ) (w v : L2UnitInterval) : L2UnitInterval :=
  -(k • sublinearNemytskii r w) + v
/-- Definitional expansion of `parabolicNonlinearity`. -/
theorem parabolicNonlinearity_def (k r : ℝ) :
    parabolicNonlinearity k r = fun _ w v ↦ -(k • sublinearNemytskii r w) + v := by rfl
/-- Pointwise evaluation of `parabolicNonlinearity`. -/
@[simp, grind =] theorem parabolicNonlinearity_apply (k r t : ℝ) (w v : L2UnitInterval) :
    parabolicNonlinearity k r t w v = -(k • sublinearNemytskii r w) + v := by rfl
/-- Joint continuity of `(t, w, v) ↦ parabolicNonlinearity k r t w v` for `r ∈ (0, 1)`. -/
theorem continuous_parabolicNonlinearity (k : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun p : ℝ × L2UnitInterval × L2UnitInterval ↦
      parabolicNonlinearity k r p.1 p.2.1 p.2.2) := by
  simp only [parabolicNonlinearity_apply]
  have hw : Continuous (fun p : ℝ × L2UnitInterval × L2UnitInterval ↦ sublinearNemytskii r p.2.1) :=
    (continuous_sublinearNemytskii hr).comp (continuous_fst.comp continuous_snd)
  exact (((continuous_const : Continuous fun _ ↦ k).smul hw).neg).add
    (continuous_snd.comp continuous_snd)
private theorem continuousOn_parabolicNonlinearity_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    (k : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : α → ℝ) {w v : α → L2UnitInterval}
    (hw : ContinuousOn w s) (hv : ContinuousOn v s) :
    ContinuousOn (fun a ↦ parabolicNonlinearity k r (t a) (w a) (v a)) s := by
  simp only [parabolicNonlinearity_apply]
  have hnw : ContinuousOn (fun a ↦ sublinearNemytskii r (w a)) s :=
    (continuous_sublinearNemytskii hr).comp_continuousOn hw
  exact (((continuousOn_const : ContinuousOn (fun _ ↦ k) s).smul hnw).neg).add hv
/-- Linear-growth bound `‖parabolicNonlinearity k r t w v‖ ≤ k * ‖w‖ + k * (1 - r) + ‖v‖`. -/
theorem norm_parabolicNonlinearity_le {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) (w v : L2UnitInterval) :
    ‖parabolicNonlinearity k r t w v‖ ≤ k * ‖w‖ + k * (1 - r) + ‖v‖ := by
  rw [parabolicNonlinearity_apply]
  calc ‖-(k • sublinearNemytskii r w) + v‖
      ≤ ‖-(k • sublinearNemytskii r w)‖ + ‖v‖ := norm_add_le _ _
    _ = k * ‖sublinearNemytskii r w‖ + ‖v‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    _ ≤ k * (‖w‖ + (1 - r)) + ‖v‖ := by gcongr; exact norm_sublinearNemytskii_le hr w
    _ = k * ‖w‖ + k * (1 - r) + ‖v‖ := by ring
/-- Linear-growth bound for `parabolicNonlinearity k r` along `f : ℝ≥0 →ᵇ L2UnitInterval`. -/
theorem norm_parabolicNonlinearity_bcf_le {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) (w : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    ‖parabolicNonlinearity k r t w (f t.toNNReal)‖ ≤ k * ‖w‖ + k * (1 - r) + ‖f‖ := by
  linarith [norm_parabolicNonlinearity_le hk hr t w (f t.toNNReal), f.norm_coe_le_norm t.toNNReal]
/-- **Global parabolic mild existence**: global mild solution existence for continuous
disturbances `f : ℝ≥0 → L2UnitInterval`, `k > 0`, and `r ∈ (0, 1)`. -/
theorem exists_parabolicMildSolution_of_continuous {k r : ℝ} (hk : 0 < k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (w₀ : L2UnitInterval) {f : ℝ≥0 → L2UnitInterval} (hf : Continuous f) :
    ∃ w : ℝ → L2UnitInterval, IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ w := by
  have hG_cont : ContinuousOn (fun p : ℝ × L2UnitInterval ↦
      parabolicNonlinearity k r p.1 p.2 (f p.1.toNNReal)) (Ici 0 ×ˢ univ) :=
    continuousOn_parabolicNonlinearity_comp k hr Prod.fst continuous_snd.continuousOn
      ((hf.comp continuous_real_toNNReal).comp continuous_fst).continuousOn
  refine exists_semilinearMildSolution_of_isImmediatelyCompact mixedLaplacianSemigroup
    mixedLaplacianSemigroup_isImmediatelyCompact hG_cont (fun T _ ↦ ?_) w₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.comp continuous_real_toNNReal).continuousOn (s := Icc (0 : ℝ) T)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  refine ⟨k * (1 - r) + max C 0, k, by positivity, hk.le, fun t ht u ↦ ?_⟩
  have hft : ‖f t.toNNReal‖ ≤ max C 0 := (hC t ht).trans (le_max_left C 0)
  linarith [norm_parabolicNonlinearity_le hk hr t u (f t.toNNReal)]
/-- Global parabolic mild solution existence for `f : ℝ≥0 →ᵇ L2UnitInterval`. -/
theorem exists_parabolicMildSolution {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    ∃ w : ℝ → L2UnitInterval, IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ w :=
  exists_parabolicMildSolution_of_continuous hk hr w₀ f.continuous
private theorem linearPMap_apply_eq_of_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {A B : E →ₗ.[ℝ] F} (h : A = B) {y : E}
    (hyA : y ∈ A.domain) (hyB : y ∈ B.domain) : A ⟨y, hyA⟩ = B ⟨y, hyB⟩ := by subst h; rfl

/-- Causal dissipative stability on `[0, T]`: if `f₁` and `f₂` agree on `[0, T]`, then
`‖w₁ t - w₂ t‖ ≤ ‖w₀₁ - w₀₂‖` for all `t ∈ [0, T]`. -/
theorem norm_parabolicMildSolution_sub_le_of_eqOn {k r : ℝ} (hk : 0 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1)
    {w₀₁ w₀₂ : L2UnitInterval} {f₁ f₂ : ℝ≥0 → L2UnitInterval} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) {w₁ w₂ : ℝ → L2UnitInterval}
    (hw₁ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f₁ s.toNNReal)) w₀₁ w₁)
    (hw₂ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f₂ s.toNNReal)) w₀₂ w₂)
    {T : ℝ} (hf_eq : ∀ s ∈ Icc 0 T, f₁ s.toNNReal = f₂ s.toNNReal) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w₁ t - w₂ t‖ ≤ ‖w₀₁ - w₀₂‖ := by
  let S := mixedLaplacianSemigroup; have hb := mixedLaplacianSemigroup_hasGrowthBound
  let g₁ : ℝ → L2UnitInterval := fun s ↦ parabolicNonlinearity k r s (w₁ s) (f₁ s.toNNReal)
  let g₂ : ℝ → L2UnitInterval := fun s ↦ parabolicNonlinearity k r s (w₂ s) (f₂ s.toNNReal)
  have hg₁ : ContinuousOn g₁ (Ici 0) := continuousOn_parabolicNonlinearity_comp k hr id
    hw₁.continuousOn (hf₁.comp continuous_real_toNNReal).continuousOn
  have hg₂ : ContinuousOn g₂ (Ici 0) := continuousOn_parabolicNonlinearity_comp k hr id
    hw₂.continuousOn (hf₂.comp continuous_real_toNNReal).continuousOn
  let g : ℝ → L2UnitInterval := g₁ - g₂; let z : ℝ → L2UnitInterval := w₁ - w₂
  let z₀ : L2UnitInterval := w₀₁ - w₀₂
  have hg : ContinuousOn g (Ici 0) := hg₁.sub hg₂
  have hz : ContinuousOn z (Ici 0) := hw₁.continuousOn.sub hw₂.continuousOn
  have hmild : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator g z₀ z :=
    (hw₁.isInhomogeneousMildSolution hg₁).sub (hw₂.isInhomogeneousMildSolution hg₂)
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hw₁.apply_zero, hw₂.apply_zero]
  · let μ_n : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hμ_gt : ∀ n : ℕ, (0 : ℝ) < μ_n n := fun n ↦ by dsimp only [μ_n]; positivity
    have hμ_tend : Tendsto μ_n atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    let R_n : ℕ → L2UnitInterval →L[ℝ] L2UnitInterval :=
      fun n ↦ μ_n n • S.resolvent hb (μ_n n) (hμ_gt n)
    have hR_tend : ∀ y : L2UnitInterval, Tendsto (fun n ↦ R_n n y) atTop (𝓝 y) := fun y ↦ by
      refine ((TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
        S hb y).comp hμ_tend).congr fun n ↦ ?_
      dsimp only [R_n, Function.comp_def]; rw [smul_apply, S.resolventFun_of_lt hb (hμ_gt n)]
    have hR_norm : ∀ n : ℕ, ‖R_n n‖ ≤ 1 := fun n ↦ by
      dsimp only [R_n]; rw [norm_smul, Real.norm_of_nonneg (hμ_gt n).le]
      have hres := S.resolvent_norm_le hb (μ_n n) (hμ_gt n); rw [sub_zero] at hres
      exact (mul_le_mul_of_nonneg_left hres (hμ_gt n).le).trans_eq
        (mul_one_div_cancel (hμ_gt n).ne')
    have hR_dom : ∀ (n : ℕ) (y : L2UnitInterval), R_n n y ∈ S.domain := fun n y ↦
      S.domain.smul_mem (μ_n n) (S.resolvent_mem_domain hb (μ_n n) (hμ_gt n) y)
    let rhs_n : ℕ → ℝ → ℝ := fun n s ↦ 2 * ⟪R_n n (g s), R_n n (z s)⟫_ℝ
    have hrhs_cont : ∀ n : ℕ, ContinuousOn (rhs_n n) (Icc 0 t) := fun n ↦
      continuousOn_const.mul ((((R_n n).continuous.comp_continuousOn
        (hg.mono Icc_subset_Ici_self))).inner
        ((R_n n).continuous.comp_continuousOn (hz.mono Icc_subset_Ici_self)))
    have hstep : ∀ n : ℕ, ‖R_n n (z t)‖ ^ 2 - ‖R_n n z₀‖ ^ 2 ≤ ∫ s in Ioc 0 t, rhs_n n s :=
      fun n ↦ by
        have hquad := quadratic_sub_eq_intervalIntegral_yosida S hb (hμ_gt n)
          (isPositiveOperator_id (X := L2UnitInterval)) hg hmild t ht_pos.le
        simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hquad
        rw [hquad, intervalIntegral.integral_of_le ht_pos.le]
        let B := LinearPMap.yosidaApproximation S.generator (μ_n n)
        have hA_R : ∀ y : L2UnitInterval,
            S.generator ⟨R_n n y, S.generator_domain.symm ▸ hR_dom n y⟩ = B y := fun y ↦ by
          have hμ_res : μ_n n ∈ LinearPMap.resolventSet S.generator :=
            S.mem_resolventSet_generator hb (hμ_gt n)
          have hres_eq := (S.generator_resolvent_eq hb (hμ_gt n)).symm
          have hdom_eq : (⟨R_n n y, S.generator_domain.symm ▸ hR_dom n y⟩ : S.generator.domain) =
              μ_n n • ⟨LinearPMap.resolvent S.generator (μ_n n) y,
                LinearPMap.resolvent_mem_domain hμ_res y⟩ := Subtype.ext (by simp [R_n, hres_eq])
          rw [hdom_eq, S.generator.map_smul]
          exact (LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent hμ_res y).symm
        let lhs_fn : ℝ → ℝ := fun s ↦
          2 * ⟪S.generator ⟨R_n n (z s), S.generator_domain.symm ▸ hR_dom n (z s)⟩,
            R_n n (z s)⟫_ℝ + 2 * ⟪R_n n (g s), R_n n (z s)⟫_ℝ
        have hlhs_cont : ContinuousOn lhs_fn (Icc 0 t) := by
          have hz_c : ContinuousOn z (Icc 0 t) := hz.mono Icc_subset_Ici_self
          have heq : EqOn lhs_fn (fun s ↦ 2 * ⟪B (z s), R_n n (z s)⟫_ℝ + rhs_n n s) (Icc 0 t) :=
            fun s _ ↦ by dsimp only [lhs_fn, rhs_n]; rw [hA_R (z s)]
          exact ((continuousOn_const.mul ((B.continuous.comp_continuousOn hz_c).inner
            ((R_n n).continuous.comp_continuousOn hz_c))).add (hrhs_cont n)).congr heq
        refine setIntegral_mono_on (hlhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((hrhs_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc fun s _ ↦ ?_
        have hyA : R_n n (z s) ∈ S.generator.domain := S.generator_domain.symm ▸ hR_dom n (z s)
        have hyB : R_n n (z s) ∈ mixedLaplacian.domain := mixedLaplacianSemigroup_generator ▸ hyA
        have hgen_eq := linearPMap_apply_eq_of_eq mixedLaplacianSemigroup_generator hyA hyB
        have hnonpos := inner_mixedLaplacian_self_nonpos ⟨R_n n (z s), hyB⟩
        dsimp only [lhs_fn, rhs_n]; rw [hgen_eq]; linarith
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.mono Icc_subset_Ici_self) (s := Icc 0 t)
    obtain ⟨M_z, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hz.mono Icc_subset_Ici_self) (s := Icc 0 t)
    let C_dom : ℝ := 2 * max M_g 0 * max M_z 0
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable (rhs_n n) (volume.restrict (Ioc 0 t)) := fun n ↦
      ((hrhs_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have h_dom : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖rhs_n n s‖ ≤ C_dom := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsIcc : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
      have hgn : ‖R_n n (g s)‖ ≤ max M_g 0 :=
        ((R_n n).le_opNorm (g s)).trans ((mul_le_of_le_one_left (norm_nonneg _) (hR_norm n)).trans
          ((hMg s hsIcc).trans (le_max_left _ _)))
      have hzn : ‖R_n n (z s)‖ ≤ max M_z 0 :=
        ((R_n n).le_opNorm (z s)).trans ((mul_le_of_le_one_left (norm_nonneg _) (hR_norm n)).trans
          ((hMz s hsIcc).trans (le_max_left _ _)))
      dsimp only [rhs_n, C_dom]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      calc 2 * |⟪R_n n (g s), R_n n (z s)⟫_ℝ|
          ≤ 2 * (‖R_n n (g s)‖ * ‖R_n n (z s)‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * (max M_g 0 * max M_z 0) := by gcongr
        _ = 2 * max M_g 0 * max M_z 0 := by ring
    have h_tend_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        Tendsto (fun n ↦ rhs_n n s) atTop (𝓝 (2 * ⟪g s, z s⟫_ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      exact tendsto_const_nhds.mul ((hR_tend (g s)).inner (hR_tend (z s)))
    have hRHS_tend : Tendsto (fun n ↦ ∫ s in Ioc 0 t, rhs_n n s) atTop
        (𝓝 (∫ s in Ioc 0 t, 2 * ⟪g s, z s⟫_ℝ)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_dom) (.of_forall h_meas)
        (.of_forall h_dom) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_tend_ae
    have hLHS_tend : Tendsto (fun n ↦ ‖R_n n (z t)‖ ^ 2 - ‖R_n n z₀‖ ^ 2) atTop
        (𝓝 (‖z t‖ ^ 2 - ‖z₀‖ ^ 2)) :=
      (((hR_tend (z t)).norm).pow 2).sub (((hR_tend z₀).norm).pow 2)
    have hlim_le : ‖z t‖ ^ 2 - ‖z₀‖ ^ 2 ≤ ∫ s in Ioc 0 t, 2 * ⟪g s, z s⟫_ℝ :=
      le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (.of_forall hstep)
    have hint_nonpos : ∫ s in Ioc 0 t, 2 * ⟪g s, z s⟫_ℝ ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hgs : g s = -(k • (sublinearNemytskii r (w₁ s) - sublinearNemytskii r (w₂ s))) := by
        dsimp only [g, g₁, g₂, Pi.sub_apply]
        rw [parabolicNonlinearity_apply, parabolicNonlinearity_apply, hf_eq s hsT, smul_sub]; abel
      dsimp only [z, Pi.sub_apply]
      rw [hgs, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      nlinarith [inner_sublinearNemytskii_sub_nonneg hr (w₁ s) (w₂ s)]
    have hsq_le : ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
/-- Causal uniqueness on `[0, T]` when `w₀₁ = w₀₂` and disturbances agree on `[0, T]`. -/
theorem parabolicMildSolution_eq_on_of_eqOn {k r : ℝ} (hk : 0 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1)
    {w₀ : L2UnitInterval} {f₁ f₂ : ℝ≥0 → L2UnitInterval} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) {w₁ w₂ : ℝ → L2UnitInterval}
    (hw₁ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f₁ s.toNNReal)) w₀ w₁)
    (hw₂ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f₂ s.toNNReal)) w₀ w₂)
    {T : ℝ} (hf_eq : ∀ s ∈ Icc 0 T, f₁ s.toNNReal = f₂ s.toNNReal) : EqOn w₁ w₂ (Icc 0 T) :=
  fun t ht ↦ by
    have hle := norm_parabolicMildSolution_sub_le_of_eqOn hk hr hf₁ hf₂ hw₁ hw₂ hf_eq ht
    rw [sub_self, norm_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
/-- Global forward uniqueness of parabolic mild solutions on `[0, ∞)`. -/
theorem parabolicMildSolution_unique {k r : ℝ} (hk : 0 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1)
    {w₀ : L2UnitInterval} {f : ℝ≥0 → L2UnitInterval} (hf : Continuous f)
    {w₁ w₂ : ℝ → L2UnitInterval}
    (hw₁ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ w₁)
    (hw₂ : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ w₂) : EqOn w₁ w₂ (Ici 0) :=
  fun _ (ht : 0 ≤ _) ↦
    parabolicMildSolution_eq_on_of_eqOn hk hr hf hf hw₁ hw₂ (fun _ _ ↦ rfl) ⟨ht, le_rfl⟩
/-- Existence and uniqueness of `w : ℝ≥0 → L2UnitInterval` for continuous `f`. -/
theorem existsUnique_parabolicMildSolution_of_continuous {k r : ℝ} (hk : 0 < k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (w₀ : L2UnitInterval) {f : ℝ≥0 → L2UnitInterval} (hf : Continuous f) :
    ∃! w : ℝ≥0 → L2UnitInterval, IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ (fun t ↦ w t.toNNReal) := by
  obtain ⟨w_raw, hw_raw⟩ := exists_parabolicMildSolution_of_continuous hk hr w₀ hf
  let w : ℝ≥0 → L2UnitInterval := fun τ ↦ w_raw τ
  have hw_eq : EqOn (fun t : ℝ ↦ w t.toNNReal) w_raw (Ici 0) :=
    fun t (ht : 0 ≤ t) ↦ congrArg w_raw (Real.coe_toNNReal t ht)
  have hw_mild : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ (fun t ↦ w t.toNNReal) :=
    hw_raw.congr (fun _ _ _ ↦ rfl) hw_eq.symm
  refine ⟨w, hw_mild, fun w' hw' ↦ funext fun τ ↦ ?_⟩
  have heq := parabolicMildSolution_unique hk.le hr hf hw' hw_mild (NNReal.coe_nonneg τ)
  simpa only [Real.toNNReal_coe] using heq
/-- Existence and uniqueness of `w : ℝ≥0 → L2UnitInterval` for `f : ℝ≥0 →ᵇ L2UnitInterval`. -/
theorem existsUnique_parabolicMildSolution {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    ∃! w : ℝ≥0 → L2UnitInterval, IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀ (fun t ↦ w t.toNNReal) :=
  existsUnique_parabolicMildSolution_of_continuous hk hr w₀ f.continuous
private def parabolicTraj {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) : ℝ≥0 → L2UnitInterval :=
  (existsUnique_parabolicMildSolution hk hr w₀ f).choose
private theorem parabolicTraj_mild {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u (f s.toNNReal)) w₀
      (fun t ↦ parabolicTraj hk hr w₀ f t.toNNReal) :=
  (existsUnique_parabolicMildSolution hk hr w₀ f).choose_spec.1
private theorem continuous_parabolicTraj {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    Continuous (parabolicTraj hk hr w₀ f) :=
  ((parabolicTraj_mild hk hr w₀ f).continuousOn.comp_continuous NNReal.continuous_coe
    fun τ ↦ NNReal.coe_nonneg τ).congr fun _ ↦
      congrArg (parabolicTraj hk hr w₀ f) Real.toNNReal_coe
/-- Forward-complete `ControlFlow` on `L2UnitInterval` for the sublinear parabolic PDE. -/
def parabolicControlFlow (k r : ℝ) (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ControlFlow L2UnitInterval L2UnitInterval (ℝ≥0 →ᵇ L2UnitInterval) where
  phi t w₀ f := parabolicTraj hk hr w₀ f t
  phi_zero w₀ f := by simpa using (parabolicTraj_mild hk hr w₀ f).apply_zero
  causality {t w₀ f₁ f₂} h := by
    have heq := parabolicMildSolution_eq_on_of_eqOn hk.le hr f₁.continuous f₂.continuous
      (parabolicTraj_mild hk hr w₀ f₁) (parabolicTraj_mild hk hr w₀ f₂) (T := (t : ℝ))
      (fun s hs ↦ h s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) ⟨NNReal.coe_nonneg t, le_rfl⟩
    simpa only [Real.toNNReal_coe] using heq
  continuous_phi w₀ f := continuous_parabolicTraj hk hr w₀ f
  cocycle t h w₀ f := by
    have hw := parabolicTraj_mild hk hr w₀ f
    let g : ℝ → L2UnitInterval :=
      fun s ↦ parabolicNonlinearity k r s (parabolicTraj hk hr w₀ f s.toNNReal) (f s.toNNReal)
    have hg : ContinuousOn g (Ici 0) := continuousOn_parabolicNonlinearity_comp k hr id
      hw.continuousOn (f.continuous.comp continuous_real_toNNReal).continuousOn
    have hw_duhamel : ∀ s : ℝ, 0 ≤ s →
        parabolicTraj hk hr w₀ f s.toNNReal = mixedLaplacianSemigroup.duhamel g w₀ s :=
      fun s hs ↦ (hw.isInhomogeneousMildSolution hg).eq_duhamel hs
    let w_shift : ℝ → L2UnitInterval := fun s ↦ parabolicTraj hk hr w₀ f (t + s.toNNReal)
    have hw_shift_cont : ContinuousOn w_shift (Ici 0) :=
      ((continuous_parabolicTraj hk hr w₀ f).comp
        (continuous_const.add continuous_real_toNNReal)).continuousOn
    have hg_shift_cont : ContinuousOn
        (fun s ↦ parabolicNonlinearity k r s (w_shift s) (shiftInput t f s.toNNReal)) (Ici 0) :=
      continuousOn_parabolicNonlinearity_comp k hr id hw_shift_cont
        ((shiftInput t f).continuous.comp continuous_real_toNNReal).continuousOn
    have hw_shift_mild : IsSemilinearMildSolution mixedLaplacianSemigroup
        (fun s u ↦ parabolicNonlinearity k r s u (shiftInput t f s.toNNReal))
        (parabolicTraj hk hr w₀ f t) w_shift := by
      refine isSemilinearMildSolution_of_continuousOn hw_shift_cont hg_shift_cont fun s hs ↦ ?_
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      have hadd_nn : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
        rw [Real.toNNReal_add ht_nn hs, Real.toNNReal_coe]
      have hdu := mixedLaplacianSemigroup.duhamel_add_right hg w₀ ht_nn hs
      rw [← hw_duhamel ((t : ℝ) + s) (add_nonneg ht_nn hs), ← hw_duhamel (t : ℝ) ht_nn,
        Real.toNNReal_coe, hadd_nn] at hdu
      dsimp only [w_shift]
      rw [hdu, mixedLaplacianSemigroup.duhamel_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ_add : ((t : ℝ) + τ).toNNReal = t + τ.toNNReal := by
        rw [Real.toNNReal_add ht_nn hτ.1.le, Real.toNNReal_coe]
      simp only [g, parabolicNonlinearity_apply, hτ_add, shiftInput_apply,
        add_comm τ.toNNReal t]
    have hm_lhs := parabolicTraj_mild hk hr (parabolicTraj hk hr w₀ f t) (shiftInput t f)
    have heq := parabolicMildSolution_unique hk.le hr (shiftInput t f).continuous
      hm_lhs hw_shift_mild (NNReal.coe_nonneg h)
    simpa only [w_shift, Real.toNNReal_coe] using heq
/-- Characterization of `(parabolicControlFlow k r hk hr).phi` via unique mild solutions. -/
theorem parabolicControlFlow_phi_eq {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (t : ℝ≥0) (w₀ : L2UnitInterval) (f : ℝ≥0 →ᵇ L2UnitInterval) :
    (parabolicControlFlow k r hk hr).phi t w₀ f =
      (existsUnique_parabolicMildSolution hk hr w₀ f).choose t := by rfl
/-- `parabolicControlFlow k r hk hr` is a genuine mild flow of `(mixedLaplacianSemigroup,
parabolicNonlinearity k r)`. -/
theorem isMildFlow_parabolicControlFlow {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsMildFlow (parabolicControlFlow k r hk hr) mixedLaplacianSemigroup
      (parabolicNonlinearity k r) := by
  rw [isMildFlow_iff]; exact fun w₀ f ↦ parabolicTraj_mild hk hr w₀ f
/-- Equilibrium preservation: `(parabolicControlFlow k r hk hr).phi t 0 0 = 0`. -/
@[simp] theorem parabolicControlFlow_zero_zero {k r : ℝ} (hk : 0 < k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (t : ℝ≥0) : (parabolicControlFlow k r hk hr).phi t 0 0 = 0 := by
  have hm := (isMildFlow_iff.mp (isMildFlow_parabolicControlFlow hk hr)) 0 0
  have hzero : IsSemilinearMildSolution mixedLaplacianSemigroup
      (fun s u ↦ parabolicNonlinearity k r s u ((0 : ℝ≥0 →ᵇ L2UnitInterval) s.toNNReal))
      0 (fun _ ↦ 0) :=
    isSemilinearMildSolution_of_continuousOn continuousOn_const
      (continuousOn_parabolicNonlinearity_comp k hr id continuousOn_const continuousOn_const)
      fun s _ ↦ by simp
  have heq := parabolicMildSolution_unique hk.le hr (0 : ℝ≥0 →ᵇ L2UnitInterval).continuous
    hm hzero (NNReal.coe_nonneg t)
  simpa only [Real.toNNReal_coe] using heq

end Papers.arxiv_2408_10378
