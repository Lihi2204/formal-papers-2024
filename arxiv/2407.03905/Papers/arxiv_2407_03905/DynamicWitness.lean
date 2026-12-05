module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03905.Defs
public import Papers.arxiv_2407_03905.SizeDependent

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Non-Stationary Dynamic Clearance Witness

Constructs a non-stationary global heteroclinic solution for the aging-and-damage local aggregation
model (`\eqref{eq:vivo6}`, Section 2.3) of Georgia S. Brennan and Alain Goriely, *A network
aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale*
(`arXiv:2407.03905v1`), proved under standard Lean axioms.

The backward unstable manifold is constructed via a Banach fixed point on `C([0, 1], ℝ³)`, extended
globally forward in time by compact trapping via
`ODE.existsUnique_globalForward_of_compactTrapping`, and lifted to the full infinite size-resolved
sequence `pSeq k t` satisfying uniform exponential derivative domination.

## Main declarations

- `exists_dynamicClearanceSol_decreasing_witness`: global non-stationary dynamic-clearance witness
  with strictly decreasing `lam t i > mu i = 2` converging to `2` as `t → ∞`.
-/

public section

namespace Papers.arxiv_2407_03905

open Filter Topology MeasureTheory
open scoped NNReal

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1
private abbrev E3 : Type := ℝ × ℝ × ℝ
private abbrev CFun : Type := C(I01, E3)
private noncomputable def hetBall : Set CFun := Metric.closedBall (0 : CFun) (1 / 1000)

private noncomputable def uVal (f : CFun) (y : ℝ) : ℝ := (f (Set.projIcc 0 1 zero_le_one y)).1
private noncomputable def wVal (f : CFun) (y : ℝ) : ℝ := (f (Set.projIcc 0 1 zero_le_one y)).2.1
private noncomputable def hVal (f : CFun) (y : ℝ) : ℝ := (f (Set.projIcc 0 1 zero_le_one y)).2.2
private noncomputable def mTil (f : CFun) (y : ℝ) : ℝ := 4 * (1 / 1000 + uVal f y) - 2 * wVal f y

private lemma continuous_uVal (f : CFun) : Continuous (uVal f) :=
  continuous_fst.comp (f.continuous.comp continuous_projIcc)

private lemma continuous_wVal (f : CFun) : Continuous (wVal f) :=
  continuous_fst.comp (continuous_snd.comp (f.continuous.comp continuous_projIcc))

private lemma continuous_hVal (f : CFun) : Continuous (hVal f) :=
  continuous_snd.comp (continuous_snd.comp (f.continuous.comp continuous_projIcc))

private lemma continuous_mTil (f : CFun) : Continuous (mTil f) :=
  ((continuous_const.add (continuous_uVal f)).const_mul 4).sub ((continuous_wVal f).const_mul 2)

private lemma vals_bound_of_mem {f : CFun} (hf : f ∈ hetBall) (y : ℝ) :
    |uVal f y| ≤ 1 / 1000 ∧ |wVal f y| ≤ 1 / 1000 ∧ |hVal f y| ≤ 1 / 1000 ∧
      |mTil f y| ≤ 1 / 100 := by
  have hn : ‖f (Set.projIcc 0 1 zero_le_one y)‖ ≤ 1 / 1000 :=
    (f.norm_coe_le_norm _).trans
      (by simpa [hetBall, Metric.mem_closedBall, dist_zero_right] using hf)
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hn
  change |uVal f y| ≤ 1 / 1000 ∧ |wVal f y| ≤ 1 / 1000 ∧ |hVal f y| ≤ 1 / 1000 at hn
  refine ⟨hn.1, hn.2.1, hn.2.2, ?_⟩
  rw [mTil]
  have hs := abs_sub (4 * (1 / 1000 + uVal f y)) (2 * wVal f y)
  have ha : |1 / 1000 + uVal f y| ≤ 2 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]; linarith [hn.1])
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith [hn.1, hn.2.1]

private lemma vals_dist_le (f g : CFun) (y : ℝ) :
    |uVal f y - uVal g y| ≤ dist f g ∧ |wVal f y - wVal g y| ≤ dist f g ∧
      |hVal f y - hVal g y| ≤ dist f g ∧ |mTil f y - mTil g y| ≤ 6 * dist f g := by
  have hd :=
    ContinuousMap.dist_apply_le_dist (Set.projIcc (0 : ℝ) 1 zero_le_one y) (f := f) (g := g)
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq] at hd
  change |uVal f y - uVal g y| ≤ dist f g ∧ |wVal f y - wVal g y| ≤ dist f g ∧
    |hVal f y - hVal g y| ≤ dist f g at hd
  refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
  have hs := abs_sub (4 * (uVal f y - uVal g y)) (2 * (wVal f y - wVal g y))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  rw [show mTil f y - mTil g y = 4 * (uVal f y - uVal g y) - 2 * (wVal f y - wVal g y) by
    dsimp [mTil]; ring]
  linarith [hd.1, hd.2.1]

private noncomputable def gU (f : CFun) (y : ℝ) : ℝ :=
  -100 * hVal f y * (1 / 1000 + uVal f y) -
    (4 / 3) * (y * (mTil f y) ^ 3 / (1 + y ^ 2 * (mTil f y) ^ 2))

private noncomputable def gW (f : CFun) (y : ℝ) : ℝ :=
  -100 * hVal f y * wVal f y - (2 / 3) * (y * (mTil f y) ^ 3 / (1 + y ^ 2 * (mTil f y) ^ 2))

private noncomputable def gH (f : CFun) (y : ℝ) : ℝ := mTil f y * (-3 / 50 - 2 * y * hVal f y)

private lemma continuous_gU (f : CFun) : Continuous (gU f) := by
  have := continuous_uVal f; have := continuous_hVal f; have := continuous_mTil f
  change Continuous fun y ↦ -100 * hVal f y * (1 / 1000 + uVal f y) -
    (4 / 3) * (y * (mTil f y) ^ 3 / (1 + y ^ 2 * (mTil f y) ^ 2))
  fun_prop (disch := intro y; exact ne_of_gt (by positivity))

private lemma continuous_gW (f : CFun) : Continuous (gW f) := by
  have := continuous_wVal f; have := continuous_hVal f; have := continuous_mTil f
  change Continuous fun y ↦ -100 * hVal f y * wVal f y -
    (2 / 3) * (y * (mTil f y) ^ 3 / (1 + y ^ 2 * (mTil f y) ^ 2))
  fun_prop (disch := intro y; exact ne_of_gt (by positivity))

private lemma continuous_gH (f : CFun) : Continuous (gH f) := by
  have := continuous_hVal f; have := continuous_mTil f
  change Continuous fun y ↦ mTil f y * (-3 / 50 - 2 * y * hVal f y); fun_prop

private noncomputable def phiMap (f : CFun) : CFun where
  toFun x :=
    ((x : ℝ) * ∫ z in (0 : ℝ)..1, gU f ((x : ℝ) * z),
     (x : ℝ) * ∫ z in (0 : ℝ)..1, z ^ 12 * gW f ((x : ℝ) * z),
     ∫ z in (0 : ℝ)..1, gH f ((x : ℝ) * z))
  continuous_toFun := by
    have := continuous_gU f; have := continuous_gW f; have := continuous_gH f
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x z ↦ gU f (x * z)) (by fun_prop) 0 1
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x z ↦ z ^ 12 * gW f (x * z)) (by fun_prop) 0 1
    have h3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x z ↦ gH f (x * z)) (by fun_prop) 0 1
    fun_prop

private lemma cubic_term_bound {a y : ℝ} (ha : |a| ≤ 1 / 100) (hy : |y| ≤ 1) :
    |y * a ^ 3 / (1 + y ^ 2 * a ^ 2)| ≤ 1 / 1000000 := by
  have hden : (1 : ℝ) ≤ 1 + y ^ 2 * a ^ 2 := le_add_of_nonneg_right (by positivity)
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2 * a ^ 2)]
  calc |y * a ^ 3| / (1 + y ^ 2 * a ^ 2)
      ≤ |y * a ^ 3| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
    _ = |y| * |a| ^ 3 := by rw [div_one, abs_mul, abs_pow]
    _ ≤ 1 * (1 / 100 : ℝ) ^ 3 := by gcongr
    _ = 1 / 1000000 := by norm_num

private lemma cubic_term_lip {a b y d : ℝ} (ha : |a| ≤ 1 / 100) (hb : |b| ≤ 1 / 100)
    (hab : |a - b| ≤ 6 * d) (hd : 0 ≤ d) (hy : |y| ≤ 1) :
    |y * a ^ 3 / (1 + y ^ 2 * a ^ 2) - y * b ^ 3 / (1 + y ^ 2 * b ^ 2)| ≤ 1 / 500 * d := by
  have heq : y * a ^ 3 / (1 + y ^ 2 * a ^ 2) - y * b ^ 3 / (1 + y ^ 2 * b ^ 2) =
      y * (a - b) * (a ^ 2 + a * b + b ^ 2 + y ^ 2 * a ^ 2 * b ^ 2) /
        ((1 + y ^ 2 * a ^ 2) * (1 + y ^ 2 * b ^ 2)) := by field_simp; ring
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < (1 + y ^ 2 * a ^ 2) * (1 + y ^ 2 * b ^ 2))]
  have hden : 1 ≤ (1 + y ^ 2 * a ^ 2) * (1 + y ^ 2 * b ^ 2) := by
    nlinarith [sq_nonneg (y * a), sq_nonneg (y * b)]
  have hpoly : |a ^ 2 + a * b + b ^ 2 + y ^ 2 * a ^ 2 * b ^ 2| ≤ 1 / 3000 := by
    have t1 := abs_add_le (a ^ 2 + a * b + b ^ 2) (y ^ 2 * a ^ 2 * b ^ 2)
    have t2 := abs_add_le (a ^ 2 + a * b) (b ^ 2)
    have t3 := abs_add_le (a ^ 2) (a * b)
    simp only [abs_mul, abs_pow] at t1 t2 t3
    have hsq : |a| ^ 2 + |a| * |b| + |b| ^ 2 + |y| ^ 2 * |a| ^ 2 * |b| ^ 2 ≤
        (1 / 100) ^ 2 + (1 / 100) * (1 / 100) + (1 / 100) ^ 2 +
          1 ^ 2 * (1 / 100) ^ 2 * (1 / 100) ^ 2 := by gcongr
    linarith
  calc _ ≤ |y * (a - b) * (a ^ 2 + a * b + b ^ 2 + y ^ 2 * a ^ 2 * b ^ 2)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
    _ = |y| * |a - b| * |a ^ 2 + a * b + b ^ 2 + y ^ 2 * a ^ 2 * b ^ 2| := by
        rw [div_one, abs_mul, abs_mul]
    _ ≤ 1 * (6 * d) * (1 / 3000) := by gcongr
    _ = 1 / 500 * d := by ring

private lemma prod_sub_abs_le {a1 a2 b1 b2 A B d : ℝ} (ha : |a1 - a2| ≤ d) (hb : |b1 - b2| ≤ d)
    (h1 : |b1| ≤ A) (h2 : |a2| ≤ B) : |a1 * b1 - a2 * b2| ≤ (A + B) * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans h2
  rw [show a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) by ring]
  calc |(a1 - a2) * b1 + a2 * (b1 - b2)|
      ≤ |a1 - a2| * |b1| + |a2| * |b1 - b2| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ d * A + B * d := by gcongr
    _ = (A + B) * d := by ring

private lemma gUW_bound_aux {a c h m y : ℝ} (ha : |a| ≤ 2 / 1000) (hh : |h| ≤ 1 / 1000)
    (hm : |m| ≤ 1 / 100) (hy : |y| ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4 / 3) :
    |-100 * h * a - c * (y * m ^ 3 / (1 + y ^ 2 * m ^ 2))| ≤ 1 / 4000 := by
  have hc := cubic_term_bound hm hy
  have h1 : |-100 * h * a| ≤ 1 / 5000 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    nlinarith [abs_nonneg h, abs_nonneg a]
  have h2 : |c * (y * m ^ 3 / (1 + y ^ 2 * m ^ 2))| ≤ 4 / 3000000 := by
    rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg (y * m ^ 3 / (1 + y ^ 2 * m ^ 2))]
  exact (abs_sub _ _).trans (by linarith)

private lemma gUW_lip_aux {h1 h2 a1 a2 m1 m2 y c d : ℝ}
    (hh1 : |h1 - h2| ≤ d) (ha12 : |a1 - a2| ≤ d) (ha1 : |a1| ≤ 2 / 1000) (hh2 : |h2| ≤ 1 / 1000)
    (hm1 : |m1| ≤ 1 / 100) (hm2 : |m2| ≤ 1 / 100) (hmd : |m1 - m2| ≤ 6 * d)
    (hy : |y| ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4 / 3) :
    |(-100 * h1 * a1 - c * (y * m1 ^ 3 / (1 + y ^ 2 * m1 ^ 2))) -
     (-100 * h2 * a2 - c * (y * m2 ^ 3 / (1 + y ^ 2 * m2 ^ 2)))| ≤ 1 / 2 * d := by
  have hdn : 0 ≤ d := (abs_nonneg _).trans hh1
  have hp := prod_sub_abs_le hh1 ha12 ha1 hh2
  have hcub := cubic_term_lip hm1 hm2 hmd hdn hy
  rw [show (-100 * h1 * a1 - c * (y * m1 ^ 3 / (1 + y ^ 2 * m1 ^ 2))) -
      (-100 * h2 * a2 - c * (y * m2 ^ 3 / (1 + y ^ 2 * m2 ^ 2))) =
      -100 * (h1 * a1 - h2 * a2) -
      c * (y * m1 ^ 3 / (1 + y ^ 2 * m1 ^ 2) - y * m2 ^ 3 / (1 + y ^ 2 * m2 ^ 2)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100), abs_of_nonneg hc0]
  nlinarith [abs_nonneg (y * m1 ^ 3 / (1 + y ^ 2 * m1 ^ 2) - y * m2 ^ 3 / (1 + y ^ 2 * m2 ^ 2))]

private lemma gU_bound {f : CFun} (hf : f ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gU f y| ≤ 1 / 4000 := by
  obtain ⟨hu, _, hh, hm⟩ := vals_bound_of_mem hf y
  have ha : |1 / 1000 + uVal f y| ≤ 2 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]; linarith)
  exact gUW_bound_aux ha hh hm hy (by norm_num) (by norm_num)

private lemma gW_bound {f : CFun} (hf : f ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gW f y| ≤ 1 / 4000 := by
  obtain ⟨_, hw, hh, hm⟩ := vals_bound_of_mem hf y
  exact gUW_bound_aux (by linarith) hh hm hy (by norm_num) (by norm_num)

private lemma gH_bound {f : CFun} (hf : f ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gH f y| ≤ 1 / 1000 := by
  obtain ⟨_, _, hh, hm⟩ := vals_bound_of_mem hf y
  have h2 : |2 * y * hVal f y| ≤ 2 / 1000 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg y, abs_nonneg (hVal f y)]
  have hfac : |-3 / 50 - 2 * y * hVal f y| ≤ 62 / 1000 :=
    (abs_sub _ _).trans (by norm_num at *; linarith)
  rw [gH, abs_mul]
  exact (mul_le_mul hm hfac (abs_nonneg _) (by positivity)).trans (by norm_num)

private lemma gU_lip {f g : CFun} (hf : f ∈ hetBall) (hg : g ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gU f y - gU g y| ≤ 1 / 2 * dist f g := by
  obtain ⟨hu1, _, _, hm1⟩ := vals_bound_of_mem hf y
  obtain ⟨_, _, hh2, hm2⟩ := vals_bound_of_mem hg y
  obtain ⟨dU, _, dH, dM⟩ := vals_dist_le f g y
  have ha1 : |1 / 1000 + uVal f y| ≤ 2 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]; linarith)
  exact gUW_lip_aux dH (by simpa only [add_sub_add_left_eq_sub] using dU) ha1 hh2 hm1 hm2 dM hy
    (by norm_num) (by norm_num)

private lemma gW_lip {f g : CFun} (hf : f ∈ hetBall) (hg : g ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gW f y - gW g y| ≤ 1 / 2 * dist f g := by
  obtain ⟨_, hw1, _, hm1⟩ := vals_bound_of_mem hf y
  obtain ⟨_, _, hh2, hm2⟩ := vals_bound_of_mem hg y
  obtain ⟨_, dW, dH, dM⟩ := vals_dist_le f g y
  exact gUW_lip_aux dH dW (by linarith) hh2 hm1 hm2 dM hy (by norm_num) (by norm_num)

private lemma gH_lip {f g : CFun} (hf : f ∈ hetBall) (hg : g ∈ hetBall) {y : ℝ} (hy : |y| ≤ 1) :
    |gH f y - gH g y| ≤ 1 / 2 * dist f g := by
  obtain ⟨_, _, hh1, _⟩ := vals_bound_of_mem hf y
  obtain ⟨_, _, _, hm2⟩ := vals_bound_of_mem hg y
  obtain ⟨_, _, dH, dM⟩ := vals_dist_le f g y
  have hfac : |-3 / 50 - 2 * y * hVal f y| ≤ 62 / 1000 := by
    have h2 : |2 * y * hVal f y| ≤ 2 / 1000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg y, abs_nonneg (hVal f y)]
    exact (abs_sub _ _).trans (by norm_num at *; linarith)
  have hhy : |-2 * y * (hVal f y - hVal g y)| ≤ 2 * dist f g := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg y, abs_nonneg (hVal f y - hVal g y)]
  rw [show gH f y - gH g y = (mTil f y - mTil g y) * (-3 / 50 - 2 * y * hVal f y) +
      mTil g y * (-2 * y * (hVal f y - hVal g y)) by dsimp [gH]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |mTil f y - mTil g y| * |-3 / 50 - 2 * y * hVal f y| ≤ 6 * dist f g * (62 / 1000) := by
    gcongr
  have h2 : |mTil g y| * |-2 * y * (hVal f y - hVal g y)| ≤ (1 / 100) * (2 * dist f g) := by
    gcongr
  linarith [dist_nonneg (x := f) (y := g)]

private lemma xz_abs_le_one {x : I01} {z : ℝ} (hz : z ∈ Set.uIoc 0 1) : |(x : ℝ) * z| ≤ 1 := by
  rw [Set.uIoc_of_le zero_le_one] at hz
  rw [abs_mul, abs_of_nonneg x.2.1, abs_of_pos hz.1]
  nlinarith [x.2.1, x.2.2, hz.1, hz.2]

private lemma abs_int01_le {F : ℝ → ℝ} {C : ℝ} (hC : ∀ z ∈ Set.uIoc (0 : ℝ) 1, |F z| ≤ C) :
    |∫ z in (0 : ℝ)..1, F z| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := F) fun z hz ↦ by simpa only [Real.norm_eq_abs] using hC z hz
  simpa [Real.norm_eq_abs] using h

private lemma abs_int01_pow12_le {F : ℝ → ℝ} {C : ℝ}
    (hF : ∀ z ∈ Set.uIoc (0 : ℝ) 1, |F z| ≤ C) : |∫ z in (0 : ℝ)..1, z ^ 12 * F z| ≤ C :=
  abs_int01_le fun z hz ↦ by
    have hz' : z ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hz
    rw [abs_mul, abs_pow, abs_of_pos hz'.1]
    exact (mul_le_mul (pow_le_one₀ hz'.1.le hz'.2) (hF z hz) (abs_nonneg _) zero_le_one).trans
      (by linarith)

private lemma abs_int01_sub_le {F G : ℝ → ℝ} {C : ℝ} (hF : Continuous F) (hG : Continuous G)
    (hC : ∀ z ∈ Set.uIoc (0 : ℝ) 1, |F z - G z| ≤ C) :
    |(∫ z in (0 : ℝ)..1, F z) - ∫ z in (0 : ℝ)..1, G z| ≤ C := by
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)]
  exact abs_int01_le hC

private lemma phiMap_mapsTo_and_lip :
    (∀ f ∈ hetBall, phiMap f ∈ hetBall) ∧ LipschitzOnWith (1 / 2) phiMap hetBall := by
  refine ⟨fun f hf ↦ ?_, LipschitzOnWith.of_dist_le_mul fun f hf g hg ↦ ?_⟩
  · rw [hetBall, Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ (by norm_num)]
    intro x
    have hi1 := abs_int01_le (F := fun z ↦ gU f ((x : ℝ) * z)) (C := 1 / 1000) fun z hz ↦
      (gU_bound hf (xz_abs_le_one hz)).trans (by norm_num)
    have hi2 := abs_int01_pow12_le (F := fun z ↦ gW f ((x : ℝ) * z)) (C := 1 / 1000) fun z hz ↦
      (gW_bound hf (xz_abs_le_one hz)).trans (by norm_num)
    have hi3 := abs_int01_le (F := fun z ↦ gH f ((x : ℝ) * z)) (C := 1 / 1000) fun z hz ↦
      gH_bound hf (xz_abs_le_one hz)
    rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
    simp only [phiMap, ContinuousMap.coe_mk, Real.norm_eq_abs]
    refine ⟨?_, ?_, hi3⟩ <;> rw [abs_mul, abs_of_nonneg x.2.1] <;>
      nlinarith [x.2.2, abs_nonneg (∫ z in (0 : ℝ)..1, gU f ((x : ℝ) * z)),
        abs_nonneg (∫ z in (0 : ℝ)..1, z ^ 12 * gW f ((x : ℝ) * z))]
  · rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro x
    have hc1 : ∀ φ : CFun, Continuous fun z ↦ gU φ ((x : ℝ) * z) := fun φ ↦
      (continuous_gU φ).comp (continuous_const.mul continuous_id)
    have hc2 : ∀ φ : CFun, Continuous fun z ↦ z ^ 12 * gW φ ((x : ℝ) * z) := fun φ ↦
      (continuous_id.pow 12).mul ((continuous_gW φ).comp (continuous_const.mul continuous_id))
    have hc3 : ∀ φ : CFun, Continuous fun z ↦ gH φ ((x : ℝ) * z) := fun φ ↦
      (continuous_gH φ).comp (continuous_const.mul continuous_id)
    have hi1 := abs_int01_sub_le (hc1 f) (hc1 g) fun z hz ↦ gU_lip hf hg (xz_abs_le_one hz)
    have hi2 : |(∫ z in (0 : ℝ)..1, z ^ 12 * gW f ((x : ℝ) * z)) -
        ∫ z in (0 : ℝ)..1, z ^ 12 * gW g ((x : ℝ) * z)| ≤ 1 / 2 * dist f g := by
      rw [← intervalIntegral.integral_sub ((hc2 f).intervalIntegrable 0 1)
        ((hc2 g).intervalIntegrable 0 1)]
      simp_rw [← mul_sub]
      exact abs_int01_pow12_le (F := fun z ↦ gW f ((x : ℝ) * z) - gW g ((x : ℝ) * z)) fun z hz ↦
        gW_lip hf hg (xz_abs_le_one hz)
    have hi3 := abs_int01_sub_le (hc3 f) (hc3 g) fun z hz ↦ gH_lip hf hg (xz_abs_le_one hz)
    rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
    simp only [phiMap, ContinuousMap.coe_mk, Real.dist_eq, ← mul_sub]
    refine ⟨?_, ?_, hi3⟩ <;> rw [abs_mul, abs_of_nonneg x.2.1] <;>
      nlinarith [x.2.2, abs_nonneg ((∫ z in (0 : ℝ)..1, gU f ((x : ℝ) * z)) -
          ∫ z in (0 : ℝ)..1, gU g ((x : ℝ) * z)),
        abs_nonneg ((∫ z in (0 : ℝ)..1, z ^ 12 * gW f ((x : ℝ) * z)) -
          ∫ z in (0 : ℝ)..1, z ^ 12 * gW g ((x : ℝ) * z))]

private noncomputable def hetFixedData : { f : hetBall // phiMap f.1 = f.1 } :=
  let _ : CompleteSpace hetBall := Metric.isClosed_closedBall.completeSpace_coe
  let _ : Nonempty hetBall := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let T : hetBall → hetBall := fun f ↦ ⟨phiMap f.1, phiMap_mapsTo_and_lip.1 f.1 f.2⟩
  have hT : ContractingWith (1 / 2 : ℝ≥0) T :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦
      phiMap_mapsTo_and_lip.2.dist_le_mul f.1 f.2 g.1 g.2⟩
  ⟨hT.fixedPoint T, congrArg Subtype.val hT.fixedPoint_isFixedPt⟩

private noncomputable def hetFixed : CFun := hetFixedData.1.1

private lemma hetFixed_mem_and_eq : hetFixed ∈ hetBall ∧ phiMap hetFixed = hetFixed :=
  ⟨hetFixedData.1.2, hetFixedData.2⟩

private lemma hetFixed_uw_bounds (y : ℝ) :
    |uVal hetFixed y| ≤ 1 / 4000 ∧ |wVal hetFixed y| ≤ 1 / 4000 ∧
      |hVal hetFixed y| ≤ 1 / 1000 ∧ 1 / 400 ≤ mTil hetFixed y ∧ mTil hetFixed y ≤ 1 / 100 := by
  have hmem := hetFixed_mem_and_eq.1
  let x := Set.projIcc (0 : ℝ) 1 zero_le_one y
  have hpt : phiMap hetFixed x = hetFixed x := congrArg (fun f : CFun ↦ f x) hetFixed_mem_and_eq.2
  have hu : |uVal hetFixed y| ≤ 1 / 4000 := by
    have hi := abs_int01_le (F := fun z ↦ gU hetFixed ((x : ℝ) * z)) (C := 1 / 4000) fun z hz ↦
      gU_bound hmem (xz_abs_le_one hz)
    rw [uVal, ← hpt]; change |(x : ℝ) * ∫ z in (0 : ℝ)..1, gU hetFixed ((x : ℝ) * z)| ≤ 1 / 4000
    rw [abs_mul, abs_of_nonneg x.2.1]
    exact (mul_le_mul x.2.2 hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hw : |wVal hetFixed y| ≤ 1 / 4000 := by
    have hi := abs_int01_pow12_le (F := fun z ↦ gW hetFixed ((x : ℝ) * z)) (C := 1 / 4000)
      fun z hz ↦ gW_bound hmem (xz_abs_le_one hz)
    rw [wVal, ← hpt]
    change |(x : ℝ) * ∫ z in (0 : ℝ)..1, z ^ 12 * gW hetFixed ((x : ℝ) * z)| ≤ 1 / 4000
    rw [abs_mul, abs_of_nonneg x.2.1]
    exact (mul_le_mul x.2.2 hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb := vals_bound_of_mem hmem y
  exact ⟨hu, hw, hb.2.2.1, by rw [mTil]; linarith [(abs_le.mp hu).1, (abs_le.mp hw).2],
    (abs_le.mp hb.2.2.2).2⟩

private lemma hetFixed_h_neg (y : ℝ) : hVal hetFixed y ≤ -1 / 8000 := by
  let x := Set.projIcc (0 : ℝ) 1 zero_le_one y
  have hpt : phiMap hetFixed x = hetFixed x := congrArg (fun f : CFun ↦ f x) hetFixed_mem_and_eq.2
  rw [hVal, ← hpt]; change ∫ z in (0 : ℝ)..1, gH hetFixed ((x : ℝ) * z) ≤ -1 / 8000
  have hint : IntervalIntegrable (fun z ↦ gH hetFixed ((x : ℝ) * z)) volume 0 1 :=
    ((continuous_gH hetFixed).comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  simpa using intervalIntegral.integral_mono_on zero_le_one hint
    (intervalIntegrable_const (c := (-1 / 8000 : ℝ))) fun z hz ↦ by
      obtain ⟨_, _, hhz, hmz, _⟩ := hetFixed_uw_bounds ((x : ℝ) * z)
      have hxz : 0 ≤ (x : ℝ) * z := mul_nonneg x.2.1 hz.1
      have hxz1 : (x : ℝ) * z ≤ 1 := by nlinarith [x.2.1, x.2.2, hz.1, hz.2]
      have h_lo : -1 / 1000 ≤ hVal hetFixed ((x : ℝ) * z) := by linarith [(abs_le.mp hhz).1]
      have hfac : -3 / 50 - 2 * ((x : ℝ) * z) * hVal hetFixed ((x : ℝ) * z) ≤ -1 / 20 := by
        nlinarith
      rw [gH]; nlinarith

private noncomputable def hetX (t : ℝ) : ℝ := Real.exp (t / 2)
private noncomputable def uNeg (t : ℝ) : ℝ := hetX t * (1 / 1000 + uVal hetFixed (hetX t))
private noncomputable def wNeg (t : ℝ) : ℝ := hetX t * wVal hetFixed (hetX t)
private noncomputable def etaNeg (t : ℝ) : ℝ := 50 * hetX t * hVal hetFixed (hetX t)
private noncomputable def pNeg (t : ℝ) : ℝ := uNeg t + wNeg t
private noncomputable def mNeg (t : ℝ) : ℝ := 4 * uNeg t - 2 * wNeg t
private noncomputable def lamNeg (t : ℝ) : ℝ := 7 / 2 + etaNeg t

private noncomputable def hetVF (v : E3) : E3 :=
  (-v.2.2 * v.1 + v.2.1 / (1 + v.2.1 ^ 2),
   -v.2.2 * v.2.1 + 8 * v.1 + 2 * v.2.1 / (1 + v.2.1 ^ 2),
   v.2.1 * (2 - v.2.2))

private lemma hasDerivAt_hetX (t : ℝ) : HasDerivAt hetX (1 / 2 * hetX t) t :=
  (((hasDerivAt_id' t).div_const (2 : ℝ)).exp).congr_deriv (by rw [hetX]; ring)

private lemma int_hetX_hasDerivAt {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..hetX s, F y) (F (hetX t) * (1 / 2 * hetX t)) t :=
  (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 (hetX t))
    (hF.stronglyMeasurableAtFilter volume _) hF.continuousAt).comp t (hasDerivAt_hetX t)

private lemma hasDerivAt_glue {f g df dg : ℝ → ℝ} (heq0 : f 0 = g 0)
    (hdf : ∀ t ≤ 0, HasDerivWithinAt f (df t) (Set.Iic 0) t)
    (hdg : ∀ t ≥ 0, HasDerivAt g (dg t) t) (hd0 : df 0 = dg 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ 0 then f s else g s) (if t ≤ 0 then df t else dg t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hnhds : Set.Iic (0 : ℝ) ∈ 𝓝 t := Iic_mem_nhds hlt
    have hev : (fun s ↦ if s ≤ 0 then f s else g s) =ᶠ[𝓝 t] f :=
      mem_of_superset hnhds fun s (hs : s ≤ 0) ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn
    simpa only [hlt.le, ↓reduceIte] using
      ((hdf t hlt.le).hasDerivAt hnhds).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt (fun s ↦ if s ≤ 0 then f s else g s) (df 0) (Set.Iic 0) 0 :=
      (hdf 0 le_rfl).congr (fun s (hs : s ≤ 0) ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn)
        (ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn)
    have hR : HasDerivWithinAt (fun s ↦ if s ≤ 0 then f s else g s) (df 0) (Set.Ici 0) 0 := by
      rw [hd0]
      refine (hdg 0 le_rfl).hasDerivWithinAt.congr (fun s (hs : 0 ≤ s) ↦ ?_) (by simp [heq0])
      rcases eq_or_lt_of_le hs with rfl | hpos
      · simp [heq0]
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hpos)
    simpa only [le_rfl, ↓reduceIte, Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hgt
    have hev : (fun s ↦ if s ≤ 0 then f s else g s) =ᶠ[𝓝 t] g :=
      mem_of_superset hnhds fun s (hs : 0 < s) ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs)
    simpa only [not_le.mpr hgt, ↓reduceIte] using (hdg t hgt.le).congr_of_eventuallyEq hev

private lemma hetNeg_spec :
    (∀ t ∈ Set.Iic (0 : ℝ),
      HasDerivWithinAt pNeg (-lamNeg t * pNeg t + mNeg t / (1 + mNeg t ^ 2)) (Set.Iic 0) t ∧
      HasDerivWithinAt mNeg
        (-lamNeg t * mNeg t + 8 * pNeg t + 2 * mNeg t / (1 + mNeg t ^ 2)) (Set.Iic 0) t ∧
      HasDerivWithinAt lamNeg (mNeg t * (2 - lamNeg t)) (Set.Iic 0) t) ∧
    (∀ t ∈ Set.Iic (0 : ℝ),
      hetX t / 2000 ≤ pNeg t ∧ pNeg t ≤ 3 / 2000 ∧ hetX t / 400 ≤ mNeg t ∧ mNeg t ≤ 1 / 100 ∧
      69 / 20 ≤ lamNeg t ∧ lamNeg t ≤ 7 / 2 - 1 / 160 * hetX t) ∧
    (1 / 2000 ≤ pNeg 0 ∧ pNeg 0 ≤ 3 / 2000 ∧ 1 / 400 ≤ mNeg 0 ∧ mNeg 0 ≤ 1 / 100 ∧
      69 / 20 ≤ lamNeg 0 ∧ lamNeg 0 ≤ 559 / 160) := by
  let uS : ℝ → ℝ := fun t ↦ hetX t * (1 / 1000 + ∫ y in (0 : ℝ)..hetX t, gU hetFixed y)
  let wS : ℝ → ℝ := fun t ↦ Real.exp (-11 / 2 * t) *
    ∫ y in (0 : ℝ)..hetX t, y ^ 12 * gW hetFixed y
  let eS : ℝ → ℝ := fun t ↦ 50 * ∫ y in (0 : ℝ)..hetX t, gH hetFixed y
  have hagree : ∀ t ∈ Set.Iic (0 : ℝ),
      uS t = uNeg t ∧ wS t = wNeg t ∧ eS t = etaNeg t := fun t ht ↦ by
    have hx_pos : 0 < hetX t := Real.exp_pos _
    have hx_mem : hetX t ∈ I01 :=
      ⟨hx_pos.le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht zero_le_two)⟩
    have hproj := Set.projIcc_of_mem zero_le_one hx_mem
    have hpt := congrArg (fun f : CFun ↦ f ⟨hetX t, hx_mem⟩) hetFixed_mem_and_eq.2
    have hu : uVal hetFixed (hetX t) = ∫ y in (0 : ℝ)..hetX t, gU hetFixed y := by
      rw [uVal, hproj, ← hpt]
      change hetX t * ∫ z in (0 : ℝ)..1, gU hetFixed (hetX t * z) = _
      rw [intervalIntegral.integral_comp_mul_left (gU hetFixed) hx_pos.ne', smul_eq_mul,
        mul_zero, mul_one, mul_inv_cancel_left₀ hx_pos.ne']
    have hw : wS t = wNeg t := by
      rw [wNeg, wVal, hproj, ← hpt]
      change wS t = hetX t * (hetX t * ∫ z in (0 : ℝ)..1, z ^ 12 * gW hetFixed (hetX t * z))
      have hfun : (fun z : ℝ ↦ z ^ 12 * gW hetFixed (hetX t * z)) =
          fun z ↦ (hetX t ^ 12)⁻¹ * ((hetX t * z) ^ 12 * gW hetFixed (hetX t * z)) := by
        ext z; rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 12 hx_pos.ne')]
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun y ↦ y ^ 12 * gW hetFixed y) hx_pos.ne',
        smul_eq_mul, mul_zero, mul_one]
      have h11 : Real.exp (-11 / 2 * t) = (hetX t ^ 11)⁻¹ := by
        rw [hetX, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      dsimp only [wS]; rw [h11]; have hne : hetX t ≠ 0 := hx_pos.ne'; field_simp
    have he : eS t = etaNeg t := by
      rw [etaNeg, hVal, hproj, ← hpt]
      change 50 * ∫ y in (0 : ℝ)..hetX t, gH hetFixed y =
        50 * hetX t * ∫ z in (0 : ℝ)..1, gH hetFixed (hetX t * z)
      rw [intervalIntegral.integral_comp_mul_left (gH hetFixed) hx_pos.ne', smul_eq_mul,
        mul_zero, mul_one, mul_assoc, mul_inv_cancel_left₀ hx_pos.ne']
    exact ⟨by dsimp [uS]; rw [← hu]; rfl, hw, he⟩
  have hderiv : ∀ t ∈ Set.Iic (0 : ℝ),
      HasDerivWithinAt pNeg (-lamNeg t * pNeg t + mNeg t / (1 + mNeg t ^ 2)) (Set.Iic 0) t ∧
      HasDerivWithinAt mNeg
        (-lamNeg t * mNeg t + 8 * pNeg t + 2 * mNeg t / (1 + mNeg t ^ 2)) (Set.Iic 0) t ∧
      HasDerivWithinAt lamNeg (mNeg t * (2 - lamNeg t)) (Set.Iic 0) t := fun t ht ↦ by
    have hx_pos : 0 < hetX t := Real.exp_pos _
    obtain ⟨hu_eq, hw_eq, he_eq⟩ := hagree t ht
    have hm_eq : mNeg t = hetX t * mTil hetFixed (hetX t) := by rw [mNeg, uNeg, wNeg, mTil]; ring
    have hu_int : ∫ y in (0 : ℝ)..hetX t, gU hetFixed y = uVal hetFixed (hetX t) := by
      have h1 : hetX t * (1 / 1000 + ∫ y in (0 : ℝ)..hetX t, gU hetFixed y) =
          hetX t * (1 / 1000 + uVal hetFixed (hetX t)) := hu_eq
      linarith [mul_left_cancel₀ hx_pos.ne' h1]
    have hw_e12 : Real.exp (-11 / 2 * t) * hetX t ^ 12 = hetX t := by
      rw [hetX, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have huS_d := ((hasDerivAt_hetX t).mul ((hasDerivAt_const t (1 / 1000 : ℝ)).add
      (int_hetX_hasDerivAt (continuous_gU hetFixed) t))).congr_deriv (by
        change (1 / 2 * hetX t) * (1 / 1000 + ∫ y in (0 : ℝ)..hetX t, gU hetFixed y) +
          hetX t * (0 + gU hetFixed (hetX t) * (1 / 2 * hetX t)) =
          (1 / 2 - etaNeg t) * uNeg t - 2 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)
        rw [hu_int, gU, hm_eq, uNeg, etaNeg]
        have hden : 1 + (hetX t * mTil hetFixed (hetX t)) ^ 2 ≠ 0 := by positivity
        field_simp; ring)
    have hw_exp : HasDerivAt (fun s ↦ Real.exp (-11 / 2 * s))
        (-11 / 2 * Real.exp (-11 / 2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-11 / 2 : ℝ)).exp
    have hwS_d := (hw_exp.mul (int_hetX_hasDerivAt
      ((continuous_id.pow 12).mul (continuous_gW hetFixed)) t)).congr_deriv (by
        have h1 : (-11 / 2 * Real.exp (-11 / 2 * t)) *
            (∫ y in (0 : ℝ)..hetX t, y ^ 12 * gW hetFixed y) = -11 / 2 * wNeg t := by
          dsimp only [wS] at hw_eq; rw [mul_assoc, hw_eq]
        have h2 : Real.exp (-11 / 2 * t) *
            (hetX t ^ 12 * gW hetFixed (hetX t) * (1 / 2 * hetX t)) =
            1 / 2 * hetX t ^ 2 * gW hetFixed (hetX t) := by
          calc _ = (Real.exp (-11 / 2 * t) * hetX t ^ 12) *
                (gW hetFixed (hetX t) * (1 / 2 * hetX t)) := by ring
            _ = 1 / 2 * hetX t ^ 2 * gW hetFixed (hetX t) := by rw [hw_e12]; ring
        change (-11 / 2 * Real.exp (-11 / 2 * t)) *
            (∫ y in (0 : ℝ)..hetX t, y ^ 12 * gW hetFixed y) +
            Real.exp (-11 / 2 * t) * (hetX t ^ 12 * gW hetFixed (hetX t) * (1 / 2 * hetX t)) =
          (-11 / 2 - etaNeg t) * wNeg t - 1 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)
        rw [h1, h2, gW, hm_eq, wNeg, etaNeg]
        have hden : 1 + (hetX t * mTil hetFixed (hetX t)) ^ 2 ≠ 0 := by positivity
        field_simp; ring)
    have heS_d := ((int_hetX_hasDerivAt (continuous_gH hetFixed) t).const_mul 50).congr_deriv
      (by rw [gH, lamNeg, hm_eq, etaNeg]; ring : _ = mNeg t * (2 - lamNeg t))
    refine ⟨?_, ?_, ?_⟩
    · have hp_val : ((1 / 2 - etaNeg t) * uNeg t - 2 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)) +
          ((-11 / 2 - etaNeg t) * wNeg t - 1 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)) =
          -lamNeg t * pNeg t + mNeg t / (1 + mNeg t ^ 2) := by
        rw [pNeg, mNeg, lamNeg]
        have hden : 1 + (4 * uNeg t - 2 * wNeg t) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      exact ((huS_d.add hwS_d).congr_deriv hp_val).hasDerivWithinAt.congr
        (fun s hs ↦ by obtain ⟨h1, h2, _⟩ := hagree s hs; dsimp only [pNeg]; rw [← h1, ← h2]; rfl)
        (by dsimp only [pNeg]; rw [← hu_eq, ← hw_eq]; rfl)
    · have hm_val : 4 * ((1 / 2 - etaNeg t) * uNeg t - 2 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)) -
          2 * ((-11 / 2 - etaNeg t) * wNeg t - 1 / 3 * mNeg t ^ 3 / (1 + mNeg t ^ 2)) =
          -lamNeg t * mNeg t + 8 * pNeg t + 2 * mNeg t / (1 + mNeg t ^ 2) := by
        rw [pNeg, mNeg, lamNeg]
        have hden : 1 + (4 * uNeg t - 2 * wNeg t) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      exact (((huS_d.const_mul 4).sub (hwS_d.const_mul 2)).congr_deriv hm_val).hasDerivWithinAt
        |>.congr
          (fun s hs ↦ by
            obtain ⟨h1, h2, _⟩ := hagree s hs; dsimp only [mNeg]; rw [← h1, ← h2]; rfl)
          (by dsimp only [mNeg]; rw [← hu_eq, ← hw_eq]; rfl)
    · exact (((hasDerivAt_const t (7 / 2 : ℝ)).add heS_d).congr_deriv
        (by ring : 0 + mNeg t * (2 - lamNeg t) = mNeg t * (2 - lamNeg t))).hasDerivWithinAt.congr
        (fun s hs ↦ by obtain ⟨_, _, h3⟩ := hagree s hs; dsimp only [lamNeg]; rw [← h3]; rfl)
        (by dsimp only [lamNeg]; rw [← he_eq]; rfl)
  have hbnd : ∀ t ∈ Set.Iic (0 : ℝ),
      hetX t / 2000 ≤ pNeg t ∧ pNeg t ≤ 3 / 2000 ∧ hetX t / 400 ≤ mNeg t ∧ mNeg t ≤ 1 / 100 ∧
      69 / 20 ≤ lamNeg t ∧ lamNeg t ≤ 7 / 2 - 1 / 160 * hetX t := fun t ht ↦ by
    obtain ⟨hu, hw, hh, hmlo, hmhi⟩ := hetFixed_uw_bounds (hetX t)
    have hhneg := hetFixed_h_neg (hetX t)
    have hx_pos : 0 < hetX t := Real.exp_pos _
    have hx_le : hetX t ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht zero_le_two)
    have hp_eq :
        pNeg t = hetX t * (1 / 1000 + uVal hetFixed (hetX t) + wVal hetFixed (hetX t)) := by
      rw [pNeg, uNeg, wNeg]; ring
    have hm_eq : mNeg t = hetX t * mTil hetFixed (hetX t) := by rw [mNeg, uNeg, wNeg, mTil]; ring
    have hl_eq : lamNeg t = 7 / 2 + 50 * hetX t * hVal hetFixed (hetX t) := by rw [lamNeg, etaNeg]
    have hplo : 1 / 2000 ≤ 1 / 1000 + uVal hetFixed (hetX t) + wVal hetFixed (hetX t) := by
      linarith [(abs_le.mp hu).1, (abs_le.mp hw).1]
    have hphi : 1 / 1000 + uVal hetFixed (hetX t) + wVal hetFixed (hetX t) ≤ 3 / 2000 := by
      linarith [(abs_le.mp hu).2, (abs_le.mp hw).2]
    exact ⟨by rw [hp_eq]; nlinarith, by rw [hp_eq]; nlinarith, by rw [hm_eq]; nlinarith,
      by rw [hm_eq]; nlinarith, by rw [hl_eq]; nlinarith [(abs_le.mp hh).1],
      by rw [hl_eq]; nlinarith⟩
  have h0 := hbnd 0 le_rfl
  have hx0 : hetX 0 = 1 := by simp [hetX]
  rw [hx0] at h0
  exact ⟨hderiv, hbnd, by linarith [h0.1], h0.2.1, by linarith [h0.2.2.1], h0.2.2.2.1,
    h0.2.2.2.2.1, by linarith [h0.2.2.2.2.2]⟩

private noncomputable def hetU : Set E3 :=
  Set.Ioi (-1 : ℝ) ×ˢ Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (1 : ℝ) 4
private noncomputable def hetK : Set E3 :=
  Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (2 : ℝ) (7 / 2)

private lemma ge_of_hasDerivWithinAt_nonneg_of_lt {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Set.Ico 0 T))
    (hyd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (y' s) (Set.Ici s) s)
    (hy0 : B ≤ y 0) (hinc : ∀ s ∈ Set.Ico 0 T, y s < B → 0 ≤ y' s) :
    ∀ t ∈ Set.Ico 0 T, B ≤ y t := fun t ht ↦ by
  have h := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := fun s ↦ -y s) (y' := fun s ↦ -y' s)
    (B := -B) hy.neg (fun s hs ↦ (hyd s hs).neg) (neg_le_neg hy0)
    (fun s hs hgt ↦ neg_nonpos.mpr (hinc s hs (neg_lt_neg_iff.mp hgt))) t ht
  exact neg_le_neg_iff.mp h

private lemma het_bounds_of_nonneg_Ico {T : ℝ} {γ : ℝ → E3}
    (hγ0 : γ 0 = (pNeg 0, mNeg 0, lamNeg 0))
    (hγ : ∀ t ∈ Set.Ico 0 T, γ t ∈ hetU ∧ HasDerivWithinAt γ (hetVF (γ t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ico 0 T, 0 ≤ (γ t).1 ∧ 0 ≤ (γ t).2.1) :
    let c₀ := min (1 / 3) (2 * pNeg 0 + mNeg 0)
    let c₁ := min (c₀ / 4) (mNeg 0)
    let c₂ := min (pNeg 0) (c₁ / 40)
    ∀ t ∈ Set.Ico 0 T, 2 ≤ (γ t).2.2 ∧ (γ t).2.2 ≤ 7 / 2 ∧ (γ t).1 ≤ 1 / 2 ∧ (γ t).2.1 ≤ 3 ∧
      c₀ ≤ 2 * (γ t).1 + (γ t).2.1 ∧ c₁ ≤ (γ t).2.1 ∧ c₂ ≤ (γ t).1 := by
  intro c₀ c₁ c₂
  let P : ℝ → ℝ := fun t ↦ (γ t).1; let M : ℝ → ℝ := fun t ↦ (γ t).2.1
  let L : ℝ → ℝ := fun t ↦ (γ t).2.2
  have hcont : ContinuousOn γ (Set.Ico 0 T) := fun s hs ↦
    (hγ s hs).2.continuousWithinAt.mono Set.Ico_subset_Ici_self
  have hPc : ContinuousOn P (Set.Ico 0 T) := continuous_fst.comp_continuousOn hcont
  have hMc : ContinuousOn M (Set.Ico 0 T) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hcont
  have hLc : ContinuousOn L (Set.Ico 0 T) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hcont
  have hPd : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt P (-L s * P s + M s / (1 + M s ^ 2)) (Set.Ici s) s := fun s hs ↦
    (hasFDerivAt_fst.comp_hasDerivWithinAt s
      ((hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))).congr_deriv (by dsimp [hetVF])
  have hMd : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt M (-L s * M s + 8 * P s + 2 * M s / (1 + M s ^ 2)) (Set.Ici s) s :=
    fun s hs ↦ ((hasFDerivAt_fst.comp (γ s) hasFDerivAt_snd).comp_hasDerivWithinAt s
      ((hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))).congr_deriv (by dsimp [hetVF])
  have hLd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt L (M s * (2 - L s)) (Set.Ici s) s :=
    fun s hs ↦ ((hasFDerivAt_snd.comp (γ s) hasFDerivAt_snd).comp_hasDerivWithinAt s
      ((hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))).congr_deriv (by dsimp [hetVF])
  obtain ⟨hp0_lo, hp0_hi, hm0_lo, hm0_hi, hl0_lo, hl0_hi⟩ := hetNeg_spec.2.2
  have hP0 : P 0 = pNeg 0 := by simp [P, hγ0]
  have hM0 : M 0 = mNeg 0 := by simp [M, hγ0]
  have hL0 : L 0 = lamNeg 0 := by simp [L, hγ0]
  have hrat_le : ∀ x : ℝ, x / (1 + x ^ 2) ≤ 1 / 2 := fun x ↦
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (x - 1)])
  have hL_ge : ∀ t ∈ Set.Ico 0 T, 2 ≤ L t :=
    ge_of_hasDerivWithinAt_nonneg_of_lt hLc hLd (by linarith)
      fun s hs hlt ↦ mul_nonneg (hnn s hs).2 (by linarith)
  have hL_le : ∀ t ∈ Set.Ico 0 T, L t ≤ 7 / 2 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hLc hLd (by linarith)
      fun s hs hgt ↦ mul_nonpos_of_nonneg_of_nonpos (hnn s hs).2 (by linarith)
  have hP_le : ∀ t ∈ Set.Ico 0 T, P t ≤ 1 / 2 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hPc hPd (by linarith) fun s hs hgt ↦ by
      have := hL_ge s hs; have := hrat_le (M s); nlinarith
  have hM_le : ∀ t ∈ Set.Ico 0 T, M t ≤ 3 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hMc hMd (by linarith) fun s hs hgt ↦ by
      have := hL_ge s hs; have := hP_le s hs
      have : 2 * M s / (1 + M s ^ 2) ≤ 1 := by rw [mul_div_assoc]; linarith [hrat_le (M s)]
      nlinarith
  have hW_ge : ∀ t ∈ Set.Ico 0 T, c₀ ≤ 2 * P t + M t :=
    ge_of_hasDerivWithinAt_nonneg_of_lt ((continuousOn_const.mul hPc).add hMc)
      (fun s hs ↦ ((hPd s hs).const_mul 2).add (hMd s hs))
      (by dsimp [c₀]; linarith [min_le_right (1 / 3) (2 * pNeg 0 + mNeg 0)])
      fun s hs hlt ↦ by
        have hP0' : 0 ≤ P s := (hnn s hs).1
        have hM0' : 0 ≤ M s := (hnn s hs).2
        have hLs := hL_le s hs
        have hMc0 : M s ≤ 1 / 3 := by
          have : 2 * P s + M s < c₀ := hlt
          linarith [min_le_left (1 / 3) (2 * pNeg 0 + mNeg 0)]
        have hden : 1 + M s ^ 2 ≤ 10 / 9 := by nlinarith
        have hdiv : 7 / 2 ≤ 4 / (1 + M s ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have hge0 := add_nonneg (mul_nonneg (by linarith : 0 ≤ 8 - 2 * L s) hP0')
          (mul_nonneg (by linarith : 0 ≤ 4 / (1 + M s ^ 2) - L s) hM0')
        have hW_d : 2 * (-L s * P s + M s / (1 + M s ^ 2)) +
            (-L s * M s + 8 * P s + 2 * M s / (1 + M s ^ 2)) =
            (8 - 2 * L s) * P s + (4 / (1 + M s ^ 2) - L s) * M s := by ring
        linarith
  have hM_ge : ∀ t ∈ Set.Ico 0 T, c₁ ≤ M t :=
    ge_of_hasDerivWithinAt_nonneg_of_lt hMc hMd
      (by dsimp [c₁]; linarith [min_le_right (c₀ / 4) (mNeg 0)])
      fun s hs hlt ↦ by
        have := hL_le s hs; have := hW_ge s hs; have := (hnn s hs).2
        have : M s < c₀ / 4 := lt_of_lt_of_le hlt (min_le_left (c₀ / 4) (mNeg 0))
        have : 0 ≤ 2 * M s / (1 + M s ^ 2) := div_nonneg (by linarith) (by positivity)
        nlinarith
  have hP_ge : ∀ t ∈ Set.Ico 0 T, c₂ ≤ P t :=
    ge_of_hasDerivWithinAt_nonneg_of_lt hPc hPd
      (by dsimp [c₂]; linarith [min_le_left (pNeg 0) (c₁ / 40)])
      fun s hs hlt ↦ by
        have := hL_le s hs; have := (hnn s hs).1; have := hM_ge s hs; have := hM_le s hs
        have : P s < c₁ / 40 := lt_of_lt_of_le hlt (min_le_right (pNeg 0) (c₁ / 40))
        have : 1 + M s ^ 2 ≤ 10 := by nlinarith
        have : c₁ / 10 ≤ M s / (1 + M s ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        nlinarith
  exact fun t ht ↦
    ⟨hL_ge t ht, hL_le t ht, hP_le t ht, hM_le t ht, hW_ge t ht, hM_ge t ht, hP_ge t ht⟩

private lemma het_trap {T : ℝ} {γ : ℝ → E3}
    (hγ0 : γ 0 = (pNeg 0, mNeg 0, lamNeg 0))
    (hγ : ∀ t ∈ Set.Ico 0 T, γ t ∈ hetU ∧ HasDerivWithinAt γ (hetVF (γ t)) (Set.Ici 0) t) :
    let c₀ := min (1 / 3) (2 * pNeg 0 + mNeg 0)
    let c₁ := min (c₀ / 4) (mNeg 0)
    let c₂ := min (pNeg 0) (c₁ / 40)
    ∀ t ∈ Set.Ico 0 T, γ t ∈ hetK ∧ c₁ ≤ (γ t).2.1 ∧ c₂ ≤ (γ t).1 := by
  intro c₀ c₁ c₂
  obtain ⟨hp0_lo, _, hm0_lo, _, _, _⟩ := hetNeg_spec.2.2
  have hc0 : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hc1 : 0 < c₁ := lt_min (by positivity) (by linarith)
  have hc2 : 0 < c₂ := lt_min (by linarith) (by positivity)
  have hpos : ∀ t ∈ Set.Ico 0 T, 0 < (γ t).1 ∧ 0 < (γ t).2.1 := fun t ht ↦ by
    by_contra hnot
    have hbad : (γ t).1 ≤ 0 ∨ (γ t).2.1 ≤ 0 := by
      rcases le_or_gt (γ t).1 0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (not_lt.mp fun h2 ↦ hnot ⟨h1, h2⟩)
    have hcont : ContinuousOn γ (Set.Icc 0 t) := fun s hs ↦
      (hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hPc := continuous_fst.comp_continuousOn hcont
    have hMc := (continuous_fst.comp continuous_snd).comp_continuousOn hcont
    let S : Set ℝ := {s ∈ Set.Icc 0 t | (γ s).1 ≤ 0 ∨ (γ s).2.1 ≤ 0}
    have hS_closed : IsClosed S := by
      rw [show S = (Set.Icc 0 t ∩ (fun s ↦ (γ s).1) ⁻¹' Set.Iic 0) ∪
          (Set.Icc 0 t ∩ (fun s ↦ (γ s).2.1) ⁻¹' Set.Iic 0) by
        ext s; simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Set.mem_ofPred_eq]; tauto]
      exact (hPc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hMc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let ts := sInf S
    have hmem : ts ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hbad⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hts_pos : 0 < ts := lt_of_le_of_ne hmem.1.1 fun h ↦ by
      have hz := h.symm ▸ hmem.2; rw [hγ0] at hz; rcases hz with h1 | h2 <;> linarith
    have hnn : ∀ s ∈ Set.Ico 0 ts, 0 ≤ (γ s).1 ∧ 0 ≤ (γ s).2.1 := fun s hs ↦ by
      by_contra hnb
      have hbad_s : (γ s).1 ≤ 0 ∨ (γ s).2.1 ≤ 0 := by
        rcases le_or_gt (γ s).1 0 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (not_lt.mp fun h2 ↦ hnb ⟨h1.le, h2.le⟩)
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hbad_s⟩)
    have hb := het_bounds_of_nonneg_Ico hγ0
      (fun s hs ↦ hγ s ⟨hs.1, lt_of_lt_of_le hs.2 (hmem.1.2.trans ht.2.le)⟩) hnn
    have hnhd : ∀ s ∈ Set.Ioo 0 ts, s ∈ Set.Icc 0 t := fun s hs ↦
      ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
    have hPts : c₂ ≤ (γ ts).1 := ge_of_tendsto ((hPc ts hmem.1).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hts_pos) hnhd)))
      (mem_of_superset (Ioo_mem_nhdsLT hts_pos) fun s hs ↦ (hb s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2)
    have hMts : c₁ ≤ (γ ts).2.1 := ge_of_tendsto ((hMc ts hmem.1).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hts_pos) hnhd)))
      (mem_of_superset (Ioo_mem_nhdsLT hts_pos) fun s hs ↦ (hb s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.1)
    rcases hmem.2 with h1 | h2 <;> linarith
  have hb := het_bounds_of_nonneg_Ico hγ0 hγ fun t ht ↦ ⟨(hpos t ht).1.le, (hpos t ht).2.le⟩
  intro t ht; obtain ⟨hL1, hL2, hP2, hM2, _, hMc1, hPc2⟩ := hb t ht
  exact ⟨⟨⟨(hpos t ht).1.le, hP2⟩, ⟨(hpos t ht).2.le, hM2⟩, ⟨hL1, hL2⟩⟩, hMc1, hPc2⟩

private noncomputable def hetPosData :
    { γ : ℝ → E3 // γ 0 = (pNeg 0, mNeg 0, lamNeg 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ hetU ∧ γ t ∈ hetK ∧ HasDerivAt γ (hetVF (γ t)) t } :=
  let hU : IsOpen hetU := isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioo)
  let hK : IsCompact hetK := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let hKU : hetK ⊆ hetU := fun x hx ↦ by
    simp only [hetK, hetU, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioo] at hx ⊢
    exact ⟨by linarith [hx.1.1], by linarith [hx.2.1.1],
      by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hC1 : ContDiffOn ℝ 1 hetVF hetU := by
    have hdiv : ContDiff ℝ 1 fun v : E3 ↦ v.2.1 / (1 + v.2.1 ^ 2) :=
      (contDiff_fst.comp contDiff_snd).div
        (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
        fun v ↦ ne_of_gt (by positivity)
    have h1 : ContDiff ℝ 1 fun v : E3 ↦ -v.2.2 * v.1 + v.2.1 / (1 + v.2.1 ^ 2) :=
      ((contDiff_snd.comp contDiff_snd).neg.mul contDiff_fst).add hdiv
    have h2 : ContDiff ℝ 1 fun v : E3 ↦ -v.2.2 * v.2.1 + 8 * v.1 + 2 * v.2.1 / (1 + v.2.1 ^ 2) :=
      (((contDiff_snd.comp contDiff_snd).neg.mul (contDiff_fst.comp contDiff_snd)).add
        (contDiff_const.mul contDiff_fst)).add
        (by simpa [mul_div_assoc] using contDiff_const.mul hdiv)
    have h3 : ContDiff ℝ 1 fun v : E3 ↦ v.2.1 * (2 - v.2.2) :=
      (contDiff_fst.comp contDiff_snd).mul (contDiff_const.sub (contDiff_snd.comp contDiff_snd))
    exact (h1.prodMk (h2.prodMk h3)).contDiffOn
  have hx0 : (pNeg 0, mNeg 0, lamNeg 0) ∈ hetU := by
    obtain ⟨hp0, _, hm0, _, hl0, hl1⟩ := hetNeg_spec.2.2
    simp only [hetU, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let h := ODE.existsUnique_globalForward_of_compactTrapping hU hC1 hx0 hK hKU
    fun _ γ _ hγ0 hγ t ht ↦ (het_trap hγ0 hγ t ht).1
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

private noncomputable def P_het (t : ℝ) : ℝ := if t ≤ 0 then pNeg t else (hetPosData.1 t).1
private noncomputable def M_het (t : ℝ) : ℝ := if t ≤ 0 then mNeg t else (hetPosData.1 t).2.1
private noncomputable def lam_het (t : ℝ) : ℝ := if t ≤ 0 then lamNeg t else (hetPosData.1 t).2.2

private lemma hetSol_spec :
    (∀ t : ℝ, HasDerivAt P_het (-lam_het t * P_het t + M_het t / (1 + M_het t ^ 2)) t) ∧
    (∀ t : ℝ, HasDerivAt M_het
      (-lam_het t * M_het t + 8 * P_het t + 2 * M_het t / (1 + M_het t ^ 2)) t) ∧
    (∀ t : ℝ, HasDerivAt lam_het (M_het t * (2 - lam_het t)) t) ∧
    (∀ t : ℝ, 0 < P_het t ∧ P_het t ≤ 1 / 2 ∧ 0 < M_het t ∧ M_het t ≤ 3 ∧
      2 ≤ lam_het t ∧ lam_het t ≤ 7 / 2) ∧
    (∃ c > 0, ∀ t ∈ Set.Ici (0 : ℝ), c ≤ M_het t) ∧ (2 < lam_het 0 ∧ lam_het 0 < 7 / 2) := by
  have hpos0 := hetPosData.2.1
  have hpos_sol := hetPosData.2.2
  have hP_d : ∀ t : ℝ, HasDerivAt P_het (-lam_het t * P_het t + M_het t / (1 + M_het t ^ 2)) t :=
    fun t ↦ by
    have h := hasDerivAt_glue (congrArg Prod.fst hpos0).symm
      (fun s hs ↦ (hetNeg_spec.1 s hs).1)
      (fun s hs ↦ hasFDerivAt_fst.comp_hasDerivAt s (hpos_sol s hs).2.2) (by rw [hpos0]; rfl) t
    dsimp only [hetVF] at h
    rw [show P_het = fun s ↦ if s ≤ 0 then pNeg s else (hetPosData.1 s).1 from rfl]
    rcases le_or_gt t 0 with ht | ht <;>
      simpa [P_het, M_het, lam_het, ht, not_le.mpr] using h
  have hM_d : ∀ t : ℝ, HasDerivAt M_het
      (-lam_het t * M_het t + 8 * P_het t + 2 * M_het t / (1 + M_het t ^ 2)) t := fun t ↦ by
    have h := hasDerivAt_glue (congrArg (fun x : E3 ↦ x.2.1) hpos0).symm
      (fun s hs ↦ (hetNeg_spec.1 s hs).2.1)
      (fun s hs ↦ (hasFDerivAt_fst.comp (hetPosData.1 s) hasFDerivAt_snd).comp_hasDerivAt s
        (hpos_sol s hs).2.2) (by rw [hpos0]; rfl) t
    dsimp only [hetVF] at h
    rw [show M_het = fun s ↦ if s ≤ 0 then mNeg s else (hetPosData.1 s).2.1 from rfl]
    rcases le_or_gt t 0 with ht | ht <;>
      simpa [P_het, M_het, lam_het, ht, not_le.mpr] using h
  have hL_d : ∀ t : ℝ, HasDerivAt lam_het (M_het t * (2 - lam_het t)) t := fun t ↦ by
    have h := hasDerivAt_glue (congrArg (fun x : E3 ↦ x.2.2) hpos0).symm
      (fun s hs ↦ (hetNeg_spec.1 s hs).2.2)
      (fun s hs ↦ (hasFDerivAt_snd.comp (hetPosData.1 s) hasFDerivAt_snd).comp_hasDerivAt s
        (hpos_sol s hs).2.2) (by rw [hpos0]; rfl) t
    dsimp only [hetVF] at h
    rw [show lam_het = fun s ↦ if s ≤ 0 then lamNeg s else (hetPosData.1 s).2.2 from rfl]
    rcases le_or_gt t 0 with ht | ht <;>
      simpa [P_het, M_het, lam_het, ht, not_le.mpr] using h
  have htrap_pos : ∀ t ≥ 0,
      let c₀ := min (1 / 3) (2 * pNeg 0 + mNeg 0)
      let c₁ := min (c₀ / 4) (mNeg 0)
      let c₂ := min (pNeg 0) (c₁ / 40)
      hetPosData.1 t ∈ hetK ∧ c₁ ≤ (hetPosData.1 t).2.1 ∧ c₂ ≤ (hetPosData.1 t).1 := fun t ht ↦
    het_trap (T := t + 1) hpos0
      (fun s hs ↦ ⟨(hpos_sol s hs.1).1, (hpos_sol s hs.1).2.2.hasDerivWithinAt⟩)
      t ⟨ht, by linarith⟩
  let c₀ := min (1 / 3) (2 * pNeg 0 + mNeg 0)
  let c₁ := min (c₀ / 4) (mNeg 0)
  let c₂ := min (pNeg 0) (c₁ / 40)
  obtain ⟨hp0_lo, _, hm0_lo, _, hl0_lo, hl0_hi⟩ := hetNeg_spec.2.2
  have hc0 : 0 < c₀ := lt_min (by norm_num) (by linarith)
  have hc1 : 0 < c₁ := lt_min (by positivity) (by linarith)
  have hc2 : 0 < c₂ := lt_min (by linarith) (by positivity)
  have hbnd : ∀ t : ℝ, 0 < P_het t ∧ P_het t ≤ 1 / 2 ∧ 0 < M_het t ∧ M_het t ≤ 3 ∧
      2 ≤ lam_het t ∧ lam_het t ≤ 7 / 2 := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · obtain ⟨hp1, hp2, hm1, hm2, hl1, hl2⟩ := hetNeg_spec.2.1 t ht
      have hx_pos : 0 < hetX t := Real.exp_pos _
      simp only [P_het, M_het, lam_het, ht, ↓reduceIte]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨hK, hMlo, hPlo⟩ := htrap_pos t ht.le
      simp only [P_het, M_het, lam_het, not_le.mpr ht, ↓reduceIte]
      exact ⟨hc2.trans_le hPlo, hK.1.2, hc1.trans_le hMlo, hK.2.1.2, hK.2.2.1, hK.2.2.2⟩
  refine ⟨hP_d, hM_d, hL_d, hbnd, ⟨c₁, hc1, fun t ht ↦ ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hgt
    · simp only [M_het, le_rfl, ↓reduceIte]; exact min_le_right _ _
    · simp only [M_het, not_le.mpr hgt, ↓reduceIte]; exact (htrap_pos t hgt.le).2.1
  · simp only [lam_het, le_rfl, ↓reduceIte]; exact ⟨by linarith, by linarith⟩

private noncomputable def J_het (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (lam_het s + 8)
private noncomputable def K_hetfn (x : ℝ) : ℝ := Real.exp (-100 * ∫ y in x..1, hVal hetFixed y)

private lemma continuous_lam_het : Continuous lam_het :=
  continuous_iff_continuousAt.mpr fun t ↦ (hetSol_spec.2.2.1 t).continuousAt

private lemma hasDerivAt_J_het (t : ℝ) : HasDerivAt J_het (lam_het t + 8) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_lam_het.add continuous_const).intervalIntegrable 0 t)
    ((continuous_lam_het.add continuous_const).stronglyMeasurableAtFilter volume _)
    (continuous_lam_het.add continuous_const).continuousAt

private lemma continuous_K_hetfn : Continuous K_hetfn := by
  have hh := continuous_hVal hetFixed
  have hi0 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hh.intervalIntegrable a b) 1
  have hi : Continuous fun x : ℝ ↦ ∫ y in x..1, hVal hetFixed y := by
    convert hi0.neg using 1; ext x; rw [intervalIntegral.integral_symm]; rfl
  exact Real.continuous_exp.comp (continuous_const.mul hi)

private lemma exp_J_het_neg {t : ℝ} (ht : t ≤ 0) :
    Real.exp (J_het t) = hetX t ^ 23 * K_hetfn (hetX t) := by
  let G : ℝ → ℝ := fun s ↦ 23 / 2 * s - 100 * ∫ y in hetX s..1, hVal hetFixed y
  have hh := continuous_hVal hetFixed
  have hG_d : ∀ s : ℝ, HasDerivAt G (lamNeg s + 8) s := fun s ↦ by
    have hi := (intervalIntegral.integral_hasDerivAt_left (hh.intervalIntegrable (hetX s) 1)
      (hh.stronglyMeasurableAtFilter volume _) hh.continuousAt).comp s (hasDerivAt_hetX s)
    refine (((hasDerivAt_id' s).const_mul (23 / 2 : ℝ)).sub (hi.const_mul 100)).congr_deriv ?_
    rw [lamNeg, etaNeg]; ring
  have hG_int : ∀ s ∈ Set.uIcc t 0, HasDerivAt G (lam_het s + 8) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    simpa only [lam_het, hs.2, ↓reduceIte] using hG_d s
  have hJ : J_het t = G t := by
    have hint : IntervalIntegrable (fun s ↦ lam_het s + 8) volume t 0 :=
      (continuous_lam_het.add continuous_const).intervalIntegrable t 0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_int hint
    have hG0 : G 0 = 0 := by simp [G, hetX]
    rw [J_het, intervalIntegral.integral_symm, hftc, hG0, zero_sub, neg_neg]
  rw [hJ, show G t = 23 * (t / 2) + -100 * ∫ y in hetX t..1, hVal hetFixed y by dsimp [G]; ring,
    Real.exp_add, K_hetfn, hetX, ← Real.exp_nat_mul]; rfl

private lemma K_hetfn_ratio_bounds {x z : ℝ} (hx : x ∈ I01) (hz : z ∈ I01) :
    1 ≤ K_hetfn (x * z) / K_hetfn x ∧ K_hetfn (x * z) / K_hetfn x ≤ 10 / 9 := by
  have hh := continuous_hVal hetFixed
  have hxz_le : x * z ≤ x := mul_le_of_le_one_right hx.1 hz.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := volume) (x * z) x) (hh.intervalIntegrable (μ := volume) x 1)
  have hdiff : (-100 * ∫ y in (x * z)..1, hVal hetFixed y) -
      (-100 * ∫ y in x..1, hVal hetFixed y) = 100 * ∫ y in (x * z)..x, (-hVal hetFixed y) := by
    rw [← hadj, intervalIntegral.integral_neg]; ring
  rw [K_hetfn, K_hetfn, ← Real.exp_sub, hdiff]
  refine ⟨Real.one_le_exp (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hxz_le
      fun y _ ↦ by linarith [hetFixed_h_neg y])), ?_⟩
  have hmono : ∫ y in (x * z)..x, (-hVal hetFixed y) ≤
      ∫ _ in (x * z)..x, (1 / 1000 : ℝ) := intervalIntegral.integral_mono_on hxz_le
    (hh.neg.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun y _ ↦ by
      linarith [(abs_le.mp (hetFixed_uw_bounds y).2.2.1).1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : x - x * z ≤ 1 := by nlinarith [hx.1, hx.2, hz.1, hz.2]
  have hexp_le : Real.exp (100 * ∫ y in (x * z)..x, (-hVal hetFixed y)) ≤ Real.exp (1 / 10) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h910 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have h109 : Real.exp (1 / 10) ≤ 10 / 9 := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (1 / 10) * 9 = 10 * (Real.exp (1 / 10) * (9 / 10)) := by ring
      _ ≤ 10 * (Real.exp (1 / 10) * (Real.exp (1 / 10))⁻¹) := by gcongr
      _ = 10 := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  exact hexp_le.trans h109

private noncomputable def qTil : ℕ → ℝ → ℝ
  | 0, x => 2 * ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) *
      (mTil hetFixed (x * z) / (1 + (x * z) ^ 2 * mTil hetFixed (x * z) ^ 2))
  | k + 1, x =>
      16 * ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * qTil k (x * z)

private lemma int_pow23 : ∫ z in (0 : ℝ)..1, z ^ 23 = (1 / 24 : ℝ) := by
  rw [integral_pow]; norm_num

private noncomputable def hetLeft0F (y : ℝ) : ℝ :=
  mTil hetFixed y / (1 + y ^ 2 * mTil hetFixed y ^ 2)

private lemma qTil_step {c b_lo b_hi : ℝ} {F : ℝ → ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b_lo)
    (hF : Continuous F) (hFb : ∀ y ∈ I01, b_lo ≤ F y ∧ F y ≤ b_hi) :
    let Q := fun x ↦
      c * ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z)
    Continuous Q ∧
      ∀ x ∈ I01, c / 24 * b_lo ≤ Q x ∧ Q x ≤ c / 24 * (10 / 9) * b_hi := by
  intro Q
  have hK := continuous_K_hetfn
  have hK_pos : ∀ y : ℝ, K_hetfn y ≠ 0 := fun y ↦ (Real.exp_pos _).ne'
  have h2 : Continuous fun p : ℝ × ℝ ↦
      p.2 ^ 23 * (K_hetfn (p.1 * p.2) / K_hetfn p.1) * F (p.1 * p.2) := by
    fun_prop (disch := intro p; exact hK_pos p.1)
  refine ⟨continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1),
    fun x hx ↦ ?_⟩
  have hI : Continuous fun z : ℝ ↦ z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z) := by
    fun_prop (disch := intro z; exact hK_pos x)
  have hlo : ∫ z in (0 : ℝ)..1, z ^ 23 * b_lo ≤
      ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z) :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_pow 23).mul continuous_const).intervalIntegrable 0 1)
      (hI.intervalIntegrable 0 1) fun z hz ↦ by
      obtain ⟨hK1, _⟩ := K_hetfn_ratio_bounds hx hz
      have hxz : x * z ∈ I01 := ⟨mul_nonneg hx.1 hz.1, by nlinarith [hx.1, hx.2, hz.1, hz.2]⟩
      obtain ⟨hF1, _⟩ := hFb (x * z) hxz
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_mul b_lo ▸ mul_le_mul hK1 hF1 hb (by linarith))
        (pow_nonneg hz.1 23)
  have hhi : ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z) ≤
      ∫ z in (0 : ℝ)..1, z ^ 23 * ((10 / 9 : ℝ) * b_hi) :=
    intervalIntegral.integral_mono_on zero_le_one (hI.intervalIntegrable 0 1)
      (((continuous_pow 23).mul continuous_const).intervalIntegrable 0 1) fun z hz ↦ by
      obtain ⟨_, hK2⟩ := K_hetfn_ratio_bounds hx hz
      have hxz : x * z ∈ I01 := ⟨mul_nonneg hx.1 hz.1, by nlinarith [hx.1, hx.2, hz.1, hz.2]⟩
      obtain ⟨hF1, hF2⟩ := hFb (x * z) hxz
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hK2 hF2 (hb.trans hF1) (by norm_num))
        (pow_nonneg hz.1 23)
  rw [intervalIntegral.integral_mul_const, int_pow23] at hlo hhi
  have h1 := mul_le_mul_of_nonneg_left hlo hc
  have h2 := mul_le_mul_of_nonneg_left hhi hc
  exact ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩

private lemma hetLeft0F_spec :
    Continuous hetLeft0F ∧ ∀ y ∈ I01, (1 / 800 : ℝ) ≤ hetLeft0F y ∧ hetLeft0F y ≤ 1 / 100 := by
  have hm := continuous_mTil hetFixed
  refine ⟨hm.div (continuous_const.add ((continuous_id.pow 2).mul (hm.pow 2)))
    fun _ ↦ ne_of_gt (by positivity), fun y hy ↦ ?_⟩
  obtain ⟨_, _, _, hm1, hm2⟩ := hetFixed_uw_bounds y
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hm2_sq : mTil hetFixed y ^ 2 ≤ 1 := by nlinarith
  have hden2 : 1 + y ^ 2 * mTil hetFixed y ^ 2 ≤ 2 := by nlinarith
  have hden1 : 1 ≤ 1 + y ^ 2 * mTil hetFixed y ^ 2 := le_add_of_nonneg_right (by positivity)
  rw [hetLeft0F]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

private lemma qTil_spec (k : ℕ) :
    Continuous (qTil k) ∧
      ∀ x ∈ I01, (1 / 9600 : ℝ) * (2 / 3) ^ k ≤ qTil k x ∧ qTil k x ≤ (4 / 5) ^ k / 1000 := by
  induction k with
  | zero =>
    obtain ⟨hc, hb⟩ :=
      qTil_step (c := 2) (by norm_num) (by norm_num) hetLeft0F_spec.1 hetLeft0F_spec.2
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hb x hx
    dsimp only [hetLeft0F] at h1 h2
    simp only [qTil, pow_zero, mul_one] at *
    exact ⟨by linarith, by linarith⟩
  | succ k ih =>
    obtain ⟨hc, hb⟩ := qTil_step (c := 16) (by norm_num) (by positivity) ih.1 ih.2
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hb x hx
    have hpow : (0 : ℝ) ≤ (4 / 5) ^ k := by positivity
    simp only [qTil] at *
    rw [pow_succ, pow_succ]
    exact ⟨by linarith, by linarith⟩

private noncomputable def pSeq : ℕ → ℝ → ℝ
  | 0, t => if t ≤ 0 then hetX t * qTil 0 (hetX t)
      else Real.exp (-J_het t) *
        (qTil 0 1 + ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * (M_het s / (1 + M_het s ^ 2)))
  | k + 1, t => if t ≤ 0 then hetX t * qTil (k + 1) (hetX t)
      else Real.exp (-J_het t) *
        (qTil (k + 1) 1 + ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * (8 * pSeq k s))

private noncomputable def hetSrc : ℕ → ℝ → ℝ
  | 0, s => M_het s / (1 + M_het s ^ 2)
  | k + 1, s => 8 * pSeq k s

private lemma hetLeft_deriv {q F src : ℝ → ℝ} {c : ℝ} (hF : Continuous F)
    (hq : ∀ x ∈ I01, q x =
      c * ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z))
    (hsrc : ∀ s ≤ 0, c / 2 * (hetX s * F (hetX s)) = src s) (t : ℝ) (ht : t ≤ 0) :
    HasDerivWithinAt (fun s ↦ hetX s * q (hetX s))
      (-(lam_het t + 8) * (hetX t * q (hetX t)) + src t) (Set.Iic 0) t := by
  let g : ℝ → ℝ := fun s ↦
    c * Real.exp (-J_het s) * ∫ y in (0 : ℝ)..hetX s, y ^ 23 * K_hetfn y * F y
  have heq : ∀ s ∈ Set.Iic (0 : ℝ), g s = hetX s * q (hetX s) := fun s hs ↦ by
    have hx_pos : 0 < hetX s := Real.exp_pos _
    have hx_mem : hetX s ∈ I01 :=
      ⟨hx_pos.le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hs zero_le_two)⟩
    rw [hq (hetX s) hx_mem]
    have hfun :
        (fun z : ℝ ↦ z ^ 23 * (K_hetfn (hetX s * z) / K_hetfn (hetX s)) * F (hetX s * z)) =
        fun z ↦ (hetX s ^ 23 * K_hetfn (hetX s))⁻¹ *
          ((hetX s * z) ^ 23 * K_hetfn (hetX s * z) * F (hetX s * z)) := by
      ext z; have h1 : hetX s ≠ 0 := hx_pos.ne'
      have h2 : K_hetfn (hetX s) ≠ 0 := (Real.exp_pos _).ne'
      rw [mul_pow]; field_simp
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun y ↦ y ^ 23 * K_hetfn y * F y) hx_pos.ne', smul_eq_mul, mul_zero, mul_one,
      ← exp_J_het_neg hs, ← Real.exp_neg]
    dsimp [g]; have hne : hetX s ≠ 0 := hx_pos.ne'; field_simp [hne]
  have hI : Continuous fun y : ℝ ↦ y ^ 23 * K_hetfn y * F y :=
    ((continuous_pow 23).mul continuous_K_hetfn).mul hF
  have hg_d : HasDerivAt g (-(lam_het t + 8) * g t +
      c * Real.exp (-J_het t) *
        (hetX t ^ 23 * K_hetfn (hetX t) * F (hetX t) * (1 / 2 * hetX t))) t := by
    have h1 := ((hasDerivAt_J_het t).neg.exp).const_mul c
    convert (h1.mul (int_hetX_hasDerivAt hI t)).congr_deriv ?_ using 1
    dsimp [g]; ring
  have hd_eq : -(lam_het t + 8) * g t +
      c * Real.exp (-J_het t) *
        (hetX t ^ 23 * K_hetfn (hetX t) * F (hetX t) * (1 / 2 * hetX t)) =
      -(lam_het t + 8) * (hetX t * q (hetX t)) + src t := by
    rw [heq t ht, ← exp_J_het_neg ht]
    have hcan : Real.exp (-J_het t) * Real.exp (J_het t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = -(lam_het t + 8) * (hetX t * q (hetX t)) +
          (Real.exp (-J_het t) * Real.exp (J_het t)) * (c / 2 * (hetX t * F (hetX t))) := by ring
      _ = -(lam_het t + 8) * (hetX t * q (hetX t)) + src t := by rw [hcan, one_mul, hsrc t ht]
  exact ((hg_d.congr_deriv hd_eq).hasDerivWithinAt).congr (fun s hs ↦ (heq s hs).symm)
    (heq t ht).symm

private lemma continuous_exp_J_het : Continuous fun u : ℝ ↦ Real.exp (J_het u) :=
  Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_J_het u).continuousAt)

private lemma pSeq_step_spec {q F src : ℝ → ℝ} {c B : ℝ} (hB : 0 < B) (hF : Continuous F)
    (hq : ∀ x ∈ I01, q x =
      c * ∫ z in (0 : ℝ)..1, z ^ 23 * (K_hetfn (x * z) / K_hetfn x) * F (x * z))
    (hq_bnd : ∀ x ∈ I01, 0 < q x ∧ q x ≤ B)
    (hsrc_left : ∀ s ≤ 0, c / 2 * (hetX s * F (hetX s)) = src s)
    (hsrc_cont : Continuous src) (hsrc_bnd : ∀ t, 0 < src t ∧ src t ≤ 10 * B) :
    let p : ℝ → ℝ := fun t ↦ if t ≤ 0 then hetX t * q (hetX t) else
      Real.exp (-J_het t) * (q 1 + ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * src s)
    (∀ t : ℝ, HasDerivAt p (-(lam_het t + 8) * p t + src t) t) ∧
    (∀ t : ℝ, 0 < p t ∧ p t ≤ B) := by
  intro p
  have hL := hetLeft_deriv hF hq hsrc_left
  have hR : ∀ t ≥ 0, HasDerivAt
      (fun s ↦ Real.exp (-J_het s) * (q 1 + ∫ u in (0 : ℝ)..s, Real.exp (J_het u) * src u))
      (-(lam_het t + 8) * (Real.exp (-J_het t) *
        (q 1 + ∫ u in (0 : ℝ)..t, Real.exp (J_het u) * src u)) + src t) t := fun t _ ↦ by
    have hint : Continuous fun u ↦ Real.exp (J_het u) * src u := continuous_exp_J_het.mul hsrc_cont
    have h1 := (hasDerivAt_J_het t).neg.exp
    have h2 := (hasDerivAt_const t (q 1)).add (intervalIntegral.integral_hasDerivAt_right
      (hint.intervalIntegrable 0 t) (hint.stronglyMeasurableAtFilter volume _) hint.continuousAt)
    convert (h1.mul h2).congr_deriv ?_ using 1
    have hcan : Real.exp (-J_het t) * Real.exp (J_het t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [Pi.neg_apply, Pi.add_apply]
    calc _ = -(lam_het t + 8) * (Real.exp (-J_het t) *
          (q 1 + ∫ u in (0 : ℝ)..t, Real.exp (J_het u) * src u)) +
          (Real.exp (-J_het t) * Real.exp (J_het t)) * src t := by ring
      _ = -(lam_het t + 8) * (Real.exp (-J_het t) *
            (q 1 + ∫ u in (0 : ℝ)..t, Real.exp (J_het u) * src u)) + src t := by rw [hcan, one_mul]
  have h0 : hetX 0 * q (hetX 0) =
      Real.exp (-J_het 0) * (q 1 + ∫ u in (0 : ℝ)..0, Real.exp (J_het u) * src u) := by
    simp [hetX, J_het]
  have hd : ∀ t : ℝ, HasDerivAt p (-(lam_het t + 8) * p t + src t) t := fun t ↦ by
    have hg := hasDerivAt_glue h0 hL hR (by rw [h0]) t
    by_cases ht : t ≤ 0 <;> simpa [p, ht] using hg
  refine ⟨hd, fun t ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · have hx_pos : 0 < hetX t := Real.exp_pos _
    have hx_mem : hetX t ∈ I01 :=
      ⟨hx_pos.le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht zero_le_two)⟩
    obtain ⟨hq1, hq2⟩ := hq_bnd (hetX t) hx_mem
    simp only [p, ht, ↓reduceIte]
    exact ⟨mul_pos hx_pos hq1, by nlinarith [hx_mem.2]⟩
  · have hcont_e : Continuous fun s ↦ Real.exp (J_het s) * src s :=
      continuous_exp_J_het.mul hsrc_cont
    have hint_ge : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * src s :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hsrc_bnd s).1.le
    obtain ⟨hq1_lo, hq1_hi⟩ := hq_bnd 1 ⟨zero_le_one, le_rfl⟩
    have hint_le :
        ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * src s ≤ B * (Real.exp (J_het t) - 1) := by
      have hI : IntervalIntegrable (fun s ↦ B * (Real.exp (J_het s) * (lam_het s + 8)))
          volume 0 t :=
        (continuous_const.mul (continuous_exp_J_het.mul
          (continuous_lam_het.add continuous_const))).intervalIntegrable 0 t
      have hm := intervalIntegral.integral_mono_on ht.le (hcont_e.intervalIntegrable 0 t) hI
        fun s _ ↦ by
          have hl := (hetSol_spec.2.2.2.1 s).2.2.2.2.1
          calc Real.exp (J_het s) * src s ≤ Real.exp (J_het s) * (10 * B) :=
                mul_le_mul_of_nonneg_left (hsrc_bnd s).2 (Real.exp_pos _).le
            _ = B * (Real.exp (J_het s) * 10) := by ring
            _ ≤ B * (Real.exp (J_het s) * (lam_het s + 8)) := by gcongr; linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hasDerivAt_J_het s).exp)
        ((continuous_exp_J_het.mul (continuous_lam_het.add continuous_const)).intervalIntegrable
          0 t)
      rw [show J_het 0 = 0 by simp [J_het], Real.exp_zero] at hftc
      rw [intervalIntegral.integral_const_mul, hftc] at hm; exact hm
    simp only [p, not_le.mpr ht, ↓reduceIte]
    have hcan : Real.exp (-J_het t) * Real.exp (J_het t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact ⟨mul_pos (Real.exp_pos _) (by linarith), by
      calc Real.exp (-J_het t) * (q 1 + ∫ s in (0 : ℝ)..t, Real.exp (J_het s) * src s)
          ≤ Real.exp (-J_het t) * (B + B * (Real.exp (J_het t) - 1)) := by gcongr
        _ = B * (Real.exp (-J_het t) * Real.exp (J_het t)) := by ring
        _ = B := by rw [hcan, mul_one]⟩

private lemma pSeq_spec (k : ℕ) :
    (∀ t : ℝ, HasDerivAt (pSeq k) (-(lam_het t + 8) * pSeq k t + hetSrc k t) t) ∧
    (∀ t : ℝ, 0 < pSeq k t ∧ pSeq k t ≤ (4 / 5 : ℝ) ^ k / 20) := by
  have hM_cont : Continuous M_het :=
    continuous_iff_continuousAt.mpr fun t ↦ (hetSol_spec.2.1 t).continuousAt
  induction k with
  | zero =>
    have hsrc_cont : Continuous (hetSrc 0) :=
      hM_cont.div (continuous_const.add (hM_cont.pow 2)) fun _ ↦ ne_of_gt (by positivity)
    have hsrc_bnd : ∀ t : ℝ, 0 < hetSrc 0 t ∧ hetSrc 0 t ≤ 10 * (1 / 20 : ℝ) := fun t ↦ by
      obtain ⟨_, _, hMlo, _, _⟩ := hetSol_spec.2.2.2.1 t
      exact ⟨div_pos hMlo (by positivity),
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (M_het t - 1)])⟩
    have hq_bnd : ∀ x ∈ I01, 0 < qTil 0 x ∧ qTil 0 x ≤ (1 / 20 : ℝ) := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := qTil_spec 0 |>.2 x hx
      exact ⟨by linarith, by linarith⟩
    exact pSeq_step_spec (by norm_num) hetLeft0F_spec.1 (fun _ _ ↦ rfl) hq_bnd
      (fun s hs ↦ by
        have hm_eq : mNeg s = hetX s * mTil hetFixed (hetX s) := by
          rw [mNeg, uNeg, wNeg, mTil]; ring
        simp only [hetLeft0F, M_het, hs, ↓reduceIte, hm_eq]; ring)
      hsrc_cont hsrc_bnd
  | succ k ih =>
    have hp_cont : Continuous (pSeq k) :=
      continuous_iff_continuousAt.mpr fun t ↦ (ih.1 t).continuousAt
    have hsrc_bnd : ∀ t : ℝ, 0 < hetSrc (k + 1) t ∧
        hetSrc (k + 1) t ≤ 10 * ((4 / 5 : ℝ) ^ (k + 1) / 20) := fun t ↦ by
      obtain ⟨hp1, hp2⟩ := ih.2 t
      exact ⟨mul_pos (by norm_num) hp1, by
        calc hetSrc (k + 1) t = 8 * pSeq k t := rfl
          _ ≤ 8 * ((4 / 5 : ℝ) ^ k / 20) := by linarith
          _ = 10 * ((4 / 5 : ℝ) ^ (k + 1) / 20) := by rw [pow_succ]; ring⟩
    have hq_bnd : ∀ x ∈ I01, 0 < qTil (k + 1) x ∧ qTil (k + 1) x ≤ (4 / 5 : ℝ) ^ (k + 1) / 20 :=
      fun x hx ↦ by
      obtain ⟨h1, h2⟩ := (qTil_spec (k + 1)).2 x hx
      have hpos : (0 : ℝ) < 1 / 9600 * (2 / 3) ^ (k + 1) := by positivity
      exact ⟨hpos.trans_le h1, by linarith⟩
    exact pSeq_step_spec (by positivity) (qTil_spec k).1 (fun _ _ ↦ rfl) hq_bnd
      (fun s hs ↦ by
        change 16 / 2 * (hetX s * qTil k (hetX s)) = 8 * pSeq k s
        cases k <;> simp only [pSeq, hs, ↓reduceIte] <;> ring)
      (continuous_const.mul hp_cont) hsrc_bnd

private lemma eq_zero_of_bounded_deriv_neg_mul {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (-lam_het t * f t) t) (hb : ∀ t : ℝ, |f t| ≤ C) :
    ∀ t : ℝ, f t = 0 := by
  let L : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, lam_het s
  have hL : ∀ t : ℝ, HasDerivAt L (lam_het t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_lam_het.intervalIntegrable 0 t)
      (continuous_lam_het.stronglyMeasurableAtFilter volume _) continuous_lam_het.continuousAt
  have hconst : ∀ t : ℝ, f t * Real.exp (L t) = f 0 := fun t ↦ by
    have h0 := is_const_of_deriv_eq_zero
      (fun s ↦ ((hf s).mul (hL s).exp).differentiableAt)
      (fun s ↦ (((hf s).mul (hL s).exp).congr_deriv (by ring :
        (-lam_het s * f s) * Real.exp (L s) + f s * (Real.exp (L s) * lam_het s) = 0)).deriv)
      t 0
    simpa [L] using h0
  have hf0 : f 0 = 0 := by_contra fun hne ↦ by
    have hpos : 0 < |f 0| := abs_pos.mpr hne
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |f 0|)
    have hint := intervalIntegral.integral_mono_on (neg_nonpos.mpr (Nat.cast_nonneg n))
      (intervalIntegrable_const (μ := volume)) (continuous_lam_het.intervalIntegrable _ 0)
      fun s _ ↦ (hetSol_spec.2.2.2.1 s).2.2.2.2.1
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm] at hint
    have hLt : L (-(n : ℝ)) ≤ -(2 * (n : ℝ)) := by dsimp [L]; linarith
    have hexp_le : Real.exp (L (-(n : ℝ))) ≤ 1 / (1 + 2 * (n : ℝ)) := by
      rw [one_div]; refine (Real.exp_le_exp.mpr hLt).trans_eq (Real.exp_neg _) |>.trans ?_
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
        (by linarith [Real.add_one_le_exp (2 * (n : ℝ))])
    have hbd : |f 0| ≤ C / (1 + 2 * (n : ℝ)) := by
      rw [← hconst (-(n : ℝ)), abs_mul, abs_of_pos (Real.exp_pos _), div_eq_mul_one_div]
      exact mul_le_mul (hb _) hexp_le (Real.exp_pos _).le hC
    have hdiv := (div_lt_iff₀ hpos).mp hn
    have hdiv2 : C / (1 + 2 * (n : ℝ)) < |f 0| := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  intro t; exact (mul_eq_zero.mp (hf0 ▸ hconst t)).resolve_right (Real.exp_pos _).ne'

/-- Non-stationary witness for the dynamic aging-and-damage model with `m0 = 1`, `kN = 0`,
`k2 = 1`, `KM = 1`, `kPlus = 4`, `beta i = 1`, `mu i = 2`, strictly decreasing clearance rates
`2 < lam 0 i < 7 / 2` converging exponentially to `2`, positive aggregates `p t i > 0`, and
uniformly bounded-below positive aggregate mass. -/
theorem exists_dynamicClearanceSol_decreasing_witness :
    ∃ (m0 k2 KM kPlus : ℝ) (beta mu : ℕ → ℝ) (p lam : ℝ → ℕ → ℝ),
      0 < m0 ∧ 0 < k2 ∧ 0 < KM ∧ 0 < kPlus ∧
      (∀ i ≥ 2, 0 < beta i) ∧ (∀ i ≥ 2, 0 < mu i) ∧
      IsDynamicClearanceSol m0 0 k2 KM kPlus beta mu p lam ∧
      (∀ t : ℝ, ∀ i ≥ 2, 0 < p t i) ∧
      (∀ t : ℝ, 0 < aggMass (p t)) ∧
      (∃ c > 0, ∀ t ∈ Set.Ici (0 : ℝ), c ≤ aggMass (p t)) ∧
      (∀ i ≥ 2, mu i < lam 0 i) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ p t (k + 2))) ∧
      (∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2))) ∧
      (∃ u : ℕ → ℝ, Summable u ∧ ∀ (k : ℕ) (t : ℝ),
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t‖ ≤ u k) ∧
      (∀ t : ℝ, ∃ L : ℝ, ∀ i ≥ 2, |lam t i| ≤ L) ∧
      (∀ i ≥ 2, AntitoneOn (fun t ↦ lam t i) (Set.Ici 0) ∧
        Tendsto (fun t ↦ lam t i) atTop (nhds (mu i))) := by
  let pHet : ℝ → ℕ → ℝ := fun t i ↦ if i < 2 then 0 else pSeq (i - 2) t
  let u : ℕ → ℝ := fun k ↦ 2 * ((k + 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ k
  have hu : Summable u := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (4 / 5 : ℝ)) (by norm_num)).summable
    have h2 := summable_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
    rw [show u = fun k : ℕ ↦ 2 * ((k : ℝ) * (4 / 5 : ℝ) ^ k) + 4 * (4 / 5 : ℝ) ^ k by
      ext k; dsimp [u]; push_cast; ring]
    exact (h1.mul_left 2).add (h2.mul_left 4)
  have hp_eq : ∀ k t, pHet t (k + 2) = pSeq k t := fun k t ↦ by simp [pHet]
  have hderiv : ∀ k t, HasDerivAt (fun s ↦ pHet s (k + 2))
      (-(lam_het t + 8) * pSeq k t + hetSrc k t) t := fun k t ↦ by
    simpa only [hp_eq k] using (pSeq_spec k).1 t
  have hdom_a : ∀ k t, ((k + 2 : ℕ) : ℝ) * |deriv (fun s ↦ pHet s (k + 2)) t| ≤ u k := fun k t ↦ by
    rw [(hderiv k t).deriv]
    have hl := (hetSol_spec.2.2.2.1 t).2.2.2.2.1; have hu' := (hetSol_spec.2.2.2.1 t).2.2.2.2.2
    have hpk := (pSeq_spec k).2 t
    have hsrc_bd : 0 ≤ hetSrc k t ∧ hetSrc k t ≤ 1 / 2 * (4 / 5 : ℝ) ^ k := by
      cases k with
      | zero =>
        exact ⟨div_nonneg (hetSol_spec.2.2.2.1 t).2.2.1.le (by positivity),
          (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (M_het t - 1)])⟩
      | succ n =>
        obtain ⟨hp1, hp2⟩ := (pSeq_spec n).2 t
        exact ⟨by dsimp [hetSrc]; linarith, by dsimp [hetSrc]; rw [pow_succ]; linarith⟩
    have hda : |-(lam_het t + 8) * pSeq k t + hetSrc k t| ≤ 2 * (4 / 5 : ℝ) ^ k := by
      rw [abs_le]; constructor <;> nlinarith [hpk.1, hpk.2, hsrc_bd.1, hsrc_bd.2]
    have hm := mul_le_mul_of_nonneg_left hda (Nat.cast_nonneg (α := ℝ) (k + 2))
    dsimp [u]; linarith
  have hdom : ∀ k t, ‖((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ pHet s (k + 2)) t‖ ≤ u k := fun k t ↦ by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 2))] using
      hdom_a k t
  have hp_sum : ∀ t, Summable fun k : ℕ ↦ pHet t (k + 2) := fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ (hp_eq k t ▸ (pSeq_spec k).2 t).1.le)
      (fun k ↦ hp_eq k t ▸ (pSeq_spec k).2 t |>.2)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const 20)
  have hm_sum_40 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((4 / 5 : ℝ) ^ k / 20) := by
    convert hu.div_const 40 using 1; ext k; dsimp [u]; ring
  have hm_sum : ∀ t, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pHet t (k + 2) := fun t ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hp_eq k t ▸ (pSeq_spec k).2 t).1.le)
      (fun k ↦ mul_le_mul_of_nonneg_left (hp_eq k t ▸ (pSeq_spec k).2 t).2 (by positivity))
      hm_sum_40
  have hP_d : ∀ t : ℝ, HasDerivAt (fun s ↦ aggNumber (pHet s))
      (-lam_het t * aggNumber (pHet t) + M_het t / (1 + M_het t ^ 2)) t := fun t ↦ by
    have hdp_bd : ∀ k s, ‖-(lam_het s + 8) * pSeq k s + hetSrc k s‖ ≤ u k := fun k s ↦ by
      rw [← (hderiv k s).deriv, Real.norm_eq_abs]
      exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_cast; omega : (1 : ℝ) ≤ _)).trans
        (hdom_a k s)
    have ht := hasDerivAt_tsum hu (fun k s ↦ hderiv k s) hdp_bd (hp_sum 0) t
    have hdp_sum := Summable.of_norm_bounded hu (hdp_bd · t)
    have hp_s : Summable fun k ↦ pSeq k t := by simpa only [hp_eq] using hp_sum t
    have htail : (∑' n : ℕ, (-(lam_het t + 8) * pSeq (n + 1) t + hetSrc (n + 1) t)) =
        -(lam_het t + 8) * (∑' n : ℕ, pSeq (n + 1) t) + 8 * ∑' n : ℕ, pSeq n t := by
      change (∑' n : ℕ, (-(lam_het t + 8) * pSeq (n + 1) t + 8 * pSeq n t)) = _
      rw [(((summable_nat_add_iff 1).2 hp_s).mul_left (-(lam_het t + 8))).tsum_add
        (hp_s.mul_left 8), tsum_mul_left, tsum_mul_left]
    have heq : (∑' k : ℕ, (-(lam_het t + 8) * pSeq k t + hetSrc k t)) =
        -lam_het t * aggNumber (pHet t) + M_het t / (1 + M_het t ^ 2) := by
      rw [hdp_sum.tsum_eq_zero_add, htail, aggNumber_def]
      simp only [hp_eq, hp_s.tsum_eq_zero_add]; dsimp [hetSrc]; ring
    exact (funext fun s ↦ aggNumber_def _ : (fun s ↦ aggNumber (pHet s)) = _) ▸ heq ▸ ht
  have hM_d : ∀ t : ℝ, HasDerivAt (fun s ↦ aggMass (pHet s))
      (-lam_het t * aggMass (pHet t) + 8 * aggNumber (pHet t) + 2 * M_het t / (1 + M_het t ^ 2))
      t := fun t ↦ by
    have ht := hasDerivAt_tsum hu (fun k s ↦ (hderiv k s).const_mul ((k + 2 : ℕ) : ℝ))
      (fun k s ↦ by rw [← (hderiv k s).deriv]; exact hdom k s) (hm_sum 0) t
    have hdm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        (-(lam_het t + 8) * pSeq k t + hetSrc k t) :=
      Summable.of_norm_bounded hu fun k ↦ by rw [← (hderiv k t).deriv]; exact hdom k t
    have hp_s : Summable fun k ↦ pSeq k t := by simpa only [hp_eq] using hp_sum t
    have hm_s : Summable fun k ↦ ((k + 2 : ℕ) : ℝ) * pSeq k t := by
      simpa only [hp_eq] using hm_sum t
    have htail : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) *
        (-(lam_het t + 8) * pSeq (n + 1) t + hetSrc (n + 1) t)) =
        -(lam_het t + 8) * (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * pSeq (n + 1) t) +
          8 * ((∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * pSeq n t) + ∑' n : ℕ, pSeq n t) := by
      have hterm : (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) *
          (-(lam_het t + 8) * pSeq (n + 1) t + hetSrc (n + 1) t)) = fun n : ℕ ↦
          -(lam_het t + 8) * (((n + 3 : ℕ) : ℝ) * pSeq (n + 1) t) +
            8 * (((n + 2 : ℕ) : ℝ) * pSeq n t + pSeq n t) := by
        ext n; dsimp [hetSrc]; push_cast; ring
      rw [hterm, (((summable_nat_add_iff 1).2 hm_s).mul_left _).tsum_add
        ((hm_s.add hp_s).mul_left 8), tsum_mul_left, tsum_mul_left, hm_s.tsum_add hp_s]
    have hsum_eq : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * pSeq (n + 1) t) =
        ∑' b : ℕ, ((b + 1 + 2 : ℕ) : ℝ) * pSeq (b + 1) t := rfl
    have heq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (-(lam_het t + 8) * pSeq k t + hetSrc k t)) =
        -lam_het t * aggMass (pHet t) + 8 * aggNumber (pHet t) +
          2 * M_het t / (1 + M_het t ^ 2) := by
      rw [hdm_sum.tsum_eq_zero_add, htail, hsum_eq, aggMass_def, aggNumber_def]
      simp only [hp_eq, hm_s.tsum_eq_zero_add]; dsimp [hetSrc]; push_cast; ring
    exact (funext fun s ↦ aggMass_def _ : (fun s ↦ aggMass (pHet s)) = _) ▸ heq ▸ ht
  have hP_bd : ∀ t : ℝ, |aggNumber (pHet t) - P_het t| ≤ 1 + 1 / 2 := fun t ↦ by
    have h1 : 0 ≤ aggNumber (pHet t) := aggNumber_nonneg fun i hi ↦ by
      simp only [pHet, show ¬i < 2 by omega, ↓reduceIte]; exact (pSeq_spec (i - 2)).2 t |>.1.le
    have h2 : aggNumber (pHet t) ≤ 1 / 4 := by
      rw [aggNumber_def]
      have hsum : HasSum (fun k : ℕ ↦ (4 / 5 : ℝ) ^ k / 20) (1 / 4) := by
        convert (hasSum_geometric_of_lt_one (r := (4 / 5 : ℝ))
          (by norm_num) (by norm_num)).div_const 20 using 1; norm_num
      exact (Summable.tsum_le_tsum (fun k ↦ hp_eq k t ▸ (pSeq_spec k).2 t |>.2)
        (hp_sum t) hsum.summable).trans_eq hsum.tsum_eq
    have hP := hetSol_spec.2.2.2.1 t
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2.1]
  have hP_eq : ∀ t : ℝ, aggNumber (pHet t) = P_het t := fun t ↦ by
    have hd := eq_zero_of_bounded_deriv_neg_mul
      (fun s ↦ ((hP_d s).sub (hetSol_spec.1 s)).congr_deriv (by dsimp; ring)) hP_bd t
    dsimp only [Pi.sub_apply] at hd; linarith
  have hM_bd : ∀ t : ℝ, |aggMass (pHet t) - M_het t| ≤ 20 + 3 := fun t ↦ by
    have h1 : 0 ≤ aggMass (pHet t) := aggMass_nonneg fun i hi ↦ by
      simp only [pHet, show ¬i < 2 by omega, ↓reduceIte]; exact (pSeq_spec (i - 2)).2 t |>.1.le
    have h2 : aggMass (pHet t) ≤ 20 := by
      rw [aggMass_def]
      have h1s := hasSum_coe_mul_geometric_of_norm_lt_one (r := (4 / 5 : ℝ)) (by norm_num)
      have h2s := hasSum_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
      have heq : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((4 / 5 : ℝ) ^ k / 20)) = fun k : ℕ ↦
          (1 / 20 : ℝ) * ((k : ℝ) * (4 / 5 : ℝ) ^ k) + (1 / 10 : ℝ) * (4 / 5 : ℝ) ^ k := by
        ext k; push_cast; ring
      have hts : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((4 / 5 : ℝ) ^ k / 20)) ≤ 20 := by
        rw [heq, (h1s.mul_left (1 / 20)).add (h2s.mul_left (1 / 10)) |>.tsum_eq]; norm_num
      exact (Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (hp_eq k t ▸ (pSeq_spec k).2 t |>.2) (by positivity)) (hm_sum t) hm_sum_40).trans hts
    have hM := hetSol_spec.2.2.2.1 t
    rw [abs_le]; constructor <;> linarith [hM.2.2.1, hM.2.2.2.1]
  have hM_eq : ∀ t : ℝ, aggMass (pHet t) = M_het t := fun t ↦ by
    have hd := eq_zero_of_bounded_deriv_neg_mul
      (fun s ↦ ((hM_d s).sub (hetSol_spec.2.1 s)).congr_deriv (by dsimp; rw [hP_eq s]; ring))
      hM_bd t
    dsimp only [Pi.sub_apply] at hd; linarith
  have hsol : IsDynamicClearanceSol 1 0 1 1 4
      (fun _ ↦ 1) (fun _ ↦ 2) pHet (fun t _ ↦ lam_het t) := by
    rw [isDynamicClearanceSol_def]; intro t
    refine ⟨?_, fun i hi ↦ ?_, fun _ _ ↦ by simpa [hM_eq t] using hetSol_spec.2.2.1 t⟩
    · have hd0 := hderiv 0 t; simp only [hetSrc] at hd0
      convert hd0 using 1; rw [hM_eq t]; simp [pHet, satFactor_def]; ring
    · have hdi := hderiv (i - 2) t; rw [show i - 2 + 2 = i by omega] at hdi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
      simp only [hetSrc] at hdi; convert hdi using 1; simp [pHet]; ring
  obtain ⟨c, hc, hMc⟩ := hetSol_spec.2.2.2.2.1
  have hc_het : ∀ t ∈ Set.Ici (0 : ℝ), c ≤ aggMass (pHet t) := fun t ht ↦ (hM_eq t) ▸ hMc t ht
  refine ⟨1, 1, 1, 4, fun _ ↦ 1, fun _ ↦ 2, pHet, fun t _ ↦ lam_het t,
    one_pos, one_pos, one_pos, by norm_num, fun _ _ ↦ one_pos, fun _ _ ↦ by norm_num,
    hsol, fun t i hi ↦ ?_, fun t ↦ ?_, ⟨c, hc, hc_het⟩, fun _ _ ↦ hetSol_spec.2.2.2.2.2.1,
    hp_sum, hm_sum, ⟨u, hu, hdom⟩, fun t ↦ ⟨7 / 2, fun _ _ ↦ by
      rw [abs_le]; constructor <;> linarith [(hetSol_spec.2.2.2.1 t).2.2.2.2.1,
        (hetSol_spec.2.2.2.1 t).2.2.2.2.2]⟩, fun i hi ↦ ?_⟩
  · simp only [pHet, show ¬i < 2 by omega, ↓reduceIte]; exact (pSeq_spec (i - 2)).2 t |>.1
  · rw [hM_eq t]; exact (hetSol_spec.2.2.2.1 t).2.2.1
  · exact ⟨(dynamicClearance_invariant_antitone hsol (fun t _ ↦
        aggMass_nonneg fun j hj ↦ by
          simp only [pHet, show ¬j < 2 by omega, ↓reduceIte]
          exact (pSeq_spec (j - 2)).2 t |>.1.le)
        hi zero_le_one hetSol_spec.2.2.2.2.2.1.le).2,
      (dynamicClearance_tendsto_basal hsol hc hc_het hi one_pos
        hetSol_spec.2.2.2.2.2.1.le).2⟩

end Papers.arxiv_2407_03905
