module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun, Xinwang Liu, Kun Yuan, "Revisiting
   Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity,
   Sufficiency, and Acceleration", arXiv:2410.16561 (v1), https://arxiv.org/abs/2410.16561.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_16561/README.md.
-/

public import Papers.arxiv_2410_16561.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples to Four Refuted Convergence Bounds (`arXiv:2410.16561v1`)

Explicit, convention-independent, zero-`sorry` counterexamples on `ℝ` and `Measure.infinitePi`
(complementing `exists_joint_standing_assumptions_witness`) disproving Theorem 1,
Theorem 3, Theorem 5, and Proposition 1 of
`arXiv:2410.16561v1` under all standing and local hypotheses, using standard Lean axioms only.
-/

public section
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace
namespace Papers.arxiv_2410_16561
section SharedInfrastructure
private def twoPointMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
private theorem isProb_twoPoint {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure q) :=
  ⟨by simp [twoPointMeasure, ← ENNReal.ofReal_add hq0 (sub_nonneg.2 hq1)]⟩
private theorem isProb_twoPoint_div {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    IsProbabilityMeasure (twoPointMeasure (ε / (M + ε))) :=
  isProb_twoPoint (by positivity) ((div_le_one (by positivity)).2 (le_add_of_nonneg_left hM.le))
private theorem integral_twoPoint {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (φ : Bool → ℝ) :
    ∫ b, φ b ∂twoPointMeasure q = q * φ true + (1 - q) * φ false := by
  have : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - q) • Measure.dirac false) := ⟨by simp⟩
  rw [twoPointMeasure, integral_add_measure .of_finite .of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]
private def twoPointDelta (M ε : ℝ) (b : Bool) : ℝ := if b then M else -ε
private theorem integral_const_prob {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (c : ℝ) : ∫ _ : α, c ∂ν = c := by
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
private theorem rpow_two_zpow_eq (k : ℤ) (q : ℝ) (n : ℤ) (h : (k : ℝ) * q = n) :
    ((2 : ℝ) ^ k) ^ q = (2 : ℝ) ^ n := by
  rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, h, Real.rpow_intCast]
private theorem rpow_two_pow_eq (k : ℕ) (q : ℝ) (n : ℕ) (h : (k : ℝ) * q = n) :
    ((2 : ℝ) ^ k) ^ q = (2 : ℝ) ^ n := by
  simpa using rpow_two_zpow_eq k q n (by exact_mod_cast h)
private theorem two_pow_nat_rpow_eq (k : ℕ) (q : ℝ) (n : ℕ) (h : (k : ℝ) * q = n) :
    ((2 ^ k : ℕ) : ℝ) ^ q = (2 : ℝ) ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat]; exact rpow_two_pow_eq k q n h
private theorem rpow_two_pow_le (k : ℕ) (q : ℝ) (n : ℕ) (h : (k : ℝ) * q ≤ n) :
    ((2 : ℝ) ^ k) ^ q ≤ (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) n]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h
private theorem zpow_mul_zpow_two {a b c : ℤ} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ two_ne_zero, h]
private theorem two_pow_mul_zpow {a : ℕ} {b c : ℤ} (h : (a : ℤ) + b = c) :
    ((2 ^ a : ℕ) : ℝ) * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) a]; exact zpow_mul_zpow_two h
private theorem two_mul_zpow_pow_pow {a : ℤ} {b c d : ℕ} (h : 1 + a + b + c = d) :
    (2 : ℝ) ^ d = 2 * ((2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c) := by
  rw [← zpow_natCast (2 : ℝ) b, ← zpow_natCast (2 : ℝ) c, ← zpow_natCast (2 : ℝ) d,
    ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_one_add₀ two_ne_zero, ← h]
  congr 1; omega
private theorem sqrt_zpow_two (a b : ℤ) (h : a = 2 * b) :
    Real.sqrt ((2 : ℝ) ^ a) = (2 : ℝ) ^ b := by
  rw [h, mul_comm, zpow_mul]; norm_cast; exact Real.sqrt_sq (by positivity)
private theorem sqrt_pow_two (a b : ℕ) (h : a = 2 * b) : Real.sqrt ((2 : ℝ) ^ a) = (2 : ℝ) ^ b :=
  by rw [h, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
private theorem two_pow_div_add_le (a b : ℕ) :
    (2 : ℝ) ^ a / ((2 : ℝ) ^ b + (2 : ℝ) ^ a) ≤ (2 : ℝ) ^ ((a : ℤ) - b) :=
  (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right
    (by positivity))).trans_eq (by rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero])
private theorem two_pow_mul_two_pow_div_add_le (t a b : ℕ) {r : ℝ}
    (hr : (2 : ℝ) ^ ((t : ℤ) + a - b) = r) :
    ((2 ^ t : ℕ) : ℝ) * ((2 : ℝ) ^ a / ((2 : ℝ) ^ b + (2 : ℝ) ^ a)) ≤ r := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) t]
  exact (mul_le_mul_of_nonneg_left (two_pow_div_add_le a b) (by positivity)).trans_eq
    (by rw [← zpow_add₀ two_ne_zero, ← add_sub_assoc, hr])
private theorem inv_two_pow_mul {a b : ℕ} {c : ℤ} (h : -(a : ℤ) - b = c) :
    1 / ((2 : ℝ) ^ a * (2 : ℝ) ^ b) = (2 : ℝ) ^ c := by
  rw [← pow_add, one_div, ← zpow_natCast, ← zpow_neg]; congr 1; omega
private theorem zpow_div_two_pow {a : ℤ} {b : ℕ} {c : ℤ} (h : a - b = c) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [div_eq_mul_inv, ← zpow_natCast (2 : ℝ) b, ← zpow_neg, ← zpow_add₀ two_ne_zero,
    ← sub_eq_add_neg, h]
private theorem one_sub_zpow_props (k : ℤ) (hk : 1 ≤ k) :
    let θ : ℝ := 1 - (2 : ℝ) ^ (-k)
    1 - θ = (2 : ℝ) ^ (-k) ∧ 0 ≤ θ ∧ θ < 1 ∧ θ ≠ 0 ∧ 0 ≤ θ / (1 - θ) ∧
      θ / (1 - θ) ≤ (2 : ℝ) ^ k := by
  intro θ; have h1m : 1 - θ = (2 : ℝ) ^ (-k) := sub_sub_cancel 1 _
  have hle : (2 : ℝ) ^ (-k) ≤ 1 / 2 :=
    (zpow_le_zpow_right₀ one_le_two (by omega : -k ≤ -1)).trans_eq (by norm_num)
  have h1 : θ < 1 := sub_lt_self 1 (zpow_pos zero_lt_two (-k))
  refine ⟨h1m, by linarith, h1, by linarith, div_nonneg (by linarith) (by positivity), ?_⟩
  rw [h1m, div_eq_mul_inv, ← zpow_neg, neg_neg]; exact mul_le_of_le_one_left (by positivity) h1.le
private theorem isHeavyTailed_twoPoint_pow {a b s e1 e2 e3 : ℕ} {p : ℝ} (gf : ℝ → ℝ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ha : (a : ℝ) * p ≤ e1) (hb : (b : ℝ) * p ≤ e2)
    (hs : (e3 : ℝ) ≤ s * p) (h13 : e1 + 1 ≤ e3) (h23 : (e2 : ℤ) + ((a : ℤ) - b) + 1 ≤ e3) :
    IsHeavyTailedNoise (fun w z ↦ gf w + twoPointDelta ((2 : ℝ) ^ b) ((2 : ℝ) ^ a) z) gf
      (twoPointMeasure ((2 : ℝ) ^ a / ((2 : ℝ) ^ b + (2 : ℝ) ^ a))) ((2 : ℝ) ^ s) p := by
  set M : ℝ := (2 : ℝ) ^ b; set ε : ℝ := (2 : ℝ) ^ a; have hden : 0 < M + ε := by positivity
  have hq0 : 0 ≤ ε / (M + ε) := by positivity
  have hq1 : ε / (M + ε) ≤ 1 := (div_le_one hden).2 (le_add_of_nonneg_left (by positivity))
  have := isProb_twoPoint hq0 hq1; refine ⟨by positivity, hp1, hp2, fun _ ↦ .of_finite, fun _ ↦ ?_⟩
  simp only [add_sub_cancel_left, Real.norm_eq_abs, integral_twoPoint hq0 hq1, twoPointDelta,
    ↓reduceIte, Bool.false_eq_true, abs_neg, abs_of_pos (by positivity : 0 < M),
    abs_of_pos (by positivity : 0 < ε),
    show 1 - ε / (M + ε) = M / (M + ε) by field_simp [hden.ne']; ring]
  have h1 : M / (M + ε) * ε ^ p ≤ (2 : ℝ) ^ ((e3 : ℤ) - 1) :=
    (mul_le_of_le_one_left (by positivity) ((div_le_one hden).2 (le_add_of_nonneg_right
      (by positivity)))).trans ((rpow_two_pow_le a p e1 ha).trans
        (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)))
  have h2 : ε / (M + ε) * M ^ p ≤ (2 : ℝ) ^ ((e3 : ℤ) - 1) :=
    (mul_le_mul (two_pow_div_add_le a b) (rpow_two_pow_le b p e2 hb) (by positivity)
      (by positivity)).trans (by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by omega))
  refine (add_le_add h2 h1).trans ((by rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; congr 1; omega :
    (2 : ℝ) ^ ((e3 : ℤ) - 1) + (2 : ℝ) ^ ((e3 : ℤ) - 1) = (2 : ℝ) ^ (e3 : ℤ)).trans_le ?_)
  rw [zpow_natCast, ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast (2 : ℝ) e3]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hs
private theorem clip_eq_self {h x : ℝ} (hx : |x| ≤ h) : clip h x = x := by
  rw [clip_def, TauCeti.projClosedBall_of_norm_sub_le (by simpa [Real.norm_eq_abs] using hx)]
private theorem clip_eq_of_lt {h x : ℝ} (hh : 0 < h) (hx : h < x) : clip h x = h := by
  rw [clip_def, TauCeti.projClosedBall_of_lt_norm_sub (by
      simpa [Real.norm_eq_abs, abs_of_pos (hh.trans hx)] using hx), sub_zero, zero_add,
    Real.norm_eq_abs, smul_eq_mul, abs_of_pos (hh.trans hx), div_mul_cancel₀ _ (hh.trans hx).ne']
private theorem sInf_range_of_isMinOn {f : ℝ → ℝ} {w0 : ℝ} (h : IsMinOn f Set.univ w0) :
    sInf (Set.range f) = f w0 :=
  le_antisymm (csInf_le ⟨f w0, by rintro _ ⟨w, rfl⟩; exact h (Set.mem_univ w)⟩ ⟨w0, rfl⟩)
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact h (Set.mem_univ w)))
private def quadObj (w : ℝ) : ℝ := w ^ 2 / 2
private theorem isMinOn_quadObj : IsMinOn quadObj Set.univ 0 := fun w _ ↦ by
  rw [show quadObj 0 = 0 by simp [quadObj]]; exact div_nonneg (sq_nonneg w) zero_le_two
private theorem quadObj_delta_zero : quadObj 0 - sInf (Set.range quadObj) = 0 := by
  rw [sInf_range_of_isMinOn isMinOn_quadObj, sub_self]
private theorem isSecondOrderSmooth_quadObj : IsSecondOrderSmoothObjective quadObj 1 :=
  ⟨zero_lt_one, (show quadObj = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 by ext x; simp [quadObj, sq_abs]) ▸
    (PaperLib.Optimization.hasLipschitzHessian_half_norm_sq (E := ℝ)).mono zero_le_one⟩
private theorem isIndivSmooth_twoPoint {f gf : ℝ → ℝ} (hf : TauCeti.HasLipschitzGrad (1 : ℝ) f gf)
    (hf0 : BddBelow (Set.range f)) (hgf0 : gf 0 = 0) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hbdd : ∀ z : Bool, BddBelow (Set.range fun w ↦ f w + twoPointDelta M ε z * w)) :
    IsIndivSmoothObjective (fun w z ↦ f w + twoPointDelta M ε z * w)
      (fun w z ↦ gf w + twoPointDelta M ε z) f gf (twoPointMeasure (ε / (M + ε)))
      0 1 (max M ε) := by
  have hden := add_pos hM hε; have hq0 := div_nonneg hε.le hden.le
  have hq1 := (div_le_one hden).2 (le_add_of_nonneg_left hM.le); have := isProb_twoPoint hq0 hq1
  have hδ : ∫ b, twoPointDelta M ε b ∂twoPointMeasure (ε / (M + ε)) = 0 := by
    rw [integral_twoPoint hq0 hq1]; simp only [twoPointDelta, ↓reduceIte, Bool.false_eq_true]
    field_simp [hden.ne']; ring
  refine ⟨zero_lt_one, lt_max_of_lt_left hM, fun z ↦ ⟨zero_le_one, fun x ↦
    ((hf.hasFDerivAt x).add ((hasDerivAt_id x).const_mul _).hasFDerivAt).congr_fderiv
      (by ext; simp [innerSL_apply_apply]), fun x y ↦ by
    simpa [add_sub_add_right_eq_sub] using hf.lipschitz x y⟩, fun _ ↦ .of_discrete,
    fun _ ↦ .of_discrete, fun _ ↦ .of_finite, fun _ ↦ .of_finite,
    fun w ↦ by rw [integral_add (integrable_const _) .of_finite, integral_mul_const, hδ, zero_mul,
      add_zero, integral_const_prob],
    fun w ↦ by rw [integral_add (integrable_const _) .of_finite, hδ, add_zero, integral_const_prob],
    hbdd, hf0, .of_forall fun z ↦ by
      cases z <;> simp [hgf0, twoPointDelta, abs_of_pos hM, abs_of_pos hε]⟩
private theorem isIndivSmooth_quad_twoPoint {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    IsIndivSmoothObjective (fun w z ↦ quadObj w + twoPointDelta M ε z * w)
      (fun w z ↦ w + twoPointDelta M ε z) quadObj id (twoPointMeasure (ε / (M + ε)))
      0 1 (max M ε) :=
  isIndivSmooth_twoPoint ((show (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = quadObj by
      ext x; simp [quadObj, sq_abs]) ▸ TauCeti.hasLipschitzGrad_half_norm_sq)
    ⟨0, by rintro _ ⟨w, rfl⟩; dsimp only [quadObj]; positivity⟩ rfl hM hε fun z ↦
    ⟨-(twoPointDelta M ε z ^ 2 / 2), by
      rintro _ ⟨w, rfl⟩; dsimp only [quadObj]
      linarith [div_nonneg (sq_nonneg (w + twoPointDelta M ε z)) zero_le_two]⟩
private theorem measurable_extrap_gF {gF : ℝ → Bool → ℝ}
    (hgF : StronglyMeasurable (Function.uncurry gF)) (ζ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ × Bool ↦ gF (p.2.1 + ζ • (p.2.1 - p.2.2.1)) p.2.2.2 :=
  hgF.measurable.comp ((measurable_snd.fst.add
    ((measurable_snd.fst.sub measurable_snd.snd.fst).const_smul ζ)).prodMk measurable_snd.snd.snd)
private theorem normalizedDir_real_of_neg {x : ℝ} (hx : x < 0) :
    Optimization.normalizedDir x = -1 := by
  rw [Optimization.normalizedDir_def, Real.norm_of_nonpos hx.le, smul_eq_mul]; field_simp [hx.ne]
private theorem sum_Icc_sub_one (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) - 1) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with | zero => simp | succ n ih =>
    rw [Finset.sum_Icc_succ_top n.succ_pos, ih]; push_cast; ring
private theorem integrable_normMomW {D : Measure Bool} [IsProbabilityMeasure D]
    {stepM : ℝ → ℝ → ℝ → Bool → ℝ}
    (hstepM : Measurable fun p : ℝ × ℝ × ℝ × Bool ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2)
    {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    Integrable (fun ω : ℕ → Bool ↦ normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t)
      (Measure.infinitePi fun _ ↦ D) :=
  .of_bound ((measurable_normalizedMomentumW hstepM γ 0 measurable_pi_apply t).mono
    ((dataFiltration (fun t (ω : ℕ → Bool) ↦ ω t) measurable_pi_apply).le t)
    le_rfl).aestronglyMeasurable (γ * t) (.of_forall fun ω ↦ by
      simpa [sub_zero] using norm_normalizedMomentumW_sub_init_le stepM hγ 0 (fun k ↦ ω k) t)
private theorem allFalse_lb_of_le {M ε γ r lb : ℝ} (T : ℕ) (hT : 1 ≤ T) (hM : 0 < M)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (gf : ℝ → ℝ) (hlip : ∀ x y, |gf x - gf y| ≤ |x - y|)
    (hgf0 : gf 0 = 0) (hgf_nn : ∀ x, 0 ≤ x → gf x = x) (stepM : ℝ → ℝ → ℝ → Bool → ℝ)
    (hstepM : Measurable fun p : ℝ × ℝ × ℝ × Bool ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hneg : ∀ m w wp, m ≤ 0 → 0 ≤ w → w ≤ (T : ℝ) * γ → 0 ≤ w - wp → w - wp ≤ γ →
      stepM m w wp false < 0)
    (hq_ub : (T : ℝ) * (ε / (M + ε)) ≤ r) (hlb_lt : lb < ((T : ℝ) - 1) / 2 * γ * (1 - r)) :
    lb < (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω : ℕ → Bool, ‖gf (normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t)‖ ∂
        Measure.infinitePi (fun _ : ℕ ↦ twoPointMeasure (ε / (M + ε))) := by
  set q := ε / (M + ε); set μ := Measure.infinitePi fun _ : ℕ ↦ twoPointMeasure q
  set E0 : Set (ℕ → Bool) := Set.pi (Finset.Icc 1 T) fun _ ↦ ({false} : Set Bool)
  have := isProb_twoPoint_div hM hε; have hTpos : (0 : ℝ) < T := by positivity
  have hq1 : q ≤ 1 := (div_le_one (add_pos hM hε)).2 (le_add_of_nonneg_left hM.le)
  have hint t : Integrable (fun ω ↦ ‖gf (normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t)‖) μ :=
    .of_bound ((Metric.continuous_iff.2 fun x δ hδ ↦ ⟨δ, hδ, fun y hy ↦ (hlip y x).trans_lt hy⟩
      ).comp_aestronglyMeasurable (integrable_normMomW (D := twoPointMeasure q) hstepM hγ t
      ).aestronglyMeasurable).norm (γ * t) (.of_forall fun ω ↦ by
      have hw := norm_normalizedMomentumW_sub_init_le stepM hγ (0 : ℝ) (fun k ↦ ω k) t
      have h1 := hlip (normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t) 0
      simp only [sub_zero, Real.norm_eq_abs, abs_abs, hgf0] at hw h1 ⊢; exact h1.trans hw)
  have hpath ω (hω : ω ∈ E0) t (ht : t ∈ Finset.Icc 1 T) :
      ((t : ℝ) - 1) * γ ≤ ‖gf (normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t)‖ := by
    have hrec k (hk : k < T) : normalizedMomentumW stepM γ 0 (fun j ↦ ω j) (k + 1) = (k : ℝ) * γ
        ∧ normalizedMomentumM stepM γ 0 (fun j ↦ ω j) (k + 1) < 0 := by
      induction k with
      | zero =>
        rw [normalizedMomentumW_one, Nat.cast_zero, zero_mul, normalizedMomentumM_succ,
          normalizedMomentumM_zero, normalizedMomentumW_one, normalizedMomentumW_zero,
          (hω 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩) : ω 1 = false)]
        exact ⟨rfl, hneg 0 0 0 le_rfl le_rfl (mul_nonneg hTpos.le hγ) (by simp) (by simpa)⟩
      | succ j ih =>
        obtain ⟨hwj, hmj⟩ := ih (Nat.lt_of_succ_lt hk)
        have hws : normalizedMomentumW stepM γ 0 (fun i ↦ ω i) (j + 2) =
            ((j + 1 : ℕ) : ℝ) * γ := by
          rw [normalizedMomentumW_add_two, hwj, normalizedDir_real_of_neg hmj]; push_cast; ring
        refine ⟨hws, ?_⟩; rw [normalizedMomentumM_succ, hws, hwj,
          (hω (j + 2) (Finset.mem_Icc.2 ⟨by omega, hk⟩) : ω (j + 2) = false)]
        exact hneg _ _ _ hmj.le (by positivity) (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk.le) hγ) (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht; have h1 := (hrec (t - 1) (by omega)).1
    rw [Nat.sub_add_cancel ht1, Nat.cast_sub ht1, Nat.cast_one] at h1
    have hnn := mul_nonneg (sub_nonneg.2 (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)) hγ
    rw [h1, hgf_nn _ hnn, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hprob : 1 - r ≤ μ.real E0 := by
    have hmf : twoPointMeasure q ({false} : Set Bool) = ENNReal.ofReal (1 - q) := by
      simp [twoPointMeasure, Measure.dirac_apply' _ (.singleton false)]
    rw [Measure.real, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ twoPointMeasure q)
      (s := Finset.Icc 1 T) (t := fun _ ↦ ({false} : Set Bool)) fun _ _ ↦ .singleton false, hmf,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]
    exact (by linarith : 1 - r ≤ 1 - (T : ℝ) * q).trans
      (by simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -q) (by linarith) T)
  refine hlb_lt.trans_le ((mul_le_mul_of_nonneg_left hprob (mul_nonneg (div_nonneg (sub_nonneg.2
    (by exact_mod_cast hT)) zero_le_two) hγ)).trans ?_)
  rw [show ((T : ℝ) - 1) / 2 * γ * μ.real E0 = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ((t : ℝ) - 1) * γ * μ.real E0 by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_Icc_sub_one]; field_simp [hTpos.ne']]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ le_trans (b := ∫ ω in E0,
    ‖gf (normalizedMomentumW stepM γ 0 (fun k ↦ ω k) t)‖ ∂μ) ?_
    (setIntegral_le_integral (hint t) (.of_forall fun _ ↦ norm_nonneg _))) (inv_nonneg.2 hTpos.le)
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _) (hint t).integrableOn (.pi
    (Finset.countable_toSet _) fun _ _ ↦ .singleton false) fun ω hω ↦ hpath ω hω t ht
private theorem mul_sum_Icc_pow {θ : ℝ} (φ : ℕ → ℝ) (n : ℕ) :
    θ * ∑ k ∈ Finset.Icc 1 n, θ ^ (n - k) * φ k =
      ∑ k ∈ Finset.Icc 1 n, θ ^ (n + 1 - k) * φ k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_add_comm (Finset.mem_Icc.1 hk).2, pow_succ']; ring
private theorem sum_geom_weights (θ : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (1 - θ) * θ ^ (t - k) = 1 - θ ^ t := by
  induction t with | zero => simp | succ n ih =>
    have hs := mul_sum_Icc_pow (θ := θ) (fun _ ↦ 1 - θ) n; simp_rw [mul_comm (θ ^ _)] at hs
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.sub_self, pow_zero, mul_one, ← hs, ih]; ring
private theorem sum_geom_weights_sq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, ((1 - θ) * θ ^ (t - k)) ^ 2 ≤ 1 - θ := by
  have h1m := sub_nonneg.2 hθ1.le
  calc _ ≤ ∑ k ∈ Finset.Icc 1 t, (1 - θ) * ((1 - θ) * θ ^ (t - k)) := Finset.sum_le_sum fun k _ ↦
        by rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h1m
          (pow_le_one₀ hθ0 hθ1.le)) (mul_nonneg h1m (pow_nonneg hθ0 _))
    _ = (1 - θ) * (1 - θ ^ t) := by rw [← Finset.mul_sum, sum_geom_weights]
    _ ≤ 1 - θ := mul_le_of_le_one_right h1m (sub_le_self 1 (pow_nonneg hθ0 t))
end SharedInfrastructure
section CounterexampleTh1
private def posHalfSq (x : ℝ) : ℝ := if x ≤ 0 then 0 else x ^ 2 / 2
private theorem hasDerivAt_posHalfSq (x : ℝ) : HasDerivAt posHalfSq (max x 0) x := by
  have h0 : ∀ t ≤ 0, posHalfSq t = 0 := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have h1 : ∀ t ≥ 0, posHalfSq t = t ^ 2 / 2 := fun t ht ↦ by
    dsimp only [posHalfSq]; split_ifs with h <;> [rw [le_antisymm h ht]; rfl]; norm_num
  have hd (t : ℝ) := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le]; exact (hasDerivAt_const x 0).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun t ht ↦ h0 t ht.le)
  · rw [max_self]; exact hasDerivWithinAt_univ.1 (Set.Iic_union_Ici (a := (0 : ℝ)) ▸
      ((hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin h0) (h0 0 le_rfl)).union
      ((hd 0).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin h1) (h1 0 le_rfl)))
  · rw [max_eq_left hx.le]; exact (hd x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ h1 t ht.le)
private def th1FObj (w : ℝ) : ℝ :=
  (w + (2 : ℝ) ^ 73) ^ 2 / 2 - 2 * posHalfSq (w + (2 : ℝ) ^ 72) + 2 * posHalfSq w
private def th1Grad (w : ℝ) : ℝ := min (w + (2 : ℝ) ^ 73) |w|
private theorem th1Grad_of_nonneg {w : ℝ} (hw : 0 ≤ w) : th1Grad w = w := by
  rw [th1Grad, abs_of_nonneg hw]; exact min_eq_right (le_add_of_nonneg_right (by positivity))
private theorem th1FObj_nonneg (w : ℝ) : 0 ≤ th1FObj w := by
  have h2 : ((2 : ℝ) ^ 72) ^ 2 = (2 : ℝ) ^ 144 := by norm_num
  dsimp only [th1FObj, posHalfSq]; split_ifs <;> nlinarith
private theorem hasDerivAt_th1FObj (w : ℝ) : HasDerivAt th1FObj (th1Grad w) w := by
  rw [show th1Grad w = w + (2 : ℝ) ^ 73 - 2 * max (w + (2 : ℝ) ^ 72) 0 + 2 * max w 0 by
    simp only [th1Grad, abs_eq_max_neg, max_def, min_def]; split_ifs <;> linarith]
  exact (((((hasDerivAt_id w).add_const ((2 : ℝ) ^ 73)).pow 2).div_const 2).sub
    (((hasDerivAt_posHalfSq _).comp w ((hasDerivAt_id w).add_const ((2 : ℝ) ^ 72))).const_mul
      2)).add ((hasDerivAt_posHalfSq w).const_mul 2) |>.congr_deriv (by simp)
private theorem abs_th1Grad_sub_le (x y : ℝ) : |th1Grad x - th1Grad y| ≤ |x - y| :=
  ((abs_min_sub_min_le_max (x + (2 : ℝ) ^ 73) |x| (y + (2 : ℝ) ^ 73) |y|).trans_eq
    (by rw [add_sub_add_right_eq_sub])).trans (max_le le_rfl (abs_abs_sub_abs_le_abs_sub x y))
private theorem isIndivSmooth_th1 :
    IsIndivSmoothObjective
      (fun w z ↦ th1FObj w + twoPointDelta ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) z * w)
      (fun w z ↦ th1Grad w + twoPointDelta ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) z) th1FObj th1Grad
      (twoPointMeasure ((2 : ℝ) ^ 76 / ((2 : ℝ) ^ 86 + (2 : ℝ) ^ 76))) 0 1 ((2 : ℝ) ^ 86) := by
  have hlip : TauCeti.HasLipschitzGrad (1 : ℝ) th1FObj th1Grad := ⟨zero_le_one, fun x ↦
    (hasDerivAt_th1FObj x).hasFDerivAt.congr_fderiv (by ext; simp [innerSL_apply_apply]),
    fun x y ↦ by simpa [Real.norm_eq_abs] using abs_th1Grad_sub_le x y⟩
  have h := isIndivSmooth_twoPoint (M := (2 : ℝ) ^ 86) (ε := (2 : ℝ) ^ 76) hlip
    ⟨0, by rintro _ ⟨w, rfl⟩; exact th1FObj_nonneg w⟩ (by simp [th1Grad]) (by positivity)
    (by positivity) fun z ↦ ⟨-(twoPointDelta ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) z ^ 2 / 2 +
      |twoPointDelta ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) z| * (2 : ℝ) ^ 73), by
      rintro _ ⟨w, rfl⟩; set d := twoPointDelta ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) z
      have h273 : (0 : ℝ) ≤ (2 : ℝ) ^ 73 := by norm_num
      have h2sq : ((2 : ℝ) ^ 72) ^ 2 = (2 : ℝ) ^ 144 := by norm_num
      have hd := abs_mul d w ▸ neg_abs_le (d * w); dsimp only [th1FObj, posHalfSq]
      by_cases h1 : w + (2 : ℝ) ^ 72 ≤ 0 <;> by_cases h2 : w ≤ 0 <;>
        simp only [h1, h2, ↓reduceIte]
      · linarith [sq_nonneg (w + (2 : ℝ) ^ 73 + d),
          mul_le_mul_of_nonneg_right (le_abs_self d) h273]
      · linarith
      · have hw : |w| ≤ (2 : ℝ) ^ 73 := by rw [abs_of_nonpos h2]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg d), sq_nonneg d]
      · linarith [sq_nonneg (w + d), mul_nonneg (abs_nonneg d) h273]⟩
  simpa only [show max ((2 : ℝ) ^ 86) ((2 : ℝ) ^ 76) = (2 : ℝ) ^ 86 by norm_num] using h

/-- Counterexample refuting Theorem 1 (`\label{th1}`, `nsgdW`) under all standing and local
hypotheses (`IsHeavyTailedNoise`, `IsIndivSmoothObjective`, `IsGlobalSmoothObjective`,
`IsMinOn`, and `1 - θ`, `γ` formulas from `heavy-tailednoise2.tex`). -/
theorem theorem_th1_counterexample :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (D : @Measure Ξ mΞ) (μ : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ξ mΞ D) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (ξ : ℕ → Ω → Ξ) (F : ℝ → Ξ → ℝ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ)
      (w0 wMin σ p L B γ θ : ℝ) (T : ℕ),
      (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧ (∀ t, μ.map (ξ t) = D) ∧
      IsHeavyTailedNoise gF gf D σ p ∧ IsIndivSmoothObjective F gF f gf D w0 L B ∧
      IsGlobalSmoothObjective f gf gF D L ∧ IsMinOn f Set.univ wMin ∧
      1 ≤ T ∧ 0 < γ ∧ 0 ≤ θ ∧ θ < 1 ∧
      (1 - θ = min (max ((L * (f w0 - sInf (Set.range f))) ^ (1 / 2 : ℝ)) 1 /
        (σ ^ ((4 * p - 4) / (3 * p - 2)) * (T : ℝ) ^ (p / (3 * p - 2)))) 1) ∧
      (γ = Real.sqrt ((f w0 - sInf (Set.range f)) / L) * Real.sqrt (1 - θ) / Real.sqrt T) ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdW gF γ θ w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
        4 * (L * (f w0 - sInf (Set.range f))) ^ (1 / 4 : ℝ) * σ ^ ((2 * p - 2) / (3 * p - 2)) /
          (T : ℝ) ^ ((p - 1) / (3 * p - 2)) +
        2 * ‖gf w0‖ * σ ^ ((4 * p - 4) / (3 * p - 2)) / (T : ℝ) ^ ((2 * p - 2) / (3 * p - 2)) +
        4 * (L * (f w0 - sInf (Set.range f))) ^ ((6 - 3 * p) / 8) * (B / L + 1) ^ ((2 - p) / 2) *
          σ ^ ((5 * p ^ 2 - 12 * p + 8) / (6 * p - 4)) /
          (T : ℝ) ^ ((p - 2) ^ 2 / (2 * (3 * p - 2)) + (p - 1) / (3 * p - 2)) +
        4 * (L * (f w0 - sInf (Set.range f))) ^ ((2 - p) / 4) * (B / L + 1) ^ ((2 - p) / 2) *
          σ ^ ((5 * p ^ 2 - 12 * p + 8) / (6 * p - 4)) /
          (T : ℝ) ^ ((p - 2) ^ 2 / (2 * (3 * p - 2)) + (p - 1) / (3 * p - 2)) +
        4 * (L * (f w0 - sInf (Set.range f))) ^ ((2 - p) / 4) * (B / L + 1) ^ ((2 - p) / 2) *
          σ ^ (p / 8) / (T : ℝ) ^ (1 / 4 : ℝ) +
        4 * Real.sqrt (L * (f w0 - sInf (Set.range f))) / (T : ℝ) ^ (1 / 2 : ℝ) +
        2 * ‖gf w0‖ / (T : ℝ)) := by
  let M : ℝ := (2 : ℝ) ^ 86; let ε : ℝ := (2 : ℝ) ^ 76; let D := twoPointMeasure (ε / (M + ε))
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ D; let ξ t (ω : ℕ → Bool) := ω t
  let F : ℝ → Bool → ℝ := fun w z ↦ th1FObj w + twoPointDelta M ε z * w
  let gF : ℝ → Bool → ℝ := fun w z ↦ th1Grad w + twoPointDelta M ε z
  let σ : ℝ := (2 : ℝ) ^ 80; let p : ℝ := 3 / 2; let γ : ℝ := (2 : ℝ) ^ 69
  let θ : ℝ := 0; let T : ℕ := 2 ^ 6
  have hD := isProb_twoPoint_div (pow_pos zero_lt_two 86) (pow_pos zero_lt_two 76)
  have hht : IsHeavyTailedNoise gF th1Grad D σ p := isHeavyTailed_twoPoint_pow (a := 76) (b := 86)
    (s := 80) (e1 := 114) (e2 := 129) (e3 := 120) th1Grad (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by omega) (by omega)
  have hindiv := isIndivSmooth_th1; have hglob := hindiv.toIsGlobalSmoothObjective
  have hmin : th1FObj (-(2 : ℝ) ^ 73) = 0 := by norm_num [th1FObj, posHalfSq]
  have hIsMin : IsMinOn th1FObj Set.univ (-(2 : ℝ) ^ 73) := fun _ _ ↦ hmin.symm ▸ th1FObj_nonneg _
  have hΔ : th1FObj 0 - sInf (Set.range th1FObj) = (2 : ℝ) ^ 144 := by
    rw [sInf_range_of_isMinOn hIsMin, hmin, sub_zero]; norm_num [th1FObj, posHalfSq]
  have hθ_eq : 1 - θ = min (max ((1 * (th1FObj 0 - sInf (Set.range th1FObj))) ^ (1 / 2 : ℝ)) 1 /
      (σ ^ ((4 * p - 4) / (3 * p - 2)) * (T : ℝ) ^ (p / (3 * p - 2)))) 1 := by
    have hTp : (T : ℝ) ^ (p / (3 * p - 2)) ≤ (2 : ℝ) ^ 4 := by
      dsimp only [T]; rw [Nat.cast_pow, Nat.cast_ofNat]
      exact rpow_two_pow_le 6 _ 4 (by norm_num [p])
    rw [hΔ, one_mul, rpow_two_pow_eq 144 (1 / 2) 72 (by norm_num), max_eq_left (by norm_num),
      rpow_two_pow_eq 80 ((4 * p - 4) / (3 * p - 2)) 64 (by norm_num [p]), min_eq_right
        ((one_le_div (by dsimp only [σ, T]; positivity)).2
          ((mul_le_mul_of_nonneg_left hTp (by positivity)).trans (by norm_num [σ])))]
    norm_num [θ]
  have hγ_eq : γ = Real.sqrt ((th1FObj 0 - sInf (Set.range th1FObj)) / 1) *
      Real.sqrt (1 - θ) / Real.sqrt T := by
    rw [hΔ, div_one, sqrt_pow_two 144 72 rfl, show (T : ℝ) = 8 ^ 2 by norm_num [T],
      Real.sqrt_sq (by positivity)]; norm_num [γ, θ]
  have hlb : (7 : ℝ) * (2 : ℝ) ^ 71 < (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖th1Grad (nsgdW gF γ θ 0 (fun k ↦ ξ k ω) t)‖ ∂μ := by
    simp_rw [nsgdW_eq]
    refine allFalse_lb_of_le (M := M) (ε := ε) (γ := γ) (r := 1 / 16) T (by norm_num [T])
      (by positivity) (by positivity) (by positivity) th1Grad abs_th1Grad_sub_le
      (by simp [th1Grad]) (fun _ hx ↦ th1Grad_of_nonneg hx) (nsgdStepM gF θ)
      (measurable_nsgdStepM hglob.stronglyMeasurable_gF θ) (fun _ _ _ _ hw0 _ _ _ ↦ by
        simp only [nsgdStepM_def, show θ = 0 from rfl, zero_smul, zero_add, sub_zero, one_smul,
          gF, th1Grad_of_nonneg hw0, twoPointDelta, Bool.false_eq_true, ↓reduceIte]
        linarith [show (T : ℝ) * γ < ε by norm_num [T, γ, ε]])
      (two_pow_mul_two_pow_div_add_le 6 76 86 (by norm_num)) (by norm_num [T, γ])
  refine ⟨Bool, inferInstance, ℕ → Bool, inferInstance, D, μ, hD, inferInstance, ξ, F, gF,
    th1FObj, th1Grad, 0, -(2 : ℝ) ^ 73, σ, p, 1, (2 : ℝ) ^ 86, γ, θ, T, measurable_pi_apply,
    TauCeti.Probability.iIndepFun_eval_infinitePi _, fun t ↦ Measure.infinitePi_map_eval _ t,
    hht, hindiv, hglob, hIsMin, by norm_num [T], pow_pos zero_lt_two 69, le_refl _, zero_lt_one,
    hθ_eq, hγ_eq, ?_⟩
  rw [hΔ]; refine not_le_of_gt (lt_trans ?_ hlb)
  have hTe1 : (1 : ℝ) ≤ (T : ℝ) ^ ((p - 1) / (3 * p - 2)) :=
    Real.one_le_rpow (by norm_num [T]) (by norm_num [p])
  have hTe2 : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num [T]) (by norm_num)
  have hTe3 : (1 : ℝ) ≤ (T : ℝ) ^ ((p - 2) ^ 2 / (2 * (3 * p - 2)) + (p - 1) / (3 * p - 2)) :=
    Real.one_le_rpow (by norm_num [T]) (by norm_num [p])
  have hB : ((2 : ℝ) ^ 86 / 1 + 1) ^ ((2 - p) / 2) ≤ (2 : ℝ) ^ 22 :=
    (Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num [p])).trans_eq
      (rpow_two_pow_eq 88 _ 22 (by norm_num [p]))
  rw [show ‖th1Grad 0‖ = 0 by simp [th1Grad], one_mul, rpow_two_pow_eq 144 (1 / 4 : ℝ) 36
      (by norm_num), rpow_two_pow_eq 80 ((2 * p - 2) / (3 * p - 2)) 32 (by norm_num [p]),
    rpow_two_pow_eq 144 ((6 - 3 * p) / 8) 27 (by norm_num [p]),
    rpow_two_pow_eq 144 ((2 - p) / 4) 18 (by norm_num [p]),
    rpow_two_pow_eq 80 ((5 * p ^ 2 - 12 * p + 8) / (6 * p - 4)) 20 (by norm_num [p]),
    rpow_two_pow_eq 80 (p / 8) 15 (by norm_num [p]), sqrt_pow_two 144 72 rfl,
    two_pow_nat_rpow_eq 6 (1 / 2 : ℝ) 3 (by norm_num)]
  simp only [mul_zero, zero_mul, zero_div]
  calc _ ≤ 4 * (2 : ℝ) ^ 36 * (2 : ℝ) ^ 32 / 1 + 0 +
        4 * (2 : ℝ) ^ 27 * (2 : ℝ) ^ 22 * (2 : ℝ) ^ 20 / 1 +
        4 * (2 : ℝ) ^ 18 * (2 : ℝ) ^ 22 * (2 : ℝ) ^ 20 / 1 +
        4 * (2 : ℝ) ^ 18 * (2 : ℝ) ^ 22 * (2 : ℝ) ^ 15 / 1 + 4 * (2 : ℝ) ^ 72 / (2 : ℝ) ^ 3 + 0 :=
        by gcongr
    _ < (7 : ℝ) * (2 : ℝ) ^ 71 := by norm_num
end CounterexampleTh1
section CounterexampleTh1c

/-- Counterexample refuting Theorem 3 (`\label{th1-c}`, `nsgdcW`) via clipping-bias decoupling on
`w^2 / 2` (`p = 2`, `T = 2^80`, `h = 2^51`, `M = 2^52`). -/
theorem theorem_th1_c_counterexample :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (D : @Measure Ξ mΞ) (μ : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ξ mΞ D) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (ξ : ℕ → Ω → Ξ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ)
      (w0 wMin σ p L γ θ h : ℝ) (T : ℕ),
      (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧ (∀ t, μ.map (ξ t) = D) ∧
      IsHeavyTailedNoise gF gf D σ p ∧ IsGlobalSmoothObjective f gf gF D L ∧
      IsMinOn f Set.univ wMin ∧ 1 ≤ T ∧ 0 < γ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < h ∧
      (1 - θ = min (max ((L * (f w0 - sInf (Set.range f))) ^ (p / (3 * p - 2))) 1 /
        (max (σ ^ ((4 * p - 4) / (3 * p - 2))) (σ ^ (2 * p / (3 * p - 2))) *
          (T : ℝ) ^ (p / (3 * p - 2)))) 1) ∧
      (γ = (if 1 ≤ L * (f w0 - sInf (Set.range f)) then
          Real.sqrt ((f w0 - sInf (Set.range f)) / L) else 1 / L) *
        (Real.sqrt (1 - θ) / Real.sqrt T)) ∧
      (h = 2 * (γ * L * (T : ℝ) ^ (2 * p / (3 * p - 2)) * max 1 (σ ^ (3 * p / (3 * p - 2)) *
        (if L * (f w0 - sInf (Set.range f)) ≤ σ ^ 2 * (T : ℝ) then 1 else 0)) + ‖gf w0‖)) ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdcW gF γ θ h w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
        (4 * (L * (f w0 - sInf (Set.range f))) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) +
          23 * σ ^ (p / (3 * p - 2)) + 3 * σ ^ ((2 * p - 2) / (3 * p - 2)) +
          16 * σ ^ ((p - 1) / (3 * p - 2)) + 16 * σ ^ (p / 8) +
          4 * (L * (f w0 - sInf (Set.range f))) ^ ((p - 1) / (3 * p - 2)) *
            σ ^ ((2 * p - 2) / (3 * p - 2)) +
          16 * (L * (f w0 - sInf (Set.range f))) ^ (p / (3 * p - 2)) *
            σ ^ ((p - 1) / (3 * p - 2)) +
          16 * (L * (f w0 - sInf (Set.range f))) ^ ((6 * p - 2 * p ^ 2 - 2) / (6 * p - 4)) *
            σ ^ (p ^ 2 / (6 * p - 4)) +
          16 * (L * (f w0 - sInf (Set.range f))) ^ (1 / 4 : ℝ) * σ ^ (p / 8)) /
            (T : ℝ) ^ ((p - 1) / (3 * p - 2)) +
        16 * ((L * (f w0 - sInf (Set.range f))) ^ (p / (6 * p - 4)) + 1) *
          ‖gf w0‖ ^ ((2 - p) / 2) * σ ^ ((3 * p ^ 2 - 6 * p + 4) / (2 * (3 * p - 2))) /
          (T : ℝ) ^ (p / (6 * p - 4)) +
        (2 * ‖gf w0‖ * σ ^ ((4 * p - 4) / (3 * p - 2)) +
          2 * ‖gf w0‖ * σ ^ (2 * p / (3 * p - 2))) / (T : ℝ) ^ ((2 * p - 2) / (3 * p - 2)) +
        (4 * Real.sqrt (L * (f w0 - sInf (Set.range f))) +
          16 * ‖gf w0‖ ^ ((2 - p) / 2) + 7) / (T : ℝ) ^ (1 / 2 : ℝ) +
        2 * ‖gf w0‖ / (T : ℝ)) := by
  let M : ℝ := (2 : ℝ) ^ 52; let ε : ℝ := (2 : ℝ) ^ 7; let D := twoPointMeasure (ε / (M + ε))
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ D; let ξ t (ω : ℕ → Bool) := ω t
  let σ : ℝ := (2 : ℝ) ^ 30; let p : ℝ := 2; let gF w z := w + twoPointDelta M ε z
  let T : ℕ := 2 ^ 80; let γ : ℝ := (2 : ℝ) ^ (-75 : ℤ); let θ : ℝ := 1 - (2 : ℝ) ^ (-70 : ℤ)
  let h := (2 : ℝ) ^ 51; have hM : 0 < M := pow_pos zero_lt_two 52
  have hε : 0 < ε := pow_pos zero_lt_two 7; have hden := add_pos hM hε
  have hq0 := div_nonneg hε.le hden.le; have hD := isProb_twoPoint_div hM hε
  have hq1 := (div_le_one hden).2 (le_add_of_nonneg_left hM.le)
  have hγ_pos : 0 < γ := zpow_pos zero_lt_two _; have hh_pos : 0 < h := pow_pos zero_lt_two 51
  have hht : IsHeavyTailedNoise gF id D σ p := isHeavyTailed_twoPoint_pow (a := 7) (b := 52)
    (s := 30) (e1 := 14) (e2 := 104) (e3 := 60) id (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by omega) (by omega)
  have hglob := (isIndivSmooth_quad_twoPoint hM hε).toIsGlobalSmoothObjective
  obtain ⟨h1mθ, hθ0, hθ1, -, -, -⟩ := one_sub_zpow_props 70 (by omega)
  have hθ_eq : 1 - θ = min (max ((1 * (quadObj 0 - sInf (Set.range quadObj))) ^
      (p / (3 * p - 2))) 1 / (max (σ ^ ((4 * p - 4) / (3 * p - 2)))
        (σ ^ (2 * p / (3 * p - 2))) * (T : ℝ) ^ (p / (3 * p - 2)))) 1 := by
    rw [quadObj_delta_zero, mul_zero, Real.zero_rpow (by norm_num [p]), max_eq_right zero_le_one,
      show (4 * p - 4) / (3 * p - 2) = 1 by norm_num [p], show 2 * p / (3 * p - 2) = 1 by
        norm_num [p], Real.rpow_one, max_self, two_pow_nat_rpow_eq 80 _ 40 (by norm_num [p]),
      h1mθ, show 1 / (σ * (2 : ℝ) ^ 40) = (2 : ℝ) ^ (-70 : ℤ) from
        inv_two_pow_mul (a := 30) (b := 40) (by norm_num), min_eq_left (by norm_num)]
  have hγ_eq : γ = (if 1 ≤ 1 * (quadObj 0 - sInf (Set.range quadObj)) then
        Real.sqrt ((quadObj 0 - sInf (Set.range quadObj)) / 1) else 1 / 1) *
      (Real.sqrt (1 - θ) / Real.sqrt T) := by
    rw [quadObj_delta_zero, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
      div_one, one_mul, h1mθ, sqrt_zpow_two (-70) (-35) rfl,
      show (T : ℝ) = ((2 : ℝ) ^ 40) ^ 2 by norm_num [T], Real.sqrt_sq (by positivity)]
    exact (zpow_div_two_pow (a := -35) (b := 40) (c := -75) (by norm_num)).symm
  have hh_eq : h = 2 * (γ * 1 * (T : ℝ) ^ (2 * p / (3 * p - 2)) * max 1 (σ ^ (3 * p / (3 * p - 2))
      * (if 1 * (quadObj 0 - sInf (Set.range quadObj)) ≤ σ ^ 2 * (T : ℝ) then 1 else 0)) +
      ‖id (0 : ℝ)‖) := by
    rw [quadObj_delta_zero, mul_zero, ite_eq_left_iff.mpr fun ha ↦ absurd
        (by dsimp only [σ, T]; positivity) ha, mul_one, mul_one, id, norm_zero, add_zero,
      two_pow_nat_rpow_eq 80 _ 80 (by norm_num [p]), rpow_two_pow_eq 30 _ 45 (by norm_num [p]),
      max_eq_right (one_le_pow₀ one_le_two)]; norm_num [γ, h]
  let w t ω := nsgdcW gF γ θ h 0 (fun j ↦ ξ j ω) t
  let m t ω := nsgdcM gF γ θ h 0 (fun j ↦ ξ j ω) t
  let yFun b := clip h (32 + twoPointDelta M ε b); let Y k ω := yFun (ξ k ω)
  let Z t ω := (1 - θ) * ∑ k ∈ Finset.Icc 1 t, θ ^ (t - k) * Y k ω; let EY := ∫ b, yFun b ∂D
  have hy_true : yFun true = h := by
    simpa [yFun, twoPointDelta] using clip_eq_of_lt hh_pos (by norm_num [M, h])
  have hy_false : yFun false = 32 - ε := by
    simp only [yFun, twoPointDelta, Bool.false_eq_true, ↓reduceIte]
    rw [clip_eq_self (by rw [abs_le]; norm_num [ε, h]), sub_eq_add_neg]
  have hEY : EY ≤ -31 := by
    dsimp only [EY, D]; rw [integral_twoPoint hq0 hq1, hy_true, hy_false, show 1 - ε / (M + ε) =
      M / (M + ε) by field_simp [hden.ne']; ring]; simp_rw [div_mul_eq_mul_div]
    rw [← add_div, div_le_iff₀ hden]; norm_num [ε, M, h]
  have hY_bd k ω : |Y k ω| ≤ h := by
    simpa [Y, yFun, Real.norm_eq_abs] using norm_clip_le (E := ℝ) hh_pos.le _
  have hTγ : γ * (T : ℝ) = 32 := (mul_comm _ _).trans
    ((two_pow_mul_zpow (a := 80) (b := -75) (c := 5) (by norm_num)).trans (by norm_num))
  have hm_le_Z : ∀ t ≤ T, ∀ ω, m t ω ≤ Z t ω := fun t ht ω ↦ by
    induction t with | zero => simp [m, nsgdcM_zero, Z] | succ k ih =>
      have hw0 := norm_normalizedMomentumW_sub_init_le (nsgdcStepM gF θ h) hγ_pos.le 0
        (fun j ↦ ξ j ω) (k + 1)
      have hle := (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) hγ_pos.le).trans_eq hTγ
      rw [sub_zero, Real.norm_eq_abs, abs_le, ← nsgdcW_eq] at hw0
      have hclip_le : clip h (gF (w (k + 1) ω) (ξ (k + 1) ω)) ≤ Y (k + 1) ω := by
        cases hξ : ξ (k + 1) ω
        · simp only [Y, hξ, hy_false, gF, twoPointDelta, Bool.false_eq_true, ↓reduceIte]
          have h256 : (256 : ℝ) ≤ h := by norm_num [h]
          rw [clip_eq_self (abs_le.2 ⟨by linarith, by linarith⟩)]; linarith
        · simpa [Y, hξ, hy_true, Real.norm_eq_abs] using
            (le_abs_self _).trans (norm_clip_le (E := ℝ) hh_pos.le _)
      dsimp only [m, Z]; rw [nsgdcM_succ, smul_eq_mul, smul_eq_mul, Finset.sum_Icc_succ_top
        (Nat.succ_pos k), Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_sum_Icc_pow]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hθ0)
        (mul_le_mul_of_nonneg_left hclip_le (sub_nonneg.2 hθ1.le))).trans_eq (by ring)
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi (fun (_ : ℕ) ↦ D)
  have hmap t : μ.map (ξ t) = D := Measure.infinitePi_map_eval (fun _ ↦ D) t
  have hmap_int (φ : Bool → ℝ) k : ∫ ω, φ (ξ k ω) ∂μ = ∫ b, φ b ∂D := by rw [← hmap k,
    integral_map (measurable_pi_apply k).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hY_meas k : Measurable (Y k) :=
    (measurable_from_top (f := yFun)).comp (measurable_pi_apply k)
  have hY_lp k : MemLp (Y k) 2 μ := MemLp.of_bound (hY_meas k).aestronglyMeasurable h
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY_bd k ω)
  have hEZ t : ∫ ω, Z t ω ∂μ = (1 - θ ^ t) * EY := by
    dsimp only [Z]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      ((hY_lp k).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, show ∀ k, ∫ ω, Y k ω ∂μ = EY from hmap_int yFun,
      ← Finset.sum_mul, ← mul_assoc, Finset.mul_sum, sum_geom_weights]
  have hVar t : Var[Z t; μ] ≤ (2 : ℝ) ^ (-12 : ℤ) := by
    let c k := (1 - θ) * θ ^ (t - k)
    have hZeq : Z t = fun ω ↦ ∑ k ∈ Finset.Icc 1 t, c k * Y k ω := by
      ext ω; simp [Z, c, Finset.mul_sum, mul_assoc]
    have hY2 k : ∫ ω, Y k ω ^ 2 ∂μ ≤ (2 : ℝ) ^ 58 := by
      rw [show (fun ω ↦ Y k ω ^ 2) = fun ω ↦ yFun (ξ k ω) ^ 2 from rfl,
        hmap_int (fun b ↦ yFun b ^ 2) k, integral_twoPoint hq0 hq1, hy_true, hy_false]
      have h1 := (show ((2 ^ 102 : ℕ) : ℝ) * ((2 : ℝ) ^ 7 / ((2 : ℝ) ^ 52 + (2 : ℝ) ^ 7)) =
        ε / (M + ε) * h ^ 2 by dsimp only [ε, M, h]; push_cast; ring) ▸
        two_pow_mul_two_pow_div_add_le 102 7 52 (r := (2 : ℝ) ^ 57) (by norm_num)
      have h2 : (1 - ε / (M + ε)) * (32 - ε) ^ 2 ≤ 100 ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (by norm_num [ε])
      linarith [show (2 : ℝ) ^ 57 + 100 ^ 2 ≤ (2 : ℝ) ^ 58 by norm_num]
    have hcov i j (hij : i ≠ j) : cov[fun ω ↦ c i * Y i ω, fun ω ↦ c j * Y j ω; μ] = 0 :=
      ((hind.comp (fun k b ↦ c k * yFun b) fun _ ↦ measurable_from_top).indepFun
        hij).covariance_eq_zero ((hY_lp i).const_mul _) ((hY_lp j).const_mul _)
    rw [hZeq, variance_fun_sum' (fun k _ ↦ (hY_lp k).const_mul _)]
    calc _ = ∑ i ∈ Finset.Icc 1 t, c i ^ 2 * Var[Y i; μ] := Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ hcov i j hji.symm) fun hni ↦ absurd hi hni,
            covariance_self ((hY_meas i).const_mul _).aemeasurable, variance_const_mul]
      _ ≤ ∑ i ∈ Finset.Icc 1 t, c i ^ 2 * (2 : ℝ) ^ 58 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((variance_le_expectation_sq
            (hY_meas i).aestronglyMeasurable).trans (hY2 i)) (sq_nonneg _)
      _ ≤ (1 - θ) * (2 : ℝ) ^ 58 := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_geom_weights_sq hθ0 hθ1 t) (by positivity)
      _ = (2 : ℝ) ^ (-12 : ℤ) := by
          rw [h1mθ, ← zpow_natCast (2 : ℝ) 58]; exact zpow_mul_zpow_two (by norm_num)
  have hm_prob t (ht74 : 2 ^ 74 ≤ t) (htT : t ≤ T) :
      μ.real {ω | 0 ≤ m t ω} ≤ (2 : ℝ) ^ (-19 : ℤ) := by
    have hθ_pow : θ ^ t ≤ 1 / 2 := by
      have hge2 : (2 : ℝ) ≤ (θ ^ t)⁻¹ :=
        ((by norm_num : (2 : ℝ) ≤ 1 + (2 : ℝ) ^ 74 * (2 : ℝ) ^ (-70 : ℤ)).trans
          (by gcongr; exact_mod_cast ht74)).trans ((one_add_mul_le_pow (by norm_num) t).trans
            ((pow_le_pow_left₀ (by positivity) (by
              rw [le_inv_comm₀ (by positivity) (by norm_num [θ])]; norm_num [θ]) t).trans_eq
              (inv_pow θ t)))
      simpa [one_div] using inv_anti₀ zero_lt_two hge2
    have hEZ_le : ∫ ω, Z t ω ∂μ ≤ -15 := by
      rw [hEZ t]; have h1m := sub_le_sub_left hθ_pow 1
      exact ((mul_le_mul_of_nonneg_left hEY ((by norm_num : (0 : ℝ) ≤ 1 - 1 / 2).trans h1m)).trans
        (mul_le_mul_of_nonpos_right h1m (by norm_num))).trans (by norm_num)
    have hsub : {ω | 0 ≤ m t ω} ⊆ {ω | (15 : ℝ) ≤ |Z t ω - μ[Z t]|} := fun ω (hω : 0 ≤ m t ω) ↦
      (by linarith [hω.trans (hm_le_Z t htT ω)] : (15 : ℝ) ≤ Z t ω - μ[Z t]).trans (le_abs_self _)
    have hmk := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
      (meas_ge_le_variance_div_sq ((memLp_finsetSum _ fun k _ ↦
        (hY_lp k).const_mul _).const_mul _) (by norm_num : (0 : ℝ) < 15)))
    rw [← Measure.real_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _)
      (by norm_num))] at hmk
    exact hmk.trans ((div_le_div_of_nonneg_right (hVar t) (by norm_num)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num : (2 : ℝ) ^ 7 ≤
        15 ^ 2)).trans_eq (zpow_div_two_pow (a := -12) (b := 7) (c := -19) (by norm_num))))
  have hstepM := measurable_nsgdcStepM hglob.stronglyMeasurable_gF θ h
  have hw_int t : Integrable (w t) μ := by
    dsimp only [w]; simp_rw [nsgdcW_eq]; exact integrable_normMomW hstepM hγ_pos.le t
  have hstep_exp t (ht1 : 1 ≤ t) : γ * (1 - 2 * μ.real {ω | 0 ≤ m t ω}) ≤
      ∫ ω, w (t + 1) ω ∂μ - ∫ ω, w t ω ∂μ := by
    set S := {ω | 0 ≤ m t ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const (by
      dsimp only [m]; simp_rw [nsgdcM_eq]; exact (measurable_normalizedMomentumM hstepM γ 0
        measurable_pi_apply t).mono ((dataFiltration ξ measurable_pi_apply).le t) le_rfl)
    have hm := integral_mono ((integrable_const γ).sub ((integrable_const (2 * γ)).indicator hS))
      ((hw_int (t + 1)).sub (hw_int t)) fun ω ↦ by
        simp only [Pi.sub_apply]; by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]; dsimp only [w]; simp_rw [nsgdcW_eq]
          have hs := norm_normalizedMomentumW_succ_sub_le (nsgdcStepM gF θ h) hγ_pos.le 0
            (fun j ↦ ξ j ω) t; rw [Real.norm_eq_abs, abs_le] at hs; linarith
        · have hadd := nsgdcW_add_two gF γ θ h 0 (fun j ↦ ξ j ω) (t - 1)
          rw [Nat.sub_add_cancel ht1, show t - 1 + 2 = t + 1 by omega] at hadd
          rw [Set.indicator_of_notMem hω, sub_zero, show w (t + 1) ω =
            w t ω - γ • Optimization.normalizedDir (m t ω) from hadd,
            normalizedDir_real_of_neg (not_le.1 hω)]; ring_nf; rfl
    simp only [Pi.sub_apply] at hm; rw [integral_sub (integrable_const _)
      ((integrable_const _).indicator hS), integral_const_prob, integral_indicator hS,
      setIntegral_const, smul_eq_mul, integral_sub (hw_int (t + 1)) (hw_int t)] at hm
    linarith [show γ - μ.real S * (2 * γ) = γ * (1 - 2 * μ.real S) by ring]
  have hlb : 4 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖id (w t ω)‖ ∂μ := by
    let Ew k := ∫ ω, w k ω ∂μ
    have hEw_ge k (hk79 : 2 ^ 79 ≤ k) (hkT : k ≤ T) : 8 ≤ ∫ ω, ‖id (w k ω)‖ ∂μ := by
      have htele := Finset.sum_Ico_sub Ew (hk79.trans' (by norm_num : 2 ^ 74 ≤ 2 ^ 79))
      have h274 : -((2 : ℝ) ^ 74 * γ) ≤ Ew (2 ^ 74) := by
        rw [← integral_const_prob μ (-((2 : ℝ) ^ 74 * γ))]
        exact integral_mono (integrable_const _) (hw_int _) fun ω ↦ by
          have hw0 := norm_normalizedMomentumW_sub_init_le (nsgdcStepM gF θ h) hγ_pos.le 0
            (fun j ↦ ξ j ω) (2 ^ 74)
          rw [sub_zero, Real.norm_eq_abs, abs_le, ← nsgdcW_eq, Nat.cast_pow, Nat.cast_ofNat,
            mul_comm] at hw0; exact hw0.1
      have hs := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico (2 ^ 74) k) ↦ (show γ * (1 -
          (2 : ℝ) ^ (-18 : ℤ)) ≤ γ * (1 - 2 * μ.real {ω | 0 ≤ m t ω}) by
        have hpr := hm_prob t (Finset.mem_Ico.1 ht).1 ((Finset.mem_Ico.1 ht).2.le.trans hkT)
        norm_num [γ] at hpr ⊢; linarith).trans (hstep_exp t ((by norm_num : 1 ≤ 2 ^ 74).trans
          (Finset.mem_Ico.1 ht).1))
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hk79.trans' (by norm_num)),
        Nat.cast_pow, Nat.cast_ofNat] at hs
      have hk_ge : (2 : ℝ) ^ 79 ≤ k := by exact_mod_cast hk79
      have hlo : ((2 : ℝ) ^ 79 - (2 : ℝ) ^ 74) * (γ * (1 - (2 : ℝ) ^ (-18 : ℤ))) ≤
          ∑ t ∈ Finset.Ico (2 ^ 74) k, (Ew (t + 1) - Ew t) :=
        (mul_le_mul_of_nonneg_right (by linarith) (by norm_num [γ])).trans hs
      have h8 : 8 ≤ Ew k := by linarith [show (8 : ℝ) ≤ -((2 : ℝ) ^ 74 * γ) +
        ((2 : ℝ) ^ 79 - (2 : ℝ) ^ 74) * (γ * (1 - (2 : ℝ) ^ (-18 : ℤ))) by norm_num [γ]]
      exact h8.trans (integral_mono (hw_int k) (hw_int k).norm fun ω ↦ by
        simpa [Real.norm_eq_abs] using le_abs_self (w k ω))
    have hcard : (T : ℝ) * 4 ≤ ∑ _t ∈ Finset.Icc (2 ^ 79) T, (8 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by norm_num [T]),
        Nat.cast_add, Nat.cast_one]; norm_num [T]
    have hTpos : (0 : ℝ) < T := by positivity
    exact (inv_mul_cancel_left₀ hTpos.ne' (4 : ℝ)).symm.le.trans (mul_le_mul_of_nonneg_left
      (hcard.trans ((Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc (2 ^ 79) T) ↦ hEw_ge t
        (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num : 1 ≤ 2 ^ 79)
          le_rfl) fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _))) (inv_nonneg.2 hTpos.le))
  refine ⟨Bool, inferInstance, ℕ → Bool, inferInstance, D, μ, hD, inferInstance, ξ, gF, quadObj,
    id, 0, 0, σ, p, 1, γ, θ, h, T, measurable_pi_apply, hind, hmap, hht, hglob, isMinOn_quadObj,
    one_le_pow₀ (by norm_num), hγ_pos, hθ0, hθ1, hh_pos, hθ_eq, hγ_eq, hh_eq, ?_⟩
  rw [quadObj_delta_zero]; refine not_le_of_gt (lt_of_lt_of_le ?_ hlb)
  have hσ3 := rpow_two_pow_le 30 ((p - 1) / (3 * p - 2)) 8 (by norm_num [p])
  have hσ4 := rpow_two_pow_le 30 (p / 8) 8 (by norm_num [p])
  rw [mul_zero, show (2 - p) / 2 = 0 by norm_num [p], Real.rpow_zero, show ‖id (0 : ℝ)‖ = 0 by
      simp, Real.zero_rpow (by norm_num [p]), Real.zero_rpow (by norm_num [p]),
    Real.zero_rpow (by norm_num [p]), Real.zero_rpow (by norm_num),
    Real.zero_rpow (by norm_num [p]), rpow_two_pow_eq 30 (p / (3 * p - 2)) 15 (by norm_num [p]),
    rpow_two_pow_eq 30 ((2 * p - 2) / (3 * p - 2)) 15 (by norm_num [p]),
    rpow_two_pow_eq 30 ((3 * p ^ 2 - 6 * p + 4) / (2 * (3 * p - 2))) 15 (by norm_num [p]),
    two_pow_nat_rpow_eq 80 ((p - 1) / (3 * p - 2)) 20 (by norm_num [p]),
    two_pow_nat_rpow_eq 80 (p / (6 * p - 4)) 20 (by norm_num [p]),
    two_pow_nat_rpow_eq 80 (1 / 2 : ℝ) 40 (by norm_num)]
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, Real.sqrt_zero, mul_one]
  calc _ ≤ (23 * (2 : ℝ) ^ 15 + 3 * (2 : ℝ) ^ 15 + 16 * (2 : ℝ) ^ 8 + 16 * (2 : ℝ) ^ 8) /
        (2 : ℝ) ^ 20 + 16 * (2 : ℝ) ^ 15 / (2 : ℝ) ^ 20 + (16 + 7) / (2 : ℝ) ^ 40 := by gcongr
    _ < 4 := by norm_num
end CounterexampleTh1c
section CounterexampleTh3c

/-- Counterexample refuting Theorem 5 (`\label{th3-c}`, `ansgdcW`) under all standing and local
hypotheses (`IsHeavyTailedNoise`, `IsGlobalSmoothObjective`, `IsSecondOrderSmoothObjective`,
`IsMinOn`, and `1 - θ`, `γ`, `h`, `ζ` formulas from `heavy-tailednoise2.tex`). -/
theorem theorem_th3_c_counterexample :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (D : @Measure Ξ mΞ) (μ : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ξ mΞ D) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (ξ : ℕ → Ω → Ξ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ)
      (w0 wMin σ p L H γ θ h ζ : ℝ) (T : ℕ),
      (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧ (∀ t, μ.map (ξ t) = D) ∧
      IsHeavyTailedNoise gF gf D σ p ∧ IsGlobalSmoothObjective f gf gF D L ∧
      IsSecondOrderSmoothObjective f H ∧ IsMinOn f Set.univ wMin ∧
      (∀ z : ℕ → Ξ, ansgdcW gF γ θ h ζ w0 z 1 = w0) ∧
      1 ≤ T ∧ 0 < γ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < h ∧ 0 ≤ ζ ∧
      (1 - θ = min (1 / (max (σ ^ (6 / 7 : ℝ)) (σ ^ (3 / 7 : ℝ)) *
        (T : ℝ) ^ (2 * p / (4 * p - 1)))) 1) ∧
      (γ = (1 - θ) ^ (2 / 3 : ℝ) / (L * (T : ℝ) ^ ((2 * p + 3) / (12 * p - 3))) *
        ((if θ = 0 then (1 : ℝ) / (T : ℝ) ^ ((8 * p - 9) / (24 * p - 6)) else 0) +
          (if θ ≠ 0 then (1 : ℝ) else 0))) ∧
      (h = 2 * (γ * L * (T : ℝ) ^ ((2 * p + 3) / (4 * p - 1)) *
        max 1 (σ ^ ((13 * p - 10) / (7 * p - 7))) + ‖gf w0‖)) ∧
      (ζ = θ / (1 - θ)) ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gf (ansgdcW gF γ θ h ζ w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
        (L * (σ ^ (4 / 7 : ℝ) + σ ^ (2 / 7 : ℝ)) * (f w0 - sInf (Set.range f)) +
          20 * (σ ^ (4 / 7 : ℝ) + σ ^ (2 / 7 : ℝ)) + 16 * σ ^ (p / 16)) /
            (T : ℝ) ^ ((2 * p - 2) / (4 * p - 1)) +
        16 * ‖gf w0‖ ^ ((2 - p) / 2) * (σ ^ (4 / 7 : ℝ) + σ ^ (2 / 7 : ℝ)) /
          (T : ℝ) ^ (p / (4 * p - 1)) +
        2 * ‖gf w0‖ * (σ ^ (6 / 7 : ℝ) + σ ^ (3 / 7 : ℝ)) / (T : ℝ) ^ ((2 * p - 1) / (4 * p - 1)) +
        H * (σ ^ (4 / 7 : ℝ) + σ ^ (2 / 7 : ℝ)) / (L ^ 2 * (T : ℝ) ^ (2 / (4 * p - 1))) +
        (σ ^ (4 / 7 : ℝ) + σ ^ (1 / 28 : ℝ)) / (2 * (T : ℝ) ^ ((2 * p + 1) / (4 * p - 1))) +
        (L * (f w0 - sInf (Set.range f)) + 5 + 16 * ‖gf w0‖ ^ ((2 - p) / 2)) /
          (T : ℝ) ^ (1 / 2 : ℝ) +
        2 * ‖gf w0‖ / (T : ℝ)) := by
  let M : ℝ := (2 : ℝ) ^ 948; let ε : ℝ := (2 : ℝ) ^ 7; let D := twoPointMeasure (ε / (M + ε))
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ D; let ξ t (ω : ℕ → Bool) := ω t
  let σ : ℝ := (2 : ℝ) ^ 196; let p : ℝ := 5 / 4; let gF w z := w + twoPointDelta M ε z
  let T : ℕ := 2 ^ 936; let γ : ℝ := (2 : ℝ) ^ (-931 : ℤ); let θ : ℝ := 1 - (2 : ℝ) ^ (-753 : ℤ)
  let h : ℝ := (2 : ℝ) ^ 1057; let ζ : ℝ := θ / (1 - θ)
  have hM : 0 < M := pow_pos zero_lt_two 948; have hε : 0 < ε := pow_pos zero_lt_two 7
  have hD := isProb_twoPoint_div hM hε; have hT1 : (1 : ℕ) ≤ T := one_le_pow₀ (by norm_num)
  have hht : IsHeavyTailedNoise gF id D σ p := isHeavyTailed_twoPoint_pow (a := 7) (b := 948)
    (s := 196) (e1 := 9) (e2 := 1185) (e3 := 245) id (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by omega) (by omega)
  have hglob := (isIndivSmooth_quad_twoPoint hM hε).toIsGlobalSmoothObjective
  obtain ⟨h1mθ, hθ0, hθ1, hθne, hζ0, hζ_le⟩ := one_sub_zpow_props 753 (by omega)
  have hθ_eq : 1 - θ = min (1 / (max (σ ^ (6 / 7 : ℝ)) (σ ^ (3 / 7 : ℝ)) *
      (T : ℝ) ^ (2 * p / (4 * p - 1)))) 1 := by
    rw [h1mθ, rpow_two_pow_eq 196 (6 / 7) 168 (by norm_num), rpow_two_pow_eq 196 (3 / 7) 84
        (by norm_num), two_pow_nat_rpow_eq 936 _ 585 (by norm_num [p]), max_eq_left
        (pow_le_pow_right₀ one_le_two (by norm_num)), inv_two_pow_mul (a := 168) (b := 585)
        (c := -753) (by norm_num), min_eq_left (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))]
  have hγ_eq : γ = (1 - θ) ^ (2 / 3 : ℝ) / (1 * (T : ℝ) ^ ((2 * p + 3) / (12 * p - 3))) *
      ((if θ = 0 then (1 : ℝ) / (T : ℝ) ^ ((8 * p - 9) / (24 * p - 6)) else 0) +
        (if θ ≠ 0 then (1 : ℝ) else 0)) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθne), ite_eq_left_iff.mpr (fun h ↦ absurd hθne h),
      zero_add, mul_one, one_mul, h1mθ, rpow_two_zpow_eq (-753) (2 / 3) (-502) (by norm_num),
      two_pow_nat_rpow_eq 936 _ 429 (by norm_num [p])]
    exact (zpow_div_two_pow (a := -502) (b := 429) (c := -931) (by norm_num)).symm
  have hh_eq : h = 2 * (γ * 1 * (T : ℝ) ^ ((2 * p + 3) / (4 * p - 1)) *
      max 1 (σ ^ ((13 * p - 10) / (7 * p - 7))) + ‖id (0 : ℝ)‖) := by
    rw [mul_one, two_pow_nat_rpow_eq 936 _ 1287 (by norm_num [p]), rpow_two_pow_eq 196 _ 700
        (by norm_num [p]), max_eq_right (one_le_pow₀ one_le_two), id, norm_zero, add_zero]
    exact two_mul_zpow_pow_pow (a := -931) (b := 1287) (c := 700) (d := 1057) (by norm_num)
  have hstepM : Measurable fun q : ℝ × ℝ × ℝ × Bool ↦
      ansgdcStepM gF θ h ζ q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp_rw [ansgdcStepM_def]; exact (measurable_fst.const_smul θ).add
      (((measurable_clip h).comp (measurable_extrap_gF hglob.stronglyMeasurable_gF ζ)).const_smul
        (1 - θ))
  have hlb : (15 : ℝ) < (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖id (ansgdcW gF γ θ h ζ 0 (fun k ↦ ξ k ω) t)‖ ∂μ := by
    simp_rw [ansgdcW_eq]
    have hTγ : (T : ℝ) * γ = 32 :=
      (two_pow_mul_zpow (a := 936) (b := -931) (c := 5) (by norm_num)).trans (by norm_num)
    refine allFalse_lb_of_le (M := M) (ε := ε) (γ := γ) (r := 1 / 32) T hT1 hM hε
      (zpow_pos zero_lt_two _).le id (fun _ _ ↦ le_rfl) rfl (fun _ _ ↦ rfl)
      (ansgdcStepM gF θ h ζ) hstepM (fun m w wp hm0 hw0 hwT hdw0 hdwγ ↦ by
        rw [hTγ] at hwT
        have hζdw : ζ * (w - wp) ≤ ζ * γ := mul_le_mul_of_nonneg_left hdwγ hζ0
        have hmul : (2 : ℝ) ^ (753 : ℤ) * γ ≤ 1 := (zpow_mul_zpow_two (a := 753) (b := -931)
          (c := -178) (by norm_num)).trans_le (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
        have hζγ : ζ * γ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hζ_le (zpow_pos zero_lt_two _).le).trans hmul
        have hζ0' : 0 ≤ ζ := hζ0; have h27 : (0 : ℝ) ≤ (2 : ℝ) ^ 7 := by positivity
        have h128 : (2 : ℝ) ^ 7 ≤ h := pow_le_pow_right₀ one_le_two (by norm_num)
        have h33 : (33 : ℝ) ≤ h := (by norm_num : (33 : ℝ) ≤ (2 : ℝ) ^ 7).trans h128
        rw [ansgdcStepM_def, clip_eq_self (by
          simp only [gF, ε, twoPointDelta, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, abs_le]
          exact ⟨(neg_le_neg h128).trans (le_add_of_nonneg_of_le (add_nonneg hw0
              (mul_nonneg hζ0' hdw0)) le_rfl),
            (add_le_of_nonpos_right (neg_nonpos.2 h27)).trans
              (((add_le_add hwT (hζdw.trans hζγ)).trans_eq (by norm_num)).trans h33)⟩)]
        simp only [smul_eq_mul, gF, ε, twoPointDelta, Bool.false_eq_true, ↓reduceIte]
        linarith [mul_nonpos_of_nonneg_of_nonpos hθ0 hm0, mul_neg_of_pos_of_neg
          (by linarith : 0 < 1 - θ) (by linarith : w + ζ * (w - wp) + -(2 : ℝ) ^ 7 < 0)])
      (two_pow_mul_two_pow_div_add_le 936 7 948 (by norm_num)) (by
        rw [show ((T : ℝ) - 1) / 2 * γ * (1 - 1 / 32) =
          ((T : ℝ) * γ / 2 - γ / 2) * (31 / 32) by ring, hTγ]
        linarith [zpow_lt_one_of_neg₀ (one_lt_two : (1 : ℝ) < 2) (by norm_num : (-931 : ℤ) < 0)])
  refine ⟨Bool, inferInstance, ℕ → Bool, inferInstance, D, μ, hD, inferInstance, ξ, gF, quadObj,
    id, 0, 0, σ, p, 1, 1, γ, θ, h, ζ, T, measurable_pi_apply,
    TauCeti.Probability.iIndepFun_eval_infinitePi _, fun t ↦ Measure.infinitePi_map_eval _ t, hht,
    hglob, isSecondOrderSmooth_quadObj, isMinOn_quadObj, fun z ↦ ansgdcW_one _ _ _ _ _ _ z, hT1,
    zpow_pos zero_lt_two _, hθ0, hθ1, pow_pos zero_lt_two _, hζ0, hθ_eq, hγ_eq, hh_eq, rfl, ?_⟩
  rw [quadObj_delta_zero]; refine not_le_of_gt (lt_trans ?_ hlb)
  have hσ16 := (rpow_two_pow_le 196 (p / 16) 16 (by norm_num [p])).trans
    (by norm_num : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 112)
  rw [show ‖id (0 : ℝ)‖ = 0 by simp, show (0 : ℝ) ^ ((2 - p) / 2) = 0 from
      Real.zero_rpow (by norm_num [p]), rpow_two_pow_eq 196 (4 / 7) 112 (by norm_num),
    rpow_two_pow_eq 196 (2 / 7) 56 (by norm_num), rpow_two_pow_eq 196 (1 / 28) 7 (by norm_num),
    two_pow_nat_rpow_eq 936 ((2 * p - 2) / (4 * p - 1)) 117 (by norm_num [p]),
    two_pow_nat_rpow_eq 936 (2 / (4 * p - 1)) 468 (by norm_num [p]),
    two_pow_nat_rpow_eq 936 ((2 * p + 1) / (4 * p - 1)) 819 (by norm_num [p]),
    two_pow_nat_rpow_eq 936 (1 / 2 : ℝ) 468 (by norm_num)]
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, one_mul, one_pow]
  have h113 : 2 * (2 : ℝ) ^ 112 ≤ (2 : ℝ) ^ 468 :=
    (pow_succ' (2 : ℝ) 112).symm.trans_le (pow_le_pow_right₀ one_le_two (by norm_num))
  have h819 : (2 : ℝ) ^ 112 ≤ (2 : ℝ) ^ 819 := pow_le_pow_right₀ one_le_two (by norm_num)
  have h468 : (1 : ℝ) ≤ (2 : ℝ) ^ 468 := one_le_pow₀ one_le_two
  calc _ ≤ (20 * ((2 : ℝ) ^ 112 + (2 : ℝ) ^ 112) + 16 * (2 : ℝ) ^ 112) / (32 * (2 : ℝ) ^ 112) +
        ((2 : ℝ) ^ 112 + (2 : ℝ) ^ 112) / (2 * (2 : ℝ) ^ 112) +
        ((2 : ℝ) ^ 112 + (2 : ℝ) ^ 112) / (2 * (2 : ℝ) ^ 112) + 5 / 1 := by
        rw [← show (2 : ℝ) ^ 117 = 32 * (2 : ℝ) ^ 112 by norm_num]; gcongr <;> norm_num
    _ < 15 := by field_simp; norm_num
end CounterexampleTh3c
section CounterexampleTh3

/-- Counterexample refuting Proposition 1 (`\label{th3}`, `ansgdW`) under all standing and local
hypotheses (`IsHeavyTailedNoise`, `IsGlobalSmoothObjective`, `IsIndivSmoothObjective`,
`IsSecondOrderSmoothObjective`, `IsMinOn`, and `1 - θ`, `γ`, `ζ` formulas from
`heavy-tailednoise2.tex`). -/
theorem theorem_th3_counterexample :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (D : @Measure Ξ mΞ) (μ : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ξ mΞ D) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (ξ : ℕ → Ω → Ξ) (F : ℝ → Ξ → ℝ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ)
      (w0 wMin σ p L B H γ θ ζ : ℝ) (T : ℕ),
      (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧ (∀ t, μ.map (ξ t) = D) ∧
      IsHeavyTailedNoise gF gf D σ p ∧ IsGlobalSmoothObjective f gf gF D L ∧
      IsIndivSmoothObjective F gF f gf D w0 L B ∧ IsSecondOrderSmoothObjective f H ∧
      IsMinOn f Set.univ wMin ∧ (∀ z : ℕ → Ξ, ansgdW gF γ θ ζ w0 z 1 = w0) ∧
      1 ≤ T ∧ 0 < γ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ ζ ∧
      (1 - θ = min (1 / (σ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (2 * p / (4 * p - 1)))) 1) ∧
      (γ = (1 - θ) ^ (3 / (4 * p)) / (L * Real.sqrt T)) ∧ (ζ = θ / (1 - θ)) ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (ansgdW gF γ θ ζ w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
        (L * σ ^ (3 / (8 * p)) * (f w0 - sInf (Set.range f)) +
          (H / L ^ 2) * σ ^ ((4 * p - 3) / (4 * p)) +
          4 * (B / L + 1) ^ ((2 - p) / 2) * (σ ^ (1 / 5 : ℝ) + σ ^ (1 / 2 : ℝ)) +
          σ ^ (3 / (8 * p))) / (T : ℝ) ^ ((2 * p - 2) / (4 * p - 1)) +
        ‖gf w0‖ * σ ^ (1 / 2 : ℝ) / (T : ℝ) ^ ((2 * p - 1) / (4 * p - 1)) +
        (L * (f w0 - sInf (Set.range f)) + 1 + 4 * (B / L + 1) ^ ((2 - p) / 2)) / Real.sqrt T +
        2 * ‖gf w0‖ / (T : ℝ)) := by
  let M : ℝ := (2 : ℝ) ^ 337; let ε : ℝ := (2 : ℝ) ^ 46; let D := twoPointMeasure (ε / (M + ε))
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ D; let ξ t (ω : ℕ → Bool) := ω t
  let σ : ℝ := (2 : ℝ) ^ 192; let p : ℝ := 2; let T : ℕ := 2 ^ 280
  let γ : ℝ := (2 : ℝ) ^ (-236 : ℤ); let θ : ℝ := 1 - (2 : ℝ) ^ (-256 : ℤ); let ζ := θ / (1 - θ)
  let F w z := quadObj w + twoPointDelta M ε z * w; let gF w z := w + twoPointDelta M ε z
  have hM : 0 < M := pow_pos zero_lt_two 337; have hε : 0 < ε := pow_pos zero_lt_two 46
  have hD := isProb_twoPoint_div hM hε; have hT1 : (1 : ℕ) ≤ T := one_le_pow₀ (by norm_num)
  have hht : IsHeavyTailedNoise gF id D σ p := isHeavyTailed_twoPoint_pow (a := 46) (b := 337)
    (s := 192) (e1 := 92) (e2 := 674) (e3 := 384) id (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by omega) (by omega)
  have hindiv : IsIndivSmoothObjective F gF quadObj id D 0 1 M :=
    (max_eq_left (pow_le_pow_right₀ one_le_two (by norm_num)) : max M ε = M) ▸
      isIndivSmooth_quad_twoPoint hM hε
  have hglob := hindiv.toIsGlobalSmoothObjective
  obtain ⟨h1mθ, hθ0, hθ1, -, hζ0, hζ_le⟩ := one_sub_zpow_props 256 (by omega)
  have hσ12 := rpow_two_pow_eq 192 (1 / 2) 96 (by norm_num)
  have hTsq : Real.sqrt T = (2 : ℝ) ^ 140 := by
    dsimp only [T]; rw [Nat.cast_pow, Nat.cast_ofNat]; exact sqrt_pow_two 280 140 rfl
  have hθ_eq : 1 - θ = min (1 / (σ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (2 * p / (4 * p - 1)))) 1 := by
    rw [h1mθ, hσ12, two_pow_nat_rpow_eq 280 _ 160 (by norm_num [p]), inv_two_pow_mul (a := 96)
      (b := 160) (c := -256) (by norm_num), min_eq_left (zpow_le_one_of_nonpos₀ one_le_two
      (by norm_num))]
  have hγ_eq : γ = (1 - θ) ^ (3 / (4 * p)) / (1 * Real.sqrt T) := by
    rw [one_mul, h1mθ, hTsq, rpow_two_zpow_eq (-256) (3 / (4 * p)) (-96) (by norm_num [p])]
    exact (zpow_div_two_pow (a := -96) (b := 140) (c := -236) (by norm_num)).symm
  have hstepM : Measurable fun q : ℝ × ℝ × ℝ × Bool ↦
      ansgdStepM gF θ ζ q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp_rw [ansgdStepM_def]; exact (measurable_fst.const_smul θ).add
      ((measurable_extrap_gF hglob.stronglyMeasurable_gF ζ).const_smul (1 - θ))
  have hlb : (7 : ℝ) * (2 : ℝ) ^ 40 < (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖id (ansgdW gF γ θ ζ 0 (fun k ↦ ξ k ω) t)‖ ∂μ := by
    simp_rw [ansgdW_eq]
    have hTγ : (T : ℝ) * γ = (2 : ℝ) ^ 44 :=
      two_pow_mul_zpow (a := 280) (b := -236) (c := 44) (by norm_num)
    refine allFalse_lb_of_le (M := M) (ε := ε) (γ := γ) (r := 1 / 2048) T hT1 hM hε
      (zpow_pos zero_lt_two _).le id (fun _ _ ↦ le_rfl) rfl (fun _ _ ↦ rfl)
      (ansgdStepM gF θ ζ) hstepM (fun m w wp hm0 _ hwT _ hdwγ ↦ by
        rw [hTγ] at hwT
        have hζγ : ζ * γ ≤ (2 : ℝ) ^ 20 := (mul_le_mul_of_nonneg_right hζ_le
          (zpow_pos zero_lt_two _).le).trans_eq (zpow_mul_zpow_two (a := 256) (b := -236)
            (c := 20) (by norm_num))
        have hζdw : ζ * (w - wp) ≤ ζ * γ := mul_le_mul_of_nonneg_left hdwγ hζ0
        have hv : w + ζ * (w - wp) < ε := by
          dsimp only [ε]; linarith [show (2 : ℝ) ^ 44 + (2 : ℝ) ^ 20 < (2 : ℝ) ^ 46 by norm_num]
        rw [ansgdStepM_def]; simp only [smul_eq_mul, gF, twoPointDelta, Bool.false_eq_true,
          ↓reduceIte]; linarith [mul_nonpos_of_nonneg_of_nonpos hθ0 hm0, mul_neg_of_pos_of_neg
            (by linarith : 0 < 1 - θ) (by linarith : w + ζ * (w - wp) + -ε < 0)])
      (two_pow_mul_two_pow_div_add_le 280 46 337 (by norm_num)) (by
        rw [show ((T : ℝ) - 1) / 2 * γ * (1 - 1 / 2048) = ((T : ℝ) * γ / 2 - γ / 2) *
          (2047 / 2048) by ring, hTγ]
        linarith [zpow_lt_one_of_neg₀ (one_lt_two : (1 : ℝ) < 2) (by norm_num : (-236 : ℤ) < 0),
          show (7 : ℝ) * (2 : ℝ) ^ 40 < ((2 : ℝ) ^ 44 / 2 - 1 / 2) * (2047 / 2048) by norm_num])
  refine ⟨Bool, inferInstance, ℕ → Bool, inferInstance, D, μ, hD, inferInstance, ξ, F, gF,
    quadObj, id, 0, 0, σ, p, 1, M, 1, γ, θ, ζ, T, measurable_pi_apply,
    TauCeti.Probability.iIndepFun_eval_infinitePi _, fun t ↦ Measure.infinitePi_map_eval _ t, hht,
    hglob, hindiv, isSecondOrderSmooth_quadObj, isMinOn_quadObj, fun z ↦ ansgdW_one _ _ _ _ _ z,
    hT1, zpow_pos zero_lt_two _, hθ0, hθ1, hζ0, hθ_eq, hγ_eq, rfl, ?_⟩
  rw [quadObj_delta_zero]; refine not_le_of_gt (lt_trans ?_ hlb)
  have hσ15 := (rpow_two_pow_le 192 (1 / 5 : ℝ) 48 (by norm_num)).trans
    (by norm_num : (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ 96)
  have h140 : (1 : ℝ) ≤ (2 : ℝ) ^ 140 := one_le_pow₀ one_le_two
  rw [show ‖id (0 : ℝ)‖ = 0 by simp, show (2 - p) / 2 = 0 by norm_num [p], Real.rpow_zero,
    rpow_two_pow_eq 192 ((4 * p - 3) / (4 * p)) 120 (by norm_num [p]),
    rpow_two_pow_eq 192 (3 / (8 * p)) 36 (by norm_num [p]), hσ12,
    two_pow_nat_rpow_eq 280 _ 80 (by norm_num [p]), hTsq]
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, one_mul, one_pow, div_one, mul_one]
  calc _ ≤ ((2 : ℝ) ^ 120 + 4 * ((2 : ℝ) ^ 96 + (2 : ℝ) ^ 96) + (2 : ℝ) ^ 96) / (2 : ℝ) ^ 80 +
        (1 + 4 : ℝ) / 1 := by gcongr <;> norm_num
    _ < (7 : ℝ) * (2 : ℝ) ^ 40 := by
        rw [show (2 : ℝ) ^ 96 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 80 by rw [← pow_add],
          show (2 : ℝ) ^ 120 = (2 : ℝ) ^ 40 * (2 : ℝ) ^ 80 by rw [← pow_add]]
        field_simp; norm_num
end CounterexampleTh3
end Papers.arxiv_2410_16561
end
