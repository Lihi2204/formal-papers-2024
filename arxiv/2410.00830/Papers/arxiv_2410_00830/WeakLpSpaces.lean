module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import Papers.arxiv_2410_00830.Defs
public import Papers.arxiv_2410_00830.FractionalCalculus

/-!
# Weak Bochner-Lebesgue Spaces and Sharp Endpoint Properties of $J_{t_0, t}^\alpha$ on $L^1$

Formalizes Subsection 3.1 ("Improving [8, Corollary 1]", lines 483–525) and
Section 1 items (i)(a1)–(a2) (lines 155–157) of Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

- Basic properties of the distribution function $\lambda_f(r)$ (`distFunc`), the weak-$L^p$
  functional $[f]_{L_w^p(t_0, t_1; X)}$ (`weakLpQuasiNorm`), and vector-space closure of
  $L_w^p(t_0, t_1; X)$ (`MemWeakBochnerLp`).
- **Theorem 6(i)** (`\label{inclusoeslp}`, lines 498–504): For $p \in [1, \infty)$,
  $L^p(t_0, t_1; X)$ is a proper vector subspace of $L_w^p(t_0, t_1; X)$ and
  $[f]_{L_w^p(t_0, t_1; X)} \le \|f\|_{L^p(t_0, t_1; X)}$ for every $f \in L^p(t_0, t_1; X)$
  (`MemBochnerLp.memWeakBochnerLp`, `weakLpQuasiNorm_le_bochnerLpNorm`,
  `exists_memWeakBochnerLp_not_memBochnerLp`, `inclusoeslp_i`).
- **Theorem 6(ii)** (`\label{inclusoeslp}`, lines 506–511): For $1 \le p < q < \infty$,
  $L_w^q(t_0, t_1; X) \subset L^p(t_0, t_1; X)$ and
  $$\|f\|_{L^p(t_0, t_1; X)} \le
    \left(\frac{q}{q - p}\right)^{1/p} (t_1 - t_0)^{(q - p)/(p q)} [f]_{L_w^q(t_0, t_1; X)}$$
  for every $f \in L_w^q(t_0, t_1; X)$ (`MemWeakBochnerLp.memBochnerLp_of_lt`,
  `bochnerLpNorm_le_of_memWeakBochnerLp`, `inclusoeslp_ii`).
- **Section 1 (i)(a1)–(a2)** (lines 155–157): For $\alpha \in (0, 1)$,
  $J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to L_w^{1/(1 - \alpha)}(t_0, t_1; X)$ and
  $J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to L^q(t_0, t_1; X)$ (for $1 \le q < 1/(1 - \alpha)$)
  are bounded (`MemBochnerLp.memWeakBochnerLp_rlFractionalIntegral_one`,
  `weakLpQuasiNorm_rlFractionalIntegral_le_bochnerLpNorm_one`,
  `MemBochnerLp.memBochnerLp_rlFractionalIntegral_one`,
  `bochnerLpNorm_rlFractionalIntegral_le_bochnerLpNorm_one`).
- **Theorem 7** (`\label{comp01}`, lines 516–525): For $\alpha \in (0, 1)$ and any
  $r \in (1/(1 - \alpha), \infty]$,
  $J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subset L_w^r(t_0, t_1; X)$
  (`comp01`, `comp01_top`, `comp01_ennreal`).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Basic Properties of `distFunc`, `weakLpQuasiNorm`, and `MemWeakBochnerLp` -/

theorem distFunc_ne_top (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ f r ≠ ∞ :=
  (distFunc_lt_top t₀ t₁ f r).ne

theorem ofReal_distFunc_toReal (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    ENNReal.ofReal (distFunc t₀ t₁ f r).toReal = distFunc t₀ t₁ f r :=
  ENNReal.ofReal_toReal (distFunc_ne_top t₀ t₁ f r)

theorem distFunc_toReal_le_length {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (f : ℝ → X) (r : ℝ) :
    (distFunc t₀ t₁ f r).toReal ≤ t₁ - t₀ := by
  have h1 : distFunc t₀ t₁ f r ≤ ENNReal.ofReal (t₁ - t₀) := distFunc_le_length f r
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr ht)] at hle

@[simp]
theorem distFunc_zero (t₀ t₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    distFunc t₀ t₁ (0 : ℝ → X) r = 0 := by
  rw [distFunc_def]
  have hemp : { t ∈ Icc t₀ t₁ | r < ‖(0 : ℝ → X) t‖ } = ∅ := by
    ext t
    simp [hr.not_gt]
  rw [hemp, measure_empty]

@[simp]
theorem distFunc_neg (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ (-f) r = distFunc t₀ t₁ f r := by
  simp [distFunc_def]

theorem distFunc_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) (r : ℝ) :
    distFunc t₀ t₁ f r = distFunc t₀ t₁ g r := by
  rw [distFunc_eq_restrict, distFunc_eq_restrict]
  refine measure_congr (hfg.mono fun t ht ↦ ?_)
  dsimp
  rw [ht]

theorem distFunc_add_le (t₀ t₁ : ℝ) (f g : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ (f + g) r ≤ distFunc t₀ t₁ f (r / 2) + distFunc t₀ t₁ g (r / 2) := by
  rw [distFunc_def, distFunc_def, distFunc_def]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro t ⟨htI, htr⟩
  by_contra hnot
  have h1 : ‖f t‖ ≤ r / 2 := not_lt.mp fun h ↦ hnot (Or.inl ⟨htI, h⟩)
  have h2 : ‖g t‖ ≤ r / 2 := not_lt.mp fun h ↦ hnot (Or.inr ⟨htI, h⟩)
  have h3 : ‖(f + g) t‖ ≤ r := by
    calc ‖(f + g) t‖ = ‖f t + g t‖ := rfl
      _ ≤ ‖f t‖ + ‖g t‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := add_le_add h1 h2
      _ = r := add_halves r
  exact h3.not_gt htr

/-- For $f \in L_w^p(t_0, t_1; X)$ with $p > 0$ and any $r > 0$,
$(r^p \lambda_f(r))^{1/p} \le [f]_{L_w^p(t_0, t_1; X)}$. -/
theorem rpow_mul_distFunc_toReal_rpow_le_weakLpQuasiNorm
    {p t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p)
    (hf : MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) ≤ weakLpQuasiNorm p t₀ t₁ f := by
  have hbdd := ((memWeakBochnerLp_ofReal_iff hp).mp hf).2
  rw [weakLpQuasiNorm_eq_sSup hp]
  exact le_csSup hbdd ⟨r, hr, rfl⟩

/-- For $f \in L_w^p(t_0, t_1; X)$ with $p > 0$ and any $r > 0$,
$r^p \lambda_f(r) \le [f]_{L_w^p(t_0, t_1; X)}^p$. -/
theorem rpow_mul_distFunc_toReal_le_weakLpQuasiNorm_rpow
    {p t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p)
    (hf : MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    r ^ p * (distFunc t₀ t₁ f r).toReal ≤ weakLpQuasiNorm p t₀ t₁ f ^ p := by
  have hle := rpow_mul_distFunc_toReal_rpow_le_weakLpQuasiNorm hp hf hr
  have hnn : 0 ≤ r ^ p * (distFunc t₀ t₁ f r).toReal := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hle hp.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow

/-- For $f \in L_w^p(t_0, t_1; X)$ with $p > 0$ and any $r > 0$,
$\lambda_f(r) \le [f]_{L_w^p(t_0, t_1; X)}^p r^{-p}$. -/
theorem distFunc_toReal_le_weakLpQuasiNorm_rpow_mul
    {p t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p)
    (hf : MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    (distFunc t₀ t₁ f r).toReal ≤ weakLpQuasiNorm p t₀ t₁ f ^ p * r ^ (-p) := by
  have hle := rpow_mul_distFunc_toReal_le_weakLpQuasiNorm_rpow hp hf hr
  have hrp : 0 < r ^ (-p) := Real.rpow_pos_of_pos hr (-p)
  have hmul := mul_le_mul_of_nonneg_right hle hrp.le
  rwa [mul_right_comm, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Extended-real form of `distFunc_toReal_le_weakLpQuasiNorm_rpow_mul`. -/
theorem distFunc_le_ofReal_weakLpQuasiNorm_rpow_mul
    {p t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p)
    (hf : MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    distFunc t₀ t₁ f r ≤ ENNReal.ofReal (weakLpQuasiNorm p t₀ t₁ f ^ p * r ^ (-p)) := by
  rw [← ofReal_distFunc_toReal t₀ t₁ f r]
  exact ENNReal.ofReal_le_ofReal (distFunc_toReal_le_weakLpQuasiNorm_rpow_mul hp hf hr)

/-- Upper bound criterion for `weakLpQuasiNorm`. -/
theorem weakLpQuasiNorm_le_of_forall_le {p t₀ t₁ : ℝ} (hp : 0 < p) {f : ℝ → X} {M : ℝ}
    (h : ∀ r > 0, (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) ≤ M) :
    weakLpQuasiNorm p t₀ t₁ f ≤ M := by
  rw [weakLpQuasiNorm_eq_sSup hp]
  refine csSup_le ⟨(1 ^ p * (distFunc t₀ t₁ f 1).toReal) ^ (1 / p), 1, one_pos, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

theorem bddAbove_weakLpSet_of_forall_le {p t₀ t₁ : ℝ} {f : ℝ → X} {M : ℝ}
    (h : ∀ r > 0, (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) ≤ M) :
    BddAbove { y : ℝ | ∃ r > 0, y = (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

theorem MemWeakBochnerLp.aestronglyMeasurable {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) :
    AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁)) :=
  (MeasureTheory.memLorentz_iff.mp hf).1

theorem MemWeakBochnerLp.zero (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    MemWeakBochnerLp p t₀ t₁ (0 : ℝ → X) :=
  MeasureTheory.MemLorentz.zero

theorem MemWeakBochnerLp.neg {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) :
    MemWeakBochnerLp p t₀ t₁ (-f) :=
  MeasureTheory.MemLorentz.neg hf

theorem MemWeakBochnerLp.congr_ae {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemWeakBochnerLp p t₀ t₁ g :=
  MeasureTheory.MemLorentz.congr_ae hf hfg

theorem MemWeakBochnerLp.const_smul [NormedSpace ℝ X] {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) (c : ℝ) :
    MemWeakBochnerLp p t₀ t₁ (c • f) :=
  MeasureTheory.MemLorentz.const_smul hf c

theorem MemWeakBochnerLp.add {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) (hg : MemWeakBochnerLp p t₀ t₁ g) :
    MemWeakBochnerLp p t₀ t₁ (f + g) :=
  MeasureTheory.MemLorentz.add hf hg

theorem MemWeakBochnerLp.sub {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemWeakBochnerLp p t₀ t₁ f) (hg : MemWeakBochnerLp p t₀ t₁ g) :
    MemWeakBochnerLp p t₀ t₁ (f - g) :=
  MeasureTheory.MemLorentz.sub hf hg

/-! ## Theorem 6(i): Chebyshev's Inequality and $L^p(t_0, t_1; X) \subsetneq L_w^p(t_0, t_1; X)$ -/

/-- **Theorem 6(i), inclusion** (`\label{inclusoeslp}`, lines 500–504): for $p > 0$,
$L^p(t_0, t_1; X) \subset L_w^p(t_0, t_1; X)$, directly from the Lorentz monotonicity
`MeasureTheory.eLorentzNorm_top_right_le_same`. -/
theorem MemBochnerLp.memWeakBochnerLp {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f := by
  rw [memWeakBochnerLp_iff, MeasureTheory.memLorentz_iff]
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  calc
    MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁))
      ≤ MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal p)
          (volume.restrict (Icc t₀ t₁)) :=
        MeasureTheory.eLorentzNorm_top_right_le_same f _ _
    _ = eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) :=
        MeasureTheory.eLorentzNorm_same_eq_eLpNorm hf.aestronglyMeasurable _
    _ < ∞ := hf.eLpNorm_lt_top

/-- **Theorem 6(i), Chebyshev bound** (`\label{inclusoeslp}`, line 502): for $p > 0$ and
$f \in L^p(t_0, t_1; X)$, $[f]_{L_w^p(t_0, t_1; X)} \le \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem weakLpQuasiNorm_le_bochnerLpNorm {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    weakLpQuasiNorm p t₀ t₁ f ≤ bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  rw [weakLpQuasiNorm_def, bochnerLpNorm_def]
  refine ENNReal.toReal_mono hf.eLpNorm_ne_top ?_
  calc
    MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁))
      ≤ MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal p)
          (volume.restrict (Icc t₀ t₁)) :=
        MeasureTheory.eLorentzNorm_top_right_le_same f _ _
    _ = eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) :=
        MeasureTheory.eLorentzNorm_same_eq_eLpNorm hf.aestronglyMeasurable _

/-- **Chebyshev / Markov inequality on $[t_0, t_1]$**: for $p > 0$,
$f \in L^p(t_0, t_1; X)$, and $r > 0$,
$(r^p \lambda_f(r))^{1/p} \le \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem rpow_mul_distFunc_toReal_rpow_le_bochnerLpNorm
    {p t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p)
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) ≤
      bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
  (rpow_mul_distFunc_toReal_rpow_le_weakLpQuasiNorm hp hf.memWeakBochnerLp hr).trans
    (weakLpQuasiNorm_le_bochnerLpNorm hf)

section ShiftedPowerProfile

variable [NormedSpace ℝ X]

/-- The shifted power profile $f(t) = (t - t_0)^s \cdot v$ for $t > t_0$ (and $0$ for $t \le t_0$),
used to separate $L_w^p(t_0, t_1; X)$ from $L^p(t_0, t_1; X)$ in Theorem 6(i) and to construct the
endpoint counterexamples in Theorem 7. -/
noncomputable def shiftedPowerProfile (t₀ s : ℝ) (v : X) (t : ℝ) : X :=
  if t₀ < t then (t - t₀) ^ s • v else 0

theorem shiftedPowerProfile_of_gt {t₀ s t : ℝ} (v : X) (ht : t₀ < t) :
    shiftedPowerProfile t₀ s v t = (t - t₀) ^ s • v :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

theorem shiftedPowerProfile_of_le {t₀ s t : ℝ} (v : X) (ht : t ≤ t₀) :
    shiftedPowerProfile t₀ s v t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (ht.not_gt h).elim

theorem norm_shiftedPowerProfile_of_gt {t₀ s t : ℝ} (v : X) (ht : t₀ < t) :
    ‖shiftedPowerProfile t₀ s v t‖ = (t - t₀) ^ s * ‖v‖ := by
  rw [shiftedPowerProfile_of_gt v ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) s)]

theorem aestronglyMeasurable_shiftedPowerProfile (t₀ s : ℝ) (v : X) {μ : Measure ℝ} :
    AEStronglyMeasurable (shiftedPowerProfile t₀ s v) μ := by
  have heq : shiftedPowerProfile t₀ s v =
      (Ioi t₀).indicator (fun t ↦ (t - t₀) ^ s • v) := by
    ext t
    by_cases ht : t₀ < t <;> simp [shiftedPowerProfile, ht]
  rw [heq]
  exact (((measurable_id.sub_const t₀).pow_const s).aestronglyMeasurable.smul_const v).indicator
    measurableSet_Ioi

theorem integrableOn_Ioo_sub_rpow_iff {t₀ t₁ s : ℝ} (ht : t₀ < t₁) :
    IntegrableOn (fun t : ℝ ↦ (t - t₀) ^ s) (Ioo t₀ t₁) volume ↔ -1 < s := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  have hcomp := IntervalIntegrable.comp_sub_right_iff (f := fun x : ℝ ↦ x ^ s)
    (a := 0) (b := t₁ - t₀) (c := t₀)
  rw [zero_add, sub_add_cancel] at hcomp
  rw [hcomp, intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr ht.le),
    intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ht)]

/-- For $t_0 < t_1$, $p > 0$, and $v \ne 0$, the shifted power profile
$t \mapsto (t - t_0)^s \cdot v$ belongs to $L^p(t_0, t_1; X)$ if and only if $s p > -1$. -/
theorem memBochnerLp_shiftedPowerProfile_iff {t₀ t₁ s p : ℝ} (ht : t₀ < t₁) (hp : 0 < p)
    {v : X} (hv : v ≠ 0) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (shiftedPowerProfile t₀ s v) ↔ -1 < s * p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (shiftedPowerProfile t₀ s v)
      (volume.restrict (Ioo t₀ t₁)) :=
    aestronglyMeasurable_shiftedPowerProfile t₀ s v
  have hvpos : 0 < ‖v‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p
  rw [memBochnerLp_iff_Ioo, MemLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)]
  have hcongr : ∫⁻ t in Ioo t₀ t₁, ‖shiftedPowerProfile t₀ s v t‖ₑ ^ p =
      ENNReal.ofReal (‖v‖ ^ p) * ∫⁻ t in Ioo t₀ t₁, ENNReal.ofReal ((t - t₀) ^ (s * p)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t htI ↦ ?_
    have hpos : 0 < t - t₀ := sub_pos.mpr htI.1
    rw [← ofReal_norm, norm_shiftedPowerProfile_of_gt v htI.1,
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hpos s) (norm_pos_iff.mpr hv)),
      Real.mul_rpow (Real.rpow_nonneg hpos.le s) (norm_nonneg v),
      ← Real.rpow_mul hpos.le, mul_comm, ENNReal.ofReal_mul hvpos.le]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo t₀ t₁)] fun t : ℝ ↦ (t - t₀) ^ (s * p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htI
    exact Real.rpow_nonneg (sub_pos.mpr htI.1).le _
  have hmul_lt_top :
      ENNReal.ofReal (‖v‖ ^ p) * ∫⁻ t in Ioo t₀ t₁, ENNReal.ofReal ((t - t₀) ^ (s * p)) < ∞ ↔
        ∫⁻ t in Ioo t₀ t₁, ENNReal.ofReal ((t - t₀) ^ (s * p)) ≠ ∞ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h)⟩
    rcases ENNReal.mul_lt_top_iff.mp h with ⟨_, h2⟩ | h0 | h0
    · exact h2.ne
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hvpos).ne'
    · rw [h0]
      exact ENNReal.zero_ne_top
  have hmeas_pow : AEStronglyMeasurable (fun t : ℝ ↦ (t - t₀) ^ (s * p))
      (volume.restrict (Ioo t₀ t₁)) :=
    ((measurable_id.sub_const t₀).pow_const (s * p)).aestronglyMeasurable
  rw [hcongr, hmul_lt_top,
    lintegral_ofReal_ne_top_iff_integrable hmeas_pow hnn,
    ← IntegrableOn, integrableOn_Ioo_sub_rpow_iff ht]

/-- For $p > 0$, the critical profile $t \mapsto (t - t_0)^{-1/p} \cdot v$ belongs to
$L_w^p(t_0, t_1; X)$ with $[f]_{L_w^p(t_0, t_1; X)} \le \|v\|_X$. -/
theorem memWeakBochnerLp_shiftedPowerProfile_neg_inv {p : ℝ} (hp : 0 < p) (t₀ t₁ : ℝ) (v : X) :
    MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) := by
  rw [memWeakBochnerLp_ofReal_iff hp]
  refine ⟨aestronglyMeasurable_shiftedPowerProfile t₀ (-1 / p) v,
    bddAbove_weakLpSet_of_forall_le (M := ‖v‖) fun r hr ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : distFunc t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) (0 : X)) r = 0 := by
      have heq : shiftedPowerProfile t₀ (-1 / p) (0 : X) = 0 := by
        ext t
        simp [shiftedPowerProfile]
      rw [heq, distFunc_zero t₀ t₁ hr.le]
    rw [h0, ENNReal.toReal_zero, mul_zero, Real.zero_rpow (one_div_ne_zero hp.ne'), norm_zero]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsub : { t ∈ Icc t₀ t₁ | r < ‖shiftedPowerProfile t₀ (-1 / p) v t‖ } ⊆
        Ioo t₀ (t₀ + (r / ‖v‖) ^ (-p)) := by
      intro t ⟨htI, htr⟩
      have ht0 : t₀ < t := by
        by_contra! hle
        rw [shiftedPowerProfile_of_le v hle, norm_zero] at htr
        exact hr.not_gt htr
      rw [norm_shiftedPowerProfile_of_gt v ht0, ← div_lt_iff₀ hvpos] at htr
      have hrpow := Real.rpow_lt_rpow (div_pos hr hvpos).le htr hp
      rw [← Real.rpow_mul (sub_pos.mpr ht0).le, neg_div, neg_mul, one_div_mul_cancel hp.ne',
        Real.rpow_neg_one] at hrpow
      have hlt := (lt_inv_comm₀ (Real.rpow_pos_of_pos (div_pos hr hvpos) p)
        (sub_pos.mpr ht0)).mp hrpow
      rw [← Real.rpow_neg (div_pos hr hvpos).le] at hlt
      exact ⟨ht0, by linarith⟩
    have hmeas_le : distFunc t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) r ≤
        ENNReal.ofReal ((r / ‖v‖) ^ (-p)) := by
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Ioo, add_sub_cancel_left]
    have htoReal : (distFunc t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) r).toReal ≤
        (r / ‖v‖) ^ (-p) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hprod : r ^ p * (distFunc t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) r).toReal ≤
        ‖v‖ ^ p := by
      calc r ^ p * (distFunc t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) r).toReal
          ≤ r ^ p * (r / ‖v‖) ^ (-p) := mul_le_mul_of_nonneg_left htoReal (by positivity)
        _ = ‖v‖ ^ p := by
            rw [Real.div_rpow hr.le hvpos.le, div_eq_mul_inv, ← mul_assoc,
              ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul,
              Real.rpow_neg hvpos.le, inv_inv]
    have hrpow := Real.rpow_le_rpow (by positivity) hprod (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul hvpos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

/-- For $t_0 < t_1$, $p > 0$, and $v \ne 0$, the critical profile
$t \mapsto (t - t_0)^{-1/p} \cdot v$ does not belong to $L^p(t_0, t_1; X)$. -/
theorem not_memBochnerLp_shiftedPowerProfile_neg_inv {t₀ t₁ p : ℝ} (ht : t₀ < t₁) (hp : 0 < p)
    {v : X} (hv : v ≠ 0) :
    ¬ MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (shiftedPowerProfile t₀ (-1 / p) v) := by
  rw [memBochnerLp_shiftedPowerProfile_iff ht hp hv, neg_div, neg_mul,
    one_div_mul_cancel hp.ne']
  exact lt_irrefl (-1)

/-- **Theorem 6(i), proper inclusion witness** (`\label{inclusoeslp}`, lines 500–504): for
$p > 0$, $t_0 < t_1$, and nontrivial $X$, there exists $f \in L_w^p(t_0, t_1; X)$ such that
$f \notin L^p(t_0, t_1; X)$. -/
theorem exists_memWeakBochnerLp_not_memBochnerLp [Nontrivial X]
    {p t₀ t₁ : ℝ} (hp : 0 < p) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        ¬ MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact ⟨shiftedPowerProfile t₀ (-1 / p) v,
    memWeakBochnerLp_shiftedPowerProfile_neg_inv hp t₀ t₁ v,
    not_memBochnerLp_shiftedPowerProfile_neg_inv ht hp hv⟩

/-- **Theorem 6(i)** (`\label{inclusoeslp}`, lines 500–504): For $p \in [1, \infty)$ and
$t_0 < t_1$, $L^p(t_0, t_1; X)$ is a proper vector subspace of $L_w^p(t_0, t_1; X)$ and
$[f]_{L_w^p(t_0, t_1; X)} \le \|f\|_{L^p(t_0, t_1; X)}$ for every $f \in L^p(t_0, t_1; X)$. -/
theorem inclusoeslp_i [Nontrivial X] {p t₀ t₁ : ℝ} (hp : 1 ≤ p) (ht : t₀ < t₁) :
    (∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        weakLpQuasiNorm p t₀ t₁ f ≤ bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) ∧
    (∃ f : ℝ → X,
      MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        ¬ MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  exact ⟨fun _ hf ↦ ⟨hf.memWeakBochnerLp, weakLpQuasiNorm_le_bochnerLpNorm hf⟩,
    exists_memWeakBochnerLp_not_memBochnerLp hp0 ht⟩

end ShiftedPowerProfile

/-! ## Theorem 6(ii): Embedding $L_w^q(t_0, t_1; X) \subset L^p(t_0, t_1; X)$ for $1 \le p < q$ -/

/-- Layer-cake upper bound on $\int_{t_0}^{t_1} \|f(t)\|_X^p \, dt$ for
$f \in L_w^q(t_0, t_1; X)$ with $0 < p < q$. -/
theorem lintegral_rpow_enorm_le_of_memWeakBochnerLp
    {p q t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p) (hpq : p < q) (ht : t₀ ≤ t₁)
    (hf : MemWeakBochnerLp (ENNReal.ofReal q) t₀ t₁ f) :
    ∫⁻ t in Icc t₀ t₁, ‖f t‖ₑ ^ p ≤
      ENNReal.ofReal
        ((q / (q - p)) * (t₁ - t₀) ^ ((q - p) / q) * (weakLpQuasiNorm q t₀ t₁ f) ^ p) := by
  let μ : Measure ℝ := volume.restrict (Icc t₀ t₁)
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  set L : ℝ := t₁ - t₀
  set A : ℝ := weakLpQuasiNorm q t₀ t₁ f
  have hL_nn : 0 ≤ L := sub_nonneg.mpr ht
  have hA_nn : 0 ≤ A := weakLpQuasiNorm_nonneg q t₀ t₁ f
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf.aestronglyMeasurable.eNorm hp]
  have hmeas_eq : ∀ r > 0, μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } = distFunc t₀ t₁ f r := by
    intro r hr
    rw [distFunc_eq_restrict]
    congr 1
    ext y
    simp only [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le]
  by_cases hAL : A = 0 ∨ L = 0
  · have hzero : ∫⁻ r in Ioi (0 : ℝ),
        μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun r hr ↦ ?_).trans
        lintegral_zero
      rw [hmeas_eq r hr]
      have hd0 : distFunc t₀ t₁ f r = 0 := by
        rcases hAL with hA0 | hL0
        · refine le_antisymm ((distFunc_le_ofReal_weakLpQuasiNorm_rpow_mul hq hf hr).trans ?_)
            zero_le
          change ENNReal.ofReal (A ^ q * r ^ (-q)) ≤ 0
          rw [hA0, Real.zero_rpow hq.ne', zero_mul, ENNReal.ofReal_zero]
        · refine le_antisymm ((distFunc_le_length f r).trans ?_) zero_le
          change ENNReal.ofReal L ≤ 0
          rw [hL0, ENNReal.ofReal_zero]
      rw [hd0, zero_mul]
    rw [hzero, mul_zero]
    exact zero_le
  push Not at hAL
  rcases hAL with ⟨hA_ne, hL_ne⟩
  have hA_pos : 0 < A := hA_nn.lt_of_ne' hA_ne
  have hL_pos : 0 < L := hL_nn.lt_of_ne' hL_ne
  set R : ℝ := A * L ^ (-1 / q)
  have hR_pos : 0 < R := mul_pos hA_pos (Real.rpow_pos_of_pos hL_pos _)
  have hsplit_set : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR_pos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Ioc_disjoint_Ioi le_rfl
  rw [hsplit_set, lintegral_union measurableSet_Ioi hdisj, ← setLIntegral_congr Ioo_ae_eq_Ioc]
  have h1 : ∫⁻ r in Ioo (0 : ℝ) R,
      μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1)) ≤
      ENNReal.ofReal (L * (R ^ p / p)) := by
    calc ∫⁻ r in Ioo (0 : ℝ) R,
          μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1))
        ≤ ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal L * ENNReal.ofReal (r ^ (p - 1)) := by
          refine setLIntegral_mono (by fun_prop) fun r hr ↦ ?_
          rw [hmeas_eq r hr.1]
          exact mul_le_mul_left (distFunc_le_length f r) _
      _ = ENNReal.ofReal L * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (p - 1)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (L * (R ^ p / p)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR_pos.le, sub_add_cancel,
            ← ENNReal.ofReal_mul hL_pos.le]
  have h2 : ∫⁻ r in Ioi R,
      μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1)) ≤
      ENNReal.ofReal (A ^ q * (R ^ (p - q) / (q - p))) := by
    calc ∫⁻ r in Ioi R,
          μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1))
        ≤ ∫⁻ r in Ioi R, ENNReal.ofReal (A ^ q) * ENNReal.ofReal (r ^ (p - q - 1)) := by
          refine setLIntegral_mono (by fun_prop) fun r (hr : R < r) ↦ ?_
          have hr0 : 0 < r := hR_pos.trans hr
          have hdist_le := distFunc_le_ofReal_weakLpQuasiNorm_rpow_mul hq hf hr0
          rw [hmeas_eq r hr0]
          refine (mul_le_mul_left hdist_le _).trans_eq ?_
          change ENNReal.ofReal (A ^ q * r ^ (-q)) * ENNReal.ofReal (r ^ (p - 1)) =
            ENNReal.ofReal (A ^ q) * ENNReal.ofReal (r ^ (p - q - 1))
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hr0,
            ENNReal.ofReal_mul (by positivity)]
          congr 3
          ring
      _ = ENNReal.ofReal (A ^ q) * ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (p - q - 1)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (A ^ q * (R ^ (p - q) / (q - p))) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hR_pos, sub_add_cancel,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [neg_div, ← div_neg, neg_sub]
  have halg : p * (L * (R ^ p / p) + A ^ q * (R ^ (p - q) / (q - p))) =
      (q / (q - p)) * L ^ ((q - p) / q) * A ^ p := by
    have hRp : L * (R ^ p / p) = p⁻¹ * L ^ ((q - p) / q) * A ^ p := by
      dsimp [R]
      rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul hL_pos.le]
      have hexp : L * L ^ (-1 / q * p) = L ^ ((q - p) / q) := by
        have h1 := (Real.rpow_add_one hL_pos.ne' (-1 / q * p)).symm
        rw [mul_comm L]
        refine h1.trans ?_
        congr 1
        have hq_ne : q ≠ 0 := hq.ne'
        field_simp
        ring
      calc L * (A ^ p * L ^ (-1 / q * p) / p)
          = p⁻¹ * (L * L ^ (-1 / q * p)) * A ^ p := by ring
        _ = p⁻¹ * L ^ ((q - p) / q) * A ^ p := by rw [hexp]
    have hRpq : A ^ q * (R ^ (p - q) / (q - p)) = (q - p)⁻¹ * L ^ ((q - p) / q) * A ^ p := by
      dsimp [R]
      rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul hL_pos.le]
      have hexpA : A ^ q * A ^ (p - q) = A ^ p := by
        rw [← Real.rpow_add hA_pos]
        congr 1
        ring
      have hexpL : -1 / q * (p - q) = (q - p) / q := by ring
      rw [hexpL]
      calc A ^ q * (A ^ (p - q) * L ^ ((q - p) / q) / (q - p))
          = (q - p)⁻¹ * L ^ ((q - p) / q) * (A ^ q * A ^ (p - q)) := by ring
        _ = (q - p)⁻¹ * L ^ ((q - p) / q) * A ^ p := by rw [hexpA]
    rw [hRp, hRpq]
    have hp_ne : p ≠ 0 := hp.ne'
    have hqp_ne : q - p ≠ 0 := hqp.ne'
    field_simp
    ring
  calc ENNReal.ofReal p *
        ((∫⁻ r in Ioo (0 : ℝ) R,
            μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1))) +
          ∫⁻ r in Ioi R,
            μ { y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ } * ENNReal.ofReal (r ^ (p - 1)))
      ≤ ENNReal.ofReal p *
          (ENNReal.ofReal (L * (R ^ p / p)) +
            ENNReal.ofReal (A ^ q * (R ^ (p - q) / (q - p)))) :=
        mul_le_mul_right (add_le_add h1 h2) _
    _ = ENNReal.ofReal
          ((q / (q - p)) * L ^ ((q - p) / q) * A ^ p) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hp.le, halg]

/-- **Theorem 6(ii), inclusion** (`\label{inclusoeslp}`, line 506): For $0 < p < q < \infty$
and $t_0 \le t_1$, $L_w^q(t_0, t_1; X) \subset L^p(t_0, t_1; X)$. -/
theorem MemWeakBochnerLp.memBochnerLp_of_lt
    {p q t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p) (hpq : p < q) (ht : t₀ ≤ t₁)
    (hf : MemWeakBochnerLp (ENNReal.ofReal q) t₀ t₁ f) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memBochnerLp_iff, MemLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
    ((lintegral_rpow_enorm_le_of_memWeakBochnerLp hp hpq ht hf).trans_lt
      ENNReal.ofReal_lt_top).ne

/-- **Theorem 6(ii), norm inequality** (`\label{inclusoeslp}`, line 508): For $0 < p < q < \infty$,
$t_0 \le t_1$, and $f \in L_w^q(t_0, t_1; X)$,
$$\|f\|_{L^p(t_0, t_1; X)} \le
  \left(\frac{q}{q - p}\right)^{1/p} (t_1 - t_0)^{(q - p)/(p q)} [f]_{L_w^q(t_0, t_1; X)}.$$ -/
theorem bochnerLpNorm_le_of_memWeakBochnerLp
    {p q t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p) (hpq : p < q) (ht : t₀ ≤ t₁)
    (hf : MemWeakBochnerLp (ENNReal.ofReal q) t₀ t₁ f) :
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ≤
      (q / (q - p)) ^ (1 / p) * (t₁ - t₀) ^ ((q - p) / (p * q)) *
        weakLpQuasiNorm q t₀ t₁ f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hL : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  have hA : 0 ≤ weakLpQuasiNorm q t₀ t₁ f := weakLpQuasiNorm_nonneg q t₀ t₁ f
  have hle := ENNReal.rpow_le_rpow
    (lintegral_rpow_enorm_le_of_memWeakBochnerLp hp hpq ht hf)
    (one_div_nonneg.mpr hp.le)
  have hlhs : (∫⁻ t in Icc t₀ t₁, ‖f t‖ₑ ^ p) ^ (1 / p) =
      eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
  have hrhs : (ENNReal.ofReal
      ((q / (q - p)) * (t₁ - t₀) ^ ((q - p) / q) * (weakLpQuasiNorm q t₀ t₁ f) ^ p)) ^ (1 / p) =
      ENNReal.ofReal
        ((q / (q - p)) ^ (1 / p) * (t₁ - t₀) ^ ((q - p) / (p * q)) *
          weakLpQuasiNorm q t₀ t₁ f) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hL, ← Real.rpow_mul hA,
      mul_one_div_cancel hp.ne', Real.rpow_one]
    congr 3
    ring
  rw [hlhs, hrhs] at hle
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity), ← bochnerLpNorm_def] at htoReal

/-- **Theorem 6(ii)** (`\label{inclusoeslp}`, lines 506–511): If $1 \le p < q < \infty$ and
$t_0 \le t_1$, then $L_w^q(t_0, t_1; X) \subset L^p(t_0, t_1; X)$ and
$$\|f\|_{L^p(t_0, t_1; X)} \le
  \left(\frac{q}{q - p}\right)^{1/p} (t_1 - t_0)^{(q - p)/(p q)} [f]_{L_w^q(t_0, t_1; X)}$$
for every $f \in L_w^q(t_0, t_1; X)$. -/
theorem inclusoeslp_ii {p q t₀ t₁ : ℝ} {f : ℝ → X} (hp : 1 ≤ p) (hpq : p < q) (ht : t₀ ≤ t₁)
    (hf : MemWeakBochnerLp (ENNReal.ofReal q) t₀ t₁ f) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
      bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ≤
        (q / (q - p)) ^ (1 / p) * (t₁ - t₀) ^ ((q - p) / (p * q)) *
          weakLpQuasiNorm q t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  exact ⟨hf.memBochnerLp_of_lt hp0 hpq ht, bochnerLpNorm_le_of_memWeakBochnerLp hp0 hpq ht hf⟩

/-! ## Endpoint Weak-$L^{1/(1-\alpha)}$ Boundedness and Theorem 7 -/

section EndpointWeakLpAndTheorem7

variable [NormedSpace ℝ X]

private theorem lintegral_Ioo_rpow_sub_shift {α : ℝ} (hα : 0 < α) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t in Ioo s (s + δ), ENNReal.ofReal ((t - s) ^ (α - 1)) =
      ENNReal.ofReal (δ ^ α / α) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioo s (s + δ)) volume :=
    (integrableOn_Ioo_sub_rpow_iff (lt_add_of_pos_right s hδ)).mpr (by linarith)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo s (s + δ))] fun t : ℝ ↦ (t - s) ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (sub_pos.mpr ht.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (α - 1)) s
    (a := s) (b := s + δ)
  rw [hcomp, sub_self, add_sub_cancel_left, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

/-- Kernel-splitting and Tonelli-Markov estimate for $J_{t_0, t}^\alpha f$ at the critical weak
exponent $q = 1 / (1 - \alpha)$ when $\alpha \in (0, 1)$ and $f \in L^1(t_0, t_1; X)$. -/
theorem rpow_mul_distFunc_rlFractionalIntegral_le
    {α t₀ t₁ : ℝ} {f : ℝ → X} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : MemBochnerLp 1 t₀ t₁ f) {r : ℝ} (hr : 0 < r) :
    (r ^ (1 / (1 - α)) *
        (distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r).toReal) ^ (1 / (1 / (1 - α))) ≤
      (2 / (α ^ (1 - α) * Real.Gamma α)) * bochnerLpNorm 1 t₀ t₁ f := by
  let μ : Measure ℝ := volume.restrict (Icc t₀ t₁)
  set q : ℝ := 1 / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hq : 0 < q := one_div_pos.mpr h1α
  have hγ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  set M : ℝ := bochnerLpNorm 1 t₀ t₁ f
  have hM_nn : 0 ≤ M := bochnerLpNorm_nonneg 1 t₀ t₁ f
  have hlint_f : ∫⁻ s, ‖f s‖ₑ ∂μ = ENNReal.ofReal M := by
    have h1 : eLpNorm f 1 μ = ∫⁻ s, ‖f s‖ₑ ∂μ :=
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable
    rw [← h1]
    exact (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  -- For any cutoff `δ > 0`, define the near-diagonal lower integral `G δ t`
  let S (δ : ℝ) : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 < p.1 ∧ p.1 < p.2 + δ }
  have hS_meas (δ : ℝ) : MeasurableSet (S δ) :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.add_const δ))
  let H (δ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
    (S δ).indicator (fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1))) p * ‖f p.2‖ₑ
  have hH_meas (δ : ℝ) : AEMeasurable (H δ) (μ.prod μ) := by
    refine (((ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).pow_const (α - 1))).indicator
        (hS_meas δ)).aemeasurable).mul ?_
    exact hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  let G (δ : ℝ) (t : ℝ) : ℝ≥0∞ := ∫⁻ s, H δ (t, s) ∂μ
  have hG_meas (δ : ℝ) : AEMeasurable (G δ) μ := (hH_meas δ).lintegral_prod_right'
  -- Pointwise decomposition on `Icc t₀ t₁` for any `δ > 0`
  have hpt (δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
      ‖rlFractionalIntegral α t₀ f t‖ₑ ≤
        ENNReal.ofReal ((Real.Gamma α)⁻¹ * δ ^ (α - 1) * M) +
          ENNReal.ofReal (Real.Gamma α)⁻¹ * G δ t := by
    have hsub_t : Ioo t₀ t ⊆ Icc t₀ t₁ :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hrest_t : μ.restrict (Ioo t₀ t) = volume.restrict (Ioo t₀ t) :=
      Measure.restrict_restrict_of_subset hsub_t
    have hstep1 : ‖rlFractionalIntegral α t₀ f t‖ₑ ≤
        ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ∫⁻ s, (Ioo t₀ t).indicator
            (fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) s ∂μ := by
      rw [rlFractionalIntegral_apply, eNorm_smul, Real.eNorm_eq_ofReal (by positivity),
        lintegral_indicator measurableSet_Ioo, hrest_t]
      refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans ?_) _
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      rw [eNorm_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
    have hstep2 : ∫⁻ s, (Ioo t₀ t).indicator
          (fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) s ∂μ ≤
        ENNReal.ofReal (δ ^ (α - 1)) * (∫⁻ s, ‖f s‖ₑ ∂μ) + G δ t := by
      rw [← lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm,
        ← lintegral_add_left' (hf.aestronglyMeasurable.eNorm.const_mul _)]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Ioo t₀ t
      · rw [indicator_of_mem hs]
        by_cases hδs : t < s + δ
        · have hmem : (t, s) ∈ S δ := ⟨hs.2, hδs⟩
          dsimp [H]
          rw [indicator_of_mem hmem]
          exact le_add_left le_rfl
        · push Not at hδs
          have hle_pow : (t - s) ^ (α - 1) ≤ δ ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
          exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle_pow) _).trans
            (le_add_right le_rfl)
      · rw [indicator_of_notMem hs]
        exact zero_le
    calc ‖rlFractionalIntegral α t₀ f t‖ₑ
        ≤ ENNReal.ofReal (Real.Gamma α)⁻¹ *
            (ENNReal.ofReal (δ ^ (α - 1)) * (∫⁻ s, ‖f s‖ₑ ∂μ) + G δ t) :=
          hstep1.trans (mul_le_mul_right hstep2 _)
      _ = ENNReal.ofReal ((Real.Gamma α)⁻¹ * δ ^ (α - 1) * M) +
            ENNReal.ofReal (Real.Gamma α)⁻¹ * G δ t := by
          rw [hlint_f, mul_add, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- Tonelli bound on `∫⁻ t, G δ t ∂μ`
  have htonelli (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ t, G δ t ∂μ ≤ ENNReal.ofReal (M * (δ ^ α / α)) := by
    dsimp [G]
    rw [lintegral_lintegral_swap (hH_meas δ)]
    have hinner : ∀ s : ℝ, ∫⁻ t, H δ (t, s) ∂μ ≤ ENNReal.ofReal (δ ^ α / α) * ‖f s‖ₑ := by
      intro s
      have hind_eq : (fun t : ℝ ↦
          (S δ).indicator (fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1))) (t, s)) =
          (Ioo s (s + δ)).indicator (fun t ↦ ENNReal.ofReal ((t - s) ^ (α - 1))) := by
        ext t
        by_cases ht : t ∈ Ioo s (s + δ)
        · have ht' : (t, s) ∈ S δ := ht
          rw [indicator_of_mem ht', indicator_of_mem ht]
        · have ht' : (t, s) ∉ S δ := ht
          rw [indicator_of_notMem ht', indicator_of_notMem ht]
      have hH_eq : (fun t : ℝ ↦ H δ (t, s)) =
          fun t : ℝ ↦
            (Ioo s (s + δ)).indicator (fun t ↦ ENNReal.ofReal ((t - s) ^ (α - 1))) t *
              ‖f s‖ₑ := by
        ext t
        dsimp [H]
        rw [congr_fun hind_eq t]
      have hmeas_ind : Measurable ((Ioo s (s + δ)).indicator
          fun t : ℝ ↦ ENNReal.ofReal ((t - s) ^ (α - 1))) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_id.sub_const s).pow_const (α - 1))).indicator measurableSet_Ioo
      rw [hH_eq, lintegral_mul_const _ hmeas_ind]
      refine mul_le_mul_left ?_ _
      rw [lintegral_indicator measurableSet_Ioo]
      calc ∫⁻ t in Ioo s (s + δ), ENNReal.ofReal ((t - s) ^ (α - 1)) ∂μ
          ≤ ∫⁻ t in Ioo s (s + δ), ENNReal.ofReal ((t - s) ^ (α - 1)) ∂volume :=
            lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
        _ = ENNReal.ofReal (δ ^ α / α) := lintegral_Ioo_rpow_sub_shift hα₀ s hδ
    calc ∫⁻ s, ∫⁻ t, H δ (t, s) ∂μ ∂μ
        ≤ ∫⁻ s, ENNReal.ofReal (δ ^ α / α) * ‖f s‖ₑ ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal (δ ^ α / α) * ∫⁻ s, ‖f s‖ₑ ∂μ :=
          lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm
      _ = ENNReal.ofReal (M * (δ ^ α / α)) := by
          rw [hlint_f, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  -- Case 1: `M = 0`
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hM0' : M = 0 := hM0.symm
    have hG0 : ∫⁻ t, G 1 t ∂μ = 0 := by
      refine le_antisymm ((htonelli 1 one_pos).trans ?_) zero_le
      rw [hM0', zero_mul, ENNReal.ofReal_zero]
    have hdist0 : distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r = 0 := by
      rw [distFunc_eq_restrict]
      have hsub_ae : { t : ℝ | r < ‖rlFractionalIntegral α t₀ f t‖ } ≤ᵐ[μ]
          { t : ℝ | ENNReal.ofReal (Real.Gamma α * r) ≤ G 1 t } := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t htI htr
        have hle := hpt 1 one_pos htI
        rw [hM0', mul_zero, ENNReal.ofReal_zero, zero_add, ← ofReal_norm] at hle
        have hlt : ENNReal.ofReal r < ENNReal.ofReal (Real.Gamma α)⁻¹ * G 1 t :=
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr htr).trans_le hle
        have hmul := mul_le_mul_right hlt.le (ENNReal.ofReal (Real.Gamma α))
        rwa [← ENNReal.ofReal_mul hγ.le, ← mul_assoc, ← ENNReal.ofReal_mul hγ.le,
          mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one, one_mul] at hmul
      have hmarkov := mul_meas_ge_le_lintegral₀ (hG_meas 1)
        (ENNReal.ofReal (Real.Gamma α * r))
      rw [hG0, nonpos_iff_eq_zero,
        mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr (mul_pos hγ hr)).ne'] at hmarkov
      exact le_antisymm ((measure_mono_ae hsub_ae).trans hmarkov.le) zero_le
    rw [hdist0, ENNReal.toReal_zero, mul_zero, Real.zero_rpow (one_div_ne_zero hq.ne'),
      hM0', mul_zero]
  -- Case 2: `0 < M`
  set A : ℝ := 2 * M / (Real.Gamma α * r)
  have hA_pos : 0 < A := by positivity
  set δ : ℝ := A ^ q
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hA_pos q
  have hδ_α1 : (Real.Gamma α)⁻¹ * δ ^ (α - 1) * M = r / 2 := by
    have hq_α1 : q * (α - 1) = -1 := by
      dsimp [q]
      have hne : 1 - α ≠ 0 := h1α.ne'
      field_simp
      ring
    have hpow : δ ^ (α - 1) = A⁻¹ := by
      dsimp [δ]
      rw [← Real.rpow_mul hA_pos.le, hq_α1, Real.rpow_neg_one]
    rw [hpow]
    dsimp [A]
    have hγ_ne : Real.Gamma α ≠ 0 := hγ.ne'
    have hM_ne : M ≠ 0 := hM_pos.ne'
    field_simp
  have hsub_ae : { t : ℝ | r < ‖rlFractionalIntegral α t₀ f t‖ } ≤ᵐ[μ]
      { t : ℝ | ENNReal.ofReal (Real.Gamma α * (r / 2)) ≤ G δ t } := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htI htr
    have hle := hpt δ hδ_pos htI
    rw [hδ_α1, ← ofReal_norm] at hle
    have hlt : ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) <
        ENNReal.ofReal (r / 2) + ENNReal.ofReal (Real.Gamma α)⁻¹ * G δ t := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr htr).trans_le hle
    have hle2 : ENNReal.ofReal (r / 2) ≤ ENNReal.ofReal (Real.Gamma α)⁻¹ * G δ t :=
      (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt |>.le
    have hmul := mul_le_mul_right hle2 (ENNReal.ofReal (Real.Gamma α))
    rwa [← ENNReal.ofReal_mul hγ.le, ← mul_assoc, ← ENNReal.ofReal_mul hγ.le,
      mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one, one_mul] at hmul
  have hmarkov : ENNReal.ofReal (Real.Gamma α * (r / 2)) *
      distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r ≤
      ENNReal.ofReal (M * (δ ^ α / α)) := by
    rw [distFunc_eq_restrict]
    exact (mul_le_mul_right (measure_mono_ae hsub_ae) _).trans
      ((mul_meas_ge_le_lintegral₀ (hG_meas δ) _).trans (htonelli δ hδ_pos))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hdist_le : (distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r).toReal ≤
      α⁻¹ * A ^ q := by
    have h1 : (distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r).toReal ≤
        A * (δ ^ α / α) := by
      rw [← le_div_iff₀' (by positivity : 0 < Real.Gamma α * (r / 2))] at htoReal
      refine htoReal.trans_eq ?_
      dsimp [A]
      have hγ_ne : Real.Gamma α ≠ 0 := hγ.ne'
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp
    refine h1.trans_eq ?_
    dsimp [δ]
    rw [← Real.rpow_mul hA_pos.le, div_eq_inv_mul, mul_left_comm A,
      ← Real.rpow_one_add' hA_pos.le]
    · congr 2
      dsimp [q]
      have hne : 1 - α ≠ 0 := h1α.ne'
      field_simp
      ring
    · have : 0 < 1 + q * α := by positivity
      exact this.ne'
  have hrq_le : r ^ q * (distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r).toReal ≤
      ((2 / (α ^ (1 - α) * Real.Gamma α)) * M) ^ q := by
    calc r ^ q * (distFunc t₀ t₁ (rlFractionalIntegral α t₀ f) r).toReal
        ≤ r ^ q * (α⁻¹ * A ^ q) := mul_le_mul_of_nonneg_left hdist_le (by positivity)
      _ = α⁻¹ * (r * A) ^ q := by
          rw [← mul_left_comm, ← Real.mul_rpow hr.le hA_pos.le]
      _ = α⁻¹ * (2 * M / Real.Gamma α) ^ q := by
          congr 2
          dsimp [A]
          have hγ_ne : Real.Gamma α ≠ 0 := hγ.ne'
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp
      _ = ((2 / (α ^ (1 - α) * Real.Gamma α)) * M) ^ q := by
          have hα_pow : (α ^ (1 - α)) ^ q = α := by
            rw [← Real.rpow_mul hα₀.le]
            dsimp [q]
            rw [mul_one_div_cancel h1α.ne', Real.rpow_one]
          have hrew : (2 / (α ^ (1 - α) * Real.Gamma α)) * M =
              (α ^ (1 - α))⁻¹ * (2 * M / Real.Gamma α) := by ring
          rw [hrew, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), hα_pow]
  have hrpow := Real.rpow_le_rpow (by positivity) hrq_le (one_div_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one] at hrpow

/-- **Section 1 (i)(a2), membership** (`\cite[Corollary 1]{CarFe1}`, line 157): For
$\alpha \in (0, 1)$ and $f \in L^1(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in L_w^{1/(1 - \alpha)}(t_0, t_1; X)$. -/
theorem MemBochnerLp.memWeakBochnerLp_rlFractionalIntegral_one
    {α t₀ t₁ : ℝ} {f : ℝ → X} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemWeakBochnerLp (ENNReal.ofReal (1 / (1 - α))) t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  have hq : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα₁)
  rw [memWeakBochnerLp_ofReal_iff hq]
  exact ⟨aestronglyMeasurable_rlFractionalIntegral α t₀ t₁ hf.aestronglyMeasurable,
    bddAbove_weakLpSet_of_forall_le fun _ hr ↦
      rpow_mul_distFunc_rlFractionalIntegral_le hα₀ hα₁ hf hr⟩

/-- **Section 1 (i)(a2), quasi-norm bound** (`\cite[Corollary 1]{CarFe1}`, line 157): For
$\alpha \in (0, 1)$ and $f \in L^1(t_0, t_1; X)$,
$$[J_{t_0, t}^\alpha f]_{L_w^{1/(1 - \alpha)}(t_0, t_1; X)} \le
  \frac{2}{\alpha^{1 - \alpha} \Gamma(\alpha)} \|f\|_{L^1(t_0, t_1; X)}.$$ -/
theorem weakLpQuasiNorm_rlFractionalIntegral_le_bochnerLpNorm_one
    {α t₀ t₁ : ℝ} {f : ℝ → X} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    weakLpQuasiNorm (1 / (1 - α)) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (2 / (α ^ (1 - α) * Real.Gamma α)) * bochnerLpNorm 1 t₀ t₁ f :=
  weakLpQuasiNorm_le_of_forall_le (one_div_pos.mpr (sub_pos.mpr hα₁)) fun _ hr ↦
    rpow_mul_distFunc_rlFractionalIntegral_le hα₀ hα₁ hf hr

/-- **Section 1 (i)(a1), membership** (`\cite[Theorem 7]{CarFe1}`, line 155): For
$\alpha \in (0, 1)$, $q \in [1, 1/(1 - \alpha))$, $t_0 \le t_1$, and $f \in L^1(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in L^q(t_0, t_1; X)$. -/
theorem MemBochnerLp.memBochnerLp_rlFractionalIntegral_one
    {α q t₀ t₁ : ℝ} {f : ℝ → X} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hq₁ : 1 ≤ q) (hq₂ : q < 1 / (1 - α)) (ht : t₀ ≤ t₁)
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemBochnerLp (ENNReal.ofReal q) t₀ t₁ (rlFractionalIntegral α t₀ f) :=
  (hf.memWeakBochnerLp_rlFractionalIntegral_one hα₀ hα₁).memBochnerLp_of_lt
    (zero_lt_one.trans_le hq₁) hq₂ ht

/-- **Section 1 (i)(a1), norm bound** (`\cite[Theorem 7]{CarFe1}`, line 155): For
$\alpha \in (0, 1)$, $q \in [1, 1/(1 - \alpha))$, $t_0 \le t_1$, and $f \in L^1(t_0, t_1; X)$,
$J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to L^q(t_0, t_1; X)$ is bounded. -/
theorem bochnerLpNorm_rlFractionalIntegral_le_bochnerLpNorm_one
    {α q t₀ t₁ : ℝ} {f : ℝ → X} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hq₁ : 1 ≤ q) (hq₂ : q < 1 / (1 - α)) (ht : t₀ ≤ t₁)
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerLpNorm (ENNReal.ofReal q) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      ((1 / (1 - α)) / (1 / (1 - α) - q)) ^ (1 / q) *
        (t₁ - t₀) ^ ((1 / (1 - α) - q) / (q * (1 / (1 - α)))) *
        (2 / (α ^ (1 - α) * Real.Gamma α)) * bochnerLpNorm 1 t₀ t₁ f := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq₁
  have hhw := hf.memWeakBochnerLp_rlFractionalIntegral_one hα₀ hα₁
  have h1 := bochnerLpNorm_le_of_memWeakBochnerLp hq0 hq₂ ht hhw
  have h2 := weakLpQuasiNorm_rlFractionalIntegral_le_bochnerLpNorm_one hα₀ hα₁ hf
  have h1α : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα₁)
  have hsub : 0 < 1 / (1 - α) - q := sub_pos.mpr hq₂
  have hL : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  calc bochnerLpNorm (ENNReal.ofReal q) t₀ t₁ (rlFractionalIntegral α t₀ f)
      ≤ ((1 / (1 - α)) / (1 / (1 - α) - q)) ^ (1 / q) *
          (t₁ - t₀) ^ ((1 / (1 - α) - q) / (q * (1 / (1 - α)))) *
          weakLpQuasiNorm (1 / (1 - α)) t₀ t₁ (rlFractionalIntegral α t₀ f) := h1
    _ ≤ ((1 / (1 - α)) / (1 / (1 - α) - q)) ^ (1 / q) *
          (t₁ - t₀) ^ ((1 / (1 - α) - q) / (q * (1 / (1 - α)))) *
          ((2 / (α ^ (1 - α) * Real.Gamma α)) * bochnerLpNorm 1 t₀ t₁ f) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((1 / (1 - α)) / (1 / (1 - α) - q)) ^ (1 / q) *
          (t₁ - t₀) ^ ((1 / (1 - α) - q) / (q * (1 / (1 - α)))) *
          (2 / (α ^ (1 - α) * Real.Gamma α)) * bochnerLpNorm 1 t₀ t₁ f := by ring

private theorem integrableOn_Ioo_rlKernel_mul_sub_rpow
    {t₀ t α γ : ℝ} (ht : t₀ < t) (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : -1 < γ) (hγ₁ : γ < 0) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * (s - t₀) ^ γ) (Ioo t₀ t) volume := by
  set m : ℝ := (t₀ + t) / 2
  have htm₀ : t₀ < m := by dsimp [m]; linarith
  have htm₁ : m < t := by dsimp [m]; linarith
  have hunion : Ioo t₀ t = Ioc t₀ m ∪ Ioo m t :=
    (Ioc_union_Ioo_eq_Ioo htm₀.le htm₁).symm
  rw [hunion, integrableOn_union, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (α - 1) * (s - t₀) ^ γ)
      (volume.restrict (Ioo t₀ m)) :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).mul
      ((measurable_id.sub_const t₀).pow_const γ)).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (α - 1) * (s - t₀) ^ γ)
      (volume.restrict (Ioo m t)) :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).mul
      ((measurable_id.sub_const t₀).pow_const γ)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · have hdom : IntegrableOn (fun s : ℝ ↦ (t - m) ^ (α - 1) * (s - t₀) ^ γ) (Ioo t₀ m) volume :=
      ((integrableOn_Ioo_sub_rpow_iff htm₀).mpr hγ₀).const_mul ((t - m) ^ (α - 1))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs1 : 0 < s - t₀ := sub_pos.mpr hs.1
    have hs2 : 0 < t - m := sub_pos.mpr htm₁
    have hs3 : t - m ≤ t - s := by linarith [hs.2]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos hs1 _))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs2 hs3 (by linarith))
      (Real.rpow_nonneg hs1.le γ)
  · have hdom : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * (m - t₀) ^ γ) (Ioo m t) volume :=
      (integrableOn_Ioo_sub_rpow (a := m) (b := t) (by linarith)).mul_const ((m - t₀) ^ γ)
    refine hdom.mono' hmeas2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs1 : 0 < t - s := sub_pos.mpr hs.2
    have hs2 : 0 < m - t₀ := sub_pos.mpr htm₀
    have hs3 : m - t₀ ≤ s - t₀ := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs1 _)
      (Real.rpow_pos_of_pos (by linarith) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs2 hs3 hγ₁.le)
      (Real.rpow_nonneg hs1.le (α - 1))

/-- Pointwise lower bound on $\|J_{t_0, t}^\alpha (s \mapsto (s - t_0)^\gamma v)(t)\|_X$ for
$t > t_0$, $\alpha \in (0, 1)$, and $\gamma \in (-1, 0)$. -/
theorem le_norm_rlFractionalIntegral_shiftedPowerProfile [CompleteSpace X]
    {t₀ t α γ : ℝ} (ht : t₀ < t) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hγ₀ : -1 < γ) (hγ₁ : γ < 0) (v : X) :
    (Real.Gamma α)⁻¹ * α⁻¹ * (t - t₀) ^ (α + γ) * ‖v‖ ≤
      ‖rlFractionalIntegral α t₀ (shiftedPowerProfile t₀ γ v) t‖ := by
  have hγ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  have hcongr : ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • shiftedPowerProfile t₀ γ v s =
      (∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (s - t₀) ^ γ) • v := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [shiftedPowerProfile_of_gt v hs.1, smul_smul]
  rw [rlFractionalIntegral_apply, hcongr, smul_smul, norm_smul, Real.norm_eq_abs]
  have hint_rhs := integrableOn_Ioo_rlKernel_mul_sub_rpow ht hα₀ hα₁ hγ₀ hγ₁
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * (t - t₀) ^ γ) (Ioo t₀ t) volume :=
    (integrableOn_Ioo_sub_rpow (a := t₀) (b := t) (by linarith)).mul_const ((t - t₀) ^ γ)
  have hle_int : α⁻¹ * (t - t₀) ^ (α + γ) ≤
      ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (s - t₀) ^ γ := by
    have hmono : ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (t - t₀) ^ γ ≤
        ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (s - t₀) ^ γ := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.1) (by linarith [hs.2]) hγ₁.le)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    refine (le_of_eq ?_).trans hmono
    rw [integral_mul_const, integral_Ioo_sub_rpow ht.le (by linarith), sub_add_cancel,
      div_eq_inv_mul, mul_assoc, ← Real.rpow_add (sub_pos.mpr ht)]
  have hpos_int : 0 < ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (s - t₀) ^ γ :=
    (mul_pos (inv_pos.mpr hα₀) (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).trans_le hle_int
  rw [abs_of_pos (mul_pos (inv_pos.mpr hγ_pos) hpos_int), mul_assoc ((Real.Gamma α)⁻¹)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hγ_pos.le))
    (norm_nonneg v)

/-- If $\alpha \in (0, 1)$, $\gamma \in (-1, 0)$, $q_0 > 0$, $(\alpha + \gamma) q_0 \le -1$,
$t_0 < t_1$, and $v \ne 0$, then $J_{t_0, t}^\alpha (s \mapsto (s - t_0)^\gamma v) \notin
L^{q_0}(t_0, t_1; X)$. -/
theorem not_memBochnerLp_rlFractionalIntegral_shiftedPowerProfile [CompleteSpace X]
    {t₀ t₁ α γ q₀ : ℝ} (ht : t₀ < t₁) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hγ₀ : -1 < γ) (hγ₁ : γ < 0) (hq₀ : 0 < q₀) (hcrit : (α + γ) * q₀ ≤ -1)
    {v : X} (hv : v ≠ 0) :
    ¬ MemBochnerLp (ENNReal.ofReal q₀) t₀ t₁
        (rlFractionalIntegral α t₀ (shiftedPowerProfile t₀ γ v)) := by
  intro hmem
  set c : ℝ := (Real.Gamma α)⁻¹ * α⁻¹
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hα₀)) (inv_pos.mpr hα₀)
  have hdom : MemLp (c • shiftedPowerProfile t₀ (α + γ) v)
      (ENNReal.ofReal q₀) (volume.restrict (Ioo t₀ t₁)) := by
    refine ((memBochnerLp_iff_Ioo.mp hmem).mono
      ((aestronglyMeasurable_shiftedPowerProfile t₀ (α + γ) v).const_smul c) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htI
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      norm_shiftedPowerProfile_of_gt v htI.1, ← mul_assoc]
    exact le_norm_rlFractionalIntegral_shiftedPowerProfile htI.1 hα₀ hα₁ hγ₀ hγ₁ v
  have hmem_pow : MemBochnerLp (ENNReal.ofReal q₀) t₀ t₁
      (shiftedPowerProfile t₀ (α + γ) v) := by
    have hsmul := (memBochnerLp_iff_Ioo.mpr hdom).const_smul c⁻¹
    rwa [inv_smul_smul₀ hc_pos.ne'] at hsmul
  have hlt := (memBochnerLp_shiftedPowerProfile_iff ht hq₀ hv).mp hmem_pow
  exact hcrit.not_gt hlt

/-- **Theorem 7, finite exponent** (`\label{comp01}`, lines 516–525): For $\alpha \in (0, 1)$,
$t_0 < t_1$, nontrivial Banach space $X$, and $r \in (1 / (1 - \alpha), \infty)$,
$J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subset L_w^r(t_0, t_1; X)$. -/
theorem comp01 [CompleteSpace X] [Nontrivial X] {α r t₀ t₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : t₀ < t₁) (hr : 1 / (1 - α) < r) :
    ∃ f : ℝ → X,
      MemBochnerLp 1 t₀ t₁ f ∧
        ¬ MemWeakBochnerLp (ENNReal.ofReal r) t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hq_crit : 1 < 1 / (1 - α) := one_lt_one_div h1α (sub_lt_self 1 hα₀)
  set q₀ : ℝ := (1 / (1 - α) + r) / 2
  have hq₀_gt : 1 / (1 - α) < q₀ := by dsimp [q₀]; linarith
  have hq₀_lt : q₀ < r := by dsimp [q₀]; linarith
  have hq₀_pos : 0 < q₀ := (zero_lt_one.trans hq_crit).trans hq₀_gt
  have hinv_lt : 1 / q₀ < 1 - α := by
    have h := one_div_lt_one_div_of_lt (zero_lt_one.trans hq_crit) hq₀_gt
    rwa [one_div_one_div] at h
  set γ : ℝ := (-1 + (-(1 / q₀) - α)) / 2
  have hγ₀ : -1 < γ := by dsimp [γ]; linarith
  have hγ_upper : γ < -(1 / q₀) - α := by dsimp [γ]; linarith
  have hγ₁ : γ < 0 := by
    have : -(1 / q₀) - α < 0 := by
      have : 0 < 1 / q₀ := one_div_pos.mpr hq₀_pos
      linarith
    exact hγ_upper.trans this
  have hcrit : (α + γ) * q₀ ≤ -1 := by
    have hlt : α + γ < -(1 / q₀) := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt hq₀_pos
    rw [neg_mul, one_div_mul_cancel hq₀_pos.ne'] at hmul
    exact hmul.le
  refine ⟨shiftedPowerProfile t₀ γ v, ?_, ?_⟩
  · have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    rw [h1, memBochnerLp_shiftedPowerProfile_iff ht one_pos hv, mul_one]
    exact hγ₀
  · intro hweak
    have hLp : MemBochnerLp (ENNReal.ofReal q₀) t₀ t₁
        (rlFractionalIntegral α t₀ (shiftedPowerProfile t₀ γ v)) :=
      hweak.memBochnerLp_of_lt hq₀_pos hq₀_lt ht.le
    exact not_memBochnerLp_rlFractionalIntegral_shiftedPowerProfile
      ht hα₀ hα₁ hγ₀ hγ₁ hq₀_pos hcrit hv hLp

/-- **Theorem 7, $r = \infty$ case** (`\label{comp01}`, lines 516–525): For $\alpha \in (0, 1)$,
$t_0 < t_1$, and nontrivial Banach space $X$,
$J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subset L_w^\infty(t_0, t_1; X)$. -/
theorem comp01_top [CompleteSpace X] [Nontrivial X] {α t₀ t₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemBochnerLp 1 t₀ t₁ f ∧
        ¬ MemWeakBochnerLp ∞ t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  set r₀ : ℝ := 1 / (1 - α) + 1
  have hr₀ : 1 / (1 - α) < r₀ := lt_add_one _
  have hr₀_pos : 0 < r₀ := by
    have : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα₁)
    linarith
  obtain ⟨f, hf1, hnot⟩ := comp01 (X := X) hα₀ hα₁ ht hr₀
  refine ⟨f, hf1, fun htop ↦ hnot ?_⟩
  rw [memWeakBochnerLp_top_iff] at htop
  have hLp : MemBochnerLp (ENNReal.ofReal r₀) t₀ t₁ (rlFractionalIntegral α t₀ f) :=
    MemLp.mono_exponent htop le_top
  exact hLp.memWeakBochnerLp

/-- **Theorem 7, unified extended-real statement** (`\label{comp01}`, lines 516–525): For
$\alpha \in (0, 1)$, $t_0 < t_1$, nontrivial Banach space $X$, and any
$r \in (1 / (1 - \alpha), \infty]$,
$J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subset L_w^r(t_0, t_1; X)$. -/
theorem comp01_ennreal [CompleteSpace X] [Nontrivial X] {α t₀ t₁ : ℝ} {r : ℝ≥0∞}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : t₀ < t₁)
    (hr : ENNReal.ofReal (1 / (1 - α)) < r) :
    ∃ f : ℝ → X,
      MemBochnerLp 1 t₀ t₁ f ∧
        ¬ MemWeakBochnerLp r t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact comp01_top hα₀ hα₁ ht
  · have hr_eq : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_top).symm
    have h1α : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα₁)
    have hr_lt : 1 / (1 - α) < r.toReal := by
      rw [hr_eq] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1α.le).mp hr
    rw [hr_eq]
    exact comp01 hα₀ hα₁ ht hr_lt

end EndpointWeakLpAndTheorem7

end Papers.arxiv_2410_00830

end
