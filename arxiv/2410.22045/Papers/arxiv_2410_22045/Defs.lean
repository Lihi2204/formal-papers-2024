module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2410_22045/README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Harmonic Hardy Space $H_h^2(\mathbb{D})$: Definitions, Coefficients, and Algebraic Structure

This module formalizes Section 1 and the space definition in Section 2 of Tseganesh Getachew
Gebrehana and Hunduma Legesse Geleta, *"Hilbert Space of Complex-Valued Harmonic Functions in the
Unit Disc"* (`arXiv:2410.22045v1`), defining the harmonic Hardy space $H_h^2(\mathbb{D})$ on the
open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ (`Metric.ball (0 : ℂ) 1`), proving
uniqueness of the canonical harmonic Taylor coefficients under $b_0 = 0$, characterizing
membership via planar harmonicity, and establishing the `AddCommGroup` and `Module ℂ` structures.

## Main declarations

* `Papers.arxiv_2410_22045.MemHarmonicHardySpace`: membership predicate on
  `Metric.ball (0 : ℂ) 1 → ℂ` for $H_h^2(\mathbb{D})$ under the canonical normalization $b_0 = 0$,
  with algebraic closure lemmas, `eq_of_hasSum_add_conj_unitDisc` (coefficient uniqueness), and
  `memHarmonicHardySpace_restrict_iff_harmonicOnNhd` (harmonic decomposition characterization).
* `Papers.arxiv_2410_22045.HarmonicHardySpace`: the carrier type of $H_h^2(\mathbb{D})$,
  equipped with `analyticCoeff`, `antiAnalyticCoeff`, `analyticPart`, `antiAnalyticPart`,
  `diskFunction`, Wirtinger derivative formulas, `ofCoeffs`, `AddCommGroup`, and `Module ℂ`.
* `Papers.arxiv_2410_22045.exists_unnormalized_zero_harmonic_nonzero_coeff_sum`: counterexample
  showing that omitting $b_0 = 0$ lets the zero function on $\mathbb{D}$ have coefficient sum
  $\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) = 2 \neq 0$.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Sections 1–2 (`main.tex`, lines 90–144):

* Section 1 (`main.tex`, lines 93–98, canonical decomposition $f = h + \overline{g}$ and Taylor
  expansions on $\mathbb{D}$): `HarmonicHardySpace.hasFPowerSeriesOnBall_of_hasSum_ball`,
  `HarmonicHardySpace.analyticOnNhd_of_hasSum_ball`,
  `HarmonicHardySpace.iteratedDeriv_zero_of_hasSum_ball`,
  `HarmonicHardySpace.coeff_eq_of_hasSum_ball`, `HarmonicHardySpace.hasSum_taylor_unitDisc`,
  `HarmonicHardySpace.hasSum_deriv_of_hasSum_unitDisc`,
  `memHarmonicHardySpace_restrict_iff_harmonicOnNhd`.
* Section 2, space definition (`main.tex`, lines 106–115): `MemHarmonicHardySpace`,
  `HarmonicHardySpace`, `eq_of_hasSum_add_conj_unitDisc`, `HarmonicHardySpace.ofCoeffs`,
  `HarmonicHardySpace.instAddCommGroup`, `HarmonicHardySpace.instModuleComplex`.

## Formalization Notes

* **Canonical normalization $g(0) = 0$ ($b_0 = 0$) in Section 2 (`main.tex`, lines 111–115)**:
  In `arXiv:2410.22045v1`, $H_h^2(\mathbb{D})$ is written as functions
  $f(z) = \sum_{n=0}^\infty a_n z^n + \sum_{n=0}^\infty \overline{b_n z^n}$ with
  $\|f\|_{H_h^2} = (\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2))^{1/2}$ without stating the standard
  normalization $g(0) = 0$ ($b_0 = 0$) from Duren (2004). Without $b_0 = 0$, the additive constant
  splitting $f = (h + c) + \overline{(g - \overline{c})}$ makes $(a_0, b_0)$ non-unique for a
  function $f : \mathbb{D} \to \mathbb{C}$, and in particular $a = (1, 0, \dots)$,
  $b = (-1, 0, \dots)$ represents the zero function on $\mathbb{D}$ while
  $\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) = 2 \neq 0$
  (`exists_unnormalized_zero_harmonic_nonzero_coeff_sum`). Imposing $b_0 = 0$ in
  `MemHarmonicHardySpace` makes the coefficients uniquely determined by the function on
  $\mathbb{D}$ (`eq_of_hasSum_add_conj_unitDisc`).
-/

public section

namespace Papers.arxiv_2410_22045

open Complex (conjCLE eqOn_of_add_conj_eqOn_ball harmonicOnNhd_add_conj_of_analyticOnNhd
  planarWirtingerDeriv planarWirtingerDerivBar planarWirtingerDeriv_add_conj
  planarWirtingerDerivBar_add_conj)
open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate ENNReal Topology

/-! ### Private conjugation and series helpers -/

private lemma hasSum_conj_of_hasSum {c : ℕ → ℂ} {s : ℂ} (h : HasSum c s) :
    HasSum (fun n : ℕ ↦ conj (c n)) (conj s) :=
  (conjCLE : ℂ →L[ℝ] ℂ).hasSum h

private lemma hasSum_of_hasSum_conj {c : ℕ → ℂ} {s : ℂ}
    (h : HasSum (fun n : ℕ ↦ conj (c n)) s) : HasSum c (conj s) := by
  simpa only [Complex.conj_conj] using hasSum_conj_of_hasSum h

private lemma summable_norm_mul_pow_of_summable_sq {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) := by
  have hz2_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hz_geom : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg ‖z‖) hz2_lt
  have hdom : Summable (fun n : ℕ ↦ (‖c n‖ ^ 2 + (‖z‖ ^ 2) ^ n) / 2) :=
    (hc.add hz_geom).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  rw [norm_mul, norm_pow]
  have hpow : (‖z‖ ^ 2) ^ n = (‖z‖ ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow]
  linarith [sq_nonneg (‖c n‖ - ‖z‖ ^ n)]

private lemma tsum_eval_zero_eq_coeff_zero (c : ℕ → ℂ) :
    (∑' n : ℕ, c n * (0 : ℂ) ^ n) = c 0 := by
  have hfun : (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) = fun n : ℕ ↦ if n = 0 then c 0 else 0 := by
    ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp [hn]
  rw [hfun, tsum_ite_eq]

private lemma sq_norm_add_le_two_mul_add_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

/-! ### Membership predicate and carrier of $H_h^2(\mathbb{D})$ -/

/-- Membership predicate for the harmonic Hardy space $H_h^2(\mathbb{D})$: `f` admits a canonical
series expansion `f(z) = ∑ a_n z^n + ∑ conj (b_n z^n)` on `Metric.ball (0 : ℂ) 1` with `b 0 = 0`
and `∑' n, (‖a n‖^2 + ‖b n‖^2) < ∞`. -/
def MemHarmonicHardySpace (f : ball (0 : ℂ) 1 → ℂ) : Prop :=
  ∃ a b : ℕ → ℂ, b 0 = 0 ∧ Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) ∧
    ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
        f z = s₁ + s₂

/-- Definitional unfolding of `MemHarmonicHardySpace`. -/
lemma memHarmonicHardySpace_def (f : ball (0 : ℂ) 1 → ℂ) :
    MemHarmonicHardySpace f =
      (∃ a b : ℕ → ℂ, b 0 = 0 ∧ Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) ∧
        ∀ z : ball (0 : ℂ) 1,
          ∃ s₁ s₂ : ℂ,
            HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
            HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
            f z = s₁ + s₂) := by rfl

/-- Characterization of `MemHarmonicHardySpace`. -/
@[simp, grind =]
lemma memHarmonicHardySpace_iff {f : ball (0 : ℂ) 1 → ℂ} :
    MemHarmonicHardySpace f ↔
      ∃ a b : ℕ → ℂ, b 0 = 0 ∧ Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) ∧
        ∀ z : ball (0 : ℂ) 1,
          ∃ s₁ s₂ : ℂ,
            HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
            HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
            f z = s₁ + s₂ := by rfl

/-- Zero function belongs to `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.zero : MemHarmonicHardySpace 0 :=
  ⟨0, 0, rfl, by simp, fun _ ↦ ⟨0, 0, by simp, by simp, by simp⟩⟩

/-- Pointwise sum of two functions in `MemHarmonicHardySpace` belongs to `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.add {f g : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) (hg : MemHarmonicHardySpace g) :
    MemHarmonicHardySpace (f + g) := by
  obtain ⟨a₁, b₁, hb₁, hs₁, hr₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, hs₂, hr₂⟩ := hg
  refine ⟨a₁ + a₂, b₁ + b₂, by simp [hb₁, hb₂], ?_, fun z ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) ((hs₁.add hs₂).mul_left 2)
    have ha := sq_norm_add_le_two_mul_add_sq (a₁ n) (a₂ n)
    have hb := sq_norm_add_le_two_mul_add_sq (b₁ n) (b₂ n)
    simp only [Pi.add_apply]; linarith
  · obtain ⟨s₁, t₁, hs₁z, ht₁z, hfz⟩ := hr₁ z
    obtain ⟨s₂, t₂, hs₂z, ht₂z, hgz⟩ := hr₂ z
    refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, by rw [Pi.add_apply, hfz, hgz]; ring⟩
    · exact (hs₁z.add hs₂z).congr_fun fun n ↦ by simp [Pi.add_apply, add_mul]
    · exact (ht₁z.add ht₂z).congr_fun fun n ↦ by simp [Pi.add_apply, add_mul]

/-- Pointwise complex scalar multiple in `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.smul (c : ℂ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) : MemHarmonicHardySpace (c • f) := by
  obtain ⟨a, b, hb0, hs, hr⟩ := hf
  refine ⟨fun n ↦ c * a n, fun n ↦ conj c * b n, by simp [hb0], ?_, fun z ↦ ?_⟩
  · refine (hs.mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_pow, mul_pow]; ring
  · obtain ⟨s₁, s₂, hs₁, hs₂, hfz⟩ := hr z
    refine ⟨c * s₁, c * s₂, ?_, ?_, by rw [Pi.smul_apply, smul_eq_mul, hfz, mul_add]⟩
    · exact (hs₁.mul_left c).congr_fun fun _ ↦ by ring
    · exact (hs₂.mul_left c).congr_fun fun _ ↦ by simp [mul_assoc]

/-- Pointwise negation in `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.neg {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) : MemHarmonicHardySpace (-f) := by
  convert hf.smul (-1 : ℂ) using 1; ext; simp

/-- Pointwise difference in `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.sub {f g : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) (hg : MemHarmonicHardySpace g) :
    MemHarmonicHardySpace (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Pointwise `ℕ`-scalar multiple in `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.nsmul (n : ℕ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) : MemHarmonicHardySpace (n • f) := by
  convert hf.smul (n : ℂ) using 1; ext; simp

/-- Pointwise `ℤ`-scalar multiple in `MemHarmonicHardySpace`. -/
theorem MemHarmonicHardySpace.zsmul (n : ℤ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemHarmonicHardySpace f) : MemHarmonicHardySpace (n • f) := by
  convert hf.smul (n : ℂ) using 1; ext; simp

/-- The Hilbert space $H_h^2(\mathbb{D})$ of complex-valued harmonic functions on the open unit
disc `Metric.ball (0 : ℂ) 1` whose canonical power-series coefficients are square-summable. -/
@[ext]
structure HarmonicHardySpace where
  /-- Underlying function on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  toFun : ball (0 : ℂ) 1 → ℂ
  /-- Membership witness certifying a square-summable canonical harmonic series representation. -/
  mem_harmonicHardySpace : MemHarmonicHardySpace toFun

/-! ### Scalar power-series helpers on open balls -/

namespace HarmonicHardySpace

/-- Any function represented pointwise on `Metric.ball (0 : ℂ) R` (`0 < R`) by `∑' n, c n * z ^ n`
has `FormalMultilinearSeries.ofScalars ℂ c` as its formal power series on the open ball. -/
theorem hasFPowerSeriesOnBall_of_hasSum_ball {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) :
    HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr_le : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr_lt ↦ ?_
    induction r with
    | top => exact absurd hr_lt (not_lt_of_ge le_top)
    | coe r =>
      have hrR : (r : ℝ) < R := by
        simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hR.le] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      have hz_mem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
        exact hrR
      have h0 := (hh ((r : ℝ) : ℂ) hz_mem).summable.tendsto_atTop_zero
      have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) :=
        (by simpa using h0.norm :
          Tendsto (fun n : ℕ ↦ ‖c n * ((r : ℝ) : ℂ) ^ n‖) atTop (𝓝 0)).congr fun n ↦ by
            rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg r.coe_nonneg]
      exact p.le_radius_of_tendsto htend
  refine ⟨hr_le, ENNReal.ofReal_pos.mpr hR, ?_⟩
  intro y hy
  have hy_ball : y ∈ ball (0 : ℂ) R := by
    simpa [Metric.mem_eball, mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR] using hy
  rw [zero_add]
  exact (hh y hy_ball).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Any function represented pointwise on `Metric.ball (0 : ℂ) R` (`0 < R`) by `∑' n, c n * z ^ n`
is complex-analytic on `Metric.ball (0 : ℂ) R`. -/
theorem analyticOnNhd_of_hasSum_ball {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) :
    AnalyticOnNhd ℂ h (ball (0 : ℂ) R) := by
  have hp := hasFPowerSeriesOnBall_of_hasSum_ball hR hh
  intro z hz
  exact hp.analyticAt_of_mem
    (by simpa [Metric.mem_eball, mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR] using hz)

/-- The `n`-th complex iterated derivative at `0` of `∑' n, c n * z ^ n` on `Metric.ball (0 : ℂ) R`
(`0 < R`) equals `n! * c n`. -/
theorem iteratedDeriv_zero_of_hasSum_ball {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) (n : ℕ) :
    iteratedDeriv n h 0 = (n.factorial : ℂ) * c n := by
  have hfac := (hasFPowerSeriesOnBall_of_hasSum_ball hR hh).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  exact hfac.symm

/-- Uniqueness of scalar power-series coefficients on `Metric.ball (0 : ℂ) R` (`0 < R`). -/
theorem coeff_eq_of_hasSum_ball {h : ℂ → ℂ} {c d : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z))
    (hd : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ d n * z ^ n) (h z)) (n : ℕ) :
    c n = d n :=
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    ((iteratedDeriv_zero_of_hasSum_ball hR hc n).symm.trans
      (iteratedDeriv_zero_of_hasSum_ball hR hd n))

/-- Taylor series expansion on `Metric.ball (0 : ℂ) 1` for any complex-analytic function `h`. -/
theorem hasSum_taylor_unitDisc {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n h 0 / (n.factorial : ℂ)) * z ^ n) (h z) :=
  (Complex.hasSum_taylorSeries_on_ball hh.differentiableOn hz).congr_fun fun n ↦ by
    simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]; ring

/-- Term-by-term complex derivative of a convergent power series on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_deriv_of_hasSum_unitDisc {h : ℂ → ℂ} {a : ℕ → ℂ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (h z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) (deriv h z) := by
  have han : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_of_hasSum_ball zero_lt_one hh
  have hderiv_an : AnalyticOnNhd ℂ (deriv h) (ball (0 : ℂ) 1) := fun w hw ↦ (han w hw).deriv
  refine (hasSum_taylor_unitDisc hderiv_an hz).congr_fun fun n ↦ ?_
  have hit : iteratedDeriv n (deriv h) 0 =
      ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) * a (n + 1) := by
    rw [← iteratedDeriv_succ', iteratedDeriv_zero_of_hasSum_ball zero_lt_one hh (n + 1),
      Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  congr 1; rw [hit]; field_simp [hfac_ne]

end HarmonicHardySpace

/-! ### Coefficient uniqueness, harmonicity characterization, and normalization counterexample -/

private lemma hasSum_tsum_pair_of_rep {f : ball (0 : ℂ) 1 → ℂ} {a b : ℕ → ℂ}
    (hrep : ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
        f z = s₁ + s₂) :
    ∀ z : ℂ, ∀ hz : z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (∑' n : ℕ, a n * z ^ n) ∧
      HasSum (fun n : ℕ ↦ b n * z ^ n) (∑' n : ℕ, b n * z ^ n) ∧
      f ⟨z, hz⟩ = (∑' n : ℕ, a n * z ^ n) + conj (∑' n : ℕ, b n * z ^ n) := by
  intro z hz
  obtain ⟨s₁, s₂, hs₁, hs₂, hfz⟩ := hrep ⟨z, hz⟩
  have hs₂' : HasSum (fun n : ℕ ↦ b n * z ^ n) (conj s₂) := hasSum_of_hasSum_conj hs₂
  refine ⟨hs₁.tsum_eq.symm ▸ hs₁, hs₂'.tsum_eq.symm ▸ hs₂', ?_⟩
  rw [hs₁.tsum_eq, hs₂'.tsum_eq, Complex.conj_conj, hfz]

/-- Uniqueness of canonical harmonic power-series coefficients on the unit disc: if `(a₁, b₁)` and
`(a₂, b₂)` satisfy `b₁ 0 = 0` and `b₂ 0 = 0` and both represent `f : Metric.ball (0 : ℂ) 1 → ℂ`
pointwise on `Metric.ball (0 : ℂ) 1`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem eq_of_hasSum_add_conj_unitDisc {f : ball (0 : ℂ) 1 → ℂ} {a₁ b₁ a₂ b₂ : ℕ → ℂ}
    (hb₁ : b₁ 0 = 0) (hb₂ : b₂ 0 = 0)
    (h₁ : ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a₁ n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b₁ n * (z : ℂ) ^ n)) s₂ ∧
        f z = s₁ + s₂)
    (h₂ : ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a₂ n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b₂ n * (z : ℂ) ^ n)) s₂ ∧
        f z = s₁ + s₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let H₁ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a₁ n * z ^ n
  let G₁ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, b₁ n * z ^ n
  let H₂ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a₂ n * z ^ n
  let G₂ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, b₂ n * z ^ n
  have hp₁ := hasSum_tsum_pair_of_rep h₁
  have hp₂ := hasSum_tsum_pair_of_rep h₂
  have hH₁_an := HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp₁ z hz).1
  have hG₁_an :=
    HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp₁ z hz).2.1
  have hH₂_an := HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp₂ z hz).1
  have hG₂_an :=
    HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp₂ z hz).2.1
  have hG_zero : G₁ 0 = G₂ 0 := by
    change (∑' n : ℕ, b₁ n * (0 : ℂ) ^ n) = ∑' n : ℕ, b₂ n * (0 : ℂ) ^ n
    rw [tsum_eval_zero_eq_coeff_zero, tsum_eval_zero_eq_coeff_zero, hb₁, hb₂]
  have heq_ball : ∀ z ∈ ball (0 : ℂ) 1, H₁ z + conj (G₁ z) = H₂ z + conj (G₂ z) :=
    fun z hz ↦ ((hp₁ z hz).2.2).symm.trans (hp₂ z hz).2.2
  obtain ⟨hH_eq, hG_eq⟩ :=
    eqOn_of_add_conj_eqOn_ball zero_lt_one hH₁_an hG₁_an hH₂_an hG₂_an hG_zero heq_ball
  refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_⟩
  · refine HarmonicHardySpace.coeff_eq_of_hasSum_ball zero_lt_one
      (h := H₁) (fun z hz ↦ (hp₁ z hz).1) (fun z hz ↦ ?_) n
    have hHz : H₁ z = H₂ z := hH_eq hz
    have hsum₂ : HasSum (fun k : ℕ ↦ a₂ k * z ^ k) (H₂ z) := (hp₂ z hz).1
    rwa [← hHz] at hsum₂
  · refine HarmonicHardySpace.coeff_eq_of_hasSum_ball zero_lt_one
      (h := G₁) (fun z hz ↦ (hp₁ z hz).2.1) (fun z hz ↦ ?_) n
    have hGz : G₁ z = G₂ z := hG_eq hz
    have hsum₂ : HasSum (fun k : ℕ ↦ b₂ k * z ^ k) (G₂ z) := (hp₂ z hz).2.1
    rwa [← hGz] at hsum₂

/-- Harmonicity characterization of `MemHarmonicHardySpace`: the domain restriction of `F : ℂ → ℂ`
to `Metric.ball (0 : ℂ) 1` belongs to `MemHarmonicHardySpace` iff `F` is harmonic on neighborhoods
of `Metric.ball (0 : ℂ) 1` and admits analytic `h, g` on `Metric.ball (0 : ℂ) 1` with `g 0 = 0`,
`F z = h z + conj (g z)` on the unit disc, and square-summable Taylor coefficients at `0`. -/
theorem memHarmonicHardySpace_restrict_iff_harmonicOnNhd {F : ℂ → ℂ} :
    MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) ↔
      HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
        ∃ h g : ℂ → ℂ,
          AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
          g 0 = 0 ∧
          (∀ z ∈ ball (0 : ℂ) 1, F z = h z + conj (g z)) ∧
          Summable (fun n : ℕ ↦
            ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 +
            ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2) := by
  constructor
  · rintro ⟨a, b, hb0, hsum, hrep⟩
    let h : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a n * z ^ n
    let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, b n * z ^ n
    have hp := hasSum_tsum_pair_of_rep hrep
    have hh_an := HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp z hz).1
    have hg_an :=
      HarmonicHardySpace.analyticOnNhd_of_hasSum_ball zero_lt_one fun z hz ↦ (hp z hz).2.1
    have hFeq : ∀ z ∈ ball (0 : ℂ) 1, F z = h z + conj (g z) := fun z hz ↦ (hp z hz).2.2
    have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) := fun z hz ↦
      (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFeq)).mpr
        (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
    have hg0 : g 0 = 0 := by
      change (∑' n : ℕ, b n * (0 : ℂ) ^ n) = 0
      rw [tsum_eval_zero_eq_coeff_zero, hb0]
    have ha_taylor : ∀ n : ℕ, iteratedDeriv n h 0 / (n.factorial : ℂ) = a n := fun n ↦ by
      rw [HarmonicHardySpace.iteratedDeriv_zero_of_hasSum_ball zero_lt_one
        (fun z hz ↦ (hp z hz).1) n,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hb_taylor : ∀ n : ℕ, iteratedDeriv n g 0 / (n.factorial : ℂ) = b n := fun n ↦ by
      rw [HarmonicHardySpace.iteratedDeriv_zero_of_hasSum_ball zero_lt_one
        (fun z hz ↦ (hp z hz).2.1) n,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    refine ⟨hF_harm, h, g, hh_an, hg_an, hg0, hFeq, ?_⟩
    simpa only [ha_taylor, hb_taylor] using hsum
  · rintro ⟨_, h, g, hh_an, hg_an, hg0, hFeq, hsum⟩
    refine ⟨fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ),
      fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ), by simp [hg0], hsum, fun z ↦ ?_⟩
    exact ⟨h z, conj (g z), HarmonicHardySpace.hasSum_taylor_unitDisc hh_an z.2,
      hasSum_conj_of_hasSum (HarmonicHardySpace.hasSum_taylor_unitDisc hg_an z.2), hFeq z z.2⟩

/-- Counterexample demonstrating the necessity of `b 0 = 0`: `a = (1, 0, …)` and `b = (-1, 0, …)`
are square-summable and sum to `0` on `Metric.ball (0 : ℂ) 1`, while
`∑' n, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) = 2 ≠ 0`. -/
theorem exists_unnormalized_zero_harmonic_nonzero_coeff_sum :
    ∃ a b : ℕ → ℂ,
      Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ a n * z ^ n) 1 ∧
        HasSum (fun n : ℕ ↦ conj (b n * z ^ n)) (-1) ∧
        (∑' n : ℕ, a n * z ^ n) + (∑' n : ℕ, conj (b n * z ^ n)) = 0) ∧
      (∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2)) = 2 ∧
      (∑' n : ℕ, (‖a n‖ ^ 2 + ‖b n‖ ^ 2)) ≠ 0 := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  let b : ℕ → ℂ := fun n ↦ if n = 0 then -1 else 0
  have hnorm_hasSum : HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) 2 := by
    have hfun : (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2) =
        fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0 := by
      ext n; rcases eq_or_ne n 0 with rfl | hn
      · simp [a, b]; norm_num
      · simp [a, b, hn]
    exact hfun ▸ hasSum_ite_eq 0 2
  refine ⟨a, b, hnorm_hasSum.summable, fun z _ ↦ ?_, hnorm_hasSum.tsum_eq,
    by rw [hnorm_hasSum.tsum_eq]; norm_num⟩
  have ha_sum : HasSum (fun n : ℕ ↦ a n * z ^ n) 1 := by
    have hfun : (fun n : ℕ ↦ a n * z ^ n) = fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n; rcases eq_or_ne n 0 with rfl | hn; · simp [a]
      · simp [a, hn]
    exact hfun ▸ hasSum_ite_eq 0 1
  have hb_sum : HasSum (fun n : ℕ ↦ conj (b n * z ^ n)) (-1) := by
    have hfun : (fun n : ℕ ↦ conj (b n * z ^ n)) =
        fun n : ℕ ↦ if n = 0 then (-1 : ℂ) else 0 := by
      ext n; rcases eq_or_ne n 0 with rfl | hn; · simp [b]
      · simp [b, hn]
    exact hfun ▸ hasSum_ite_eq 0 (-1)
  exact ⟨ha_sum, hb_sum, by rw [ha_sum.tsum_eq, hb_sum.tsum_eq, add_neg_cancel]⟩

namespace HarmonicHardySpace

/-! ### Canonical coefficients, analytic/anti-analytic parts, and Wirtinger derivatives -/

/-- The analytic Taylor coefficient sequence `(a_n)_{n ≥ 0}` of `f ∈ HarmonicHardySpace`. -/
noncomputable def analyticCoeff (f : HarmonicHardySpace) : ℕ → ℂ :=
  f.mem_harmonicHardySpace.choose

/-- The anti-analytic coefficient sequence `(b_n)_{n ≥ 0}` (with `b_0 = 0`) of `f`. -/
noncomputable def antiAnalyticCoeff (f : HarmonicHardySpace) : ℕ → ℂ :=
  f.mem_harmonicHardySpace.choose_spec.choose

private lemma coeff_spec (f : HarmonicHardySpace) :
    f.antiAnalyticCoeff 0 = 0 ∧
    Summable (fun n : ℕ ↦ ‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) ∧
    ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ f.analyticCoeff n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (f.antiAnalyticCoeff n * (z : ℂ) ^ n)) s₂ ∧
        f.toFun z = s₁ + s₂ :=
  f.mem_harmonicHardySpace.choose_spec.choose_spec

/-- Uniqueness characterization of `analyticCoeff` and `antiAnalyticCoeff` from `f.toFun`. -/
theorem coeff_eq_of_hasSum_toFun (f : HarmonicHardySpace) {a b : ℕ → ℂ} (hb0 : b 0 = 0)
    (hrep : ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
        f.toFun z = s₁ + s₂) :
    f.analyticCoeff = a ∧ f.antiAnalyticCoeff = b :=
  eq_of_hasSum_add_conj_unitDisc (coeff_spec f).1 hb0 (coeff_spec f).2.2 hrep

/-- Canonical normalization `b_0 = 0` of the anti-analytic coefficient sequence. -/
@[simp, grind =]
theorem antiAnalyticCoeff_zero (f : HarmonicHardySpace) : f.antiAnalyticCoeff 0 = 0 :=
  (coeff_spec f).1

/-- Joint square-summability `∑' n, (‖a_n‖^2 + ‖b_n‖^2) < ∞` of the canonical coefficients. -/
theorem summable_coeff_norm_sq (f : HarmonicHardySpace) :
    Summable (fun n : ℕ ↦ ‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) :=
  (coeff_spec f).2.1

/-- Square-summability `∑' n, ‖a_n‖^2 < ∞` of the analytic coefficients of `f`. -/
theorem summable_analyticCoeff_sq (f : HarmonicHardySpace) :
    Summable (fun n : ℕ ↦ ‖f.analyticCoeff n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ le_add_of_nonneg_right (sq_nonneg (‖f.antiAnalyticCoeff n‖))) f.summable_coeff_norm_sq

/-- Square-summability `∑' n, ‖b_n‖^2 < ∞` of the anti-analytic coefficients of `f`. -/
theorem summable_antiAnalyticCoeff_sq (f : HarmonicHardySpace) :
    Summable (fun n : ℕ ↦ ‖f.antiAnalyticCoeff n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ le_add_of_nonneg_left (sq_nonneg (‖f.analyticCoeff n‖))) f.summable_coeff_norm_sq

/-- Absolute summability of `∑' n, ‖a_n * z^n‖` for `‖z‖ < 1`. -/
theorem summable_norm_analyticCoeff_mul_pow (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖f.analyticCoeff n * z ^ n‖) :=
  summable_norm_mul_pow_of_summable_sq f.summable_analyticCoeff_sq hz

/-- Summability of `∑' n, a_n * z^n` for `‖z‖ < 1`. -/
theorem summable_analyticCoeff_mul_pow (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ f.analyticCoeff n * z ^ n) :=
  (f.summable_norm_analyticCoeff_mul_pow hz).of_norm

/-- Absolute summability of `∑' n, ‖b_n * z^n‖` for `‖z‖ < 1`. -/
theorem summable_norm_antiAnalyticCoeff_mul_pow (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖f.antiAnalyticCoeff n * z ^ n‖) :=
  summable_norm_mul_pow_of_summable_sq f.summable_antiAnalyticCoeff_sq hz

/-- Summability of `∑' n, b_n * z^n` for `‖z‖ < 1`. -/
theorem summable_antiAnalyticCoeff_mul_pow (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ f.antiAnalyticCoeff n * z ^ n) :=
  (f.summable_norm_antiAnalyticCoeff_mul_pow hz).of_norm

/-- The analytic part `h(z) = ∑' n, a_n * z^n` of `f ∈ HarmonicHardySpace` as a function `ℂ → ℂ`. -/
noncomputable def analyticPart (f : HarmonicHardySpace) (z : ℂ) : ℂ :=
  ∑' n : ℕ, f.analyticCoeff n * z ^ n

/-- Definitional formula for `analyticPart`. -/
lemma analyticPart_def (f : HarmonicHardySpace) :
    f.analyticPart = fun z : ℂ ↦ ∑' n : ℕ, f.analyticCoeff n * z ^ n := by rfl

/-- Pointwise series formula for `analyticPart`. -/
lemma analyticPart_eq_tsum (f : HarmonicHardySpace) (z : ℂ) :
    f.analyticPart z = ∑' n : ℕ, f.analyticCoeff n * z ^ n := by rfl

/-- The co-analytic analytic component `g(z) = ∑' n, b_n * z^n` (with `g(0) = 0`) of `f`. -/
noncomputable def antiAnalyticPart (f : HarmonicHardySpace) (z : ℂ) : ℂ :=
  ∑' n : ℕ, f.antiAnalyticCoeff n * z ^ n

/-- Definitional formula for `antiAnalyticPart`. -/
lemma antiAnalyticPart_def (f : HarmonicHardySpace) :
    f.antiAnalyticPart = fun z : ℂ ↦ ∑' n : ℕ, f.antiAnalyticCoeff n * z ^ n := by rfl

/-- Pointwise series formula for `antiAnalyticPart`. -/
lemma antiAnalyticPart_eq_tsum (f : HarmonicHardySpace) (z : ℂ) :
    f.antiAnalyticPart z = ∑' n : ℕ, f.antiAnalyticCoeff n * z ^ n := by rfl

/-- Ambient function `diskFunction f : ℂ → ℂ` given by
`f.analyticPart z + conj (f.antiAnalyticPart z)`. -/
noncomputable def diskFunction (f : HarmonicHardySpace) (z : ℂ) : ℂ :=
  f.analyticPart z + conj (f.antiAnalyticPart z)

/-- Definitional formula for `diskFunction`. -/
lemma diskFunction_def (f : HarmonicHardySpace) :
    f.diskFunction = fun z : ℂ ↦ f.analyticPart z + conj (f.antiAnalyticPart z) := by rfl

/-- Decomposition `f.diskFunction z = f.analyticPart z + conj (f.antiAnalyticPart z)`. -/
theorem diskFunction_eq_add_conj (f : HarmonicHardySpace) (z : ℂ) :
    f.diskFunction z = f.analyticPart z + conj (f.antiAnalyticPart z) := by rfl

/-- Pointwise convergence `HasSum (fun n ↦ a_n * z^n) (f.analyticPart z)` on the open unit disc. -/
theorem hasSum_analyticPart (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ f.analyticCoeff n * z ^ n) (f.analyticPart z) :=
  (f.summable_analyticCoeff_mul_pow (mem_ball_zero_iff.mp hz)).hasSum

/-- Pointwise convergence `HasSum (fun n ↦ b_n * z^n) (f.antiAnalyticPart z)` on the unit disc. -/
theorem hasSum_antiAnalyticPart (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ f.antiAnalyticCoeff n * z ^ n) (f.antiAnalyticPart z) :=
  (f.summable_antiAnalyticCoeff_mul_pow (mem_ball_zero_iff.mp hz)).hasSum

/-- Pointwise convergence `HasSum (fun n ↦ conj (b_n * z^n)) (conj (f.antiAnalyticPart z))`. -/
theorem hasSum_conj_antiAnalyticPart (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ conj (f.antiAnalyticCoeff n * z ^ n)) (conj (f.antiAnalyticPart z)) :=
  hasSum_conj_of_hasSum (f.hasSum_antiAnalyticPart hz)

/-- `f.diskFunction` agrees with `f.toFun` on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem diskFunction_eq_toFun (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f.diskFunction z = f.toFun z :=
  ((hasSum_tsum_pair_of_rep (coeff_spec f).2.2) z z.2).2.2.symm

/-- `f.analyticPart` is complex-analytic on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_analyticPart (f : HarmonicHardySpace) :
    AnalyticOnNhd ℂ f.analyticPart (ball (0 : ℂ) 1) :=
  analyticOnNhd_of_hasSum_ball zero_lt_one fun _ hz ↦ f.hasSum_analyticPart hz

/-- `f.antiAnalyticPart` is complex-analytic on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_antiAnalyticPart (f : HarmonicHardySpace) :
    AnalyticOnNhd ℂ f.antiAnalyticPart (ball (0 : ℂ) 1) :=
  analyticOnNhd_of_hasSum_ball zero_lt_one fun _ hz ↦ f.hasSum_antiAnalyticPart hz

/-- Evaluation of `f.analyticPart` at `0` equals `f.analyticCoeff 0`. -/
@[simp, grind =]
theorem analyticPart_zero (f : HarmonicHardySpace) : f.analyticPart 0 = f.analyticCoeff 0 :=
  tsum_eval_zero_eq_coeff_zero f.analyticCoeff

/-- Normalization `f.antiAnalyticPart 0 = 0` at `0`. -/
@[simp, grind =]
theorem antiAnalyticPart_zero (f : HarmonicHardySpace) : f.antiAnalyticPart 0 = 0 := by
  rw [antiAnalyticPart_eq_tsum, tsum_eval_zero_eq_coeff_zero, f.antiAnalyticCoeff_zero]

/-- Evaluation of `f.diskFunction` at `0` equals `f.analyticCoeff 0`. -/
@[simp, grind =]
theorem diskFunction_zero (f : HarmonicHardySpace) : f.diskFunction 0 = f.analyticCoeff 0 := by
  rw [diskFunction_eq_add_conj, analyticPart_zero, antiAnalyticPart_zero, map_zero, add_zero]

/-- `f.diskFunction` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_diskFunction (f : HarmonicHardySpace) :
    HarmonicOnNhd f.diskFunction (ball (0 : ℂ) 1) :=
  harmonicOnNhd_add_conj_of_analyticOnNhd f.analyticOnNhd_analyticPart
    f.analyticOnNhd_antiAnalyticPart

/-- Holomorphic Wirtinger derivative `∂_z (f.diskFunction) z = deriv f.analyticPart z`. -/
theorem planarWirtingerDeriv_diskFunction (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv f.diskFunction z = deriv f.analyticPart z :=
  planarWirtingerDeriv_add_conj
    ((f.analyticOnNhd_analyticPart z hz).differentiableAt)
    ((f.analyticOnNhd_antiAnalyticPart z hz).differentiableAt)

/-- Antiholomorphic Wirtinger derivative
`∂_{\bar z} (f.diskFunction) z = conj (deriv f.antiAnalyticPart z)`. -/
theorem planarWirtingerDerivBar_diskFunction (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar f.diskFunction z = conj (deriv f.antiAnalyticPart z) :=
  planarWirtingerDerivBar_add_conj
    ((f.analyticOnNhd_analyticPart z hz).differentiableAt)
    ((f.analyticOnNhd_antiAnalyticPart z hz).differentiableAt)

/-- Power-series expansion of `deriv f.analyticPart` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_deriv_analyticPart (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f.analyticCoeff (n + 1) * z ^ n)
      (deriv f.analyticPart z) :=
  hasSum_deriv_of_hasSum_unitDisc (fun _ hw ↦ f.hasSum_analyticPart hw) hz

/-- Power-series expansion of `deriv f.antiAnalyticPart` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_deriv_antiAnalyticPart (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f.antiAnalyticCoeff (n + 1) * z ^ n)
      (deriv f.antiAnalyticPart z) :=
  hasSum_deriv_of_hasSum_unitDisc (fun _ hw ↦ f.hasSum_antiAnalyticPart hw) hz

/-! ### Constructing elements from canonical coefficients -/

private lemma ofCoeffs_hasSum_rep {a b : ℕ → ℂ}
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) (z : ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) (∑' n : ℕ, a n * (z : ℂ) ^ n) ∧
      HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n))
        (∑' n : ℕ, conj (b n * (z : ℂ) ^ n)) := by
  have ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ le_add_of_nonneg_right (sq_nonneg (‖b n‖))) hs
  have hb : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ le_add_of_nonneg_left (sq_nonneg (‖a n‖))) hs
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hsa := (summable_norm_mul_pow_of_summable_sq ha hz).of_norm
  have hsb := (summable_norm_mul_pow_of_summable_sq hb hz).of_norm
  exact ⟨hsa.hasSum, (hasSum_conj_of_hasSum hsb.hasSum).summable.hasSum⟩

/-- Construct an element of `HarmonicHardySpace` directly from sequences `a, b : ℕ → ℂ` satisfying
`b 0 = 0` and `Summable (fun n ↦ ‖a n‖^2 + ‖b n‖^2)`. -/
noncomputable def ofCoeffs (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) : HarmonicHardySpace where
  toFun z := (∑' n : ℕ, a n * (z : ℂ) ^ n) + ∑' n : ℕ, conj (b n * (z : ℂ) ^ n)
  mem_harmonicHardySpace :=
    ⟨a, b, hb0, hs, fun z ↦
      ⟨_, _, (ofCoeffs_hasSum_rep hs z).1, (ofCoeffs_hasSum_rep hs z).2, rfl⟩⟩

/-- Underlying function evaluation of `ofCoeffs a b hb0 hs`. -/
theorem toFun_ofCoeffs (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) (z : ball (0 : ℂ) 1) :
    (ofCoeffs a b hb0 hs).toFun z =
      (∑' n : ℕ, a n * (z : ℂ) ^ n) + ∑' n : ℕ, conj (b n * (z : ℂ) ^ n) := by rfl

private lemma coeff_ofCoeffs_aux (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) :
    (ofCoeffs a b hb0 hs).analyticCoeff = a ∧ (ofCoeffs a b hb0 hs).antiAnalyticCoeff = b :=
  (ofCoeffs a b hb0 hs).coeff_eq_of_hasSum_toFun hb0 fun z ↦
    ⟨_, _, (ofCoeffs_hasSum_rep hs z).1, (ofCoeffs_hasSum_rep hs z).2, rfl⟩

/-- The analytic coefficients of `ofCoeffs a b hb0 hs` equal `a`. -/
@[simp, grind =]
theorem analyticCoeff_ofCoeffs (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) :
    (ofCoeffs a b hb0 hs).analyticCoeff = a :=
  (coeff_ofCoeffs_aux a b hb0 hs).1

/-- The anti-analytic coefficients of `ofCoeffs a b hb0 hs` equal `b`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_ofCoeffs (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) :
    (ofCoeffs a b hb0 hs).antiAnalyticCoeff = b :=
  (coeff_ofCoeffs_aux a b hb0 hs).2

/-! ### Pointwise `AddCommGroup` and `Module ℂ` structure -/

/-- Pointwise `AddCommGroup` structure on `HarmonicHardySpace`. -/
noncomputable instance instAddCommGroup : AddCommGroup HarmonicHardySpace where
  zero := ⟨0, MemHarmonicHardySpace.zero⟩
  add f g := ⟨f.toFun + g.toFun, f.mem_harmonicHardySpace.add g.mem_harmonicHardySpace⟩
  neg f := ⟨-f.toFun, f.mem_harmonicHardySpace.neg⟩
  sub f g := ⟨f.toFun - g.toFun, f.mem_harmonicHardySpace.sub g.mem_harmonicHardySpace⟩
  nsmul n f := ⟨n • f.toFun, f.mem_harmonicHardySpace.nsmul n⟩
  zsmul n f := ⟨n • f.toFun, f.mem_harmonicHardySpace.zsmul n⟩
  add_assoc _ _ _ := HarmonicHardySpace.ext (add_assoc _ _ _)
  zero_add _ := HarmonicHardySpace.ext (zero_add _)
  add_zero _ := HarmonicHardySpace.ext (add_zero _)
  nsmul_zero _ := HarmonicHardySpace.ext (zero_smul ℕ _)
  nsmul_succ n _ := HarmonicHardySpace.ext (succ_nsmul _ n)
  zsmul_zero' _ := HarmonicHardySpace.ext (zero_smul ℤ _)
  zsmul_succ' n _ := HarmonicHardySpace.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := HarmonicHardySpace.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := HarmonicHardySpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := HarmonicHardySpace.ext (neg_add_cancel _)
  add_comm _ _ := HarmonicHardySpace.ext (add_comm _ _)

/-- Underlying function of `0 : HarmonicHardySpace`. -/
theorem toFun_zero : (0 : HarmonicHardySpace).toFun = 0 := by rfl

/-- Underlying function of `f + g : HarmonicHardySpace`. -/
theorem toFun_add (f g : HarmonicHardySpace) : (f + g).toFun = f.toFun + g.toFun := by rfl

/-- Underlying function of `-f : HarmonicHardySpace`. -/
theorem toFun_neg (f : HarmonicHardySpace) : (-f).toFun = -f.toFun := by rfl

/-- Underlying function of `f - g : HarmonicHardySpace`. -/
theorem toFun_sub (f g : HarmonicHardySpace) : (f - g).toFun = f.toFun - g.toFun := by rfl

/-- Pointwise `Module ℂ` structure on `HarmonicHardySpace`. -/
noncomputable instance instModuleComplex : Module ℂ HarmonicHardySpace where
  smul c f := ⟨c • f.toFun, f.mem_harmonicHardySpace.smul c⟩
  one_smul _ := HarmonicHardySpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := HarmonicHardySpace.ext (mul_smul _ _ _)
  smul_zero _ := HarmonicHardySpace.ext (smul_zero _)
  smul_add _ _ _ := HarmonicHardySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := HarmonicHardySpace.ext (add_smul _ _ _)
  zero_smul _ := HarmonicHardySpace.ext (zero_smul ℂ _)

/-- Underlying function of `c • f : HarmonicHardySpace`. -/
theorem toFun_smul (c : ℂ) (f : HarmonicHardySpace) : (c • f).toFun = c • f.toFun := by rfl

private lemma add_coeff_eq (f g : HarmonicHardySpace) :
    (f + g).analyticCoeff = f.analyticCoeff + g.analyticCoeff ∧
      (f + g).antiAnalyticCoeff = f.antiAnalyticCoeff + g.antiAnalyticCoeff := by
  refine (f + g).coeff_eq_of_hasSum_toFun (by simp) fun z ↦
    ⟨f.analyticPart z + g.analyticPart z,
      conj (f.antiAnalyticPart z) + conj (g.antiAnalyticPart z), ?_, ?_, ?_⟩
  · exact ((f.hasSum_analyticPart z.2).add (g.hasSum_analyticPart z.2)).congr_fun
      fun k ↦ by simp [Pi.add_apply, add_mul]
  · exact ((f.hasSum_conj_antiAnalyticPart z.2).add
      (g.hasSum_conj_antiAnalyticPart z.2)).congr_fun fun k ↦ by simp [Pi.add_apply, add_mul]
  · change f.toFun z + g.toFun z = _
    rw [← f.diskFunction_eq_toFun z, ← g.diskFunction_eq_toFun z,
      diskFunction_eq_add_conj, diskFunction_eq_add_conj]; ring

private lemma smul_coeff_eq (c : ℂ) (f : HarmonicHardySpace) :
    (c • f).analyticCoeff = (fun k ↦ c * f.analyticCoeff k) ∧
      (c • f).antiAnalyticCoeff = (fun k ↦ conj c * f.antiAnalyticCoeff k) := by
  refine (c • f).coeff_eq_of_hasSum_toFun (by simp) fun z ↦
    ⟨c * f.analyticPart z, c * conj (f.antiAnalyticPart z), ?_, ?_, ?_⟩
  · exact ((f.hasSum_analyticPart z.2).mul_left c).congr_fun fun _ ↦ by ring
  · exact ((f.hasSum_conj_antiAnalyticPart z.2).mul_left c).congr_fun fun _ ↦ by simp [mul_assoc]
  · change c * f.toFun z = _
    rw [← f.diskFunction_eq_toFun z, diskFunction_eq_add_conj, mul_add]

/-- Analytic coefficients of `0 : HarmonicHardySpace`. -/
@[simp, grind =]
theorem zero_analyticCoeff (n : ℕ) : (0 : HarmonicHardySpace).analyticCoeff n = 0 :=
  congrFun (((0 : HarmonicHardySpace).coeff_eq_of_hasSum_toFun (a := 0) (b := 0) rfl
    fun _ ↦ ⟨0, 0, by simp, by simp, (add_zero 0).symm⟩).1) n

/-- Anti-analytic coefficients of `0 : HarmonicHardySpace`. -/
@[simp, grind =]
theorem zero_antiAnalyticCoeff (n : ℕ) : (0 : HarmonicHardySpace).antiAnalyticCoeff n = 0 :=
  congrFun (((0 : HarmonicHardySpace).coeff_eq_of_hasSum_toFun (a := 0) (b := 0) rfl
    fun _ ↦ ⟨0, 0, by simp, by simp, (add_zero 0).symm⟩).2) n

/-- Analytic coefficients of `f + g`. -/
@[simp, grind =]
theorem analyticCoeff_add (f g : HarmonicHardySpace) (n : ℕ) :
    (f + g).analyticCoeff n = f.analyticCoeff n + g.analyticCoeff n :=
  congrFun (add_coeff_eq f g).1 n

/-- Anti-analytic coefficients of `f + g`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_add (f g : HarmonicHardySpace) (n : ℕ) :
    (f + g).antiAnalyticCoeff n = f.antiAnalyticCoeff n + g.antiAnalyticCoeff n :=
  congrFun (add_coeff_eq f g).2 n

/-- Analytic coefficients of `c • f`. -/
@[simp, grind =]
theorem analyticCoeff_smul (c : ℂ) (f : HarmonicHardySpace) (n : ℕ) :
    (c • f).analyticCoeff n = c * f.analyticCoeff n :=
  congrFun (smul_coeff_eq c f).1 n

/-- Anti-analytic coefficients of `c • f`:
`(c • f).antiAnalyticCoeff n = conj c * f.antiAnalyticCoeff n`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_smul (c : ℂ) (f : HarmonicHardySpace) (n : ℕ) :
    (c • f).antiAnalyticCoeff n = conj c * f.antiAnalyticCoeff n :=
  congrFun (smul_coeff_eq c f).2 n

/-- Analytic coefficients of `-f`. -/
@[simp, grind =]
theorem analyticCoeff_neg (f : HarmonicHardySpace) (n : ℕ) :
    (-f).analyticCoeff n = -f.analyticCoeff n := by
  rw [← neg_one_smul ℂ f, analyticCoeff_smul, neg_one_mul]

/-- Anti-analytic coefficients of `-f`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_neg (f : HarmonicHardySpace) (n : ℕ) :
    (-f).antiAnalyticCoeff n = -f.antiAnalyticCoeff n := by
  rw [← neg_one_smul ℂ f, antiAnalyticCoeff_smul, map_neg, map_one, neg_one_mul]

/-- Analytic coefficients of `f - g`. -/
@[simp, grind =]
theorem analyticCoeff_sub (f g : HarmonicHardySpace) (n : ℕ) :
    (f - g).analyticCoeff n = f.analyticCoeff n - g.analyticCoeff n := by
  rw [sub_eq_add_neg f g, analyticCoeff_add, analyticCoeff_neg, ← sub_eq_add_neg]

/-- Anti-analytic coefficients of `f - g`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_sub (f g : HarmonicHardySpace) (n : ℕ) :
    (f - g).antiAnalyticCoeff n = f.antiAnalyticCoeff n - g.antiAnalyticCoeff n := by
  rw [sub_eq_add_neg f g, antiAnalyticCoeff_add, antiAnalyticCoeff_neg, ← sub_eq_add_neg]

end HarmonicHardySpace

end Papers.arxiv_2410_22045
