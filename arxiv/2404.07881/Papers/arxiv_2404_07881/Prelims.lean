module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Preliminaries: Wigner Ensembles and High-Probability Asymptotics

Formalizes the random-matrix ensembles, high-probability asymptotic notation, and asymptotic
independence definitions from Section 2 (`prelims.tex`), Section 4 (`results-statement.tex`), and
Section 6 (`poly-iterations.tex`) of Jones and Pesenti, *"Fourier Analysis of Iterative
Algorithms"* (`arXiv:2404.07881v2`).

## Main definitions

- `IsSubgaussianDist`, `IsWignerMatrix`, `IsWignerSequence`, `IsRademacherWignerMatrix`
- `WithHighProb`, `ApproxOTildeHalf`, `ScalarApproxOTildeHalf`
- `AsymptoticallyIndependent`, `AsymptoticallyIndependentTraj`

## Main results

- `exists_isWignerSequence`, `exists_isRademacherWignerSequence`
- `WithHighProb.ae_tendsto_zero`, `ApproxOTildeHalf.add`, `ApproxOTildeHalf.trans`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Nat Topology BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Wigner and Rademacher Random Matrix Ensembles -/

section WignerEnsemble

/-- A probability distribution $\mu$ on $\mathbb{R}$ is *subgaussian* if there exists $C > 0$ such
that $\mathbb{E}_{X \sim \mu}[|X|^q] \le C^q q^{q/2}$ for all $q \in \mathbb{N}$
(`prelims.tex`, Assumption `assump:A-entries`, Footnote 1). -/
@[expose] def IsSubgaussianDist (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      Integrable (fun x : ℝ ↦ |x| ^ q) μ ∧
        ∫ x : ℝ, |x| ^ q ∂μ ≤ C ^ q * (q : ℝ) ^ ((q : ℝ) / 2)

/-- The point mass at $0$ is subgaussian. -/
theorem isSubgaussianDist_dirac_zero : IsSubgaussianDist (Measure.dirac (0 : ℝ)) := by
  refine ⟨inferInstance, 1, zero_lt_one, fun q ↦ ⟨integrable_dirac (by norm_num), ?_⟩⟩
  rw [integral_dirac]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [abs_zero, zero_pow hq.ne', one_pow, one_mul]
    positivity

/-- The symmetric Rademacher distribution $\frac{1}{2}(\delta_{-1} + \delta_{+1})$ is
subgaussian. -/
theorem isSubgaussianDist_rademacherMeasure :
    IsSubgaussianDist TauCeti.Probability.rademacherMeasure := by
  refine ⟨inferInstance, 1, zero_lt_one, fun q ↦ ?_⟩
  refine ⟨TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ |x| ^ q), ?_⟩
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul, abs_one, one_pow, abs_neg, one_mul]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num
  · have h1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ ((q : ℝ) / 2) := Real.one_le_rpow h1 (by positivity)
    linarith

private lemma doubleFactorial_two_mul_sub_one_le_pow (q : ℕ) :
    ((2 * q - 1 : ℕ)‼ : ℝ) ≤ (2 * (q : ℝ)) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : (2 * (q + 1) - 1 : ℕ)‼ = (2 * q + 1) * (2 * q - 1)‼ := by
      rcases q with _ | q
      · simp
      · have heq : 2 * (q + 1 + 1) - 1 = (2 * (q + 1) - 1) + 2 := by omega
        rw [heq, Nat.doubleFactorial_add_two]
        have hodd : 2 * (q + 1) - 1 + 2 = 2 * (q + 1) + 1 := by omega
        rw [hodd, mul_comm]
    rw [hstep, Nat.cast_mul, pow_succ']
    have h1 : ((2 * q + 1 : ℕ) : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (2 * (q : ℝ)) ^ q ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ q :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) q
    exact mul_le_mul h1 (ih.trans h2) (by positivity) (by positivity)

private lemma integrable_pow_gaussianReal_zero_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) :=
  TauCeti.integrable_pow_of_exp_moment
    ⟨1, zero_lt_one, integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))⟩ k

/-- The standard Gaussian distribution $\mathcal{N}(0, 1)$ is subgaussian. -/
theorem isSubgaussianDist_gaussianReal_zero_one :
    IsSubgaussianDist (gaussianReal 0 1) := by
  refine ⟨inferInstance, Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, fun q ↦ ?_⟩
  have hint_2q : Integrable (fun x : ℝ ↦ x ^ (2 * q)) (gaussianReal 0 1) :=
    integrable_pow_gaussianReal_zero_one (2 * q)
  have hint_q : Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 1) := by
    refine ((integrable_const (1 : ℝ)).add hint_2q).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) q), Pi.add_apply]
    have hsq : (|x| ^ q) ^ 2 = x ^ (2 * q) := by
      rw [← pow_mul, mul_comm q 2, pow_mul, sq_abs, ← pow_mul]
    nlinarith [sq_nonneg (|x| ^ q - 1)]
  refine ⟨hint_q, ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hcs : (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) ^ 2 ≤
        ∫ x : ℝ, x ^ (2 * q) ∂gaussianReal 0 1 := by
      let m : ℝ := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
      have hnonneg : 0 ≤ ∫ x : ℝ, (|x| ^ q - m) ^ 2 ∂gaussianReal 0 1 :=
        integral_nonneg fun x ↦ sq_nonneg _
      have hexp : (fun x : ℝ ↦ (|x| ^ q - m) ^ 2) =
          fun x : ℝ ↦ (x ^ (2 * q) - 2 * m * |x| ^ q) + m ^ 2 := by
        ext x
        have hsq : (|x| ^ q) ^ 2 = x ^ (2 * q) := by
          rw [← pow_mul, mul_comm q 2, pow_mul, sq_abs, ← pow_mul]
        linarith [show (|x| ^ q - m) ^ 2 = (|x| ^ q) ^ 2 - 2 * m * |x| ^ q + m ^ 2 by ring]
      have hsub_int : Integrable (fun x : ℝ ↦ x ^ (2 * q) - 2 * m * |x| ^ q) (gaussianReal 0 1) :=
        hint_2q.sub (hint_q.const_mul (2 * m))
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub hint_2q (hint_q.const_mul (2 * m)),
        integral_const_mul, integral_const] at hnonneg
      simp only [probReal_univ, one_smul] at hnonneg
      change 0 ≤ (∫ x, x ^ (2 * q) ∂gaussianReal 0 1) - 2 * m * m + m ^ 2 at hnonneg
      linarith
    have hmom2q : ∫ x : ℝ, x ^ (2 * q) ∂gaussianReal 0 1 = ((2 * q - 1 : ℕ)‼ : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 q
    rw [hmom2q] at hcs
    have hbound : (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) ^ 2 ≤
        (Real.sqrt 2 ^ q * (q : ℝ) ^ ((q : ℝ) / 2)) ^ 2 := by
      have hrpow : ((q : ℝ) ^ ((q : ℝ) / 2)) ^ 2 = (q : ℝ) ^ q := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ ((q : ℝ) / 2)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg q)]
        push_cast
        rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul, Real.sq_sqrt zero_le_two, hrpow, ← mul_pow]
      exact hcs.trans (doubleFactorial_two_mul_sub_one_le_pow q)
    exact (abs_le_of_sq_le_sq' hbound (by positivity)).2

/-- An $n \times n$ Wigner random symmetric matrix $A$ with diagonal entry law $\mu_0$ and
off-diagonal entry law $\mu$ scaled by $1/\sqrt{n}$
(`prelims.tex`, Assumption `assump:A-entries`). -/
@[expose] def IsWignerMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ μ₀ : Measure ℝ) (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    IsSubgaussianDist μ ∧
    IsSubgaussianDist μ₀ ∧
    (∫ x : ℝ, x ∂μ = 0) ∧
    (∫ x : ℝ, x ^ 2 ∂μ = 1) ∧
    (∀ ω i j, A ω i j = A ω j i) ∧
    (∀ i j, Measurable (fun ω ↦ A ω i j)) ∧
    iIndepFun (fun (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) ω ↦ A ω p.1.1 p.1.2) P ∧
    (∀ i : Fin n, Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * A ω i i) P = μ₀) ∧
    (∀ i j : Fin n, i < j → Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * A ω i j) P = μ)

/-- A sequence $A = (A(n))_{n \in \mathbb{N}}$ of Wigner random matrices satisfying
Assumption `assump:A-entries` for every dimension $n \in \mathbb{N}$. -/
@[expose] def IsWignerSequence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ μ₀ : Measure ℝ) (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ n : ℕ, IsWignerMatrix P μ μ₀ n (A n)

/-- Canonical entry measure on the product sample space for Wigner matrices. -/
def wignerSampleEntryMeasure (μ μ₀ : Measure ℝ) (n : ℕ)
    (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) : Measure ℝ :=
  if p.1.1 = p.1.2 then
    μ₀.map (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * x)
  else
    μ.map (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * x)

instance (μ μ₀ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀] (n : ℕ)
    (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) :
    IsProbabilityMeasure (wignerSampleEntryMeasure μ μ₀ n p) := by
  unfold wignerSampleEntryMeasure
  split_ifs <;> infer_instance

/-- Product sample space for Wigner matrix sequences. -/
abbrev WignerSampleSpace : Type :=
  ∀ n : ℕ, { p : Fin n × Fin n // p.1 ≤ p.2 } → ℝ

/-- Canonical symmetric matrix extracted from the product sample space. -/
def wignerSampleMatrix (n : ℕ) (ω : WignerSampleSpace) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hij : i ≤ j then ω n ⟨(i, j), hij⟩
    else ω n ⟨(j, i), le_of_lt (not_le.mp hij)⟩

/-- **Non-vacuity of `IsWignerSequence`**: for any subgaussian distributions $\mu, \mu_0$ on
$\mathbb{R}$ with $\int x \, d\mu = 0$ and $\int x^2 \, d\mu = 1$, there exists a probability space
and a Wigner matrix sequence $A(n)$ satisfying `IsWignerSequence`. -/
theorem exists_isWignerSequence {μ μ₀ : Measure ℝ}
    (hμ : IsSubgaussianDist μ) (hμ₀ : IsSubgaussianDist μ₀)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ),
      @IsWignerSequence Ω mΩ P μ μ₀ A := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure μ₀ := hμ₀.1
  let P₀ : ∀ n : ℕ, Measure ({ p : Fin n × Fin n // p.1 ≤ p.2 } → ℝ) := fun n ↦
    Measure.pi (wignerSampleEntryMeasure μ μ₀ n)
  let P : Measure WignerSampleSpace := Measure.infinitePi P₀
  have hP_prob : IsProbabilityMeasure P :=
    show IsProbabilityMeasure
      (Measure.infinitePi (fun n ↦ Measure.pi (wignerSampleEntryMeasure μ μ₀ n))) from
      inferInstance
  refine ⟨WignerSampleSpace, inferInstance, P, fun n ω ↦ wignerSampleMatrix n ω, fun n ↦ ?_⟩
  have hsym : ∀ ω i j, wignerSampleMatrix n ω i j = wignerSampleMatrix n ω j i := by
    intro ω i j
    simp only [wignerSampleMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [dite_eq_left hij.le, dite_eq_right (not_le.mpr hij)]
    · rfl
    · rw [dite_eq_right (not_le.mpr hji), dite_eq_left hji.le]
  have hmeas_entry : ∀ i j,
      Measurable (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω i j) := by
    intro i j
    simp only [wignerSampleMatrix, Matrix.of_apply]
    split_ifs with hij
    · exact (measurable_pi_apply (⟨(i, j), hij⟩ : { p : Fin n × Fin n // p.1 ≤ p.2 })).comp
        (measurable_pi_apply n)
    · exact (measurable_pi_apply
        (⟨(j, i), le_of_lt (not_le.mp hij)⟩ : { p : Fin n × Fin n // p.1 ≤ p.2 })).comp
        (measurable_pi_apply n)
  have hcoord : ∀ p : { p : Fin n × Fin n // p.1 ≤ p.2 },
      (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω p.1.1 p.1.2) = fun ω ↦ ω n p := by
    intro ⟨⟨i, j⟩, hij⟩
    ext ω
    simp [wignerSampleMatrix, hij]
  have hmp_n : MeasurePreserving (fun ω : WignerSampleSpace ↦ ω n) P (P₀ n) :=
    measurePreserving_eval_infinitePi P₀ n
  have hmap_entry : ∀ (p : { p : Fin n × Fin n // p.1 ≤ p.2 }),
      Measure.map (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω p.1.1 p.1.2) P =
        wignerSampleEntryMeasure μ μ₀ n p := by
    intro p
    have hmp_p : MeasurePreserving
        (fun x : { p : Fin n × Fin n // p.1 ≤ p.2 } → ℝ ↦ x p) (P₀ n)
        (wignerSampleEntryMeasure μ μ₀ n p) :=
      measurePreserving_eval (wignerSampleEntryMeasure μ μ₀ n) p
    have hcomp : (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω p.1.1 p.1.2) =
        (fun x : { p : Fin n × Fin n // p.1 ≤ p.2 } → ℝ ↦ x p) ∘
          (fun ω : WignerSampleSpace ↦ ω n) := by
      ext ω; exact congrFun (hcoord p) ω
    rw [hcomp, ← Measure.map_map hmp_p.measurable hmp_n.measurable, hmp_n.map_eq, hmp_p.map_eq]
  have hindep : iIndepFun
      (fun (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) (ω : WignerSampleSpace) ↦
        wignerSampleMatrix n ω p.1.1 p.1.2) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) ↦ (hmeas_entry p.1.1 p.1.2).aemeasurable)]
    have hfun : (fun (ω : WignerSampleSpace) (p : { p : Fin n × Fin n // p.1 ≤ p.2 }) ↦
        wignerSampleMatrix n ω p.1.1 p.1.2) = fun ω ↦ ω n := by
      ext ω p; exact congrFun (hcoord p) ω
    rw [hfun, hmp_n.map_eq]
    simp_rw [hmap_entry]
    rfl
  have hscale : ∀ (hn : 0 < n) (ν : Measure ℝ),
      (ν.map (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * x)).map
        (fun y : ℝ ↦ Real.sqrt (n : ℝ) * y) = ν := by
    intro hn ν
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hid : ((fun y : ℝ ↦ Real.sqrt (n : ℝ) * y) ∘
        fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * x) = id := by
      ext x; simp [mul_inv_cancel_left₀ hsq]
    rw [hid, Measure.map_id]
  refine ⟨hP_prob, hμ, hμ₀, hmean, hvar, hsym, hmeas_entry, hindep, ?_, ?_⟩
  · intro i
    have hcomp : (fun ω : WignerSampleSpace ↦ Real.sqrt (n : ℝ) * wignerSampleMatrix n ω i i) =
        (fun y : ℝ ↦ Real.sqrt (n : ℝ) * y) ∘
          (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω i i) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (hmeas_entry i i),
      hmap_entry ⟨(i, i), le_rfl⟩]
    simp only [wignerSampleEntryMeasure, ↓reduceIte]
    exact hscale i.pos μ₀
  · intro i j hij
    have hcomp : (fun ω : WignerSampleSpace ↦ Real.sqrt (n : ℝ) * wignerSampleMatrix n ω i j) =
        (fun y : ℝ ↦ Real.sqrt (n : ℝ) * y) ∘
          (fun ω : WignerSampleSpace ↦ wignerSampleMatrix n ω i j) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (hmeas_entry i j),
      hmap_entry ⟨(i, j), hij.le⟩]
    simp only [wignerSampleEntryMeasure, hij.ne, ↓reduceIte]
    exact hscale ((lt_of_le_of_lt (Nat.zero_le i.1) hij).trans_le j.isLt.le) μ

/-- Rademacher symmetric random matrix ensemble (`poly-iterations.tex`, Assumption
`assume:rademacher`): $A_{ii} = 0$ and $(A_{ij})_{i < j}$ are i.i.d. uniform on
$\{-(n-1)^{-1/2}, (n-1)^{-1/2}\}$. -/
@[expose] def IsRademacherWignerMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω i j, A ω i j = A ω j i) ∧
    (∀ ω i, A ω i i = 0) ∧
    (∀ i j, Measurable (fun ω ↦ A ω i j)) ∧
    iIndepFun (fun (p : { p : Fin n × Fin n // p.1 < p.2 }) ω ↦ A ω p.1.1 p.1.2) P ∧
    (∀ i j : Fin n, i < j →
      Measure.map (fun ω ↦ Real.sqrt ((n - 1 : ℕ) : ℝ) * A ω i j) P =
        TauCeti.Probability.rademacherMeasure)

/-- Canonical entry measure on the product sample space for Rademacher symmetric matrices. -/
def rademacherSampleEntryMeasure (n : ℕ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ * x)

instance (n : ℕ) : IsProbabilityMeasure (rademacherSampleEntryMeasure n) := by
  unfold rademacherSampleEntryMeasure
  infer_instance

/-- Product sample space for Rademacher symmetric matrix sequences. -/
abbrev RademacherSampleSpace : Type :=
  ∀ n : ℕ, { p : Fin n × Fin n // p.1 < p.2 } → ℝ

/-- Canonical Rademacher symmetric matrix extracted from the product sample space. -/
def rademacherSampleMatrix (n : ℕ) (ω : RademacherSampleSpace) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then ω n ⟨(i, j), hij⟩
    else if hji : j < i then ω n ⟨(j, i), hji⟩
    else 0

/-- **Non-vacuity of `IsRademacherWignerMatrix`**: there exists a probability space and a sequence
of symmetric Rademacher matrices satisfying `IsRademacherWignerMatrix` for all
$n \in \mathbb{N}$. -/
theorem exists_isRademacherWignerSequence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ),
      ∀ n : ℕ, @IsRademacherWignerMatrix Ω mΩ P n (A n) := by
  let P₀ : ∀ n : ℕ, Measure ({ p : Fin n × Fin n // p.1 < p.2 } → ℝ) := fun n ↦
    Measure.pi (fun _ ↦ rademacherSampleEntryMeasure n)
  let P : Measure RademacherSampleSpace := Measure.infinitePi P₀
  have hP_prob : IsProbabilityMeasure P :=
    show IsProbabilityMeasure
      (Measure.infinitePi (fun n ↦ Measure.pi (fun _ ↦ rademacherSampleEntryMeasure n))) from
      inferInstance
  refine ⟨RademacherSampleSpace, inferInstance, P, fun n ω ↦ rademacherSampleMatrix n ω, fun n ↦ ?_⟩
  have hsym : ∀ ω i j, rademacherSampleMatrix n ω i j = rademacherSampleMatrix n ω j i := by
    intro ω i j
    simp only [rademacherSampleMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [dite_eq_left hij, dite_eq_right (lt_asymm hij), dite_eq_left hij]
    · simp
    · rw [dite_eq_right (lt_asymm hji), dite_eq_left hji, dite_eq_left hji]
  have hdiag : ∀ ω i, rademacherSampleMatrix n ω i i = 0 := by
    intro ω i; simp [rademacherSampleMatrix]
  have hmeas_entry : ∀ i j,
      Measurable (fun ω : RademacherSampleSpace ↦ rademacherSampleMatrix n ω i j) := by
    intro i j
    simp only [rademacherSampleMatrix, Matrix.of_apply]
    split_ifs with hij hji
    · exact (measurable_pi_apply (⟨(i, j), hij⟩ : { p : Fin n × Fin n // p.1 < p.2 })).comp
        (measurable_pi_apply n)
    · exact (measurable_pi_apply (⟨(j, i), hji⟩ : { p : Fin n × Fin n // p.1 < p.2 })).comp
        (measurable_pi_apply n)
    · exact measurable_const
  have hcoord : ∀ p : { p : Fin n × Fin n // p.1 < p.2 },
      (fun ω : RademacherSampleSpace ↦ rademacherSampleMatrix n ω p.1.1 p.1.2) =
        fun ω ↦ ω n p := by
    intro ⟨⟨i, j⟩, hij⟩
    ext ω
    simp [rademacherSampleMatrix, hij]
  have hmp_n : MeasurePreserving (fun ω : RademacherSampleSpace ↦ ω n) P (P₀ n) :=
    measurePreserving_eval_infinitePi P₀ n
  have hmap_entry : ∀ p : { p : Fin n × Fin n // p.1 < p.2 },
      Measure.map (fun ω : RademacherSampleSpace ↦ rademacherSampleMatrix n ω p.1.1 p.1.2) P =
        rademacherSampleEntryMeasure n := by
    intro p
    have hmp_p : MeasurePreserving
        (fun x : { p : Fin n × Fin n // p.1 < p.2 } → ℝ ↦ x p) (P₀ n)
        (rademacherSampleEntryMeasure n) :=
      measurePreserving_eval (fun _ ↦ rademacherSampleEntryMeasure n) p
    have hcomp : (fun ω : RademacherSampleSpace ↦ rademacherSampleMatrix n ω p.1.1 p.1.2) =
        (fun x : { p : Fin n × Fin n // p.1 < p.2 } → ℝ ↦ x p) ∘
          (fun ω : RademacherSampleSpace ↦ ω n) := by
      ext ω; exact congrFun (hcoord p) ω
    rw [hcomp, ← Measure.map_map hmp_p.measurable hmp_n.measurable, hmp_n.map_eq, hmp_p.map_eq]
  have hindep : iIndepFun
      (fun (p : { p : Fin n × Fin n // p.1 < p.2 }) (ω : RademacherSampleSpace) ↦
        rademacherSampleMatrix n ω p.1.1 p.1.2) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun (p : { p : Fin n × Fin n // p.1 < p.2 }) ↦ (hmeas_entry p.1.1 p.1.2).aemeasurable)]
    have hfun : (fun (ω : RademacherSampleSpace) (p : { p : Fin n × Fin n // p.1 < p.2 }) ↦
        rademacherSampleMatrix n ω p.1.1 p.1.2) = fun ω ↦ ω n := by
      ext ω p; exact congrFun (hcoord p) ω
    rw [hfun, hmp_n.map_eq]
    simp_rw [hmap_entry]
    rfl
  refine ⟨hP_prob, hsym, hdiag, hmeas_entry, hindep, fun i j hij ↦ ?_⟩
  have hcomp2 :
      (fun ω : RademacherSampleSpace ↦
        Real.sqrt ((n - 1 : ℕ) : ℝ) * rademacherSampleMatrix n ω i j) =
      (fun y : ℝ ↦ Real.sqrt ((n - 1 : ℕ) : ℝ) * y) ∘
        (fun ω : RademacherSampleSpace ↦ rademacherSampleMatrix n ω i j) := rfl
  rw [hcomp2, ← Measure.map_map (by fun_prop) (hmeas_entry i j), hmap_entry ⟨(i, j), hij⟩,
    rademacherSampleEntryMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  have hn2 : 2 ≤ n := by omega
  have hsq : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hid : ((fun y : ℝ ↦ Real.sqrt ((n - 1 : ℕ) : ℝ) * y) ∘
      fun x : ℝ ↦ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ * x) = id := by
    ext x; simp [mul_inv_cancel_left₀ hsq]
  rw [hid, Measure.map_id]

end WignerEnsemble

/-! ### Section 2: High-Probability Events and $\widetilde{O}(n^{-1/2})$ Asymptotics -/

section HighProb

/-- A sequence of events $(E_n)_{n \in \mathbb{N}}$ holds *with high probability* if
$\mathbb{P}(E_n^c) \le C n^{-c}$ for every $c > 0$ (`prelims.tex`, Footnote 2). -/
@[expose] def WithHighProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω) : Prop :=
  ∀ c : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → P.real (E n)ᶜ ≤ C * (n : ℝ) ^ (-c)

/-- Vector $\widetilde{O}(n^{-1/2})$ closeness with high probability: there exists $C > 0$ such
that $\|x_n - y_n\|_\infty \le (\log(n + 2))^C n^{-1/2}$ with high probability. -/
@[expose] def ApproxOTildeHalf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x y : ∀ n : ℕ, Ω → Fin n → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    WithHighProb P (fun n ↦ { ω | ∀ i : Fin n,
      |x n ω i - y n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) })

/-- Scalar $\widetilde{O}(n^{-1/2})$ closeness with high probability. -/
@[expose] def ScalarApproxOTildeHalf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x y : ℕ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    WithHighProb P (fun n ↦ { ω |
      |x n ω - y n ω| ≤ (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) })

theorem WithHighProb.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E F : ℕ → Set Ω} (hE : WithHighProb P E) (hsub : ∀ n, 1 ≤ n → E n ⊆ F n) :
    WithHighProb P F := by
  intro c
  obtain ⟨C, hC, hbound⟩ := hE c
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  exact (measureReal_mono (Set.compl_subset_compl.mpr (hsub n hn)) (measure_ne_top P _)).trans
    (hbound n hn)

theorem WithHighProb.iInter_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {E : ι → ℕ → Set Ω}
    (hE : ∀ i ∈ s, WithHighProb P (E i)) :
    WithHighProb P (fun n ↦ ⋂ i ∈ s, E i n) := by
  classical
  intro c
  choose C hC hbound using fun i (hi : i ∈ s) ↦ hE i hi c
  have hsum_nn : 0 ≤ ∑ i ∈ s.attach, C i.1 i.2 :=
    Finset.sum_nonneg fun i _ ↦ (hC i.1 i.2).le
  refine ⟨1 + ∑ i ∈ s.attach, C i.1 i.2, by linarith, fun n hn ↦ ?_⟩
  have hcompl : (⋂ i ∈ s, E i n)ᶜ = ⋃ i ∈ s, (E i n)ᶜ := by simp [Set.compl_iInter]
  rw [hcompl]
  have h1 : P.real (⋃ i ∈ s, (E i n)ᶜ) ≤ ∑ i ∈ s, P.real (E i n)ᶜ := by
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le s (fun i ↦ (E i n)ᶜ))
  have h2 : ∑ i ∈ s, P.real (E i n)ᶜ ≤ (∑ i ∈ s.attach, C i.1 i.2) * (n : ℝ) ^ (-c) := by
    rw [← Finset.sum_attach s, Finset.sum_mul]
    exact Finset.sum_le_sum fun ⟨i, hi⟩ _ ↦ hbound i hi n hn
  have hpow_nn : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith

theorem WithHighProb.iInter_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ∀ n : ℕ, Fin n → Set Ω}
    (hE : ∀ c : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : Fin n),
      P.real (E n i)ᶜ ≤ C * (n : ℝ) ^ (-c)) :
    WithHighProb P (fun n ↦ ⋂ i : Fin n, E n i) := by
  intro c
  obtain ⟨C, hC, hbound⟩ := hE (c + 1)
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hcompl : (⋂ i : Fin n, E n i)ᶜ = ⋃ i : Fin n, (E n i)ᶜ := by simp [Set.compl_iInter]
  rw [hcompl]
  have h1 : P.real (⋃ i : Fin n, (E n i)ᶜ) ≤ ∑ i : Fin n, P.real (E n i)ᶜ := by
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
      (measure_iUnion_fintype_le P (fun i : Fin n ↦ (E n i)ᶜ))
  have h2 : ∑ i : Fin n, P.real (E n i)ᶜ ≤ (n : ℝ) * (C * (n : ℝ) ^ (-(c + 1))) := by
    calc ∑ i : Fin n, P.real (E n i)ᶜ
      _ ≤ ∑ _i : Fin n, C * (n : ℝ) ^ (-(c + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hbound n i
      _ = (n : ℝ) * (C * (n : ℝ) ^ (-(c + 1))) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3 : (n : ℝ) * (C * (n : ℝ) ^ (-(c + 1))) = C * (n : ℝ) ^ (-c) := by
    calc (n : ℝ) * (C * (n : ℝ) ^ (-(c + 1)))
      _ = C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1))) := by rw [Real.rpow_one]; ring
      _ = C * (n : ℝ) ^ ((1 : ℝ) + -(c + 1)) := by rw [← Real.rpow_add hn_pos]
      _ = C * (n : ℝ) ^ (-c) := by ring_nf
  exact h1.trans (h2.trans_eq h3)

/-- Any sequence of real random variables bounded by $\varepsilon_n \to 0$ with high probability
converges to $0$ almost surely by the first Borel–Cantelli lemma. -/
theorem WithHighProb.ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hwhp : WithHighProb P (fun n ↦ { ω | |X n ω| ≤ ε n })) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hwhp 2
  have hsum : ∑' n : ℕ, P { ω | ε n < |X n ω| } ≠ ⊤ := by
    have hcomp_eq : ∀ n : ℕ, { ω | ε n < |X n ω| } = ({ ω | |X n ω| ≤ ε n })ᶜ := by
      intro n; ext ω; simp
    have hle : ∀ n : ℕ, P { ω | ε n < |X n ω| } ≤
        ENNReal.ofReal (if n = 0 then (1 : ℝ) else C * (1 / ((n : ℝ) ^ 2))) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [prob_le_one]
      · rw [ite_eq_right hn, hcomp_eq]
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hb := hbound n hn1
        have hrew : (n : ℝ) ^ (-(2 : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, one_div]
        rw [hrew] at hb
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal hb
    have hsumm_real : Summable (fun n : ℕ ↦
        if n = 0 then (1 : ℝ) else C * (1 / ((n : ℝ) ^ 2))) := by
      rw [← summable_nat_add_iff 1]
      have hp2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
        Real.summable_one_div_nat_pow (p := 2) |>.mpr one_lt_two
      have hs : Summable (fun n : ℕ ↦ C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))) :=
        ((summable_nat_add_iff 1).mpr hp2).mul_left C
      refine hs.congr fun n ↦ ?_
      simp
    have htsum_eq :
        ∑' n : ℕ, ENNReal.ofReal (if n = 0 then (1 : ℝ) else C * (1 / ((n : ℝ) ^ 2))) =
          ENNReal.ofReal (∑' n : ℕ, if n = 0 then (1 : ℝ) else C * (1 / ((n : ℝ) ^ 2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hsumm_real).symm
    exact ((tsum_le_tsum hle).trans_eq htsum_eq |>.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| ≤ ε n := by
    have hbc := measure_limsup_atTop_eq_zero hsum
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    intro k
    by_contra hnot
    push Not at hnot
    exact hω (eventually_atTop.mpr ⟨k, fun n hn ↦ hnot n hn⟩)
  filter_upwards [hae] with ω hω
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero_norm' ?_ hε_lim
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_apply, Real.norm_of_nonneg (abs_nonneg _)]
  exact hn

/-- For every $n \ge 1$, $1 < \log(n + 2)$ and $2 \le (\log(n + 2))^8$. -/
theorem two_le_log_add_two_pow_eight {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (Real.log ((n : ℝ) + 2)) ^ 8 := by
  have he12 : Real.exp 12 < ((n : ℝ) + 2) ^ 11 := by
    have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have he12_le : Real.exp 12 < (2.72 : ℝ) ^ 12 := by
      have : Real.exp 12 = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have h3_11 : (2.72 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
    exact he12_le.trans (h3_11.trans_le (pow_le_pow_left₀ (by norm_num) h3 11))
  have hlog : (12 / 11 : ℝ) < Real.log ((n : ℝ) + 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt := Real.log_lt_log (Real.exp_pos 12) he12
    rw [Real.log_exp, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hpow : (12 / 11 : ℝ) ^ 8 < (Real.log ((n : ℝ) + 2)) ^ 8 :=
    pow_lt_pow_left₀ hlog (by norm_num) (by norm_num)
  linarith [show (2 : ℝ) ≤ (12 / 11 : ℝ) ^ 8 by norm_num]

theorem ApproxOTildeHalf.refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ∀ n : ℕ, Ω → Fin n → ℝ) : ApproxOTildeHalf P x x := by
  refine ⟨1, zero_lt_one, fun c ↦ ⟨1, zero_lt_one, fun n hn ↦ ?_⟩⟩
  have huniv : { ω | ∀ i : Fin n,
      |x n ω i - x n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) } =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_univ, iff_true]
    intro _
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    positivity
  dsimp only
  rw [huniv, Set.compl_univ, measureReal_empty]
  positivity

theorem ApproxOTildeHalf.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x y : ∀ n : ℕ, Ω → Fin n → ℝ} (h : ApproxOTildeHalf P x y) :
    ApproxOTildeHalf P y x := by
  obtain ⟨C, hC, hwhp⟩ := h
  refine ⟨C, hC, fun c ↦ ?_⟩
  obtain ⟨K, hK, hbound⟩ := hwhp c
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have heq : { ω | ∀ i : Fin n,
      |y n ω i - x n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) } =
      { ω | ∀ i : Fin n,
      |x n ω i - y n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) } := by
    ext ω; simp only [Set.mem_ofPred_eq, abs_sub_comm]
  dsimp only
  rw [heq]
  exact hbound n hn

theorem ApproxOTildeHalf.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Ω → Fin n → ℝ}
    (h₁ : ApproxOTildeHalf P x₁ y₁) (h₂ : ApproxOTildeHalf P x₂ y₂) :
    ApproxOTildeHalf P (fun n ω i ↦ x₁ n ω i + x₂ n ω i) (fun n ω i ↦ y₁ n ω i + y₂ n ω i) := by
  obtain ⟨C₁, hC₁, hwhp₁⟩ := h₁
  obtain ⟨C₂, hC₂, hwhp₂⟩ := h₂
  let C : ℝ := max C₁ C₂ + 8
  refine ⟨C, by positivity, ?_⟩
  have hinter := WithHighProb.iInter_finset (Finset.univ : Finset (Fin 2)) (E := fun j ↦
    if j = 0 then
      fun n ↦ { ω | ∀ i : Fin n,
        |x₁ n ω i - y₁ n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) }
    else
      fun n ↦ { ω | ∀ i : Fin n,
        |x₂ n ω i - y₂ n ω i| ≤ (Real.log ((n : ℝ) + 2)) ^ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) })
    (by
      intro j _
      fin_cases j
      · simpa using hwhp₁
      · simpa using hwhp₂)
  refine hinter.mono fun n hn ω hω i ↦ ?_
  have hω0 := Set.mem_iInter₂.mp hω 0 (Finset.mem_univ 0)
  have hω1 := Set.mem_iInter₂.mp hω 1 (Finset.mem_univ 1)
  simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] at hω0
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hω1
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h8 := two_le_log_add_two_pow_eight hn
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have : (Real.log ((n : ℝ) + 2)) ^ 8 < 1 := pow_lt_one₀ hnn hlt (by norm_num)
    linarith
  have hpow1 : (Real.log ((n : ℝ) + 2)) ^ C₁ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hpow2 : (Real.log ((n : ℝ) + 2)) ^ C₂ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have h8 : 2 ≤ (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ) := by
    simpa [Real.rpow_natCast] using two_le_log_add_two_pow_eight hn
  have hsplit : (Real.log ((n : ℝ) + 2)) ^ C =
      (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ) :=
    Real.rpow_add (by positivity) _ _
  have hnpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmax_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) := Real.rpow_nonneg (by positivity) _
  have htri : |(x₁ n ω i + x₂ n ω i) - (y₁ n ω i + y₂ n ω i)| ≤
      |x₁ n ω i - y₁ n ω i| + |x₂ n ω i - y₂ n ω i| := by
    rw [show (x₁ n ω i + x₂ n ω i) - (y₁ n ω i + y₂ n ω i) =
      (x₁ n ω i - y₁ n ω i) + (x₂ n ω i - y₂ n ω i) by ring]
    exact abs_add_le _ _
  calc |(x₁ n ω i + x₂ n ω i) - (y₁ n ω i + y₂ n ω i)|
    _ ≤ |x₁ n ω i - y₁ n ω i| + |x₂ n ω i - y₂ n ω i| := htri
    _ ≤ (Real.log ((n : ℝ) + 2)) ^ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (Real.log ((n : ℝ) + 2)) ^ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add (hω0 i) (hω1 i)
    _ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow1 hnpow_nn)
          (mul_le_mul_of_nonneg_right hpow2 hnpow_nn)
    _ = ((Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ ((Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hmax_nn) hnpow_nn
    _ = (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hsplit]

theorem ApproxOTildeHalf.trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x y z : ∀ n : ℕ, Ω → Fin n → ℝ}
    (hxy : ApproxOTildeHalf P x y) (hyz : ApproxOTildeHalf P y z) :
    ApproxOTildeHalf P x z := by
  have h := hxy.add hyz
  obtain ⟨C, hC, hwhp⟩ := h
  refine ⟨C, hC, hwhp.mono fun n _ ω hω i ↦ ?_⟩
  have h1 := hω i
  have hrew : x n ω i - z n ω i = (x n ω i + y n ω i) - (y n ω i + z n ω i) := by ring
  rw [hrew]
  exact h1

theorem ApproxOTildeHalf.sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    {x y : ι → ∀ n : ℕ, Ω → Fin n → ℝ}
    (h : ∀ j ∈ s, ApproxOTildeHalf P (x j) (y j)) :
    ApproxOTildeHalf P (fun n ω i ↦ ∑ j ∈ s, x j n ω i)
      (fun n ω i ↦ ∑ j ∈ s, y j n ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ApproxOTildeHalf.refl P (fun _ _ _ ↦ 0)
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hadd := ha'.add hs'
    obtain ⟨C, hC, hwhp⟩ := hadd
    refine ⟨C, hC, hwhp.mono fun n _ ω hω i ↦ ?_⟩
    simpa [Finset.sum_insert ha] using hω i

theorem ScalarApproxOTildeHalf.refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) : ScalarApproxOTildeHalf P x x := by
  refine ⟨1, zero_lt_one, fun c ↦ ⟨1, zero_lt_one, fun n hn ↦ ?_⟩⟩
  have huniv : { ω | |x n ω - x n ω| ≤
      (Real.log ((n : ℝ) + 2)) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) } = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_univ, iff_true]
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    positivity
  dsimp only
  rw [huniv, Set.compl_univ, measureReal_empty]
  positivity

theorem ScalarApproxOTildeHalf.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x y : ℕ → Ω → ℝ} (h : ScalarApproxOTildeHalf P x y) :
    ScalarApproxOTildeHalf P y x := by
  obtain ⟨C, hC, hwhp⟩ := h
  refine ⟨C, hC, fun c ↦ ?_⟩
  obtain ⟨K, hK, hbound⟩ := hwhp c
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have heq : { ω | |y n ω - x n ω| ≤
      (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) } =
      { ω | |x n ω - y n ω| ≤
      (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) } := by
    ext ω; simp only [Set.mem_ofPred_eq, abs_sub_comm]
  dsimp only
  rw [heq]
  exact hbound n hn

theorem ScalarApproxOTildeHalf.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x₁ y₁ x₂ y₂ : ℕ → Ω → ℝ}
    (h₁ : ScalarApproxOTildeHalf P x₁ y₁) (h₂ : ScalarApproxOTildeHalf P x₂ y₂) :
    ScalarApproxOTildeHalf P (fun n ω ↦ x₁ n ω + x₂ n ω) (fun n ω ↦ y₁ n ω + y₂ n ω) := by
  obtain ⟨C₁, hC₁, hwhp₁⟩ := h₁
  obtain ⟨C₂, hC₂, hwhp₂⟩ := h₂
  let C : ℝ := max C₁ C₂ + 8
  refine ⟨C, by positivity, ?_⟩
  have hinter := WithHighProb.iInter_finset (Finset.univ : Finset (Fin 2)) (E := fun j ↦
    if j = 0 then
      fun n ↦ { ω | |x₁ n ω - y₁ n ω| ≤
        (Real.log ((n : ℝ) + 2)) ^ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) }
    else
      fun n ↦ { ω | |x₂ n ω - y₂ n ω| ≤
        (Real.log ((n : ℝ) + 2)) ^ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) })
    (by
      intro j _
      fin_cases j
      · simpa using hwhp₁
      · simpa using hwhp₂)
  refine hinter.mono fun n hn ω hω ↦ ?_
  have hω0 := Set.mem_iInter₂.mp hω 0 (Finset.mem_univ 0)
  have hω1 := Set.mem_iInter₂.mp hω 1 (Finset.mem_univ 1)
  simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] at hω0
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hω1
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h8 := two_le_log_add_two_pow_eight hn
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have : (Real.log ((n : ℝ) + 2)) ^ 8 < 1 := pow_lt_one₀ hnn hlt (by norm_num)
    linarith
  have hpow1 : (Real.log ((n : ℝ) + 2)) ^ C₁ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hpow2 : (Real.log ((n : ℝ) + 2)) ^ C₂ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have h8 : 2 ≤ (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ) := by
    simpa [Real.rpow_natCast] using two_le_log_add_two_pow_eight hn
  have hsplit : (Real.log ((n : ℝ) + 2)) ^ C =
      (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ) :=
    Real.rpow_add (by positivity) _ _
  have hnpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmax_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) := Real.rpow_nonneg (by positivity) _
  have htri : |(x₁ n ω + x₂ n ω) - (y₁ n ω + y₂ n ω)| ≤
      |x₁ n ω - y₁ n ω| + |x₂ n ω - y₂ n ω| := by
    rw [show (x₁ n ω + x₂ n ω) - (y₁ n ω + y₂ n ω) =
      (x₁ n ω - y₁ n ω) + (x₂ n ω - y₂ n ω) by ring]
    exact abs_add_le _ _
  calc |(x₁ n ω + x₂ n ω) - (y₁ n ω + y₂ n ω)|
    _ ≤ |x₁ n ω - y₁ n ω| + |x₂ n ω - y₂ n ω| := htri
    _ ≤ (Real.log ((n : ℝ) + 2)) ^ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (Real.log ((n : ℝ) + 2)) ^ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add hω0 hω1
    _ ≤ (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow1 hnpow_nn)
          (mul_le_mul_of_nonneg_right hpow2 hnpow_nn)
    _ = ((Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ ((Real.log ((n : ℝ) + 2)) ^ (max C₁ C₂) * (Real.log ((n : ℝ) + 2)) ^ (8 : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hmax_nn) hnpow_nn
    _ = (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hsplit]

theorem ScalarApproxOTildeHalf.trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x y z : ℕ → Ω → ℝ}
    (hxy : ScalarApproxOTildeHalf P x y) (hyz : ScalarApproxOTildeHalf P y z) :
    ScalarApproxOTildeHalf P x z := by
  obtain ⟨C, hC, hwhp⟩ := hxy.add hyz
  refine ⟨C, hC, hwhp.mono fun n _ ω hω ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hrew : x n ω - z n ω = (x n ω + y n ω) - (y n ω + z n ω) := by ring
  rw [hrew]
  exact hω

theorem ScalarApproxOTildeHalf.sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    {x y : ι → ℕ → Ω → ℝ}
    (h : ∀ j ∈ s, ScalarApproxOTildeHalf P (x j) (y j)) :
    ScalarApproxOTildeHalf P (fun n ω ↦ ∑ j ∈ s, x j n ω)
      (fun n ω ↦ ∑ j ∈ s, y j n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ScalarApproxOTildeHalf.refl P (fun _ _ ↦ 0)
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    obtain ⟨C, hC, hwhp⟩ := ha'.add hs'
    refine ⟨C, hC, hwhp.mono fun n _ ω hω ↦ ?_⟩
    simpa [Finset.sum_insert ha] using hω

end HighProb

/-! ### Section 3: Asymptotic Independence (`def:asymptotic-indpt`) -/

section AsymptoticIndependence

/-- **Asymptotic independence** (`results-statement.tex`, Definition `def:asymptotic-indpt`):
a family of real-valued random variables $(X_{n, i})_{n \in \mathbb{N}, i \in \mathcal{I}_n}$ is
asymptotically independent if for every fixed $q \in \mathbb{N}$, there exists
$\varepsilon(q, n) \to 0$ as $n \to \infty$ such that for every finitely supported exponent
multi-index $k : \mathcal{I}_n \to_0 \mathbb{N}$ with $\sum_i k_i = q$,
$|\mathbb{E}[\prod_i X_{n, i}^{k_i}] - \prod_i \mathbb{E}[X_{n, i}^{k_i}]| \le \varepsilon(q, n)$.
-/
@[expose] def AsymptoticallyIndependent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ι : ℕ → Type*) (X : ∀ n : ℕ, ι n → Ω → ℝ) : Prop :=
  ∀ q : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (n : ℕ) (k : ι n →₀ ℕ), k.sum (fun _ m ↦ m) = q →
      |∫ ω, (k.prod fun i m ↦ X n i ω ^ m) ∂P -
        k.prod (fun i m ↦ ∫ ω, X n i ω ^ m ∂P)| ≤ ε n

/-- **Asymptotic independence of trajectories** (`results-statement.tex:311-317`):
extension of asymptotic independence to $\mathbb{R}^{t + 1}$-valued random variables
$(X_{n, i})_{n \in \mathbb{N}, i \in \mathcal{I}_n}$. -/
@[expose] def AsymptoticallyIndependentTraj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : ℕ) (ι : ℕ → Type*) (X : ∀ n : ℕ, ι n → Ω → Fin (t + 1) → ℝ) : Prop :=
  ∀ q : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (n : ℕ) (k : ι n × Fin (t + 1) →₀ ℕ), k.sum (fun _ m ↦ m) = q →
      let := Classical.decEq (ι n)
      |∫ ω, (k.prod fun p m ↦ X n p.1 ω p.2 ^ m) ∂P -
        ∏ i ∈ k.support.image Prod.fst,
          ∫ ω, (∏ j : Fin (t + 1), X n i ω j ^ k (i, j)) ∂P| ≤ ε n

end AsymptoticIndependence

end Papers.arxiv_2404_07881
