module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Analysis.Asymptotics.RegularlyVaryingSeq
public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Core Definitions for the Renewal Covering of the Natural Numbers

Core definitions, sequence interpolations, process specification, and Conjecture 1 for
Alberto M. Campos, *"First order of the renewal covering of the natural numbers"*
(`arXiv:2405.05793v1`), built on canonical `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory.shiftedGeometricMeasure`, `Asymptotics.IsRegularlyVaryingSeq`, and
`MeasureTheory.TendstoInDistribution`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Sequence Ceiling Interpolation and Slowly Varying Sequences -/

/-- Ceiling interpolation of a real sequence $\gamma : \mathbb{N} \to \mathbb{R}$ to the real line,
defined by $\gamma(x) = \gamma_{\lceil x \rceil}$ (with $\lceil x \rceil = 0$ for $x \le 0$). -/
noncomputable def seqCeil (γ : ℕ → ℝ) (x : ℝ) : ℝ := γ ⌈x⌉₊

/-- Definitional unfolding of `seqCeil γ`. -/
theorem seqCeil_def (γ : ℕ → ℝ) : seqCeil γ = fun x ↦ γ ⌈x⌉₊ := by rfl

/-- Pointwise evaluation of `seqCeil γ`. -/
@[simp, grind =]
theorem seqCeil_apply (γ : ℕ → ℝ) (x : ℝ) : seqCeil γ x = γ ⌈x⌉₊ := by rfl

/-- Evaluating `seqCeil γ` at a natural number cast recovers $\gamma_n$. -/
theorem seqCeil_natCast (γ : ℕ → ℝ) (n : ℕ) : seqCeil γ (n : ℝ) = γ n := by
  simp [seqCeil_apply]

/-- Canonical carrier for slowly varying sequences $\gamma : \mathbb{N} \to \mathbb{R}$
($\mathrm{SV}_0$), defined via `Asymptotics.IsRegularlyVaryingSeq γ 0` from
`PaperLib.Analysis.Asymptotics.RegularlyVaryingSeq`. -/
public abbrev IsSlowlyVaryingSeq (γ : ℕ → ℝ) : Prop :=
  Asymptotics.IsRegularlyVaryingSeq γ 0

/-! ### 2. Deterministic and Random Geometric Parameters -/

/-- The single-step retention probability `1 - 1 / a` clamped to `unitInterval`. For every
`a ≥ 1`, its real coercion equals `1 - 1 / (a : ℝ)`. -/
noncomputable def oneSubInvUnit (a : ℕ) : unitInterval :=
  ⟨max 0 (1 - 1 / (a : ℝ)), le_max_left _ _, max_le zero_le_one (by
    rw [sub_le_self_iff]
    positivity)⟩

/-- Definitional unfolding of `oneSubInvUnit`. -/
theorem oneSubInvUnit_def (a : ℕ) :
    (oneSubInvUnit a : ℝ) = max 0 (1 - 1 / (a : ℝ)) := by rfl

/-- Real coercion of `oneSubInvUnit a` for `a ≥ 1`. -/
@[simp]
theorem oneSubInvUnit_coe_of_pos {a : ℕ} (ha : 1 ≤ a) :
    (oneSubInvUnit a : ℝ) = 1 - 1 / (a : ℝ) := by
  rw [oneSubInvUnit_def, max_eq_right]
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  rw [sub_nonneg, div_le_one ha0]
  exact ha1

/-- Deterministic finite prefix parameter $\prod_{k=1}^n (1 - 1/a_k)$ in `unitInterval`. -/
noncomputable def lamPrefix (n : ℕ) (a : ℕ → ℕ) : unitInterval :=
  ∏ k ∈ Finset.Icc 1 n, oneSubInvUnit (a k)

/-- Definitional unfolding of `lamPrefix`. -/
theorem lamPrefix_def (n : ℕ) (a : ℕ → ℕ) :
    lamPrefix n a = ∏ k ∈ Finset.Icc 1 n, oneSubInvUnit (a k) := by rfl

/-- Base case `n = 0` of `lamPrefix`. -/
@[simp]
theorem lamPrefix_zero (a : ℕ → ℕ) : lamPrefix 0 a = 1 := by
  simp [lamPrefix_def]

/-- Inductive step of `lamPrefix`. -/
@[simp]
theorem lamPrefix_succ (n : ℕ) (a : ℕ → ℕ) :
    lamPrefix (n + 1) a = lamPrefix n a * oneSubInvUnit (a (n + 1)) := by
  simp [lamPrefix_def, Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]

/-- The random step parameter $\lambda_n(\omega) = \prod_{k=1}^n (1 - 1 / P_k(\omega))$ as an
element of `unitInterval`. -/
noncomputable def lam {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : unitInterval :=
  lamPrefix n (fun k ↦ P k ω)

/-- Definitional unfolding of `lam`. -/
theorem lam_def {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lam P n ω = lamPrefix n (fun k ↦ P k ω) := by rfl

/-- Base case `n = 0` of `lam`. -/
@[simp]
theorem lam_zero {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) : lam P 0 ω = 1 :=
  lamPrefix_zero _

/-- Inductive step of `lam`. -/
@[simp]
theorem lam_succ {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lam P (n + 1) ω = lam P n ω * oneSubInvUnit (P (n + 1) ω) :=
  lamPrefix_succ n _

/-- Real-valued version of $\lambda_n(\omega)$. -/
noncomputable def lamReal {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (lam P n ω : ℝ)

/-- Definitional unfolding of `lamReal`. -/
theorem lamReal_def {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lamReal P n ω = (lam P n ω : ℝ) := by rfl

/-- Base case `n = 0` of `lamReal`. -/
@[simp]
theorem lamReal_zero {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) : lamReal P 0 ω = 1 := by
  simp [lamReal_def]

/-- Inductive step of `lamReal`. -/
@[simp]
theorem lamReal_succ {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lamReal P (n + 1) ω = lamReal P n ω * (oneSubInvUnit (P (n + 1) ω) : ℝ) := by
  simp [lamReal_def, lam_succ]

/-- Ceiling interpolation $\lambda(x, \omega) = \lambda_{\lceil x \rceil}(\omega)$ used in the
slowly varying tightness analysis. -/
noncomputable def lamCeil {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  seqCeil (fun n ↦ lamReal P n ω) x

/-- Definitional unfolding of `lamCeil`. -/
theorem lamCeil_def {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) (x : ℝ) :
    lamCeil P ω x = seqCeil (fun n ↦ lamReal P n ω) x := by rfl

/-- Evaluation of `lamCeil` at natural numbers. -/
@[simp]
theorem lamCeil_natCast {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) (n : ℕ) :
    lamCeil P ω (n : ℝ) = lamReal P n ω := by
  rw [lamCeil_def, seqCeil_natCast]

/-! ### 3. Renewal Covering Process Specification and Canonical Path Space -/

/-- A sequence of $\mathbb{N}$-valued random variables $(P_n)_{n \ge 1}$ on `(Ω, μ)` is a
**renewal covering of the natural numbers** (`\label{eq:DefiniçãoPn}`–`\label{eq:Definiçãolambdan}`)
if `μ` is a probability measure, each `P_n` ($n \ge 1$) is measurable, `P_1 = 2` almost surely, and
for every $n \ge 1$ and finite history $(a_1, \dots, a_n)$, conditioned on
`(P_1, …, P_n) = (a_1, …, a_n)`, the step increment `P_{n+1} - P_n` is distributed as
`shiftedGeometricMeasure (lamPrefix n a)`. -/
structure IsRenewalCoveringProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Ω → ℕ) (μ : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable : ∀ n : ℕ, 1 ≤ n → Measurable (P n)
  first_ae : ∀ᵐ ω ∂μ, P 1 ω = 2
  cond_step : ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℕ → ℕ) (j : ℕ),
    μ {ω | (∀ k ∈ Finset.Icc 1 n, P k ω = a k) ∧ P (n + 1) ω - P n ω = j} =
      μ {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = a k} * shiftedGeometricMeasure (lamPrefix n a) {j}

/-- Definitional equivalence for `IsRenewalCoveringProcess`. -/
theorem isRenewalCoveringProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} :
    IsRenewalCoveringProcess P μ ↔
      IsProbabilityMeasure μ ∧ (∀ n : ℕ, 1 ≤ n → Measurable (P n)) ∧
        (∀ᵐ ω ∂μ, P 1 ω = 2) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℕ → ℕ) (j : ℕ),
          μ {ω | (∀ k ∈ Finset.Icc 1 n, P k ω = a k) ∧ P (n + 1) ω - P n ω = j} =
            μ {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = a k} *
              shiftedGeometricMeasure (lamPrefix n a) {j} :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Canonical path space $\Omega = \{(q_n)_{n \ge 0} : q_n \in \mathbb{N},\, q_n > q_{n-1}\}$ of
strictly increasing natural-number sequences (`main.tex`, line 107), equipped with the subspace
cylinder `MeasurableSpace`. -/
public abbrev IncreasingNatSeq : Type := {q : ℕ → ℕ // StrictMono q}

/-- Restriction of the first `n` generator values `(P 1 ω, …, P n ω)` to `Fin n → ℕ`. -/
def prefixVec {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Fin n → ℕ :=
  fun i ↦ P (i.1 + 1) ω

/-- Pointwise evaluation of `prefixVec`. -/
@[simp]
theorem prefixVec_apply {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (i : Fin n) :
    prefixVec P n ω i = P (i.1 + 1) ω := by rfl

/-- Canonical extension of a `Fin n → ℕ` vector to a `ℕ → ℕ` sequence indexed on `[1, n]`. -/
def extendPrefix {n : ℕ} (v : Fin n → ℕ) (k : ℕ) : ℕ :=
  if _ : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0

/-- Pointwise evaluation of `extendPrefix` inside `[1, n]`. -/
@[simp]
theorem extendPrefix_apply {n : ℕ} (v : Fin n → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    extendPrefix v k = v ⟨k - 1, by omega⟩ := by
  simp [extendPrefix, hk1, hkn]

/-! ### 4. Conjecture 1 (Second-Order Fluctuations) -/

/-- Distributional convergence condition for the second-order fluctuations of a process `P` on a
probability space `(Ω, μ)`: `(P_n - n \ln n - n \ln(\ln n)) / n` converges in distribution to a
real-valued random variable `Z`. -/
def SecondOrderFluctuationConverges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
    (Z : Ω' → ℝ),
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        ((P n ω : ℝ) - (n : ℝ) * Real.log n - (n : ℝ) * Real.log (Real.log n)) / (n : ℝ))
      atTop Z (fun _ ↦ μ) ν

/-- Definitional unfolding of `SecondOrderFluctuationConverges`. -/
theorem secondOrderFluctuationConverges_def {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    SecondOrderFluctuationConverges P μ =
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
        (Z : Ω' → ℝ),
        MeasureTheory.TendstoInDistribution
          (fun (n : ℕ) (ω : Ω) ↦
            ((P n ω : ℝ) - (n : ℝ) * Real.log n - (n : ℝ) * Real.log (Real.log n)) / (n : ℝ))
          atTop Z (fun _ ↦ μ) ν) := by rfl

/-- **Conjecture 1** (`\label{Conj:1}`, `main.tex`, lines 144–149) for a process `(P, μ)`. -/
def secondOrderFluctuationConjecture {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Ω → ℕ) (μ : Measure Ω) : Prop :=
  ∀ hP : IsRenewalCoveringProcess P μ,
    @SecondOrderFluctuationConverges Ω _ P μ hP.isProbabilityMeasure

/-- Global closed statement of **Conjecture 1** (`\label{Conj:1}`, `main.tex`, lines 144–149)
quantified over all renewal covering processes `(Ω, μ, P)`. -/
def SecondOrderFluctuationConjectureStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : ℕ → Ω → ℕ) (μ : Measure Ω)
    (hP : IsRenewalCoveringProcess P μ),
    @SecondOrderFluctuationConverges Ω _ P μ hP.isProbabilityMeasure

end Papers.arxiv_2405_05793
