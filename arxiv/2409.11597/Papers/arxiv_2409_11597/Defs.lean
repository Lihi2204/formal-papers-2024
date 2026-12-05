module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Logic.Function.DependsOn
public import PaperLib.Combinatorics.BooleanFunction.SoftJunta

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for arXiv:2409.11597

Core mathematical definitions and basic API lemmas for Guy Blanc, Alexandre Hayderi, Caleb Koch,
and Li-Yang Tan, *"The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
Theorem"* (`arXiv:2409.11597`).

## Main definitions

* Sign and majority conventions: `signReal`, `majFun` (aligned with `Cslib.strictMajority`).
* Smoothness, density, and agreement: `IsKappaSmooth`, `HasDensity`, `expectSign`, `agreement`,
  `advantage`, `dist`.
* Juntas and lifting: `IsJunta`, `juntaComplexity`, `juntaComplexityOn`, `softJuntaComplexity`,
  `liftedFun`, `liftedClass`, `inducedDist`.
* Sub-Gaussian and sub-exponential random variables: `IsSubGaussian`, `IsSubExponential`.
* Learning, boosting, and the weak learner of Figure 1: `LearnCorrect`, `WeakLearnCorrect`,
  `SmoothWeakLearnCorrect`, `trainEst`, `sumEst`, `thresholdHyp`, `weakLearnerHyp`.

## Main results

* `isKappaSmooth_iff_hasDensity`: a distribution has density `c` iff it is `1 / c`-smooth.
* `signReal_sum_signVal_eq_strictMajority`: the paper's `sign(∑ x_i)` matches `Cslib.strictMajority`
  for every `k` (both even and odd).
* `agreement_eq_half_mul_one_add_advantage`, `dist_eq_half_mul_one_sub_advantage`: standard
  relations between agreement, disagreement distance, and `±1`-advantage.
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability PaperLib.BooleanFunction
open scoped BigOperators ENNReal NNReal

/-! ### Sign, majority, and Boolean function conventions -/

/-- The paper's sign function (`Preliminaries.tex`): `1` if `t ≥ 0`, `-1` otherwise. -/
@[expose] noncomputable def signReal (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Piecewise formula for `signReal`. -/
theorem signReal_eq_ite (t : ℝ) : signReal t = if 0 ≤ t then 1 else -1 := rfl

/-- `signReal t` takes values in `{-1, 1}` and satisfies `|signReal t| = 1`. -/
theorem abs_signReal (t : ℝ) : |signReal t| = 1 := by
  unfold signReal
  split_ifs <;> norm_num

/-- `signReal t * t = |t|` for every real `t`. -/
theorem signReal_mul_self (t : ℝ) : signReal t * t = |t| := by
  unfold signReal
  split_ifs with ht
  · rw [one_mul, abs_of_nonneg ht]
  · rw [neg_one_mul, abs_of_neg (not_le.mp ht)]

/-- `signReal t` agrees with `signVal (decide (t < 0))`. -/
theorem signReal_eq_signVal_decide (t : ℝ) : signReal t = signVal (decide (t < 0)) := by
  unfold signReal
  by_cases ht : t < 0
  · simp [ht, not_le.mpr ht, signVal]
  · simp [ht, not_lt.mp ht, signVal]

/-- The paper's majority function on `k` bits:
`signReal (∑ i, signVal (x i)) = signVal (majFun k x)`.
Using `Cslib.strictMajority k` (`weight x > k / 2`) matches `sign(∑ x_i)` for every `k : ℕ`,
both even and odd. -/
abbrev majFun (k : ℕ) : BooleanFunction k :=
  Cslib.strictMajority k

/-- `majFun` coincides with `Cslib.strictMajority`. -/
theorem majFun_eq_strictMajority (k : ℕ) : majFun k = Cslib.strictMajority k := rfl

/-- `signReal (∑ i, signVal (x i))` equals `signVal (majFun k x)` for all `k` and `x`. -/
theorem signReal_sum_signVal_eq_majFun (k : ℕ) (x : BitString k) :
    signReal (∑ i : Fin k, signVal (x i)) = signVal (majFun k x) := by
  rw [signReal_eq_signVal_decide]
  congr 1
  rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, majFun, strictMajority,
    threshold_apply]
  have hw : (k : ℝ) - 2 * (weight x : ℝ) < 0 ↔ k / 2 < weight x := by
    constructor
    · intro h
      have h' : k < 2 * weight x := by
        exact_mod_cast (show (k : ℝ) < 2 * (weight x : ℝ) by linarith)
      omega
    · intro h
      have h' : k < 2 * weight x := by omega
      have h'' : (k : ℝ) < 2 * (weight x : ℝ) := by exact_mod_cast h'
      linarith
  simp [hw]

/-- `signVal (majFun k x) * (∑ i, signVal (x i)) = |∑ i, signVal (x i)|` for every `k` and `x`. -/
theorem signVal_majFun_mul_sum_signVal (k : ℕ) (x : BitString k) :
    signVal (majFun k x) * (∑ i : Fin k, signVal (x i)) = |∑ i : Fin k, signVal (x i)| := by
  rw [← signReal_sum_signVal_eq_majFun, signReal_mul_self]

/-! ### Smoothness, density, agreement, distance, and advantage -/

/-- A probability distribution `D` over a finite domain `α` is **`κ`-smooth** (`Preliminaries.tex`)
if `D(x) ≤ κ / |α|` for all `x ∈ α`. -/
@[expose] def IsKappaSmooth {α : Type*} [Fintype α] (κ : ℝ) (D : PMF α) : Prop :=
  ∀ x : α, (D x).toReal ≤ κ / Fintype.card α

/-- A probability distribution `H` over a finite domain `α` has **density `c`**
(`def:distribution-density`) if `H(x) ≤ 1 / (c * |α|)` for all `x ∈ α` (with `0 < c`). -/
@[expose] def HasDensity {α : Type*} [Fintype α] (c : ℝ) (H : PMF α) : Prop :=
  0 < c ∧ ∀ x : α, (H x).toReal ≤ 1 / (c * Fintype.card α)

/-- A distribution has density `c` (`0 < c`) iff it is `(1 / c)`-smooth. -/
theorem hasDensity_iff_isKappaSmooth {α : Type*} [Fintype α] {c : ℝ} (hc : 0 < c) (H : PMF α) :
    HasDensity c H ↔ IsKappaSmooth (1 / c) H := by
  unfold HasDensity IsKappaSmooth
  have heq : 1 / (c * Fintype.card α) = (1 / c) / Fintype.card α := by
    rw [div_div]
  simp only [heq, hc, true_and]

/-- Expectation of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (D x).toReal * f x

/-- Sum formula for `pmfExpect`. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ) :
    pmfExpect D f = ∑ x : α, (D x).toReal * f x := rfl

/-- Probability of a predicate under a finite `PMF`. -/
@[expose] noncomputable def pmfProb {α : Type*} [Fintype α] (D : PMF α) (p : α → Prop)
    [DecidablePred p] : ℝ :=
  ∑ x : α, (D x).toReal * (if p x then 1 else 0)

/-- Sum formula for `pmfProb`. -/
theorem pmfProb_eq_sum {α : Type*} [Fintype α] (D : PMF α) (p : α → Prop) [DecidablePred p] :
    pmfProb D p = ∑ x : α, (D x).toReal * (if p x then 1 else 0) := rfl

/-- The **advantage** (`Preliminaries.tex`) of hypothesis `h` with respect to `f` under `D`:
`𝔼_{x ~ D}[signVal (h x) * signVal (f x)]`. -/
@[expose] noncomputable def advantage {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) : ℝ :=
  pmfExpect D (fun x => signVal (h x) * signVal (f x))

/-- Expectation formula for `advantage`. -/
theorem advantage_eq_pmfExpect {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) :
    advantage D f h = pmfExpect D (fun x => signVal (h x) * signVal (f x)) := rfl

/-- Agreement probability `Pr_{x ~ D}[h x = f x]`. -/
@[expose] noncomputable def agreement {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) : ℝ :=
  pmfProb D (fun x => h x = f x)

/-- Probability formula for `agreement`. -/
theorem agreement_eq_pmfProb {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) :
    agreement D f h = pmfProb D (fun x => h x = f x) := rfl

/-- Disagreement distance `Pr_{x ~ D}[h x ≠ f x]`. -/
@[expose] noncomputable def distPMF {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) : ℝ :=
  pmfProb D (fun x => h x ≠ f x)

/-- Probability formula for `distPMF`. -/
theorem distPMF_eq_pmfProb {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) :
    distPMF D f h = pmfProb D (fun x => h x ≠ f x) := rfl

/-- Uniform disagreement distance `dist(f, h) = Pr_{x ~ Unif}[f x ≠ h x]`. -/
@[expose] noncomputable def unifDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) : ℝ :=
  (hammingDist f h : ℝ) / 2 ^ Fintype.card ι

/-- Hamming-distance formula for `unifDist`. -/
theorem unifDist_eq_hammingDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) :
    unifDist f h = (hammingDist f h : ℝ) / 2 ^ Fintype.card ι := rfl

/-- Uniform agreement probability `Pr_{x ~ Unif}[f x = h x]`. -/
@[expose] noncomputable def unifAgree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) : ℝ :=
  1 - unifDist f h

/-- Complement formula for `unifAgree`. -/
theorem unifAgree_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) :
    unifAgree f h = 1 - unifDist f h := rfl

/-- `agreement D f h + distPMF D f h = 1`. -/
theorem agreement_add_distPMF {α : Type*} [Fintype α] (D : PMF α) (f h : α → Bool) :
    agreement D f h + distPMF D f h = 1 := by
  unfold agreement distPMF pmfProb
  rw [← Finset.sum_add_distrib]
  have hpt (x : α) :
      (D x).toReal * (if h x = f x then (1 : ℝ) else 0) +
        (D x).toReal * (if h x ≠ f x then 1 else 0) = (D x).toReal := by
    by_cases hx : h x = f x <;> simp [hx]
  simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]

/-- `agreement D f h = (1 + advantage D f h) / 2`. -/
theorem agreement_eq_half_mul_one_add_advantage {α : Type*} [Fintype α] (D : PMF α)
    (f h : α → Bool) :
    agreement D f h = (1 + advantage D f h) / 2 := by
  unfold agreement advantage pmfProb pmfExpect
  have hpt (x : α) :
      (if h x = f x then (1 : ℝ) else 0) = (1 + signVal (h x) * signVal (f x)) / 2 := by
    cases h x <;> cases f x <;> norm_num [signVal]
  simp_rw [hpt, add_div, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ x : α, (D x).toReal * (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have h2 : (∑ x : α, (D x).toReal * (signVal (h x) * signVal (f x) / 2)) =
      (∑ x : α, (D x).toReal * (signVal (h x) * signVal (f x))) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]

/-- `distPMF D f h = (1 - advantage D f h) / 2`. -/
theorem distPMF_eq_half_mul_one_sub_advantage {α : Type*} [Fintype α] (D : PMF α)
    (f h : α → Bool) :
    distPMF D f h = (1 - advantage D f h) / 2 := by
  linarith [agreement_add_distPMF D f h, agreement_eq_half_mul_one_add_advantage D f h]

/-- `distPMF (uniformOfFintype (ι → Bool)) f h = unifDist f h`. -/
theorem distPMF_uniform_eq_unifDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f h : (ι → Bool) → Bool) :
    distPMF (PMF.uniformOfFintype (ι → Bool)) f h = unifDist f h := by
  unfold distPMF pmfProb unifDist hammingDist
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, Finset.sum_boole, inv_mul_eq_div]
  congr 1
  exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm))

/-! ### Juntas, soft juntas, lifted classes, and induced distributions -/

/-- A Boolean function `h` is an **`r`-junta** if there exists a subset `J` of at most `r`
coordinates on which `h` depends. -/
@[expose] def IsJunta {ι : Type*} (r : ℕ) (h : (ι → Bool) → Bool) : Prop :=
  ∃ J : Finset ι, #J ≤ r ∧ DependsOn h (J : Set ι)

/-- **Distribution-dependent `δ`-approximate junta complexity** `J_D(g, δ)` (`Lifting.tex`):
the smallest `r : ℕ` such that `g` is within distance `δ` under `D` of an `r`-junta. -/
@[expose] noncomputable def juntaComplexityOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) (g : (ι → Bool) → Bool) (δ : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ h : (ι → Bool) → Bool, IsJunta r h ∧ distPMF D g h ≤ δ}

/-- Recall of `PaperLib.BooleanFunction.juntaComplexity` under the uniform distribution. -/
noncomputable abbrev juntaComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (δ : ℝ) : ℕ :=
  PaperLib.BooleanFunction.juntaComplexity g δ

/-- Recall of `PaperLib.BooleanFunction.softJuntaComplexity`. -/
noncomputable abbrev softJuntaComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (δ : ℝ) : ℝ :=
  PaperLib.BooleanFunction.softJuntaComplexity g δ

/-- `juntaComplexityOn (PMF.uniformOfFintype _) g δ = juntaComplexity g δ`. -/
theorem juntaComplexityOn_uniform_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (δ : ℝ) :
    juntaComplexityOn (PMF.uniformOfFintype (ι → Bool)) g δ = juntaComplexity g δ := by
  rw [juntaComplexity, juntaComplexity_eq_sInf]
  unfold juntaComplexityOn IsJunta
  congr 1
  ext r
  constructor
  · rintro ⟨h, ⟨J, hJ, hh⟩, hdist⟩
    rw [distPMF_uniform_eq_unifDist, unifDist] at hdist
    exact ⟨J, h, hJ, hh, hdist⟩
  · rintro ⟨J, h, hJ, hh, hdist⟩
    refine ⟨h, ⟨J, hJ, hh⟩, ?_⟩
    rw [distPMF_uniform_eq_unifDist, unifDist]
    exact hdist

/-- Block decomposition equivalence `(Fin k → BitString n) ≃ BitString (k * n)`. -/
@[expose] def blockEquiv (k n : ℕ) : (Fin k → BitString n) ≃ BitString (k * n) :=
  (Equiv.curry (Fin k) (Fin n) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

/-- Explicit equivalence formula for `blockEquiv`. -/
theorem blockEquiv_eq (k n : ℕ) :
    blockEquiv k n =
      (Equiv.curry (Fin k) (Fin n) Bool).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)) := rfl

/-- Extract the `i`-th `n`-bit block of a `(k * n)`-bit string. -/
@[expose] def blockOf {k n : ℕ} (X : BitString (k * n)) (i : Fin k) : BitString n :=
  (blockEquiv k n).symm X i

/-- Characterization of `blockOf` via `blockEquiv`. -/
theorem blockOf_eq {k n : ℕ} (X : BitString (k * n)) (i : Fin k) :
    blockOf X i = (blockEquiv k n).symm X i := rfl

/-- **Lifted Boolean function** `F = g(f_1, ..., f_k)` on `k * n` bits (`ProofOverview.tex`). -/
@[expose] def liftedFun {k n : ℕ} (g : BooleanFunction k)
    (f : Fin k → BooleanFunction n) : BooleanFunction (k * n) :=
  fun X => g (fun i => f i (blockOf X i))

/-- Evaluation formula for `liftedFun`. -/
theorem liftedFun_apply {k n : ℕ} (g : BooleanFunction k)
    (f : Fin k → BooleanFunction n) (X : BitString (k * n)) :
    liftedFun g f X = g (fun i => f i (blockOf X i)) := rfl

/-- **Lifted concept class** `Lift_n(g)` consisting of all `g(f_1, ..., f_k)` with balanced
inner functions `f_1, ..., f_k : BitString n → Bool`. -/
@[expose] def liftedClass {k n : ℕ} (g : BooleanFunction k) : Set (BooleanFunction (k * n)) :=
  {F | ∃ f : Fin k → BooleanFunction n, (∀ i, IsBalanced (f i)) ∧ F = liftedFun g f}

/-- **Induced distribution** `Ind(H)` on `BitString k` (`def:induce`): draw `X ~ H` on
`BitString (k * n)` and output `(f_1(X^(1)), ..., f_k(X^(k)))`. -/
@[expose] noncomputable def inducedDist {k n : ℕ} (f : Fin k → BooleanFunction n)
    (H : PMF (BitString (k * n))) : PMF (BitString k) :=
  H.map (fun X i => f i (blockOf X i))

/-- Pushforward formula for `inducedDist`. -/
theorem inducedDist_eq_map {k n : ℕ} (f : Fin k → BooleanFunction n)
    (H : PMF (BitString (k * n))) :
    inducedDist f H = H.map (fun X i => f i (blockOf X i)) := rfl

/-! ### Sub-Gaussian and sub-exponential random variables -/

/-- A real random variable `X` under a finite `PMF` `D` is **sub-Gaussian with parameter `t > 0`**
(`Lifting.tex`, Section 6) if `𝔼_D[exp(X² / t²)] ≤ 2`. -/
@[expose] def IsSubGaussian {α : Type*} [Fintype α] (D : PMF α) (X : α → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ pmfExpect D (fun a => Real.exp (X a ^ 2 / t ^ 2)) ≤ 2

/-- A real random variable `X` under a finite `PMF` `D` is **sub-exponential with parameter
`t > 0`** (`Lifting.tex`, Section 6) if `𝔼_D[exp(|X| / t)] ≤ 2`. -/
@[expose] def IsSubExponential {α : Type*} [Fintype α] (D : PMF α) (X : α → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ pmfExpect D (fun a => Real.exp (|X a| / t)) ≤ 2

/-! ### PAC learning, smooth weak learning, and the Figure 1 weak learner -/

/-- Distribution-specific **strong PAC learning** (`def:PAC-learning`) for finite domains using
`m` i.i.d. samples from `D`: a randomized learner `A` (with finite randomness `Ω`) learns `C`
over `D` to accuracy `1 - ε` with success probability `1 - δ`. -/
@[expose] def IsDistPACLearner {α Ω : Type*} [Fintype α] [Fintype Ω]
    (D : PMF α) (Q : PMF Ω) (C : Set (α → Bool)) (m : ℕ) (ε δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) : Prop :=
  ∀ f ∈ C,
    ∑ ω : Ω, (Q ω).toReal *
      pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
        (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ ε) ≥ 1 - δ

/-- Characterization of `IsDistPACLearner`. -/
theorem isDistPACLearner_iff {α Ω : Type*} [Fintype α] [Fintype Ω]
    (D : PMF α) (Q : PMF Ω) (C : Set (α → Bool)) (m : ℕ) (ε δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) :
    IsDistPACLearner D Q C m ε δ A ↔
      ∀ f ∈ C,
        ∑ ω : Ω, (Q ω).toReal *
          pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
            (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ ε) ≥ 1 - δ := Iff.rfl

/-- Distribution-specific **`γ`-weak learning** (`def:PAC-learning`): accuracy `1 / 2 + γ`
(equivalently disagreement `≤ 1 / 2 - γ`) with success probability `1 - δ`. -/
@[expose] def IsDistWeakLearner {α Ω : Type*} [Fintype α] [Fintype Ω]
    (D : PMF α) (Q : PMF Ω) (C : Set (α → Bool)) (m : ℕ) (γ δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) : Prop :=
  IsDistPACLearner D Q C m (1 / 2 - γ) δ A

/-- Characterization of `IsDistWeakLearner`. -/
theorem isDistWeakLearner_iff {α Ω : Type*} [Fintype α] [Fintype Ω]
    (D : PMF α) (Q : PMF Ω) (C : Set (α → Bool)) (m : ℕ) (γ δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) :
    IsDistWeakLearner D Q C m γ δ A ↔ IsDistPACLearner D Q C m (1 / 2 - γ) δ A := Iff.rfl

/-- **Smooth `γ`-weak learner**: a learner using `m` samples that `γ`-weak learns `C` with
success probability `1 - δ` over *every* `κ`-smooth distribution `D` on `α`. -/
@[expose] def IsSmoothWeakLearner {α Ω : Type*} [Fintype α] [Fintype Ω]
    (Q : PMF Ω) (C : Set (α → Bool)) (κ : ℝ) (m : ℕ) (γ δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) : Prop :=
  ∀ D : PMF α, IsKappaSmooth κ D → IsDistWeakLearner D Q C m γ δ A

/-- Characterization of `IsSmoothWeakLearner`. -/
theorem isSmoothWeakLearner_iff {α Ω : Type*} [Fintype α] [Fintype Ω]
    (Q : PMF Ω) (C : Set (α → Bool)) (κ : ℝ) (m : ℕ) (γ δ : ℝ)
    (A : Ω → (Fin m → α × Bool) → (α → Bool)) :
    IsSmoothWeakLearner Q C κ m γ δ A ↔
      ∀ D : PMF α, IsKappaSmooth κ D → IsDistWeakLearner D Q C m γ δ A := Iff.rfl

/-- Deterministic specialization of `IsSmoothWeakLearner`. -/
@[expose] def IsDetSmoothWeakLearner {α : Type*} [Fintype α]
    (C : Set (α → Bool)) (κ : ℝ) (m : ℕ) (γ δ : ℝ)
    (A : (Fin m → α × Bool) → (α → Bool)) : Prop :=
  IsSmoothWeakLearner (PMF.pure ()) C κ m γ δ (fun _ => A)

/-- Characterization of `IsDetSmoothWeakLearner`. -/
theorem isDetSmoothWeakLearner_iff {α : Type*} [Fintype α]
    (C : Set (α → Bool)) (κ : ℝ) (m : ℕ) (γ δ : ℝ)
    (A : (Fin m → α × Bool) → (α → Bool)) :
    IsDetSmoothWeakLearner C κ m γ δ A ↔
      IsSmoothWeakLearner (PMF.pure ()) C κ m γ δ (fun _ => A) := Iff.rfl

/-! #### The weak learner of Figure 1 (`fig:weak-learner`, `BoostingProofs.tex`) -/

/-- Training-set overwrite estimate `g_{i, S}(x)` for block `i` and input `x : BitString n`
(`BoostingProofs.tex`, Figure 1): initialized to `0`, overwritten by `y` for each `(X, y) ∈ S`
with `X^(i) = x` (so equal to the label of the last matching sample, or `0` if none match). -/
@[expose] noncomputable def trainEst {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (i : Fin k) (x : BitString n) : ℝ :=
  let hits := Finset.univ.filter (fun j : Fin m => blockOf (S j).1 i = x)
  if h : hits.Nonempty then signVal (S (hits.max' h)).2 else 0

/-- Piecewise formula for `trainEst`. -/
theorem trainEst_eq_ite {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (i : Fin k) (x : BitString n) :
    trainEst S i x =
      let hits := Finset.univ.filter (fun j : Fin m => blockOf (S j).1 i = x)
      if h : hits.Nonempty then signVal (S (hits.max' h)).2 else 0 := rfl

/-- Summed block estimate `G_S(X) = ∑_{i=1}^k g_{i, S}(X^{(i)})` (`fig:weak-learner`). -/
@[expose] noncomputable def sumEst {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (X : BitString (k * n)) : ℝ :=
  ∑ i : Fin k, trainEst S i (blockOf X i)

/-- Sum formula for `sumEst`. -/
theorem sumEst_eq_sum {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (X : BitString (k * n)) :
    sumEst S X = ∑ i : Fin k, trainEst S i (blockOf X i) := rfl

/-- Threshold hypothesis `h_{S, τ}(X) = sign(G_S(X) - τ)` returned as a `Bool`
(`fig:weak-learner`, `true` iff `G_S(X) - τ < 0`). -/
@[expose] noncomputable def thresholdHyp {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (τ : ℝ) (X : BitString (k * n)) : Bool :=
  decide (sumEst S X < τ)

/-- `signVal (thresholdHyp S τ X) = signReal (sumEst S X - τ)`. -/
theorem signVal_thresholdHyp {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (τ : ℝ) (X : BitString (k * n)) :
    signVal (thresholdHyp S τ X) = signReal (sumEst S X - τ) := by
  rw [signReal_eq_signVal_decide, thresholdHyp]
  simp only [sub_lt_zero]

/-- Candidate hypothesis family `H_S = { h_{S, τ} | τ ∈ [-u, u] ∩ ℤ } ∪ {+1, -1}` of size at
most `2 u + 3` for the Figure 1 weak learner (using integer thresholds `τ ∈ [-u, u]` together with
the two constant hypotheses). -/
@[expose] noncomputable def weakLearnerCandidates {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (u : ℕ) : Finset (BitString (k * n) → Bool) :=
  (Finset.Icc (-(u : ℤ)) (u : ℤ)).image (fun τ : ℤ => thresholdHyp S (τ : ℝ)) ∪
    {fun _ => false, fun _ => true}

/-- Union formula for `weakLearnerCandidates`. -/
theorem weakLearnerCandidates_eq {k n m : ℕ}
    (S : Fin m → BitString (k * n) × Bool) (u : ℕ) :
    weakLearnerCandidates S u =
      (Finset.Icc (-(u : ℤ)) (u : ℤ)).image (fun τ : ℤ => thresholdHyp S (τ : ℝ)) ∪
        {fun _ => false, fun _ => true} := rfl

/-- Empirical disagreement loss on a validation sample `S₂`. -/
@[expose] noncomputable def empiricalLoss {α : Type*} {m : ℕ}
    (S₂ : Fin m → α × Bool) (h : α → Bool) : ℝ :=
  if m = 0 then 0 else ((Finset.univ.filter fun j : Fin m => h (S₂ j).1 ≠ (S₂ j).2).card : ℝ) / m

/-- Piecewise formula for `empiricalLoss`. -/
theorem empiricalLoss_eq_ite {α : Type*} {m : ℕ} (S₂ : Fin m → α × Bool) (h : α → Bool) :
    empiricalLoss S₂ h =
      if m = 0 then 0 else
        ((Finset.univ.filter fun j : Fin m => h (S₂ j).1 ≠ (S₂ j).2).card : ℝ) / m := rfl

end Papers.arxiv_2409_11597
