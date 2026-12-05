module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, Henry D. Pfister, "On the
   maximal L1 influence of real-valued boolean functions", arXiv:2406.10772,
   https://arxiv.org/abs/2406.10772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis on the $p$-Biased Hypercube

This module formalizes Section 3 (`sec:background`, lines 89–273) of *On the maximal L1 influence
of real-valued boolean functions* (`arXiv:2406.10772`) by Andrew J. Young and Henry D. Pfister,
building directly on `Cslib.BitString.bernoulliWeight` and `Cslib.BitString.bernoulliAverage` from
`CslibFrontier`.

We identify the Boolean hypercube $\{-1, 1\}^n$ with `ι → Bool` (and `Fin n → Bool`) via
`false ↔ -1` (weight `1 - p`) and `true ↔ +1` (weight `p`). Under this identification, the partial
order `false ≤ true` matches `-1 ≤ 1`, and `Function.update x i true` / `false` correspond to
`τᵢ⁺` / `τᵢ⁻`.

## Main definitions

* `Papers.arxiv_2406_10772.tauPlus`, `Papers.arxiv_2406_10772.tauMinus`: coordinate fixing maps
  $\tau_i^+$ and $\tau_i^-$.
* `Papers.arxiv_2406_10772.pBiasedInner`, `Papers.arxiv_2406_10772.pBiasedLpNorm`,
  `Papers.arxiv_2406_10772.pBiasedVar`: $p$-biased inner product, $L^q$ norm, and variance.
* `Papers.arxiv_2406_10772.coordExpect`, `Papers.arxiv_2406_10772.coordDiff`,
  `Papers.arxiv_2406_10772.pBiasedL1Influence`: single-coordinate expectation $E_i[f]$,
  difference $f^{(i)} = f - E_i[f]$, and $L^1$ influence $\|f - E_i[f]\|_1$.
* `Papers.arxiv_2406_10772.pBiasedChi`, `Papers.arxiv_2406_10772.pBiasedFourierCoeff`,
  `Papers.arxiv_2406_10772.pBiasedNoiseOp`: orthonormal $p$-biased Fourier basis $\chi_S$,
  Fourier coefficients $\hat{f}(S)$, and smoothing operator $T_\delta$.

## Main results

* `Papers.arxiv_2406_10772.pBiasedChi_orthonormal`: orthonormality of $\{\chi_S\}$.
* `Papers.arxiv_2406_10772.pBiased_fourier_expansion`,
  `Papers.arxiv_2406_10772.pBiased_parseval`,
  `Papers.arxiv_2406_10772.pBiasedVar_eq_sum_sq`: Fourier expansion and Parseval identities.
* `Papers.arxiv_2406_10772.pBiasedNoiseOp_eq_markov`,
  `Papers.arxiv_2406_10772.pBiasedLpNorm_noiseOp_le`: Markov kernel representation and $L^q$
  contraction of $T_\delta$.
* `Papers.arxiv_2406_10772.lemma_expectation_spectrum_i`,
  `Papers.arxiv_2406_10772.lemma_expectation_spectrum_ii`: Lemma `lemma_expectation_spectrum`
  (`main.tex:233-273`).
-/

public section

namespace Papers.arxiv_2406_10772

open Finset Cslib.BitString
open scoped BigOperators

section ScalarDefs

/-- Real value $\pm 1$ corresponding to a Boolean bit (`true ↦ 1`, `false ↦ -1`). -/
def boolToSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem boolToSign_true : boolToSign true = 1 := by simp [boolToSign]

@[simp]
theorem boolToSign_false : boolToSign false = -1 := by simp [boolToSign]

/-- Standard deviation $\sigma = 2\sqrt{p(1 - p)}$ of a $p$-biased $\{-1, 1\}$-valued bit. -/
noncomputable def pBiasedSigma (p : ℝ) : ℝ :=
  2 * √(p * (1 - p))

theorem pBiasedSigma_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < pBiasedSigma p := by
  unfold pBiasedSigma
  have : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  positivity

theorem pBiasedSigma_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pBiasedSigma p ^ 2 = 4 * p * (1 - p) := by
  unfold pBiasedSigma
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1))]
  ring

end ScalarDefs

section CoordOps

variable {ι : Type*}

/-- Single-coordinate $p$-biased orthonormal character $\chi_i(x)$ (`main.tex:114-120`). -/
noncomputable def pBiasedChiSingle (p : ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  if x i then √((1 - p) / p) else -√(p / (1 - p))

theorem pBiasedChiSingle_eq_centered_div_sigma {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (x : ι → Bool) :
    pBiasedChiSingle p i x = (boolToSign (x i) - (2 * p - 1)) / pBiasedSigma p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  unfold pBiasedChiSingle pBiasedSigma boolToSign
  cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp
    rw [Real.sq_sqrt hp0.le]
    ring
  · rw [Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp
    rw [Real.sq_sqrt h1p.le]
    ring

/-- The $p$-biased orthonormal basis function $\chi_S(x) = \prod_{i \in S} \chi_i(x)$
(`main.tex:101`). -/
noncomputable def pBiasedChi (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, pBiasedChiSingle p i x

@[simp]
theorem pBiasedChi_empty (p : ℝ) (x : ι → Bool) : pBiasedChi p ∅ x = 1 := by
  simp [pBiasedChi]

@[simp]
theorem pBiasedChi_singleton (p : ℝ) (i : ι) (x : ι → Bool) :
    pBiasedChi p {i} x = pBiasedChiSingle p i x := by
  simp [pBiasedChi]

variable [DecidableEq ι]

theorem pBiasedChi_insert {p : ℝ} {i : ι} {S : Finset ι} (hi : i ∉ S) (x : ι → Bool) :
    pBiasedChi p (insert i S) x = pBiasedChiSingle p i x * pBiasedChi p S x := by
  simp [pBiasedChi, prod_insert hi]

/-- Fixing coordinate `i` to `+1` (`true`), denoted $\tau_i^+$ in `main.tex:94`. -/
def tauPlus (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i true

/-- Fixing coordinate `i` to `-1` (`false`), denoted $\tau_i^-$ in `main.tex:94`. -/
def tauMinus (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i false

@[simp]
theorem tauPlus_apply_self (i : ι) (x : ι → Bool) : tauPlus i x i = true := by
  simp [tauPlus]

@[simp]
theorem tauMinus_apply_self (i : ι) (x : ι → Bool) : tauMinus i x i = false := by
  simp [tauMinus]

theorem tauPlus_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    tauPlus i x j = x j := by
  simp [tauPlus, h]

theorem tauMinus_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    tauMinus i x j = x j := by
  simp [tauMinus, h]

@[simp]
theorem tauPlus_tauPlus (i : ι) (x : ι → Bool) : tauPlus i (tauPlus i x) = tauPlus i x := by
  simp [tauPlus]

@[simp]
theorem tauPlus_tauMinus (i : ι) (x : ι → Bool) : tauPlus i (tauMinus i x) = tauPlus i x := by
  simp [tauPlus, tauMinus]

@[simp]
theorem tauMinus_tauPlus (i : ι) (x : ι → Bool) : tauMinus i (tauPlus i x) = tauMinus i x := by
  simp [tauPlus, tauMinus]

@[simp]
theorem tauMinus_tauMinus (i : ι) (x : ι → Bool) : tauMinus i (tauMinus i x) = tauMinus i x := by
  simp [tauMinus]

theorem tauPlus_eq_self_of_true {i : ι} {x : ι → Bool} (hx : x i = true) :
    tauPlus i x = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [tauPlus, hj]

theorem tauMinus_eq_self_of_false {i : ι} {x : ι → Bool} (hx : x i = false) :
    tauMinus i x = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [tauMinus, hj]

/-- Integration over the $i$-th coordinate $E_i[f]$ (`main.tex:96, 569-571`). -/
def coordExpect (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (1 - p) * f (tauMinus i x) + p * f (tauPlus i x)

/-- The $i$-th coordinate centered difference $f^{(i)} = f - E_i[f]$ (`main.tex:62, 235`). -/
def coordDiff (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  f x - coordExpect p i f x

/-- Lemma `lemma_expectation_spectrum` part (ii) (`main.tex:248-250`):
$f - E_i[f] = \frac{\sigma}{2} (f \circ \tau_i^+ - f \circ \tau_i^-) \chi_i$. -/
theorem lemma_expectation_spectrum_ii {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordDiff p i f x =
      pBiasedSigma p / 2 * (f (tauPlus i x) - f (tauMinus i x)) * pBiasedChiSingle p i x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  unfold coordDiff coordExpect pBiasedSigma pBiasedChiSingle
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tauMinus_eq_self_of_false hx, Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
    have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp
    rw [Real.sq_sqrt hp0.le]
    ring
  · simp only [↓reduceIte]
    rw [tauPlus_eq_self_of_true hx, Real.sqrt_mul hp0.le, Real.sqrt_div h1p.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    field_simp
    rw [Real.sq_sqrt h1p.le]
    ring

private lemma pBiased_mean_chiSingle {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * (-√(p / (1 - p))) + p * √((1 - p) / p) = 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.sqrt_div hp0.le, Real.sqrt_div h1p.le]
  have hsp : √p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp
  rw [Real.sq_sqrt hp0.le, Real.sq_sqrt h1p.le]
  ring

theorem coordExpect_pBiasedChi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (S : Finset ι) (x : ι → Bool) :
    coordExpect p i (pBiasedChi p S) x = if i ∈ S then 0 else pBiasedChi p S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    have hnot : i ∉ S.erase i := Finset.notMem_erase i S
    have hrest : ∀ b : Bool,
        pBiasedChi p (S.erase i) (Function.update x i b) = pBiasedChi p (S.erase i) x := by
      intro b
      unfold pBiasedChi
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [pBiasedChiSingle, Function.update_of_ne hji]
    unfold coordExpect tauMinus tauPlus
    rw [hS, pBiasedChi_insert hnot, pBiasedChi_insert hnot, hrest false, hrest true]
    simp only [pBiasedChiSingle, Function.update_self, Bool.false_eq_true, ↓reduceIte]
    linear_combination pBiasedChi p (S.erase i) x * pBiased_mean_chiSingle hp0 hp1
  · simp only [hi, ↓reduceIte]
    have hconst : ∀ b : Bool,
        pBiasedChi p S (Function.update x i b) = pBiasedChi p S x := by
      intro b
      unfold pBiasedChi
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [pBiasedChiSingle, Function.update_of_ne hji]
    unfold coordExpect tauMinus tauPlus
    rw [hconst false, hconst true]
    ring

end CoordOps

section WeightAndKernel

variable {ι : Type*} [Fintype ι]

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliWeight p x := by
  unfold bernoulliWeight
  exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith

/-- Single-coordinate Markov kernel weight for the $p$-biased noise operator $T_\delta$. -/
def pBiasedKernelSingle (p δ : ℝ) (a b : Bool) : ℝ :=
  (if a = b then δ else 0) + (1 - δ) * (if b then p else 1 - p)

/-- Product Markov kernel $K_\delta^{\otimes n}(x, y)$ for the $p$-biased noise operator. -/
def pBiasedKernel (p δ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, pBiasedKernelSingle p δ (x i) (y i)

theorem pBiasedKernelSingle_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a b : Bool) : 0 ≤ pBiasedKernelSingle p δ a b := by
  unfold pBiasedKernelSingle
  have h1 : 0 ≤ if a = b then δ else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ (1 - δ) * (if b then p else 1 - p) :=
    mul_nonneg (sub_nonneg.mpr hδ1) (by split_ifs <;> linarith)
  linarith

theorem pBiasedKernel_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : ι → Bool) : 0 ≤ pBiasedKernel p δ x y :=
  Finset.prod_nonneg fun i _ ↦ pBiasedKernelSingle_nonneg hp0 hp1 hδ0 hδ1 (x i) (y i)

theorem sum_pBiasedKernelSingle_right (p δ : ℝ) (a : Bool) :
    pBiasedKernelSingle p δ a false + pBiasedKernelSingle p δ a true = 1 := by
  unfold pBiasedKernelSingle
  cases a <;> simp <;> ring

theorem pBiasedKernelSingle_reversible (p δ : ℝ) (a b : Bool) :
    (if a then p else 1 - p) * pBiasedKernelSingle p δ a b =
      (if b then p else 1 - p) * pBiasedKernelSingle p δ b a := by
  unfold pBiasedKernelSingle
  cases a <;> cases b <;> simp <;> ring

theorem pBiasedKernel_reversible (p δ : ℝ) (x y : ι → Bool) :
    bernoulliWeight p x * pBiasedKernel p δ x y =
      bernoulliWeight p y * pBiasedKernel p δ y x := by
  unfold bernoulliWeight pBiasedKernel
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ pBiasedKernelSingle_reversible p δ (x i) (y i)

/-- Dual completeness identity: $\sum_S \chi_S(x)\chi_S(y) = \mathbf{1}_{x=y} / \mu_p(x)$. -/
theorem sum_pBiasedChi_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : ι → Bool) :
    ∑ S : Finset ι, pBiasedChi p S x * pBiasedChi p S y =
      if x = y then (bernoulliWeight p x)⁻¹ else 0 := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hfact : ∑ S : Finset ι, pBiasedChi p S x * pBiasedChi p S y =
      ∏ i : ι, (1 + pBiasedChiSingle p i x * pBiasedChiSingle p i y) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [pBiasedChi, Finset.prod_mul_distrib]
  rw [hfact]
  have hpair : ∀ i : ι, 1 + pBiasedChiSingle p i x * pBiasedChiSingle p i y =
      if x i = y i then (if x i then p else 1 - p)⁻¹ else 0 := by
    intro i
    unfold pBiasedChiSingle
    cases hx : x i <;> cases hy : y i <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · rw [neg_mul_neg, Real.mul_self_sqrt (div_nonneg hp0.le h1p.le)]
      field_simp [h1p.ne']
      ring
    · rw [neg_mul, ← Real.sqrt_mul (div_nonneg hp0.le h1p.le)]
      have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp0.ne', h1p.ne']
      rw [this, Real.sqrt_one, add_neg_cancel]
    · rw [mul_neg, ← Real.sqrt_mul (div_nonneg h1p.le hp0.le)]
      have : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp [hp0.ne', h1p.ne']
      rw [this, Real.sqrt_one, add_neg_cancel]
    · rw [Real.mul_self_sqrt (div_nonneg h1p.le hp0.le)]
      field_simp [hp0.ne']
      ring
  simp_rw [hpair]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, bernoulliWeight, Finset.prod_inv_distrib]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

end WeightAndKernel

section FiniteSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $p$-biased inner product $\langle f, g \rangle = E[f g]$. -/
def pBiasedInner (p : ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p (fun x ↦ f x * g x)

/-- The $p$-biased $L^q$ norm $\|f\|_q = (E[|f|^q])^{1/q}$ (`main.tex:96`). -/
noncomputable def pBiasedLpNorm (p q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  (bernoulliAverage p (fun x ↦ |f x| ^ q)) ^ q⁻¹

/-- The $L^\infty$ (supremum) norm $\|f\|_\infty = \max_x |f(x)|$ on the Boolean cube. -/
def supNorm (f : (ι → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|)

/-- The $p$-biased variance $\mathrm{var}(f) = E[(f - E[f])^2]$. -/
def pBiasedVar (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p (fun x ↦ (f x - bernoulliAverage p f) ^ 2)

/-- The $p$-biased $L^1$ influence $\|f - E_i[f]\|_1$ of coordinate `i` (`main.tex:96`). -/
noncomputable def pBiasedL1Influence (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  pBiasedLpNorm p 1 (coordDiff p i f)

theorem pBiasedL1Influence_eq_lpNorm (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    pBiasedL1Influence p i f = pBiasedLpNorm p 1 (coordDiff p i f) := by
  unfold pBiasedL1Influence; rfl

/-- The $p$-biased Fourier coefficient $\hat{f}(S) = \langle f, \chi_S \rangle$ (`main.tex:128`). -/
noncomputable def pBiasedFourierCoeff (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  pBiasedInner p f (pBiasedChi p S)

/-- The $p$-biased smoothing (noise) operator $T_\delta f = \sum_S \delta^{|S|} \hat{f}(S) \chi_S$
(`main.tex:135`). -/
noncomputable def pBiasedNoiseOp (p δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, δ ^ S.card * pBiasedFourierCoeff p f S * pBiasedChi p S x

/-! ### Basic properties of `supNorm`, `pBiasedLpNorm`, and `bernoulliAverage` -/

theorem abs_le_supNorm (f : (ι → Bool) → ℝ) (x : ι → Bool) : |f x| ≤ supNorm f :=
  Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)

theorem supNorm_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ supNorm f :=
  (abs_nonneg (f (fun _ ↦ false))).trans (abs_le_supNorm f _)

theorem supNorm_le_iff (f : (ι → Bool) → ℝ) {B : ℝ} :
    supNorm f ≤ B ↔ ∀ x, |f x| ≤ B := by
  simp [supNorm]

theorem supNorm_const (c : ℝ) : supNorm (fun _ : ι → Bool ↦ c) = |c| := by
  unfold supNorm
  exact Finset.sup'_const _ _

theorem bernoulliAverage_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ bernoulliAverage p f := by
  unfold bernoulliAverage
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (bernoulliWeight_nonneg hp0 hp1 x) (hf x)

theorem bernoulliAverage_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : bernoulliAverage p f = 0 ↔ ∀ x, f x = 0 := by
  unfold bernoulliAverage
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
    mul_nonneg (bernoulliWeight_pos hp0 hp1 x).le (hf x))]
  constructor
  · intro h x
    have hx := h x (Finset.mem_univ x)
    exact (mul_eq_zero.mp hx).resolve_left (bernoulliWeight_pos hp0 hp1 x).ne'
  · intro h x _
    simp [h x]

theorem bernoulliAverage_pos_of_exists_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (hx : ∃ x, 0 < f x) :
    0 < bernoulliAverage p f := by
  obtain ⟨x, hfx⟩ := hx
  have hnn : 0 ≤ bernoulliAverage p f := bernoulliAverage_nonneg hp0.le hp1.le hf
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  exact hfx.ne' ((bernoulliAverage_eq_zero_iff hp0 hp1 hf).mp h0 x)

theorem pBiasedLpNorm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ)
    (f : (ι → Bool) → ℝ) : 0 ≤ pBiasedLpNorm p q f :=
  Real.rpow_nonneg (bernoulliAverage_nonneg hp0 hp1 fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem pBiasedLpNorm_rpow {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : q ≠ 0)
    (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q f ^ q = bernoulliAverage p (fun x ↦ |f x| ^ q) :=
  Real.rpow_inv_rpow (bernoulliAverage_nonneg hp0 hp1 fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq

theorem pBiasedLpNorm_sq_eq {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q f ^ 2 = (bernoulliAverage p (fun x ↦ |f x| ^ q)) ^ (2 / q) := by
  unfold pBiasedLpNorm
  have hnn := bernoulliAverage_nonneg hp0 hp1 fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) q
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat, inv_mul_eq_div]

theorem pBiasedLpNorm_congr {p q : ℝ} {f g : (ι → Bool) → ℝ} (h : ∀ x, f x = g x) :
    pBiasedLpNorm p q f = pBiasedLpNorm p q g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem pBiasedLpNorm_one (p : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 1 f = bernoulliAverage p (fun x ↦ |f x|) := by
  simp [pBiasedLpNorm]

theorem pBiasedLpNorm_two_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 f ^ 2 = bernoulliAverage p (fun x ↦ f x ^ 2) := by
  have h := pBiasedLpNorm_rpow hp0 hp1 (by norm_num : (2 : ℝ) ≠ 0) f
  rw [← Real.rpow_natCast]
  simpa only [Nat.cast_ofNat, Real.rpow_two, sq_abs] using h

theorem pBiasedLpNorm_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 f = √(bernoulliAverage p (fun x ↦ f x ^ 2)) := by
  rw [← pBiasedLpNorm_two_sq hp0 hp1, Real.sqrt_sq (pBiasedLpNorm_nonneg hp0 hp1 2 f)]

theorem pBiasedLpNorm_eq_zero_iff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (f : (ι → Bool) → ℝ) : pBiasedLpNorm p q f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hpow : bernoulliAverage p (fun x ↦ |f x| ^ q) = 0 := by
      rw [← pBiasedLpNorm_rpow hp0.le hp1.le hq.ne', h, Real.zero_rpow hq.ne']
    have hall := (bernoulliAverage_eq_zero_iff hp0 hp1
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hpow
    funext x
    have hx := hall x
    by_contra hfx
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hfx) q).ne' hx
  · rintro rfl
    unfold pBiasedLpNorm
    have h0 : (fun x : ι → Bool ↦ |(0 : (ι → Bool) → ℝ) x| ^ q) = fun _ ↦ 0 := by
      funext x; simp [Real.zero_rpow hq.ne']
    rw [h0, bernoulliAverage_const, Real.zero_rpow (inv_ne_zero hq.ne')]

theorem pBiasedLpNorm_pos_iff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (f : (ι → Bool) → ℝ) : 0 < pBiasedLpNorm p q f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (pBiasedLpNorm_nonneg hp0.le hp1.le q f),
    ne_comm, not_iff_not]
  exact pBiasedLpNorm_eq_zero_iff hp0 hp1 hq f

theorem pBiasedL1Influence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι)
    (f : (ι → Bool) → ℝ) : 0 ≤ pBiasedL1Influence p i f :=
  pBiasedLpNorm_nonneg hp0 hp1 1 (coordDiff p i f)

theorem pBiasedL1Influence_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : ι)
    (f : (ι → Bool) → ℝ) : pBiasedL1Influence p i f = 0 ↔ coordDiff p i f = 0 :=
  pBiasedLpNorm_eq_zero_iff hp0 hp1 zero_lt_one (coordDiff p i f)

theorem pBiasedL1Influence_pos_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : ι)
    (f : (ι → Bool) → ℝ) : 0 < pBiasedL1Influence p i f ↔ coordDiff p i f ≠ 0 :=
  pBiasedLpNorm_pos_iff hp0 hp1 zero_lt_one (coordDiff p i f)

theorem pBiasedLpNorm_const {p q : ℝ} (hq : q ≠ 0) (c : ℝ) :
    pBiasedLpNorm p q (fun _ : ι → Bool ↦ c) = |c| := by
  unfold pBiasedLpNorm
  rw [bernoulliAverage_const, ← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ hq, Real.rpow_one]

theorem pBiasedLpNorm_one_half (q : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm (1 / 2) q f = Cslib.lpNorm q f := by
  unfold pBiasedLpNorm Cslib.lpNorm
  rw [bernoulliAverage_one_half]

theorem pBiasedLpNorm_of_isEmpty [IsEmpty ι] {p q : ℝ} (hq : q ≠ 0) (f : (ι → Bool) → ℝ)
    (x₀ : ι → Bool) : pBiasedLpNorm p q f = |f x₀| := by
  have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (Subsingleton.elim x x₀)
  rw [hconst, pBiasedLpNorm_const hq]

theorem pBiasedLpNorm_le_of_le {p q₁ q₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q₁ f ≤ pBiasedLpNorm p q₂ f := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hle
  have hr : 1 ≤ q₂ / q₁ := (one_le_div hq₁).mpr hle
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q₂ / q₁)) :=
    convexOn_rpow hr
  have hsum_w : ∑ x : ι → Bool, bernoulliWeight p x = 1 := by
    have := bernoulliAverage_const (ι := ι) p 1
    simpa [bernoulliAverage] using this
  have hjensen := hconv.map_sum_le (t := Finset.univ)
    (w := fun x ↦ bernoulliWeight p x) (p := fun x ↦ |f x| ^ q₁)
    (fun x _ ↦ bernoulliWeight_nonneg hp0 hp1 x) hsum_w
    (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  simp only [smul_eq_mul] at hjensen
  have hsimp : ∑ x : ι → Bool, bernoulliWeight p x * (|f x| ^ q₁) ^ (q₂ / q₁) =
      bernoulliAverage p (fun x ↦ |f x| ^ q₂) := by
    unfold bernoulliAverage
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq₁.ne']
  rw [hsimp] at hjensen
  have hlhs_nn : 0 ≤ bernoulliAverage p (fun x ↦ |f x| ^ q₁) :=
    bernoulliAverage_nonneg hp0 hp1 fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn _) hjensen (inv_nonneg.mpr hq₂.le)
  unfold pBiasedLpNorm
  rw [← Real.rpow_mul hlhs_nn, show q₂ / q₁ * q₂⁻¹ = q₁⁻¹ by field_simp [hq₂.ne']] at hstep
  exact hstep

/-- Hölder's inequality for the $p$-biased measure (`main.tex:227`). -/
theorem pBiasedInner_le_mul_lpNorm {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 1 < q) (hr : 1 < r) (hqr : q⁻¹ + r⁻¹ = 1) (f g : (ι → Bool) → ℝ) :
    pBiasedInner p f g ≤ pBiasedLpNorm p q f * pBiasedLpNorm p r g := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have habs : pBiasedInner p f g ≤
      ∑ x : ι → Bool, (bernoulliWeight p x ^ q⁻¹ * |f x|) *
        (bernoulliWeight p x ^ r⁻¹ * |g x|) := by
    unfold pBiasedInner bernoulliAverage
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hw : 0 ≤ bernoulliWeight p x := bernoulliWeight_nonneg hp0 hp1 x
    have hsplit : bernoulliWeight p x ^ q⁻¹ * bernoulliWeight p x ^ r⁻¹ = bernoulliWeight p x := by
      rw [← Real.rpow_add' hw (by linarith), hqr, Real.rpow_one]
    calc bernoulliWeight p x * (f x * g x)
        ≤ bernoulliWeight p x * |f x * g x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hw
      _ = bernoulliWeight p x * (|f x| * |g x|) := by rw [abs_mul]
      _ = (bernoulliWeight p x ^ q⁻¹ * bernoulliWeight p x ^ r⁻¹) * (|f x| * |g x|) := by
          rw [hsplit]
      _ = (bernoulliWeight p x ^ q⁻¹ * |f x|) * (bernoulliWeight p x ^ r⁻¹ * |g x|) := by ring
  have hconj : Real.HolderConjugate q r := Real.holderConjugate_iff.mpr ⟨hq, hqr⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun x ↦ bernoulliWeight p x ^ q⁻¹ * |f x|)
    (g := fun x ↦ bernoulliWeight p x ^ r⁻¹ * |g x|) hconj
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (bernoulliWeight_nonneg hp0 hp1 x) _) (abs_nonneg _))
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (bernoulliWeight_nonneg hp0 hp1 x) _) (abs_nonneg _))
  refine habs.trans (hholder.trans_eq ?_)
  have hterm : ∀ (s : ℝ) (hs : 0 < s) (h : (ι → Bool) → ℝ),
      (∑ x : ι → Bool, (bernoulliWeight p x ^ s⁻¹ * |h x|) ^ s) ^ (1 / s) =
        pBiasedLpNorm p s h := by
    intro s hs h
    unfold pBiasedLpNorm bernoulliAverage
    rw [one_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hw : 0 ≤ bernoulliWeight p x := bernoulliWeight_nonneg hp0 hp1 x
    rw [Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg _),
      ← Real.rpow_mul hw, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  rw [hterm q hq0 f, hterm r hr0 g]

/-- Coordinate expectation preserves the total $p$-biased expectation: $E[E_i[f]] = E[f]$. -/
theorem bernoulliAverage_coordExpect (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (coordExpect p i f) = bernoulliAverage p f := by
  have hW (x : ι → Bool) : bernoulliWeight p x =
      (if x i then p else 1 - p) * ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ if x j then p else 1 - p) (Finset.mem_univ i)).symm
  have hR (x : ι → Bool) (b : Bool) :
      ∏ j ∈ Finset.univ.erase i, (if Function.update x i b j then p else 1 - p) =
        ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e₁ := sum_update_false_add_update_true i fun x ↦
    bernoulliWeight p x * coordExpect p i f x
  have e₂ := sum_update_false_add_update_true i fun x ↦
    bernoulliWeight p x * f x
  have hpt : ∑ x : ι → Bool,
      (bernoulliWeight p (Function.update x i false) *
          coordExpect p i f (Function.update x i false) +
        bernoulliWeight p (Function.update x i true) *
          coordExpect p i f (Function.update x i true)) =
      ∑ x : ι → Bool,
        (bernoulliWeight p (Function.update x i false) * f (Function.update x i false) +
          bernoulliWeight p (Function.update x i true) * f (Function.update x i true)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [coordExpect, tauMinus, tauPlus, Function.update_idem, hW, hR, Function.update_self,
      Bool.false_eq_true, ↓reduceIte]
    ring
  unfold bernoulliAverage
  linarith

/-- Factorization when one factor is independent of coordinate `i`. -/
theorem bernoulliAverage_mul_of_indep (p : ℝ) (i : ι) {g : (ι → Bool) → ℝ} (h : Bool → ℝ)
    (hg : ∀ x b, g (Function.update x i b) = g x) :
    bernoulliAverage p (fun x ↦ g x * h (x i)) =
      bernoulliAverage p g * ((1 - p) * h false + p * h true) := by
  rw [← bernoulliAverage_coordExpect p i (fun x ↦ g x * h (x i))]
  have hce : coordExpect p i (fun x ↦ g x * h (x i)) =
      fun x ↦ ((1 - p) * h false + p * h true) * g x := by
    funext x
    unfold coordExpect tauMinus tauPlus
    dsimp only
    rw [Function.update_self, Function.update_self, hg x false, hg x true]
    ring
  rw [hce, bernoulliAverage_const_mul, mul_comm]

/-! ### Orthonormality and Fourier expansion -/

/-- Orthonormality of the $p$-biased basis $\{\chi_S\}$ (`main.tex:99-120`). -/
theorem pBiasedChi_orthonormal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    pBiasedInner p (pBiasedChi p S) (pBiasedChi p T) = if S = T then 1 else 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hprod : (fun x : ι → Bool ↦ pBiasedChi p S x * pBiasedChi p T x) =
      fun x ↦ ∏ i : ι, (if i ∈ S then pBiasedChiSingle p i x else 1) *
        (if i ∈ T then pBiasedChiSingle p i x else 1) := by
    funext x
    simp only [pBiasedChi, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  unfold pBiasedInner
  rw [hprod]
  have havg := bernoulliAverage_prod p fun (i : ι) (b : Bool) ↦
    (if i ∈ S then (if b then √((1 - p) / p) else -√(p / (1 - p))) else 1) *
      (if i ∈ T then (if b then √((1 - p) / p) else -√(p / (1 - p))) else 1)
  have havg_eq : bernoulliAverage p (fun x ↦ ∏ i : ι,
      (if i ∈ S then pBiasedChiSingle p i x else 1) *
        (if i ∈ T then pBiasedChiSingle p i x else 1)) =
      ∏ i : ι, ((1 - p) * ((if i ∈ S then -√(p / (1 - p)) else 1) *
          (if i ∈ T then -√(p / (1 - p)) else 1)) +
        p * ((if i ∈ S then √((1 - p) / p) else 1) *
          (if i ∈ T then √((1 - p) / p) else 1))) := by
    simpa [pBiasedChiSingle] using havg
  rw [havg_eq]
  have hchi1 := pBiased_mean_chiSingle hp0 hp1
  have hchi2 : (1 - p) * (-√(p / (1 - p)) * -√(p / (1 - p))) +
      p * (√((1 - p) / p) * √((1 - p) / p)) = 1 := by
    rw [neg_mul_neg, Real.mul_self_sqrt (div_nonneg hp0.le h1p.le),
      Real.mul_self_sqrt (div_nonneg h1p.le hp0.le)]
    field_simp [hp0.ne', h1p.ne']
    ring
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact hchi2
    · simp only [hi, ↓reduceIte, mul_one]; ring
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact ⟨(hall i).1, fun hi ↦ by by_contra hni; exact (hall i).2 hni hi⟩
    obtain ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩ := hex
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hiS, hiT, ↓reduceIte, mul_one, hchi1]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hiS, hiT, ↓reduceIte, one_mul, hchi1]

/-- Every real-valued Boolean function equals its $p$-biased Fourier expansion (`main.tex:124`). -/
theorem pBiased_fourier_expansion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, pBiasedFourierCoeff p f S * pBiasedChi p S x := by
  unfold pBiasedFourierCoeff pBiasedInner bernoulliAverage
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : ι → Bool,
      ∑ S : Finset ι, bernoulliWeight p y * (f y * pBiasedChi p S y) * pBiasedChi p S x =
        if y = x then f x else 0 := by
    intro y
    have hre : ∀ S : Finset ι,
        bernoulliWeight p y * (f y * pBiasedChi p S y) * pBiasedChi p S x =
          (bernoulliWeight p y * f y) * (pBiasedChi p S y * pBiasedChi p S x) := by
      intro S; ring
    simp_rw [hre, ← Finset.mul_sum, sum_pBiasedChi_mul hp0 hp1]
    split_ifs with hyx
    · subst hyx
      have hw : bernoulliWeight p y ≠ 0 := (bernoulliWeight_pos hp0 hp1 y).ne'
      field_simp [hw]
    · simp
  simp_rw [hterm]
  simp

/-- Plancherel's theorem for the $p$-biased inner product. -/
theorem pBiased_plancherel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f g : (ι → Bool) → ℝ) :
    pBiasedInner p f g =
      ∑ S : Finset ι, pBiasedFourierCoeff p f S * pBiasedFourierCoeff p g S := by
  have hf := pBiased_fourier_expansion hp0 hp1 f
  conv_lhs =>
    unfold pBiasedInner
    rw [show (fun x ↦ f x * g x) =
      fun x ↦ ∑ S : Finset ι, (pBiasedFourierCoeff p f S * (pBiasedChi p S x * g x)) by
        funext x; rw [hf x, Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ by ring]
  rw [bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bernoulliAverage_const_mul]
  congr 1
  unfold pBiasedFourierCoeff pBiasedInner
  congr 1
  funext x; ring

/-- Parseval's theorem: $\|f\|_2^2 = \sum_S \hat{f}(S)^2$ (`main.tex:132`). -/
theorem pBiased_parseval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 f ^ 2 = ∑ S : Finset ι, pBiasedFourierCoeff p f S ^ 2 := by
  rw [pBiasedLpNorm_two_sq hp0.le hp1.le]
  have h := pBiased_plancherel hp0 hp1 f f
  unfold pBiasedInner at h
  simpa only [sq] using h

/-- The empty-set Fourier coefficient equals the expectation: $\hat{f}(\emptyset) = E[f]$. -/
theorem pBiasedFourierCoeff_empty (p : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedFourierCoeff p f ∅ = bernoulliAverage p f := by
  simp [pBiasedFourierCoeff, pBiasedInner]

/-- Parseval's variance identity: $\mathrm{var}(f) = \sum_{S \ne \emptyset} \hat{f}(S)^2$
(`main.tex:132`). -/
theorem pBiasedVar_eq_sum_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    pBiasedVar p f = ∑ S ∈ Finset.univ.erase ∅, pBiasedFourierCoeff p f S ^ 2 := by
  have hvar : pBiasedVar p f =
      bernoulliAverage p (fun x ↦ f x ^ 2) - bernoulliAverage p f ^ 2 := by
    unfold pBiasedVar
    have hexp : (fun x ↦ (f x - bernoulliAverage p f) ^ 2) =
        fun x ↦ f x ^ 2 - (2 * bernoulliAverage p f) * f x + bernoulliAverage p f ^ 2 := by
      funext x; ring
    rw [hexp, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
      bernoulliAverage_const]
    ring
  rw [hvar, ← pBiasedLpNorm_two_sq hp0.le hp1.le, pBiased_parseval hp0 hp1,
    ← pBiasedFourierCoeff_empty p f]
  have hsplit := Finset.add_sum_erase Finset.univ (fun S ↦ pBiasedFourierCoeff p f S ^ 2)
    (Finset.mem_univ (∅ : Finset ι))
  linarith

theorem pBiasedVar_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    0 ≤ pBiasedVar p f :=
  bernoulliAverage_nonneg hp0 hp1 fun _ ↦ sq_nonneg _

theorem pBiasedVar_le_supNorm_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    pBiasedVar p f ≤ supNorm f ^ 2 := by
  have hvar : pBiasedVar p f =
      bernoulliAverage p (fun x ↦ f x ^ 2) - bernoulliAverage p f ^ 2 := by
    unfold pBiasedVar
    have hexp : (fun x ↦ (f x - bernoulliAverage p f) ^ 2) =
        fun x ↦ f x ^ 2 - (2 * bernoulliAverage p f) * f x + bernoulliAverage p f ^ 2 := by
      funext x; ring
    rw [hexp, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
      bernoulliAverage_const]
    ring
  have hle : bernoulliAverage p (fun x ↦ f x ^ 2) ≤ supNorm f ^ 2 := by
    calc bernoulliAverage p (fun x ↦ f x ^ 2)
        ≤ bernoulliAverage p (fun _ ↦ supNorm f ^ 2) := by
          refine bernoulliAverage_mono hp0 hp1 fun x ↦ ?_
          rw [← sq_abs (f x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNorm f x) 2
      _ = supNorm f ^ 2 := bernoulliAverage_const p _
  nlinarith [sq_nonneg (bernoulliAverage p f)]

/-! ### Lemma `lemma_expectation_spectrum` part (i) and $L^1$/$L^2$ influence identities -/

/-- Lemma `lemma_expectation_spectrum` part (i) (`main.tex:239-246`):
$\widehat{f_i}(S) = \hat{f}(S)$ if $i \in S$ and $0$ otherwise. -/
theorem lemma_expectation_spectrum_i {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    pBiasedFourierCoeff p (coordDiff p i f) S =
      if i ∈ S then pBiasedFourierCoeff p f S else 0 := by
  have hexp : ∀ x, coordDiff p i f x =
      ∑ T : Finset ι, (if i ∈ T then pBiasedFourierCoeff p f T else 0) * pBiasedChi p T x := by
    intro x
    have hf := pBiased_fourier_expansion hp0 hp1 f
    have hce : coordExpect p i f x =
        ∑ T : Finset ι, pBiasedFourierCoeff p f T * coordExpect p i (pBiasedChi p T) x := by
      unfold coordExpect
      rw [hf (tauMinus i x), hf (tauPlus i x), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ by ring
    unfold coordDiff
    rw [hf x, hce, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [coordExpect_pBiasedChi hp0 hp1 i T x]
    split_ifs <;> ring
  conv_lhs => unfold pBiasedFourierCoeff pBiasedInner
  have hfun : (fun x ↦ coordDiff p i f x * pBiasedChi p S x) =
      fun x ↦ ∑ T : Finset ι,
        (if i ∈ T then pBiasedFourierCoeff p f T else 0) *
          (pBiasedChi p T x * pBiasedChi p S x) := by
    funext x
    rw [hexp x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hfun, bernoulliAverage_sum]
  have hterm : ∀ T : Finset ι,
      bernoulliAverage p (fun x ↦ (if i ∈ T then pBiasedFourierCoeff p f T else 0) *
          (pBiasedChi p T x * pBiasedChi p S x)) =
        if T = S then (if i ∈ T then pBiasedFourierCoeff p f T else 0) else 0 := by
    intro T
    rw [bernoulliAverage_const_mul]
    have ho : bernoulliAverage p (fun x ↦ pBiasedChi p T x * pBiasedChi p S x) =
        if T = S then 1 else 0 := pBiasedChi_orthonormal hp0 hp1 T S
    rw [ho]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Parseval identity for $f_i$: $\|f_i\|_2^2 = \sum_{S \ni i} \hat{f}(S)^2$ (`main.tex:318`). -/
theorem pBiasedLpNorm_two_sq_coordDiff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S), pBiasedFourierCoeff p f S ^ 2 := by
  rw [pBiased_parseval hp0 hp1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [lemma_expectation_spectrum_i hp0 hp1 i f S]
  split_ifs <;> simp

/-- Total $L^2$ influence identity: $\sum_i \|f_i\|_2^2 = \sum_S |S| \hat{f}(S)^2$
(`main.tex:323`). -/
theorem sum_pBiasedLpNorm_two_sq_coordDiff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    ∑ i : ι, pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 =
      ∑ S : Finset ι, (S.card : ℝ) * pBiasedFourierCoeff p f S ^ 2 := by
  simp_rw [pBiasedLpNorm_two_sq_coordDiff hp0 hp1, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by
    ext i; simp
  rw [hfilt]

/-- Exact $L^1$ influence formula:
$\|f - E_i[f]\|_1 = 2 p (1 - p) \|f \circ \tau_i^+ - f \circ \tau_i^-\|_1$. -/
theorem pBiasedL1Influence_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    pBiasedL1Influence p i f =
      2 * p * (1 - p) * bernoulliAverage p (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  unfold pBiasedL1Influence
  rw [pBiasedLpNorm_one]
  have hpt : (fun x ↦ |coordDiff p i f x|) =
      fun x ↦ (pBiasedSigma p / 2 * |f (tauPlus i x) - f (tauMinus i x)|) *
        |(if x i then √((1 - p) / p) else -√(p / (1 - p)))| := by
    funext x
    rw [lemma_expectation_spectrum_ii hp0 hp1 i f x, abs_mul, abs_mul,
      abs_of_pos (half_pos (pBiasedSigma_pos hp0 hp1))]
    rfl
  rw [hpt, bernoulliAverage_mul_of_indep p i
    (h := fun b ↦ |if b then √((1 - p) / p) else -√(p / (1 - p))|)]
  · rw [bernoulliAverage_const_mul]
    have habs_chi : (1 - p) * |-√(p / (1 - p))| + p * |√((1 - p) / p)| = pBiasedSigma p := by
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_div hp0.le, Real.sqrt_div h1p.le]
      unfold pBiasedSigma
      rw [Real.sqrt_mul hp0.le]
      have hsp : √p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      have hs1p : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      field_simp
      rw [Real.sq_sqrt hp0.le, Real.sq_sqrt h1p.le]
      ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [habs_chi]
    have hsq := pBiasedSigma_sq hp0.le hp1.le
    calc pBiasedSigma p / 2 * bernoulliAverage p (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) *
          pBiasedSigma p
        = pBiasedSigma p ^ 2 / 2 *
            bernoulliAverage p (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) := by ring
      _ = 2 * p * (1 - p) *
            bernoulliAverage p (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) := by
          rw [hsq]; ring
  · intro x b
    simp [tauPlus, tauMinus]

/-- Exact $L^2$ influence formula:
$\|f - E_i[f]\|_2^2 = p (1 - p) E[(f \circ \tau_i^+ - f \circ \tau_i^-)^2]$. -/
theorem pBiasedLpNorm_two_sq_coordDiff_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 =
      p * (1 - p) * bernoulliAverage p (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [pBiasedLpNorm_two_sq hp0.le hp1.le]
  have hpt : (fun x ↦ coordDiff p i f x ^ 2) =
      fun x ↦ ((pBiasedSigma p / 2) ^ 2 * (f (tauPlus i x) - f (tauMinus i x)) ^ 2) *
        ((if x i then √((1 - p) / p) else -√(p / (1 - p))) ^ 2) := by
    funext x
    rw [lemma_expectation_spectrum_ii hp0 hp1 i f x]
    unfold pBiasedChiSingle
    ring
  rw [hpt, bernoulliAverage_mul_of_indep p i
    (h := fun b ↦ (if b then √((1 - p) / p) else -√(p / (1 - p))) ^ 2)]
  · rw [bernoulliAverage_const_mul]
    have hsq_chi : (1 - p) * (-√(p / (1 - p))) ^ 2 + p * (√((1 - p) / p)) ^ 2 = 1 := by
      rw [neg_sq, Real.sq_sqrt (div_nonneg hp0.le h1p.le),
        Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
      field_simp [hp0.ne', h1p.ne']
      ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsq_chi, mul_one]
    have hsq := pBiasedSigma_sq hp0.le hp1.le
    calc (pBiasedSigma p / 2) ^ 2 *
          bernoulliAverage p (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2)
        = pBiasedSigma p ^ 2 / 4 *
            bernoulliAverage p (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2) := by ring
      _ = p * (1 - p) *
            bernoulliAverage p (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2) := by
          rw [hsq]; ring
  · intro x b
    simp [tauPlus, tauMinus]

/-- For every coordinate `i`, $\|f^{(i)}\|_2^2 \le \|f\|_\infty \cdot \|f^{(i)}\|_1$
(the Hölder bound behind Equation `equation_real_kkl_bounded`, `main.tex:80-85`). -/
theorem pBiasedLpNorm_two_sq_coordDiff_le_supNorm_mul_l1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 ≤ supNorm f * pBiasedL1Influence p i f := by
  rw [pBiasedLpNorm_two_sq_coordDiff_eq hp0 hp1 i f, pBiasedL1Influence_eq hp0 hp1 i f]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hle : bernoulliAverage p (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2) ≤
      2 * supNorm f * bernoulliAverage p (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) := by
    rw [← bernoulliAverage_const_mul]
    refine bernoulliAverage_mono hp0.le hp1.le fun x ↦ ?_
    have hdiff : |f (tauPlus i x) - f (tauMinus i x)| ≤ 2 * supNorm f := by
      calc |f (tauPlus i x) - f (tauMinus i x)|
          ≤ |f (tauPlus i x)| + |f (tauMinus i x)| := abs_sub _ _
        _ ≤ supNorm f + supNorm f := add_le_add (abs_le_supNorm f _) (abs_le_supNorm f _)
        _ = 2 * supNorm f := by ring
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0.le h1p.le
  nlinarith

/-- For a $\{-1, 1\}$-valued function at $p = 1/2$, $\|f^{(i)}\|_2^2 = \|f^{(i)}\|_1$
(`main.tex:79`). -/
theorem pBiasedLpNorm_two_sq_coordDiff_eq_l1_of_sign {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    pBiasedLpNorm (1 / 2) 2 (coordDiff (1 / 2) i f) ^ 2 = pBiasedL1Influence (1 / 2) i f := by
  rw [pBiasedLpNorm_two_sq_coordDiff_eq (by norm_num) (by norm_num) i f,
    pBiasedL1Influence_eq (by norm_num) (by norm_num) i f]
  have hpt : (fun x ↦ (f (tauPlus i x) - f (tauMinus i x)) ^ 2) =
      fun x ↦ 2 * |f (tauPlus i x) - f (tauMinus i x)| := by
    funext x
    rcases hf (tauPlus i x) with h1 | h1 <;> rcases hf (tauMinus i x) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  rw [hpt, bernoulliAverage_const_mul]
  ring

/-! ### Smoothing operator `T_δ`: algebraic properties and Markov kernel representation -/

theorem pBiasedFourierCoeff_noiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    pBiasedFourierCoeff p (pBiasedNoiseOp p δ f) S = δ ^ S.card * pBiasedFourierCoeff p f S := by
  conv_lhs => unfold pBiasedFourierCoeff pBiasedInner pBiasedNoiseOp
  have hfun : (fun x ↦ (∑ T : Finset ι,
        δ ^ T.card * pBiasedFourierCoeff p f T * pBiasedChi p T x) * pBiasedChi p S x) =
      fun x ↦ ∑ T : Finset ι,
        (δ ^ T.card * pBiasedFourierCoeff p f T) * (pBiasedChi p T x * pBiasedChi p S x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hfun, bernoulliAverage_sum]
  have hterm : ∀ T : Finset ι,
      bernoulliAverage p (fun x ↦ (δ ^ T.card * pBiasedFourierCoeff p f T) *
          (pBiasedChi p T x * pBiasedChi p S x)) =
        if T = S then δ ^ T.card * pBiasedFourierCoeff p f T else 0 := by
    intro T
    rw [bernoulliAverage_const_mul]
    have ho : bernoulliAverage p (fun x ↦ pBiasedChi p T x * pBiasedChi p S x) =
        if T = S then 1 else 0 := pBiasedChi_orthonormal hp0 hp1 T S
    rw [ho]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

theorem pBiasedNoiseOp_noiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ₁ δ₂ : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedNoiseOp p δ₁ (pBiasedNoiseOp p δ₂ f) = pBiasedNoiseOp p (δ₁ * δ₂) f := by
  funext x
  change ∑ S : Finset ι, δ₁ ^ S.card * pBiasedFourierCoeff p (pBiasedNoiseOp p δ₂ f) S *
      pBiasedChi p S x =
    ∑ S : Finset ι, (δ₁ * δ₂) ^ S.card * pBiasedFourierCoeff p f S * pBiasedChi p S x
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pBiasedFourierCoeff_noiseOp hp0 hp1 δ₂ f S, mul_pow]
  ring

theorem pBiasedNoiseOp_zero (p : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p 0 f x = bernoulliAverage p f := by
  unfold pBiasedNoiseOp
  rw [Finset.sum_eq_single (∅ : Finset ι)]
  · simp [pBiasedFourierCoeff_empty]
  · intro S _ hS
    have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [zero_pow hcard]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pBiasedNoiseOp_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    pBiasedNoiseOp p 1 f = f := by
  funext x
  rw [pBiased_fourier_expansion hp0 hp1 f x]
  unfold pBiasedNoiseOp
  refine Finset.sum_congr rfl fun S _ ↦ by simp

theorem pBiasedInner_noiseOp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p δ f) ^ 2 =
      pBiasedInner p (pBiasedNoiseOp p (δ ^ 2) f) f := by
  rw [pBiased_parseval hp0 hp1, pBiased_plancherel hp0 hp1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pBiasedFourierCoeff_noiseOp hp0 hp1 δ f S,
    pBiasedFourierCoeff_noiseOp hp0 hp1 (δ ^ 2) f S, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm 2 S.card]
  ring

theorem pBiasedLpNorm_two_sq_noiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p 2 (pBiasedNoiseOp p δ f) ^ 2 =
      ∑ S : Finset ι, δ ^ (2 * S.card) * pBiasedFourierCoeff p f S ^ 2 := by
  rw [pBiased_parseval hp0 hp1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pBiasedFourierCoeff_noiseOp hp0 hp1 δ f S, mul_pow, ← pow_mul, mul_comm S.card 2]

theorem sum_pBiasedKernel_right (p δ : ℝ) (x : ι → Bool) :
    ∑ y : ι → Bool, pBiasedKernel p δ x y = 1 := by
  unfold pBiasedKernel
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) ↦ pBiasedKernelSingle p δ (x i) b)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  exact sum_pBiasedKernelSingle_right p δ (x i)

theorem sum_bernoulliWeight_mul_pBiasedKernel (p δ : ℝ) (y : ι → Bool) :
    ∑ x : ι → Bool, bernoulliWeight p x * pBiasedKernel p δ x y = bernoulliWeight p y := by
  simp_rw [pBiasedKernel_reversible p δ, ← Finset.mul_sum, sum_pBiasedKernel_right, mul_one]

/-- Markov kernel representation of the $p$-biased smoothing operator $T_\delta$. -/
theorem pBiasedNoiseOp_eq_markov {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p δ f x = ∑ y : ι → Bool, pBiasedKernel p δ x y * f y := by
  have hchi1 := pBiased_mean_chiSingle hp0 hp1
  have hsingle : ∀ (i : ι) (S : Finset ι),
      ∑ b : Bool, pBiasedKernelSingle p δ (x i) b *
        (if i ∈ S then (if b then √((1 - p) / p) else -√(p / (1 - p))) else 1) =
      (if i ∈ S then δ * pBiasedChiSingle p i x else 1) := by
    intro i S
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, pBiasedKernelSingle, pBiasedChiSingle]
      cases hx : x i <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      · linear_combination (1 - δ) * hchi1
      · linear_combination (1 - δ) * hchi1
    · simp only [hi, ↓reduceIte, mul_one]
      rw [add_comm]
      exact sum_pBiasedKernelSingle_right p δ (x i)
  have hon_chi : ∀ S : Finset ι,
      ∑ y : ι → Bool, pBiasedKernel p δ x y * pBiasedChi p S y =
        δ ^ S.card * pBiasedChi p S x := by
    intro S
    have hpt : ∀ y : ι → Bool,
        pBiasedKernel p δ x y * pBiasedChi p S y =
          ∏ i : ι, pBiasedKernelSingle p δ (x i) (y i) *
            (if i ∈ S then (if y i then √((1 - p) / p) else -√(p / (1 - p))) else 1) := by
      intro y
      unfold pBiasedKernel pBiasedChi
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
      rfl
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) ↦
      pBiasedKernelSingle p δ (x i) b *
        (if i ∈ S then (if b then √((1 - p) / p) else -√(p / (1 - p))) else 1))]
    simp_rw [hsingle]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  have hf := pBiased_fourier_expansion hp0 hp1 f
  have hrhs : ∑ y : ι → Bool, pBiasedKernel p δ x y * f y =
      ∑ y : ι → Bool, ∑ S : Finset ι,
        pBiasedFourierCoeff p f S * (pBiasedKernel p δ x y * pBiasedChi p S y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hf y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hrhs, Finset.sum_comm]
  unfold pBiasedNoiseOp
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, hon_chi S]
  ring

theorem pBiasedNoiseOp_of_isEmpty [IsEmpty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p δ f x = f x := by
  rw [pBiasedNoiseOp_eq_markov hp0 hp1 δ f x, Fintype.sum_subsingleton _ x]
  simp [pBiasedKernel]

/-- For $0 \le \delta \le 1$ and $q \ge 1$, the $p$-biased smoothing operator $T_\delta$ is a
contraction on $L^q(\mu_p)$: $\|T_\delta f\|_q \le \|f\|_q$. -/
theorem pBiasedLpNorm_noiseOp_le {p δ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq : 1 ≤ q) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q (pBiasedNoiseOp p δ f) ≤ pBiasedLpNorm p q f := by
  have hq0 : 0 < q := by linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_rpow hq
  have hpt : ∀ x : ι → Bool,
      |pBiasedNoiseOp p δ f x| ^ q ≤ ∑ y : ι → Bool, pBiasedKernel p δ x y * |f y| ^ q := by
    intro x
    rw [pBiasedNoiseOp_eq_markov hp0 hp1 δ f x]
    have habs : |∑ y : ι → Bool, pBiasedKernel p δ x y * f y| ≤
        ∑ y : ι → Bool, pBiasedKernel p δ x y * |f y| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pBiasedKernel_nonneg hp0.le hp1.le hδ0 hδ1 x y)]
    have hj := hconv.map_sum_le (t := Finset.univ)
      (w := fun y ↦ pBiasedKernel p δ x y) (p := fun y ↦ |f y|)
      (fun y _ ↦ pBiasedKernel_nonneg hp0.le hp1.le hδ0 hδ1 x y)
      (sum_pBiasedKernel_right p δ x)
      (fun y _ ↦ abs_nonneg _)
    simp only [smul_eq_mul] at hj
    exact (Real.rpow_le_rpow (abs_nonneg _) habs hq0.le).trans hj
  have hsum : bernoulliAverage p (fun x ↦ |pBiasedNoiseOp p δ f x| ^ q) ≤
      bernoulliAverage p (fun y ↦ |f y| ^ q) := by
    calc bernoulliAverage p (fun x ↦ |pBiasedNoiseOp p δ f x| ^ q)
        ≤ bernoulliAverage p (fun x ↦ ∑ y : ι → Bool, pBiasedKernel p δ x y * |f y| ^ q) :=
          bernoulliAverage_mono hp0.le hp1.le hpt
      _ = ∑ x : ι → Bool, ∑ y : ι → Bool,
            (bernoulliWeight p x * pBiasedKernel p δ x y) * |f y| ^ q := by
          unfold bernoulliAverage
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : ι → Bool, (∑ x : ι → Bool, bernoulliWeight p x * pBiasedKernel p δ x y) *
            |f y| ^ q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
      _ = bernoulliAverage p (fun y ↦ |f y| ^ q) := by
          unfold bernoulliAverage
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sum_bernoulliWeight_mul_pBiasedKernel]
  unfold pBiasedLpNorm
  exact Real.rpow_le_rpow
    (bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hsum (inv_nonneg.mpr hq0.le)

/-- At $p = 1/2$, the $p$-biased smoothing operator coincides with `Cslib.BitString.noiseOp`. -/
theorem pBiasedNoiseOp_one_half (δ : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedNoiseOp (1 / 2) δ f = Cslib.BitString.noiseOp δ f := by
  funext x
  rw [pBiasedNoiseOp_eq_markov (by norm_num) (by norm_num) δ f x]
  unfold Cslib.BitString.noiseOp bernoulliAverage bernoulliWeight
  have hbij : ∑ y : ι → Bool, pBiasedKernel (1 / 2) δ x y * f y =
      ∑ P : ι → Bool, pBiasedKernel (1 / 2) δ x (x + P) * f (x + P) :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ pBiasedKernel (1 / 2) δ x y * f y)).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  unfold pBiasedKernel pBiasedKernelSingle
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi : (x + P) i = (x i ^^ P i) := Bool.add_eq_xor (x i) (P i)
  rw [hxi]
  cases x i <;> cases P i <;> simp <;> ring

/-- Bit-negation symmetry of `bernoulliAverage`: flipping all bits swaps `p` and `1 - p`. -/
theorem bernoulliAverage_not (p : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p f = bernoulliAverage (1 - p) (fun x ↦ f (fun i ↦ !(x i))) := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x i ↦ !(x i)
      invFun := fun x i ↦ !(x i)
      left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
      right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
  unfold bernoulliAverage
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  unfold bernoulliWeight
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (if !(x i) then p else 1 - p) = if x i then 1 - p else 1 - (1 - p)
  cases x i <;> simp

/-- Bit-negation symmetry of `pBiasedLpNorm`: flipping all bits swaps `p` and `1 - p`. -/
theorem pBiasedLpNorm_not (p q : ℝ) (f : (ι → Bool) → ℝ) :
    pBiasedLpNorm p q f = pBiasedLpNorm (1 - p) q (fun x ↦ f (fun i ↦ !(x i))) := by
  unfold pBiasedLpNorm
  rw [bernoulliAverage_not]

/-- Bit-negation symmetry of `pBiasedNoiseOp`: flipping all bits swaps `p` and `1 - p`. -/
theorem pBiasedNoiseOp_not {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p δ f (fun i ↦ !(x i)) =
      pBiasedNoiseOp (1 - p) δ (fun y ↦ f (fun i ↦ !(y i))) x := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun y i ↦ !(y i)
      invFun := fun y i ↦ !(y i)
      left_inv := fun y ↦ funext fun i ↦ Bool.not_not (y i)
      right_inv := fun y ↦ funext fun i ↦ Bool.not_not (y i) }
  rw [pBiasedNoiseOp_eq_markov hp0 hp1, pBiasedNoiseOp_eq_markov (sub_pos.mpr hp1) (by linarith)]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  unfold pBiasedKernel pBiasedKernelSingle
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (if (!x i) = (!y i) then δ else 0) + (1 - δ) * (if !y i then p else 1 - p) =
    (if x i = y i then δ else 0) + (1 - δ) * (if y i then 1 - p else 1 - (1 - p))
  cases x i <;> cases y i <;> simp

/-- Single-bit expectation under the $p$-biased measure on `Unit → Bool`. -/
theorem bernoulliAverage_unit (p : ℝ) (f : (Unit → Bool) → ℝ) :
    bernoulliAverage p f = (1 - p) * f (fun _ ↦ false) + p * f (fun _ ↦ true) := by
  unfold bernoulliAverage bernoulliWeight
  rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm, Fintype.sum_bool]
  have eF : (Equiv.funUnique Unit Bool).symm false = fun _ ↦ false := rfl
  have eT : (Equiv.funUnique Unit Bool).symm true = fun _ ↦ true := rfl
  simp [eF, eT]
  ring

/-- Explicit formula for the $p$-biased noise operator on a single bit `Unit → Bool`. -/
theorem pBiasedNoiseOp_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ)
    (f : (Unit → Bool) → ℝ) (b : Bool) :
    pBiasedNoiseOp p δ f (fun _ ↦ b) =
      ((if b = false then δ else 0) + (1 - δ) * (1 - p)) * f (fun _ ↦ false) +
      ((if b = true then δ else 0) + (1 - δ) * p) * f (fun _ ↦ true) := by
  rw [pBiasedNoiseOp_eq_markov hp0 hp1, ← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm,
    Fintype.sum_bool]
  have eF : (Equiv.funUnique Unit Bool).symm false = fun _ ↦ false := rfl
  have eT : (Equiv.funUnique Unit Bool).symm true = fun _ ↦ true := rfl
  simp only [eF, eT, pBiasedKernel, Fintype.prod_unique, pBiasedKernelSingle, Bool.false_eq_true,
    ↓reduceIte]
  ring

end FiniteSpace

section ReindexAndSumElim

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem pBiasedLpNorm_reindex (e : ι ≃ κ) (p q : ℝ) (f : (κ → Bool) → ℝ) :
    pBiasedLpNorm p q (fun x : ι → Bool ↦ f (fun j ↦ x (e.symm j))) = pBiasedLpNorm p q f := by
  unfold pBiasedLpNorm
  rw [bernoulliAverage_reindex e p (fun y ↦ |f y| ^ q)]

theorem pBiasedNoiseOp_reindex (e : ι ≃ κ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (κ → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p δ (fun y : ι → Bool ↦ f (fun j ↦ y (e.symm j))) x =
      pBiasedNoiseOp p δ f (fun j ↦ x (e.symm j)) := by
  rw [pBiasedNoiseOp_eq_markov hp0 hp1, pBiasedNoiseOp_eq_markov hp0 hp1]
  let E : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp E (fun y ↦ pBiasedKernel p δ (fun j ↦ x (e.symm j)) y * f y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hE : E y = fun j ↦ y (e.symm j) := rfl
  rw [hE]
  congr 1
  unfold pBiasedKernel
  have hre : ∏ i : ι, pBiasedKernelSingle p δ (x i) (y i) =
      ∏ i : ι, pBiasedKernelSingle p δ (x (e.symm (e i))) (y (e.symm (e i))) :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  exact hre.trans (Equiv.prod_comp e
    (fun j ↦ pBiasedKernelSingle p δ (x (e.symm j)) (y (e.symm j))))

/-- On a disjoint union `ι ⊕ κ`, the $p$-biased noise operator acts independently on the two
coordinate blocks. -/
theorem pBiasedNoiseOp_sumElim {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (δ : ℝ) (f : (ι ⊕ κ → Bool) → ℝ) (x₁ : ι → Bool) (x₂ : κ → Bool) :
    pBiasedNoiseOp p δ f (Sum.elim x₁ x₂) =
      pBiasedNoiseOp p δ
        (fun y₁ ↦ pBiasedNoiseOp p δ (fun y₂ ↦ f (Sum.elim y₁ y₂)) x₂) x₁ := by
  rw [pBiasedNoiseOp_eq_markov hp0 hp1, pBiasedNoiseOp_eq_markov hp0 hp1]
  simp_rw [pBiasedNoiseOp_eq_markov hp0 hp1, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun y : (ι → Bool) × (κ → Bool) ↦
    pBiasedKernel p δ x₁ y.1 * (pBiasedKernel p δ x₂ y.2 * f (Sum.elim y.1 y.2)))]
  let E : (ι ⊕ κ → Bool) ≃ (ι → Bool) × (κ → Bool) := Equiv.sumArrowEquivProdArrow ι κ Bool
  rw [← Equiv.sum_comp E.symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hEy : E.symm y = Sum.elim y.1 y.2 := rfl
  rw [hEy, ← mul_assoc]
  congr 1
  unfold pBiasedKernel
  rw [Fintype.prod_sum_type]
  rfl

/-- Iterated $L^q$ norm on `ι ⊕ κ` under the $p$-biased measure. -/
theorem pBiasedLpNorm_sumElim {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : q ≠ 0)
    (f : (ι ⊕ κ → Bool) → ℝ) :
    pBiasedLpNorm p q f =
      pBiasedLpNorm p q (fun x₁ ↦ pBiasedLpNorm p q (fun x₂ ↦ f (Sum.elim x₁ x₂))) := by
  unfold pBiasedLpNorm
  rw [bernoulliAverage_sumElim]
  congr 1
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  congr 1
  dsimp only
  have hnn : 0 ≤ bernoulliAverage p (fun x₂ ↦ |f (Sum.elim x₁ x₂)| ^ q) :=
    bernoulliAverage_nonneg hp0 hp1 fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, inv_mul_cancel₀ hq,
    Real.rpow_one]

end ReindexAndSumElim

end Papers.arxiv_2406_10772
