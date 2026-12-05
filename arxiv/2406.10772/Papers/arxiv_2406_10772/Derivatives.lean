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

public import Papers.arxiv_2406_10772.RealKKL
public import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
public import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 5: Large Derivatives

This module formalizes Section 5 of Young and Pfister (arXiv:2406.10772):

* **Rossignol's Lemma** (`lemma_rossignol`, `deriv_bernoulliAverage_eq`): reusing
  `Cslib.BitString.hasDerivAt_bernoulliAverage`, relates $\frac{d}{dp} E_p[f]$ to
  $\sum_{i} E_p[f \circ \tau_i^+ - f \circ \tau_i^-]$.
* **Monotonicity and symmetry** (`two_mul_sum_pBiasedL1Influence_le_deriv_of_monotone`,
  `pBiasedL1Influence_eq_of_isPretransitive`, `eventually_deriv_ge_of_monotone_symmetric`):
  using `Cslib.BitString.aut` and `MulAction.IsPretransitive`, shows that uniformly bounded
  monotone transitive-symmetric sequences have large derivative
  $\frac{d}{dp} E_p[f_n] \ge \frac{9}{10b} \frac{1}{1 + |\ln(p/(1-p))|} \mathrm{var}(f_n) \ln n$.
* **Subsection 5.1: Conditions implying monotonicity** (`prodMeasureAvg`,
  `prodMeasureAvg_nonneg_iff`, `hasDerivAt_prodMeasureAvg_update`,
  `monotone_iff_forall_partialDeriv_nonneg`, plus the explicit $n = 1$ formulas): characterizes
  nonnegativity and monotonicity of $f$ via the heterogeneous product measure expectation
  $g(\underline{p}) = E_{\underline{p}}[f]$ and its partial derivatives.
* **Subsection 5.2: Weak conditions** (`IsWeaklyMonotone`, `IsWeaklySymmetric`,
  `IsWeaklyMonotoneSeq`, `IsWeaklySymmetricSeq`, `weak_monotone_symmetric_combined`,
  `eventually_deriv_ge_of_weak_condition`, `eventually_deriv_ge_of_weak_monotone_symmetric`):
  extends the asymptotic derivative lower bound to weakly monotone and weakly symmetric sequences.

## References

* A. J. Young and H. D. Pfister, *On the maximal $L^1$ influence of real-valued boolean
  functions*, arXiv:2406.10772 (2024), Section 5.
* R. Rossignol, *Threshold for monotone symmetric properties through a logarithmic Sobolev
  inequality*, Ann. Probab. 34(5) (2006), 1707–1725.
-/

public section

namespace Papers.arxiv_2406_10772

open Cslib.BitString Filter Set
open scoped BigOperators Topology

private theorem tauPlus_eq_update {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    tauPlus i x = Function.update x i true := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [tauPlus_apply_self]
  · simp [tauPlus_apply_of_ne hj, Function.update_of_ne hj]

private theorem tauMinus_eq_update {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    tauMinus i x = Function.update x i false := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [tauMinus_apply_self]
  · simp [tauMinus_apply_of_ne hj, Function.update_of_ne hj]

private theorem tauMinus_le_tauPlus {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    tauMinus i x ≤ tauPlus i x := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [tauMinus_apply_self, tauPlus_apply_self]
  · simp [tauMinus_apply_of_ne hj, tauPlus_apply_of_ne hj]

section RossignolAndSymmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rossignol's Lemma** (`main.tex:497-520`, citing Rossignol 2006):
the derivative in $p$ of the $p$-biased expectation $E_p[f]$ equals
$\sum_{i} E_p[f \circ \tau_i^+ - f \circ \tau_i^-]$. Directly recalls
`Cslib.BitString.hasDerivAt_bernoulliAverage`. -/
theorem lemma_rossignol (f : (ι → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun q ↦ bernoulliAverage q f)
      (∑ i : ι, bernoulliAverage p fun x ↦ f (tauPlus i x) - f (tauMinus i x)) p := by
  refine (hasDerivAt_bernoulliAverage f p).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  funext x
  rw [tauPlus_eq_update, tauMinus_eq_update]

/-- Derivative form of Rossignol's Lemma (`main.tex:500-502`). -/
theorem deriv_bernoulliAverage_eq (f : (ι → Bool) → ℝ) (p : ℝ) :
    deriv (fun q ↦ bernoulliAverage q f) p =
      ∑ i : ι, bernoulliAverage p fun x ↦ f (tauPlus i x) - f (tauMinus i x) :=
  (lemma_rossignol f p).deriv

/-- Derivative lower bound for monotone functions (`main.tex:531-535`):
for any monotone function $f : \{-1, 1\}^n \to \mathbb{R}$ and $0 < p < 1$,
$$\frac{d}{dp} E_p[f] \ge 2 \sum_{i} \|f - E_i[f]\|_1.$$ -/
theorem two_mul_sum_pBiasedL1Influence_le_deriv_of_monotone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    2 * ∑ i : ι, pBiasedL1Influence p i f ≤ deriv (fun q ↦ bernoulliAverage q f) p := by
  rw [deriv_bernoulliAverage_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pBiasedL1Influence_eq hp0 hp1 i f]
  have hdiff_nn : ∀ x : ι → Bool, 0 ≤ f (tauPlus i x) - f (tauMinus i x) := fun x ↦
    sub_nonneg.mpr (hf (tauMinus_le_tauPlus i x))
  have habs_eq : (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) =
      fun x ↦ f (tauPlus i x) - f (tauMinus i x) :=
    funext fun x ↦ abs_of_nonneg (hdiff_nn x)
  rw [habs_eq]
  have havg_nn : 0 ≤ bernoulliAverage p fun x ↦ f (tauPlus i x) - f (tauMinus i x) :=
    bernoulliAverage_nonneg hp0.le hp1.le hdiff_nn
  have h4p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  calc 2 * (2 * p * (1 - p) * bernoulliAverage p fun x ↦ f (tauPlus i x) - f (tauMinus i x))
      = (4 * p * (1 - p)) * bernoulliAverage p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
        ring
    _ ≤ 1 * bernoulliAverage p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) :=
        mul_le_mul_of_nonneg_right h4p havg_nn
    _ = bernoulliAverage p fun x ↦ f (tauPlus i x) - f (tauMinus i x) := one_mul _

/-- Automorphisms of $f$ preserve the $L^1$ norm of coordinate differences
$\|f \circ \tau_i^+ - f \circ \tau_i^-\|_1$ (`main.tex:536-542`). -/
theorem pBiasedLpNorm_coordStep_apply_of_mem_aut (p : ℝ)
    {f : (ι → Bool) → ℝ} {π : Equiv.Perm ι} (hπ : π ∈ aut f) (i : ι) :
    pBiasedLpNorm p 1 (fun x ↦ f (tauPlus (π i) x) - f (tauMinus (π i) x)) =
      pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
  rw [pBiasedLpNorm_one p, pBiasedLpNorm_one p]
  have hre := bernoulliAverage_reindex π p
    (fun x ↦ |f (tauPlus (π i) x) - f (tauMinus (π i) x)|)
  rw [← hre]
  congr 1
  funext x
  have hplus : f (tauPlus (π i) (fun j ↦ x (π.symm j))) = f (tauPlus i x) := by
    have h1 := (mem_aut.mp hπ) (tauPlus (π i) (fun j ↦ x (π.symm j)))
    rw [← h1]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [tauPlus_apply_self]
    · have hne : π j ≠ π i := fun h ↦ hj (π.injective h)
      simp [tauPlus_apply_of_ne hj, tauPlus_apply_of_ne hne]
  have hminus : f (tauMinus (π i) (fun j ↦ x (π.symm j))) = f (tauMinus i x) := by
    have h1 := (mem_aut.mp hπ) (tauMinus (π i) (fun j ↦ x (π.symm j)))
    rw [← h1]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [tauMinus_apply_self]
    · have hne : π j ≠ π i := fun h ↦ hj (π.injective h)
      simp [tauMinus_apply_of_ne hj, tauMinus_apply_of_ne hne]
  rw [hplus, hminus]

/-- Automorphisms of $f$ preserve $p$-biased $L^1$ influences (`main.tex:536-542`). -/
theorem pBiasedL1Influence_apply_of_mem_aut {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → ℝ} {π : Equiv.Perm ι} (hπ : π ∈ aut f) (i : ι) :
    pBiasedL1Influence p (π i) f = pBiasedL1Influence p i f := by
  rw [pBiasedL1Influence_eq hp0 hp1 (π i) f, pBiasedL1Influence_eq hp0 hp1 i f,
    ← pBiasedLpNorm_one p, ← pBiasedLpNorm_one p,
    pBiasedLpNorm_coordStep_apply_of_mem_aut p hπ i]

/-- All coordinates of a transitive-symmetric real-valued Boolean function have the same $p$-biased
$L^1$ influence (`main.tex:536-542`). -/
theorem pBiasedL1Influence_eq_of_isPretransitive {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) [MulAction.IsPretransitive (aut f) ι] (i j : ι) :
    pBiasedL1Influence p i f = pBiasedL1Influence p j f := by
  obtain ⟨⟨π, hπ⟩, rfl⟩ := MulAction.exists_smul_eq (aut f) i j
  exact (pBiasedL1Influence_apply_of_mem_aut hp0 hp1 hπ i).symm

/-- For a transitive-symmetric function on `Fin n`, the sum of $L^1$ influences equals
`n * maxL1Influence p f`. -/
theorem sum_pBiasedL1Influence_eq_card_mul_max {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) [MulAction.IsPretransitive (aut f) (Fin n)] :
    ∑ i : Fin n, pBiasedL1Influence p i f = (n : ℝ) * maxL1Influence p f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hi0 : Fin n := ⟨0, hn⟩
    have hc : ∀ i : Fin n, pBiasedL1Influence p i f = pBiasedL1Influence p hi0 f := fun i ↦
      pBiasedL1Influence_eq_of_isPretransitive hp0 hp1 f i hi0
    rw [maxL1Influence_eq_of_const hn f (pBiasedL1Influence p hi0 f) hc]
    calc ∑ i : Fin n, pBiasedL1Influence p i f
        = ∑ _ : Fin n, pBiasedL1Influence p hi0 f := Finset.sum_congr rfl fun i _ ↦ hc i
      _ = (n : ℝ) * pBiasedL1Influence p hi0 f := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Asymptotic derivative lower bound for bounded monotone symmetric sequences (`main.tex:543-547`):
for any uniformly bounded sequence of non-constant monotone transitive-symmetric functions
$f_n : \{-1, 1\}^n \to \mathbb{R}$ with $\|f_n\|_\infty \le b$, eventually
$$\frac{d}{dp} E_p[f_n] \ge \frac{9}{10b} \frac{1}{1 + |\ln(p/(1-p))|} \mathrm{var}(f_n) \ln n.$$ -/
theorem eventually_deriv_ge_of_monotone_symmetric {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hmono : ∀ n, Monotone (f n))
    (hsym : ∀ n, MulAction.IsPretransitive (aut (f n)) (Fin n))
    (hbound : ∀ n, supNorm (f n) ≤ b)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n)) :
    ∀ᶠ n : ℕ in atTop,
      (9 / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        pBiasedVar p (f n) * Real.log n ≤
        deriv (fun q ↦ bernoulliAverage q (f n)) p := by
  have hev := eventually_maxL1Influence_ge_of_bounded hp0 hp1 hb f hbound hvar_pos
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have : MulAction.IsPretransitive (aut (f n)) (Fin n) := hsym n
  have hderiv := two_mul_sum_pBiasedL1Influence_le_deriv_of_monotone hp0 hp1 (hmono n)
  rw [sum_pBiasedL1Influence_eq_card_mul_max hp0 hp1 (f n)] at hderiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmul : 2 * ((n : ℝ) * ((9 / 20 : ℝ) * (1 / b) *
      (1 / (1 + |Real.log (p / (1 - p))|)) *
      (pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ))))) ≤
      2 * ((n : ℝ) * maxL1Influence p (f n)) := by
    gcongr
  have hsimp : 2 * ((n : ℝ) * ((9 / 20 : ℝ) * (1 / b) *
      (1 / (1 + |Real.log (p / (1 - p))|)) *
      (pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ))))) =
      (9 / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        pBiasedVar p (f n) * Real.log (n : ℝ) := by
    field_simp [hn_pos.ne', hb.ne']
    ring
  linarith

end RossignolAndSymmetry

section MonotonicityConditions

/-! ### Subsection 5.1: Conditions implying monotonicity (`main.tex:550-584`) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product-measure weight $\mu_{\underline{p}}(x) = \prod_i \mu_i(x_i)$ with coordinate biases
`p : ι → ℝ` (`main.tex:552`). -/
def prodMeasureWeight (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p i else 1 - p i

/-- Expectation $g(\underline{p}) = E_{\underline{p}}[f]$ under the heterogeneous product measure
$\mu_1 \otimes \dots \otimes \mu_n$ (`main.tex:552-556`). -/
def prodMeasureAvg (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, prodMeasureWeight p x * f x

/-- For constant bias `fun _ ↦ p`, `prodMeasureAvg` agrees with `bernoulliAverage`. -/
theorem prodMeasureAvg_const (p : ℝ) (f : (ι → Bool) → ℝ) :
    prodMeasureAvg (fun _ ↦ p) f = bernoulliAverage p f := by
  rfl

omit [DecidableEq ι] in
/-- Product-measure weights are nonnegative for `p ∈ [0, 1]^ι`. -/
theorem prodMeasureWeight_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) (x : ι → Bool) :
    0 ≤ prodMeasureWeight p x := by
  unfold prodMeasureWeight
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

/-- Product-measure expectation preserves nonnegativity for `p ∈ [0, 1]^ι`. -/
theorem prodMeasureAvg_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ prodMeasureAvg p f := by
  unfold prodMeasureAvg
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (prodMeasureWeight_nonneg hp x) (hf x)

/-- Product-measure expectation is additive in `f`. -/
theorem prodMeasureAvg_add (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    prodMeasureAvg p (fun x ↦ f x + g x) = prodMeasureAvg p f + prodMeasureAvg p g := by
  simp only [prodMeasureAvg, mul_add, Finset.sum_add_distrib]

/-- Product-measure expectation commutes with subtraction in `f`. -/
theorem prodMeasureAvg_sub (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    prodMeasureAvg p (fun x ↦ f x - g x) = prodMeasureAvg p f - prodMeasureAvg p g := by
  simp only [prodMeasureAvg, mul_sub, Finset.sum_sub_distrib]

/-- Product-measure expectation commutes with scalar multiplication. -/
theorem prodMeasureAvg_const_mul (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    prodMeasureAvg p (fun x ↦ c * f x) = c * prodMeasureAvg p f := by
  simp only [prodMeasureAvg, Finset.mul_sum, mul_left_comm]

/-- Evaluating $g(\underline{p})$ at the deterministic corner `p_x i = if x i then 1 else 0`
recovers the pointwise value $f(x)$ (`main.tex:566`). -/
theorem prodMeasureAvg_indicator (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    prodMeasureAvg (fun i ↦ if x i then 1 else 0) f = f x := by
  unfold prodMeasureAvg prodMeasureWeight
  have hterm : ∀ y : ι → Bool,
      (∏ i : ι, if y i then (if x i then (1 : ℝ) else 0) else 1 - (if x i then 1 else 0)) =
        if y = x then 1 else 0 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      cases y i <;> simp
    · rw [ite_eq_right hyx]
      have hex : ∃ i : ι, y i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hxi : x i <;> cases hyi : y i <;> simp_all
  simp_rw [hterm]
  simp

/-- Nonnegativity characterization (`main.tex:566`): $g(\underline{p}) \ge 0$ for all
$\underline{p} \in [0, 1]^n$ if and only if $f(x) \ge 0$ for all $x \in \{-1, 1\}^n$. -/
theorem prodMeasureAvg_nonneg_iff (f : (ι → Bool) → ℝ) :
    (∀ p : ι → ℝ, (∀ i, p i ∈ Icc 0 1) → 0 ≤ prodMeasureAvg p f) ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun h x ↦ ?_, fun hf _ hp ↦ prodMeasureAvg_nonneg hp hf⟩
  have hmem : ∀ i : ι, (if x i then (1 : ℝ) else 0) ∈ Icc 0 1 := fun i ↦ by
    cases x i <;> simp
  have hval := h (fun i ↦ if x i then 1 else 0) hmem
  rwa [prodMeasureAvg_indicator] at hval

/-- If $h$ does not depend on coordinate $i$, then $E_{\underline{p}}[h]$ is independent of $p_i$
(`main.tex:573`). -/
theorem prodMeasureAvg_update_of_indep (p : ι → ℝ) (i : ι) (t : ℝ)
    {h : (ι → Bool) → ℝ} (hind : ∀ x b, h (Function.update x i b) = h x) :
    prodMeasureAvg (Function.update p i t) h = prodMeasureAvg p h := by
  have hsum_split : ∀ (q : ι → ℝ),
      prodMeasureAvg q h =
        (1 / 2 : ℝ) * ∑ x : ι → Bool,
          (∏ j ∈ Finset.univ.erase i, if x j then q j else 1 - q j) * h x := by
    intro q
    have e := sum_update_false_add_update_true i (fun x ↦ prodMeasureWeight q x * h x)
    have hpt : ∀ x : ι → Bool,
        prodMeasureWeight q (Function.update x i false) * h (Function.update x i false) +
          prodMeasureWeight q (Function.update x i true) * h (Function.update x i true) =
        (∏ j ∈ Finset.univ.erase i, if x j then q j else 1 - q j) * h x := by
      intro x
      have hW (b : Bool) : prodMeasureWeight q (Function.update x i b) =
          (if b then q i else 1 - q i) *
            ∏ j ∈ Finset.univ.erase i, if x j then q j else 1 - q j := by
        unfold prodMeasureWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hW false, hW true, hind x false, hind x true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hpt] at e
    unfold prodMeasureAvg
    linarith
  rw [hsum_split (Function.update p i t), hsum_split p]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Affine decomposition in coordinate $i$ (`main.tex:576`):
$E_{\underline{p}}[f] = E_{\underline{p}}[f \circ \tau_i^-] + p_i E_{\underline{p}}[f \circ \tau_i^+
- f \circ \tau_i^-]$. -/
theorem prodMeasureAvg_eq_affine (p : ι → ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    prodMeasureAvg p f =
      prodMeasureAvg p (fun x ↦ f (tauMinus i x)) +
        p i * prodMeasureAvg p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
  have e₁ := sum_update_false_add_update_true i (fun x ↦ prodMeasureWeight p x * f x)
  have e₂ := sum_update_false_add_update_true i (fun x ↦ prodMeasureWeight p x *
    (f (tauMinus i x) + p i * (f (tauPlus i x) - f (tauMinus i x))))
  have hW (x : ι → Bool) (b : Bool) : prodMeasureWeight p (Function.update x i b) =
      (if b then p i else 1 - p i) *
        ∏ j ∈ Finset.univ.erase i, if x j then p j else 1 - p j := by
    unfold prodMeasureWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hpt : ∀ x : ι → Bool,
      prodMeasureWeight p (Function.update x i false) * f (Function.update x i false) +
        prodMeasureWeight p (Function.update x i true) * f (Function.update x i true) =
      prodMeasureWeight p (Function.update x i false) *
          (f (tauMinus i (Function.update x i false)) +
            p i * (f (tauPlus i (Function.update x i false)) -
              f (tauMinus i (Function.update x i false)))) +
        prodMeasureWeight p (Function.update x i true) *
          (f (tauMinus i (Function.update x i true)) +
            p i * (f (tauPlus i (Function.update x i true)) -
              f (tauMinus i (Function.update x i true)))) := by
    intro x
    rw [hW x false, hW x true]
    simp only [tauPlus_eq_update, tauMinus_eq_update, Function.update_idem,
      Bool.false_eq_true, ↓reduceIte]
    ring
  have hsum_eq : ∑ x : ι → Bool, prodMeasureWeight p x * f x =
      ∑ x : ι → Bool, prodMeasureWeight p x *
        (f (tauMinus i x) + p i * (f (tauPlus i x) - f (tauMinus i x))) := by
    have h3 : (∑ x : ι → Bool, (prodMeasureWeight p (Function.update x i false) *
          f (Function.update x i false) +
        prodMeasureWeight p (Function.update x i true) * f (Function.update x i true))) =
      ∑ x : ι → Bool, (prodMeasureWeight p (Function.update x i false) *
          (f (tauMinus i (Function.update x i false)) +
            p i * (f (tauPlus i (Function.update x i false)) -
              f (tauMinus i (Function.update x i false)))) +
        prodMeasureWeight p (Function.update x i true) *
          (f (tauMinus i (Function.update x i true)) +
            p i * (f (tauPlus i (Function.update x i true)) -
              f (tauMinus i (Function.update x i true))))) :=
      Finset.sum_congr rfl fun x _ ↦ hpt x
    linarith
  calc prodMeasureAvg p f
      = prodMeasureAvg p (fun x ↦
          f (tauMinus i x) + p i * (f (tauPlus i x) - f (tauMinus i x))) := hsum_eq
    _ = prodMeasureAvg p (fun x ↦ f (tauMinus i x)) +
          p i * prodMeasureAvg p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
        rw [prodMeasureAvg_add, prodMeasureAvg_const_mul]

/-- Partial derivative formula for $g(\underline{p}) = E_{\underline{p}}[f]$ (`main.tex:580-581`):
$$\frac{\partial}{\partial p_i} g(\underline{p}) = E_{\underline{p}}[f \circ \tau_i^+ - f \circ
\tau_i^-].$$ -/
theorem hasDerivAt_prodMeasureAvg_update (f : (ι → Bool) → ℝ) (p : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ prodMeasureAvg (Function.update p i t) f)
      (prodMeasureAvg p fun x ↦ f (tauPlus i x) - f (tauMinus i x)) (p i) := by
  have hind_m : ∀ x b, f (tauMinus i (Function.update x i b)) = f (tauMinus i x) := fun x b ↦ by
    simp [tauMinus_eq_update]
  have hind_d : ∀ x b,
      (f (tauPlus i (Function.update x i b)) - f (tauMinus i (Function.update x i b))) =
        (f (tauPlus i x) - f (tauMinus i x)) := fun x b ↦ by
    simp [tauPlus_eq_update, tauMinus_eq_update]
  have hfun : (fun t ↦ prodMeasureAvg (Function.update p i t) f) =
      fun t ↦ prodMeasureAvg p (fun x ↦ f (tauMinus i x)) +
        t * prodMeasureAvg p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
    funext t
    rw [prodMeasureAvg_eq_affine (Function.update p i t) i f, Function.update_self,
      prodMeasureAvg_update_of_indep p i t hind_m,
      prodMeasureAvg_update_of_indep p i t hind_d]
  rw [hfun]
  have hd := ((hasDerivAt_id (p i)).mul_const
    (prodMeasureAvg p fun x ↦ f (tauPlus i x) - f (tauMinus i x))).const_add
    (prodMeasureAvg p fun x ↦ f (tauMinus i x))
  simpa using hd

/-- Partial derivative value of $g(\underline{p})$ in coordinate $i$. -/
theorem deriv_prodMeasureAvg_update_eq (f : (ι → Bool) → ℝ) (p : ι → ℝ) (i : ι) :
    deriv (fun t ↦ prodMeasureAvg (Function.update p i t) f) (p i) =
      prodMeasureAvg p fun x ↦ f (tauPlus i x) - f (tauMinus i x) :=
  (hasDerivAt_prodMeasureAvg_update f p i).deriv

/-- Monotonicity characterization via partial derivatives (`main.tex:583`):
$f : \{-1, 1\}^n \to \mathbb{R}$ is monotone if and only if
$\frac{\partial}{\partial p_i} g(\underline{p}) \ge 0$ for all $i$ and all
$\underline{p} \in [0, 1]^n$. -/
theorem monotone_iff_forall_partialDeriv_nonneg (f : (ι → Bool) → ℝ) :
    Monotone f ↔ ∀ (p : ι → ℝ), (∀ j, p j ∈ Icc 0 1) → ∀ i : ι,
      0 ≤ deriv (fun t ↦ prodMeasureAvg (Function.update p i t) f) (p i) := by
  simp_rw [deriv_prodMeasureAvg_update_eq]
  constructor
  · intro hf p hp i
    exact prodMeasureAvg_nonneg hp fun x ↦ sub_nonneg.mpr (hf (tauMinus_le_tauPlus i x))
  · intro h
    have hstep : ∀ (i : ι) (x : ι → Bool), f (tauMinus i x) ≤ f (tauPlus i x) := by
      intro i
      have hall := (prodMeasureAvg_nonneg_iff (fun x ↦ f (tauPlus i x) - f (tauMinus i x))).mp
        (fun p hp ↦ h p hp i)
      intro x
      linarith [hall x]
    -- Induct on the finite set of coordinates where x and y differ
    have hdiff_ind : ∀ (S : Finset ι) (x y : ι → Bool),
        x ≤ y → (∀ i, x i ≠ y i → i ∈ S) → f x ≤ f y := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro x y _ hS
        have hxy : x = y := funext fun i ↦ by
          by_contra hne
          exact Finset.notMem_empty i (hS i hne)
        rw [hxy]
      | insert a S ha ih =>
        intro x y hxy hS
        by_cases hax : x a = y a
        · exact ih x y hxy fun i hi ↦ by
            have hmem := hS i hi
            rcases Finset.mem_insert.mp hmem with rfl | hmemS
            · exact absurd hax hi
            · exact hmemS
        · have hxa : x a = false := by
            cases h1 : x a <;> cases h2 : y a
            · exact absurd (h1.trans h2.symm) hax
            · rfl
            · have hle := hxy a; rw [h1, h2] at hle; exact le_antisymm hle (Bool.false_le true)
            · exact absurd (h1.trans h2.symm) hax
          have hya : y a = true := by
            cases h2 : y a
            · exact absurd (hxa.trans h2.symm) hax
            · rfl
          let x' := tauPlus a x
          have hfx : f x ≤ f x' := by
            have hx_eq : tauMinus a x = x := by
              rw [tauMinus_eq_update]
              exact Function.update_eq_self_iff.mpr hxa.symm
            simpa only [hx_eq] using hstep a x
          have hx'y : x' ≤ y := by
            intro j
            by_cases hj : j = a
            · subst hj; simp [x', tauPlus_apply_self, hya]
            · simp only [x', tauPlus_apply_of_ne hj]; exact hxy j
          have hS' : ∀ i, x' i ≠ y i → i ∈ S := by
            intro i hi
            by_cases hia : i = a
            · subst hia
              exact absurd (by simp [x', tauPlus_apply_self, hya]) hi
            · have hne : x i ≠ y i := by simpa [x', tauPlus_apply_of_ne hia] using hi
              exact (Finset.mem_insert.mp (hS i hne)).resolve_left hia
          exact hfx.trans (ih x' y hx'y hS')
    intro x y hxy
    exact hdiff_ind Finset.univ x y hxy fun i _ ↦ Finset.mem_univ i

/-- Explicit $n = 1$ expectation formula (`main.tex:560`):
$g(p) = (1 - p) f(-1) + p f(1)$. -/
theorem bernoulliAverage_fin_one_eq (f : (Fin 1 → Bool) → ℝ) (p : ℝ) :
    bernoulliAverage p f = (1 - p) * f (fun _ ↦ false) + p * f (fun _ ↦ true) := by
  have h1 := bernoulliAverage_cons p f
  have h0_f : bernoulliAverage p (fun x : Fin 0 → Bool ↦ f (Fin.cons false x)) =
      f (fun _ ↦ false) := by
    have heq : (fun x : Fin 0 → Bool ↦ f (Fin.cons false x)) = fun _ ↦ f (fun _ ↦ false) := by
      funext x; congr 1; funext i; fin_cases i; rfl
    rw [heq, bernoulliAverage_const]
  have h0_t : bernoulliAverage p (fun x : Fin 0 → Bool ↦ f (Fin.cons true x)) =
      f (fun _ ↦ true) := by
    have heq : (fun x : Fin 0 → Bool ↦ f (Fin.cons true x)) = fun _ ↦ f (fun _ ↦ true) := by
      funext x; congr 1; funext i; fin_cases i; rfl
    rw [heq, bernoulliAverage_const]
  rw [h1, h0_f, h0_t]

/-- Explicit $n = 1$ derivative formula (`main.tex:562`):
$g'(p) = f(1) - f(-1)$. -/
theorem hasDerivAt_bernoulliAverage_fin_one (f : (Fin 1 → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun q ↦ bernoulliAverage q f) (f (fun _ ↦ true) - f (fun _ ↦ false)) p := by
  have hfun : (fun q ↦ bernoulliAverage q f) =
      fun q ↦ (1 - q) * f (fun _ ↦ false) + q * f (fun _ ↦ true) :=
    funext fun q ↦ bernoulliAverage_fin_one_eq f q
  rw [hfun]
  have h1 : HasDerivAt (fun q : ℝ ↦ (1 - q) * f (fun _ ↦ false)) (-f (fun _ ↦ false)) p := by
    simpa using ((hasDerivAt_id p).const_sub 1).mul_const (f (fun _ ↦ false))
  have h2 : HasDerivAt (fun q : ℝ ↦ q * f (fun _ ↦ true)) (f (fun _ ↦ true)) p := by
    simpa using (hasDerivAt_id p).mul_const (f (fun _ ↦ true))
  convert h1.fun_add h2 using 1
  ring

/-- Explicit $n = 1$ monotonicity characterization (`main.tex:564`):
$f$ on one bit is monotone iff $g'(p) \ge 0$. -/
theorem monotone_fin_one_iff_deriv_nonneg (f : (Fin 1 → Bool) → ℝ) (p : ℝ) :
    Monotone f ↔ 0 ≤ deriv (fun q ↦ bernoulliAverage q f) p := by
  rw [(hasDerivAt_bernoulliAverage_fin_one f p).deriv, sub_nonneg]
  constructor
  · intro hf; exact hf fun _ ↦ Bool.false_le true
  · intro h x y hxy
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hx, hy]
    cases hx0 : x 0 <;> cases hy0 : y 0
    · exact le_rfl
    · exact h
    · have hle := hxy 0; rw [hx0, hy0] at hle; exact absurd hle (by decide)
    · exact le_rfl

end MonotonicityConditions

section WeakConditions

/-! ### Subsection 5.2: Weak conditions (`main.tex:586-608`) -/

/-- Maximum coordinate difference $L^1$ norm $\max_i \|f \circ \tau_i^+ - f \circ \tau_i^-\|_1$
(`main.tex:592, 604`). -/
noncomputable def maxCoordDiffL1 (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)))
  else 0

/-- Relation between `maxL1Influence` and `maxCoordDiffL1`:
`maxL1Influence p f = 2 * p * (1 - p) * maxCoordDiffL1 p f` for $0 < p < 1$. -/
theorem maxL1Influence_eq_mul_maxCoordDiffL1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    maxL1Influence p f = 2 * p * (1 - p) * maxCoordDiffL1 p f := by
  have hc : 0 < 2 * p * (1 - p) := mul_pos (mul_pos two_pos hp0) (sub_pos.mpr hp1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxL1Influence_zero]; simp [maxCoordDiffL1]
  · refine le_antisymm ?_ ?_
    · have hnn : 0 ≤ 2 * p * (1 - p) * maxCoordDiffL1 p f := by
        refine mul_nonneg hc.le ?_
        unfold maxCoordDiffL1
        simp only [hn, ↓reduceDIte]
        have h0 : 0 ≤ pBiasedLpNorm p 1
            (fun x ↦ f (tauPlus ⟨0, hn⟩ x) - f (tauMinus ⟨0, hn⟩ x)) := by
          rw [pBiasedLpNorm_one p]
          exact bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ abs_nonneg _
        exact h0.trans (Finset.le_sup'
          (fun j : Fin n ↦ pBiasedLpNorm p 1 (fun x ↦ f (tauPlus j x) - f (tauMinus j x)))
          (Finset.mem_univ ⟨0, hn⟩))
      refine maxL1Influence_le_of_forall f hnn fun i ↦ ?_
      rw [pBiasedL1Influence_eq hp0 hp1 i f, ← pBiasedLpNorm_one p]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      unfold maxCoordDiffL1
      simp only [hn, ↓reduceDIte]
      exact Finset.le_sup'
        (fun j : Fin n ↦ pBiasedLpNorm p 1 (fun x ↦ f (tauPlus j x) - f (tauMinus j x)))
        (Finset.mem_univ i)
    · rw [← le_div_iff₀' hc]
      unfold maxCoordDiffL1
      simp only [hn, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [le_div_iff₀' hc]
      have hle := pBiasedL1Influence_le_maxL1Influence p f i
      rwa [pBiasedL1Influence_eq hp0 hp1 i f, ← pBiasedLpNorm_one p] at hle

/-- Weak monotonicity condition with parameter $\alpha > 0$ (`main.tex:596-600`):
$\sum_i E_p[f \circ \tau_i^+ - f \circ \tau_i^-] \ge
\alpha \sum_i \|f \circ \tau_i^+ - f \circ \tau_i^-\|_1$. -/
def IsWeaklyMonotone (p α : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : Prop :=
  0 < α ∧
    α * ∑ i : ι, pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) ≤
      ∑ i : ι, bernoulliAverage p (fun x ↦ f (tauPlus i x) - f (tauMinus i x))

/-- Weak symmetry condition with parameter $\beta > 0$ (`main.tex:601-605`):
$\sum_i \|f \circ \tau_i^+ - f \circ \tau_i^-\|_1 \ge
\beta n \max_i \|f \circ \tau_i^+ - f \circ \tau_i^-\|_1$. -/
def IsWeaklySymmetric (p β : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  0 < β ∧
    β * (n : ℝ) * maxCoordDiffL1 p f ≤
      ∑ i : Fin n, pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x))

/-- A sequence `{f_n}` is weakly monotone if `f_n` is eventually weakly monotone for some fixed
$\alpha > 0$ (`main.tex:606`). -/
def IsWeaklyMonotoneSeq (p : ℝ) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ) : Prop :=
  ∃ α : ℝ, ∀ᶠ n in atTop, IsWeaklyMonotone p α (f n)

/-- A sequence `{f_n}` is weakly symmetric if `f_n` is eventually weakly symmetric for some fixed
$\beta > 0$ (`main.tex:606`). -/
def IsWeaklySymmetricSeq (p : ℝ) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ) : Prop :=
  ∃ β : ℝ, ∀ᶠ n in atTop, IsWeaklySymmetric p β (f n)

/-- Constructor for `IsWeaklyMonotoneSeq`. -/
theorem isWeaklyMonotoneSeq_of_eventually {p α : ℝ} {f : ∀ n : ℕ, (Fin n → Bool) → ℝ}
    (h : ∀ᶠ n in atTop, IsWeaklyMonotone p α (f n)) : IsWeaklyMonotoneSeq p f := by
  unfold IsWeaklyMonotoneSeq
  exact ⟨α, h⟩

/-- Constructor for `IsWeaklySymmetricSeq`. -/
theorem isWeaklySymmetricSeq_of_eventually {p β : ℝ} {f : ∀ n : ℕ, (Fin n → Bool) → ℝ}
    (h : ∀ᶠ n in atTop, IsWeaklySymmetric p β (f n)) : IsWeaklySymmetricSeq p f := by
  unfold IsWeaklySymmetricSeq
  exact ⟨β, h⟩

/-- Every monotone function is weakly monotone with parameter $\alpha = 1$. -/
theorem monotone_isWeaklyMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    IsWeaklyMonotone p 1 f := by
  refine ⟨zero_lt_one, ?_⟩
  rw [one_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pBiasedLpNorm_one p]
  have habs : (fun x ↦ |f (tauPlus i x) - f (tauMinus i x)|) =
      fun x ↦ f (tauPlus i x) - f (tauMinus i x) :=
    funext fun x ↦ abs_of_nonneg (sub_nonneg.mpr (hf (tauMinus_le_tauPlus i x)))
  rw [habs]

/-- Every transitive-symmetric function on `Fin n` is weakly symmetric with $\beta = 1$. -/
theorem isPretransitive_isWeaklySymmetric (p : ℝ)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) [MulAction.IsPretransitive (aut f) (Fin n)] :
    IsWeaklySymmetric p 1 f := by
  refine ⟨zero_lt_one, ?_⟩
  rw [one_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxCoordDiffL1]
  · have hi0 : Fin n := ⟨0, hn⟩
    have hc : ∀ i : Fin n,
        pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) =
          pBiasedLpNorm p 1 (fun x ↦ f (tauPlus hi0 x) - f (tauMinus hi0 x)) := by
      intro i
      obtain ⟨⟨π, hπ⟩, hpi⟩ := MulAction.exists_smul_eq (aut f) hi0 i
      have hEq : π hi0 = i := hpi
      rw [← hEq]
      exact pBiasedLpNorm_coordStep_apply_of_mem_aut p hπ hi0
    have hmax : maxCoordDiffL1 p f =
        pBiasedLpNorm p 1 (fun x ↦ f (tauPlus hi0 x) - f (tauMinus hi0 x)) := by
      unfold maxCoordDiffL1
      simp only [hn, ↓reduceDIte]
      have hfun : (fun i : Fin n ↦
          pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x))) =
          fun _ ↦ pBiasedLpNorm p 1 (fun x ↦ f (tauPlus hi0 x) - f (tauMinus hi0 x)) :=
        funext hc
      rw [hfun]
      exact Finset.sup'_const _ _
    rw [hmax]
    exact le_of_eq (calc
      (n : ℝ) * pBiasedLpNorm p 1 (fun x ↦ f (tauPlus hi0 x) - f (tauMinus hi0 x))
          = ∑ _ : Fin n, pBiasedLpNorm p 1 (fun x ↦ f (tauPlus hi0 x) - f (tauMinus hi0 x)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ i : Fin n, pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) :=
            Finset.sum_congr rfl fun i _ ↦ (hc i).symm)

/-- Combining weak monotonicity (with $\alpha$) and weak symmetry (with $\beta$) yields the
sufficient condition (`main.tex:590-593`) with $\gamma = \alpha \beta$. -/
theorem weak_monotone_symmetric_combined {p α β : ℝ} {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hmono : IsWeaklyMonotone p α f) (hsym : IsWeaklySymmetric p β f) :
    (α * β) * (n : ℝ) * maxCoordDiffL1 p f ≤
      ∑ i : Fin n, bernoulliAverage p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := by
  calc (α * β) * (n : ℝ) * maxCoordDiffL1 p f
      = α * (β * (n : ℝ) * maxCoordDiffL1 p f) := by ring
    _ ≤ α * ∑ i : Fin n, pBiasedLpNorm p 1 (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) :=
        mul_le_mul_of_nonneg_left hsym.2 hmono.1.le
    _ ≤ ∑ i : Fin n, bernoulliAverage p (fun x ↦ f (tauPlus i x) - f (tauMinus i x)) := hmono.2

/-- Asymptotic derivative lower bound under the combined weak condition (`main.tex:589-593`):
if eventually $\sum_i E_p[f_n \circ \tau_i^+ - f_n \circ \tau_i^-] \ge
\gamma n \max_i \|f_n \circ \tau_i^+ - f_n \circ \tau_i^-\|_1$ for some $\gamma > 0$, then
eventually
$$\frac{d}{dp} E_p[f_n] \ge \frac{9 \gamma}{10 b} \frac{1}{1 + |\ln(p/(1-p))|}
  \mathrm{var}(f_n) \ln n.$$ -/
theorem eventually_deriv_ge_of_weak_condition {p b γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (hγ : 0 < γ) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hbound : ∀ n, supNorm (f n) ≤ b)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hweak : ∀ᶠ n : ℕ in atTop,
      γ * (n : ℝ) * maxCoordDiffL1 p (f n) ≤
        ∑ i : Fin n, bernoulliAverage p (fun x ↦ f n (tauPlus i x) - f n (tauMinus i x))) :
    ∀ᶠ n : ℕ in atTop,
      (9 * γ / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        pBiasedVar p (f n) * Real.log n ≤
        deriv (fun q ↦ bernoulliAverage q (f n)) p := by
  have hev := eventually_maxL1Influence_ge_of_bounded hp0 hp1 hb f hbound hvar_pos
  have hc_pos : 0 < 2 * p * (1 - p) := mul_pos (mul_pos two_pos hp0) (sub_pos.mpr hp1)
  have hc_le : 2 * p * (1 - p) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * p - 1)]
  filter_upwards [hev, hweak, Filter.eventually_ge_atTop 1] with n hn hw hn1
  rw [deriv_bernoulliAverage_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmax_eq := maxL1Influence_eq_mul_maxCoordDiffL1 hp0 hp1 (f n)
  have hmax_ge : 2 * maxL1Influence p (f n) ≤ maxCoordDiffL1 p (f n) := by
    have hnn : 0 ≤ maxCoordDiffL1 p (f n) := by
      have hnn1 := maxL1Influence_nonneg hp0.le hp1.le (f n)
      rw [hmax_eq] at hnn1
      exact nonneg_of_mul_nonneg_right hnn1 hc_pos
    rw [hmax_eq]
    nlinarith
  have hstep1 : (9 * γ / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
      pBiasedVar p (f n) * Real.log (n : ℝ) ≤
      γ * (n : ℝ) * (2 * maxL1Influence p (f n)) := by
    have hmul : γ * (n : ℝ) * (2 * ((9 / 20 : ℝ) * (1 / b) *
        (1 / (1 + |Real.log (p / (1 - p))|)) *
        (pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ))))) ≤
        γ * (n : ℝ) * (2 * maxL1Influence p (f n)) := by
      gcongr
    have hsimp : γ * (n : ℝ) * (2 * ((9 / 20 : ℝ) * (1 / b) *
        (1 / (1 + |Real.log (p / (1 - p))|)) *
        (pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ))))) =
        (9 * γ / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
          pBiasedVar p (f n) * Real.log (n : ℝ) := by
      field_simp [hn_pos.ne', hb.ne']
      ring
    linarith
  have hstep2 : γ * (n : ℝ) * (2 * maxL1Influence p (f n)) ≤
      γ * (n : ℝ) * maxCoordDiffL1 p (f n) := by
    gcongr
  exact (hstep1.trans hstep2).trans hw

/-- Asymptotic derivative lower bound for weakly monotone, weakly symmetric bounded sequences
(`main.tex:595-607`). -/
theorem eventually_deriv_ge_of_weak_monotone_symmetric {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hbound : ∀ n, supNorm (f n) ≤ b)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hmono : IsWeaklyMonotoneSeq p f) (hsym : IsWeaklySymmetricSeq p f) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      (9 * γ / (10 * b)) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        pBiasedVar p (f n) * Real.log n ≤
        deriv (fun q ↦ bernoulliAverage q (f n)) p := by
  obtain ⟨α, hα⟩ := hmono
  obtain ⟨β, hβ⟩ := hsym
  obtain ⟨n₀, hα0, hβ0⟩ := (hα.and hβ).exists
  have hγ : 0 < α * β := mul_pos hα0.1 hβ0.1
  refine ⟨α * β, hγ, eventually_deriv_ge_of_weak_condition hp0 hp1 hb hγ f hbound hvar_pos ?_⟩
  filter_upwards [hα, hβ] with n hmn hsn
  exact weak_monotone_symmetric_combined hmn hsn

end WeakConditions

end Papers.arxiv_2406_10772
