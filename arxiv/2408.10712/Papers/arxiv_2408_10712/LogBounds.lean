module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_10712.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Numerical Logarithm and Continued-Fraction Bounds for `arXiv:2408.10712`

Constructs a standard-Lean-axioms verified numerical engine providing:
1. Elementary $\mathrm{artanh}$ Taylor brackets for $\log((1 + t)/(1 - t))$ and a
   computable fixed-point `Nat` wrapper `atanhNatBounds`.
2. 70-digit verified rational brackets for $\log 2$, $\log 3$, $\log 5$, $\log 10$, the plastic
   constant $\alpha$, $\log \alpha$, and $\tau = \log 10 / \log \alpha$, together with coarse
   decimal bounds.
3. An elementary unimodular continued-fraction prefix homogeneous lower bound
   `hom_lower_bound_of_cfPrefix`, instantiated for $\tau$ up to $2.1 \times 10^{31}$ (constant
   $51$) and up to $7 \times 10^{16}$ (constant $15$).
4. A computable `Nat`-only binary-reduction logarithm bracket `logBracket` at scale $10^{28}$
   together with scale-$10^{28}$ brackets for $\log 2$, $\log 9$, and $\log \alpha$.
-/

namespace Papers.arxiv_2408_10712

open Finset

public section

/-! ### 1. Elementary `atanh` Taylor Brackets and Fixed-Point `Nat` Engine -/

/-- Elementary $\mathrm{artanh}$ Taylor brackets for $\log((1 + t)/(1 - t))$ on $[0, 1)$. -/
theorem log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
        Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤
        2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
          2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun x => 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - S x
  have hS_deriv : ∀ x : ℝ, HasDerivAt S (2 * ∑ j ∈ Finset.range K, x ^ (2 * j)) x := by
    intro x
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range K, x ^ (2 * j)) x := by
      have hterm : ∀ j ∈ Finset.range K,
          HasDerivAt (fun x : ℝ => x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (x ^ (2 * j)) x := by
        intro j _
        have hd := (hasDerivAt_pow (2 * j + 1) x).div_const (2 * j + 1 : ℝ)
        have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        convert hd using 1
        push_cast
        field_simp [hne]
      simpa using HasDerivAt.fun_sum hterm
    simpa [S] using hsum.const_mul 2
  have hlog_deriv : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
    intro x hx0 hx1
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log h1p.ne'
      simpa [div_eq_mul_inv] using this
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have := hsub.log h1m.ne'
      simpa [div_eq_mul_inv] using this
    have hdiff := hd1.sub hd2
    have hval : 1 / (1 + x) - -(1 / (1 - x)) = 2 / (1 - x ^ 2) := by
      have h1 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      rw [h1]
      field_simp [h1p.ne', h1m.ne']
      ring
    rw [hval] at hdiff
    refine hdiff.congr_of_eventuallyEq ?_
    have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
  have hf_deriv : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasDerivAt f (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx0 hx1
    have hsub := (hlog_deriv x hx0 hx1).sub (hS_deriv x)
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hgeom : ∑ j ∈ Finset.range K, x ^ (2 * j) = (1 - x ^ (2 * K)) / (1 - x ^ 2) := by
      have hpow : ∀ j : ℕ, x ^ (2 * j) = (x ^ 2) ^ j := fun j => pow_mul x 2 j
      simp_rw [hpow]
      have hsub : x ^ 2 - 1 ≠ 0 := by nlinarith
      rw [geom_sum_eq (by nlinarith : x ^ 2 ≠ 1), ← pow_mul]
      field_simp [h1mx2, hsub]
      ring
    convert hsub using 1
    rw [hgeom]
    field_simp [h1mx2]
    ring
  have hf0 : f 0 = 0 := by simp [f, S]
  have hf_cont : ContinuousOn f (Set.Icc 0 t) := fun x hx =>
    (hf_deriv x hx.1 (lt_of_le_of_lt hx.2 ht1)).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 t)) := fun x hx => by
    rw [interior_Icc] at hx
    exact (hf_deriv x hx.1.le (lt_trans hx.2 ht1)).differentiableAt.differentiableWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hf_cont hf_diff ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hf_deriv x hx.1.le (lt_trans hx.2 ht1)).deriv]
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht1]
    have hpow : 0 ≤ x ^ (2 * K) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) K
    positivity
  have hlo : 0 ≤ f t := by rw [← hf0]; exact hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  let g : ℝ → ℝ := fun x => 2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) - f x
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasDerivAt g (2 * x ^ (2 * K) / (1 - t ^ 2) - 2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx0 hx1
    have hd1 : HasDerivAt (fun y : ℝ => 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)))
        (2 * x ^ (2 * K) / (1 - t ^ 2)) x := by
      have hd := ((hasDerivAt_pow (2 * K + 1) x).const_mul 2).div_const
        ((2 * K + 1 : ℝ) * (1 - t ^ 2))
      have hne : (2 * K + 1 : ℝ) ≠ 0 := by positivity
      convert hd using 1
      push_cast
      field_simp [hne, h1mt2.ne']
    exact hd1.sub (hf_deriv x hx0 hx1)
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := fun x hx =>
    (hg_deriv x hx.1 (lt_of_le_of_lt hx.2 ht1)).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := fun x hx => by
    rw [interior_Icc] at hx
    exact (hg_deriv x hx.1.le (lt_trans hx.2 ht1)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont hg_diff ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x hx.1.le (lt_trans hx.2 ht1)).deriv]
    have hpow : 0 ≤ x ^ (2 * K) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) K
    have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hdiv : 2 * x ^ (2 * K) / (1 - x ^ 2) ≤ 2 * x ^ (2 * K) / (1 - t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) h1mt2 hle
    linarith
  have hhi : 0 ≤ g t := by rw [← hg0]; exact hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  constructor <;> linarith [hlo, hhi]

/-- Computable fixed-point lower partial sum of $2 S \sum_{j=0}^{K-1} (p/q)^{2j+1}/(2j+1)$. -/
@[expose]
def atanhSumLo (p q S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => atanhSumLo p q S k + (2 * S * p ^ (2 * k + 1)) / ((2 * k + 1) * q ^ (2 * k + 1))

/-- Definitional equation for `atanhSumLo`. -/
theorem atanhSumLo_def (p q S : ℕ) :
    ∀ k : ℕ, atanhSumLo p q S k = match k with
      | 0 => 0
      | j + 1 => atanhSumLo p q S j + (2 * S * p ^ (2 * j + 1)) / ((2 * j + 1) * q ^ (2 * j + 1))
  | 0 => rfl
  | _ + 1 => rfl

/-- Computable fixed-point upper tail bound for $2 S (p/q)^{2K+1} / ((2K+1)(1 - (p/q)^2))$. -/
@[expose]
def atanhTailHi (p q S K : ℕ) : ℕ :=
  (2 * S * p ^ (2 * K + 1) * q) / ((2 * K + 1) * q ^ (2 * K) * (q * q - p * p)) + 1

/-- Definitional equation for `atanhTailHi`. -/
theorem atanhTailHi_def (p q S K : ℕ) :
    atanhTailHi p q S K =
      (2 * S * p ^ (2 * K + 1) * q) / ((2 * K + 1) * q ^ (2 * K) * (q * q - p * p)) + 1 := by rfl

/-- Computable fixed-point lower and upper `Nat` brackets at scale `S` for
$\log((q + p)/(q - p))$ using `K` terms of the $\mathrm{artanh}$ series. -/
@[expose]
def atanhNatBounds (p q K S : ℕ) : ℕ × ℕ :=
  let lo := atanhSumLo p q S K
  (lo, lo + K + atanhTailHi p q S K)

/-- Definitional equation for `atanhNatBounds`. -/
theorem atanhNatBounds_def (p q K S : ℕ) :
    atanhNatBounds p q K S = (atanhSumLo p q S K, atanhSumLo p q S K + K + atanhTailHi p q S K) :=
  by rfl

private theorem real_div_le_nat_div_succ {m n : ℕ} (hn : 0 < n) :
    (m : ℝ) / (n : ℝ) ≤ ((m / n + 1 : ℕ) : ℝ) := by
  have hltR : (m : ℝ) < (n : ℝ) * ((m / n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ m hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ hnR).2 (by linarith)

private theorem atanhSumLo_bounds {p q S : ℕ} (hq : 0 < q) (hS : 0 < S) (K : ℕ) :
    (atanhSumLo p q S K : ℝ) / (S : ℝ) ≤
        2 * (∑ j ∈ Finset.range K, ((p : ℝ) / (q : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ∧
      2 * (∑ j ∈ Finset.range K, ((p : ℝ) / (q : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
        ((atanhSumLo p q S K + K : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  induction K with
  | zero => simp [atanhSumLo]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hterm_eq :
        2 * (((p : ℝ) / (q : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) =
          (((2 * S * p ^ (2 * k + 1) : ℕ) : ℝ) /
            (((2 * k + 1) * q ^ (2 * k + 1) : ℕ) : ℝ)) / (S : ℝ) := by
      push_cast; rw [div_pow]; field_simp [hSR.ne', hqR.ne']
    have hden_pos : 0 < (2 * k + 1) * q ^ (2 * k + 1) := by positivity
    have hlo_div : (((2 * S * p ^ (2 * k + 1)) / ((2 * k + 1) * q ^ (2 * k + 1)) : ℕ) : ℝ) /
        (S : ℝ) ≤ 2 * (((p : ℝ) / (q : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
      rw [hterm_eq]
      exact div_le_div_of_nonneg_right Nat.cast_div_le hSR.le
    have hhi_div : 2 * (((p : ℝ) / (q : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
        ((((2 * S * p ^ (2 * k + 1)) / ((2 * k + 1) * q ^ (2 * k + 1)) + 1 : ℕ) : ℝ)) /
          (S : ℝ) := by
      rw [hterm_eq]
      exact div_le_div_of_nonneg_right
        (real_div_le_nat_div_succ (m := 2 * S * p ^ (2 * k + 1)) hden_pos) hSR.le
    constructor
    · simp only [atanhSumLo, Nat.cast_add, add_div]
      linarith [ih.1, hlo_div]
    · simp only [atanhSumLo, Nat.cast_add, Nat.cast_one]
      have hsplit :
          ((atanhSumLo p q S k : ℝ) +
              (((2 * S * p ^ (2 * k + 1)) / ((2 * k + 1) * q ^ (2 * k + 1)) : ℕ) : ℝ) +
              ((k : ℝ) + 1)) / (S : ℝ) =
            ((atanhSumLo p q S k + k : ℕ) : ℝ) / (S : ℝ) +
              ((((2 * S * p ^ (2 * k + 1)) / ((2 * k + 1) * q ^ (2 * k + 1)) + 1 : ℕ) : ℝ)) /
                (S : ℝ) := by push_cast; ring
      rw [hsplit]
      linarith [ih.2, hhi_div]

/-- Soundness of `atanhNatBounds`: for `p < q` and `S > 0`, `atanhNatBounds p q K S` brackets
$S \cdot \log((q + p)/(q - p))$. -/
theorem atanhNatBounds_sound {p q K S : ℕ} (hpq : p < q) (hS : 0 < S) :
    ((atanhNatBounds p q K S).1 : ℝ) / (S : ℝ) ≤
        Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) ∧
      Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) ≤
        ((atanhNatBounds p q K S).2 : ℝ) / (S : ℝ) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le p) hpq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hbase := log_one_add_div_one_sub_bounds (by positivity) ((div_lt_one hqR).2 hpqR) K
  have hratio : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) := by
    field_simp [hqR.ne', (show (q : ℝ) - (p : ℝ) ≠ 0 by linarith)]
  rw [hratio] at hbase
  have hsum := atanhSumLo_bounds (p := p) hq hS K
  have hq2_sub : p * p < q * q := Nat.mul_lt_mul'' hpq hpq
  have hden_pos : 0 < (2 * K + 1) * q ^ (2 * K) * (q * q - p * p) := by
    have : 0 < q * q - p * p := Nat.sub_pos_of_lt hq2_sub
    positivity
  have htail_eq :
      2 * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) /
          ((2 * K + 1 : ℝ) * (1 - ((p : ℝ) / (q : ℝ)) ^ 2)) =
        (((2 * S * p ^ (2 * K + 1) * q : ℕ) : ℝ) /
          (((2 * K + 1) * q ^ (2 * K) * (q * q - p * p) : ℕ) : ℝ)) / (S : ℝ) := by
    have hcast_sub : ((q * q - p * p : ℕ) : ℝ) = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
      rw [Nat.cast_sub hq2_sub.le]; push_cast; ring
    have hsub_ne : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
    have h2K_ne : (2 * K + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [hcast_sub, div_pow, div_pow, pow_succ (q : ℝ) (2 * K)]
    field_simp [hSR.ne', hqR.ne', hsub_ne, h2K_ne]
  have htail_le :
      2 * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) /
          ((2 * K + 1 : ℝ) * (1 - ((p : ℝ) / (q : ℝ)) ^ 2)) ≤
        (atanhTailHi p q S K : ℝ) / (S : ℝ) := by
    rw [htail_eq, atanhTailHi]
    exact div_le_div_of_nonneg_right
      (real_div_le_nat_div_succ (m := 2 * S * p ^ (2 * K + 1) * q) hden_pos) hSR.le
  constructor
  · simp only [atanhNatBounds]; linarith [hsum.1, hbase.1]
  · simp only [atanhNatBounds]
    have hsplit : ((atanhSumLo p q S K + K + atanhTailHi p q S K : ℕ) : ℝ) / (S : ℝ) =
        ((atanhSumLo p q S K + K : ℕ) : ℝ) / (S : ℝ) + (atanhTailHi p q S K : ℝ) / (S : ℝ) := by
      push_cast; ring
    rw [hsplit]
    linarith [hsum.2, hbase.2, htail_le]

/-- Bracket $\log(a/b)$ for `0 < b ≤ a` directly via `atanhNatBounds (a - b) (a + b) K S`. -/
theorem log_bounds_of_rat_ratio {a b K S : ℕ} (hb : 0 < b) (hba : b ≤ a) (hS : 0 < S) :
    ((atanhNatBounds (a - b) (a + b) K S).1 : ℝ) / (S : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) ∧
      Real.log ((a : ℝ) / (b : ℝ)) ≤ ((atanhNatBounds (a - b) (a + b) K S).2 : ℝ) / (S : ℝ) := by
  have hsound := atanhNatBounds_sound (p := a - b) (q := a + b) (K := K) (by omega) hS
  have hrat : (((a + b : ℕ) : ℝ) + ((a - b : ℕ) : ℝ)) /
      (((a + b : ℕ) : ℝ) - ((a - b : ℕ) : ℝ)) = (a : ℝ) / (b : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hba]
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [hbR]; ring
  rwa [hrat] at hsound

/-! ### 2. 70-Digit Verified Brackets for `log 2`, `log 3`, `log 5`, `log 10`, `α`, `log α`, `τ` -/

private theorem plasticAlpha_cube_eq : plasticAlpha ^ 3 = plasticAlpha + 1 := by
  rw [plasticAlpha_def]
  set r : ℝ := Real.sqrt 69
  have hr2 : r ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hr_lt : 12 * r < 108 := by
    have hsq : (12 * r) ^ 2 < 108 ^ 2 := by nlinarith [hr2]
    nlinarith [Real.sqrt_nonneg 69]
  have hpos1 : (0 : ℝ) ≤ 108 + 12 * r := by linarith [Real.sqrt_nonneg 69]
  have hpos2 : (0 : ℝ) ≤ 108 - 12 * r := by linarith
  set u : ℝ := (108 + 12 * r) ^ ((1 : ℝ) / 3)
  set v : ℝ := (108 - 12 * r) ^ ((1 : ℝ) / 3)
  have hu3 : u ^ 3 = 108 + 12 * r := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hpos1]; norm_num
  have hv3 : v ^ 3 = 108 - 12 * r := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hpos2]; norm_num
  have huv : u * v = 12 := by
    rw [← Real.mul_rpow hpos1 hpos2]
    have hprod : (108 + 12 * r) * (108 - 12 * r) = (12 : ℝ) ^ (3 : ℕ) := by nlinarith [hr2]
    rw [hprod, ← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  calc
    ((u + v) / 6) ^ 3 = (u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v)) / 216 := by ring
    _ = ((108 + 12 * r) + (108 - 12 * r) + 3 * 12 * (u + v)) / 216 := by rw [hu3, hv3, huv]
    _ = (u + v) / 6 + 1 := by ring

private theorem one_lt_plasticAlpha_priv : (1 : ℝ) < plasticAlpha := by
  have hcube := plasticAlpha_cube_eq
  have hpos : 0 < plasticAlpha := by
    rw [plasticAlpha_def]
    have hr : 0 ≤ Real.sqrt 69 := Real.sqrt_nonneg 69
    have h1 : 0 < (108 + 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 ≤ (108 - 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsq : (12 * Real.sqrt 69) ^ 2 < 108 ^ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69); nlinarith
      exact Real.rpow_nonneg (by nlinarith) _
    linarith
  by_contra hle
  push Not at hle
  have hsq : plasticAlpha ^ 2 ≤ 1 := by nlinarith
  have h1 : plasticAlpha ^ 3 ≤ plasticAlpha := by nlinarith
  linarith

private theorem plasticAlpha_bracket_of_cubic {lo hi : ℝ} (hlo1 : 1 ≤ lo) (hhi1 : 1 ≤ hi)
    (hlo : lo ^ 3 < lo + 1) (hhi : hi + 1 < hi ^ 3) :
    lo < plasticAlpha ∧ plasticAlpha < hi := by
  have hcube := plasticAlpha_cube_eq
  have ha1 := one_lt_plasticAlpha_priv
  constructor
  · by_contra h
    push Not at h
    have hdiff : (lo ^ 3 - lo) - (plasticAlpha ^ 3 - plasticAlpha) =
        (lo - plasticAlpha) * (lo ^ 2 + lo * plasticAlpha + plasticAlpha ^ 2 - 1) := by ring
    have hfac : 0 < lo ^ 2 + lo * plasticAlpha + plasticAlpha ^ 2 - 1 := by nlinarith
    have hge : 0 ≤ (lo ^ 3 - lo) - (plasticAlpha ^ 3 - plasticAlpha) := by
      rw [hdiff]; exact mul_nonneg (by linarith) hfac.le
    linarith
  · by_contra h
    push Not at h
    have hdiff : (plasticAlpha ^ 3 - plasticAlpha) - (hi ^ 3 - hi) =
        (plasticAlpha - hi) * (plasticAlpha ^ 2 + plasticAlpha * hi + hi ^ 2 - 1) := by ring
    have hfac : 0 < plasticAlpha ^ 2 + plasticAlpha * hi + hi ^ 2 - 1 := by nlinarith
    have hge : 0 ≤ (plasticAlpha ^ 3 - plasticAlpha) - (hi ^ 3 - hi) := by
      rw [hdiff]; exact mul_nonneg (by linarith) hfac.le
    linarith

private def s72 : ℕ := 10 ^ 72
private def s68 : ℕ := 10 ^ 68
private def s28 : ℕ := 10 ^ 28

private def alphaLo72 : ℕ :=
  1324717957244746025960908854478097340734404056901733364534015050302827851

private def alphaHi72 : ℕ :=
  1324717957244746025960908854478097340734404056901733364534015050302827852

private theorem plasticAlpha_bounds72 :
    (alphaLo72 : ℝ) / (s72 : ℝ) < plasticAlpha ∧ plasticAlpha < (alphaHi72 : ℝ) / (s72 : ℝ) := by
  have hSpos : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have hlo1 : (1 : ℝ) ≤ (alphaLo72 : ℝ) / (s72 : ℝ) := by
    rw [le_div_iff₀ hSpos, one_mul]; exact_mod_cast (by decide : s72 ≤ alphaLo72)
  have hhi1 : (1 : ℝ) ≤ (alphaHi72 : ℝ) / (s72 : ℝ) := by
    rw [le_div_iff₀ hSpos, one_mul]; exact_mod_cast (by decide : s72 ≤ alphaHi72)
  have hlo : ((alphaLo72 : ℝ) / (s72 : ℝ)) ^ 3 < (alphaLo72 : ℝ) / (s72 : ℝ) + 1 := by
    have hR : (alphaLo72 : ℝ) ^ 3 < (alphaLo72 : ℝ) * (s72 : ℝ) ^ 2 + (s72 : ℝ) ^ 3 := by
      exact_mod_cast (by decide : alphaLo72 ^ 3 < alphaLo72 * s72 ^ 2 + s72 ^ 3)
    rw [div_pow, div_lt_iff₀ (pow_pos hSpos 3)]
    have heq : ((alphaLo72 : ℝ) / (s72 : ℝ) + 1) * (s72 : ℝ) ^ 3 =
        (alphaLo72 : ℝ) * (s72 : ℝ) ^ 2 + (s72 : ℝ) ^ 3 := by field_simp [hSpos.ne']
    rw [heq]; exact hR
  have hhi : (alphaHi72 : ℝ) / (s72 : ℝ) + 1 < ((alphaHi72 : ℝ) / (s72 : ℝ)) ^ 3 := by
    have hR : (alphaHi72 : ℝ) * (s72 : ℝ) ^ 2 + (s72 : ℝ) ^ 3 < (alphaHi72 : ℝ) ^ 3 := by
      exact_mod_cast (by decide : alphaHi72 * s72 ^ 2 + s72 ^ 3 < alphaHi72 ^ 3)
    rw [div_pow, lt_div_iff₀ (pow_pos hSpos 3)]
    have heq : ((alphaHi72 : ℝ) / (s72 : ℝ) + 1) * (s72 : ℝ) ^ 3 =
        (alphaHi72 : ℝ) * (s72 : ℝ) ^ 2 + (s72 : ℝ) ^ 3 := by field_simp [hSpos.ne']
    rw [heq]; exact hR
  exact plasticAlpha_bracket_of_cubic hlo1 hhi1 hlo hhi

private theorem log_machin_eq {x : ℝ} {e1 e2 e3 : ℕ}
    (hx : x = (16 / 15 : ℝ) ^ e1 * (25 / 24 : ℝ) ^ e2 * (81 / 80 : ℝ) ^ e3) :
    Real.log x =
      (e1 : ℝ) * Real.log (16 / 15) + (e2 : ℝ) * Real.log (25 / 24) +
        (e3 : ℝ) * Real.log (81 / 80) := by
  conv_lhs => rw [hx]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]

private def aLo72 : ℕ :=
  64538521137571171672923915683992928128908625349753842835377812861901194
private def aHi72 : ℕ :=
  64538521137571171672923915683992928128908625349753842835377812861901221
private def bLo72 : ℕ :=
  40821994520255129554577065155319870177211747633520229728561420830682806
private def bHi72 : ℕ :=
  40821994520255129554577065155319870177211747633520229728561420830682830
private def cLo72 : ℕ :=
  12422519998557153311293128631208906762360339581459068543409405102223692
private def cHi72 : ℕ :=
  12422519998557153311293128631208906762360339581459068543409405102223711

private theorem log_16_15_bounds72 :
    (aLo72 : ℝ) / (s72 : ℝ) ≤ Real.log (16 / 15) ∧
      Real.log (16 / 15) ≤ (aHi72 : ℝ) / (s72 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 31) (K := 26) (S := s72) (by decide) (by decide)
  have h1 : (atanhNatBounds 1 31 26 s72).1 = aLo72 := by decide
  have h2 : (atanhNatBounds 1 31 26 s72).2 = aHi72 := by decide
  rw [h1, h2] at h
  have hrat : (((31 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((31 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 16 / 15 := by
    norm_num
  rwa [hrat] at h

private theorem log_25_24_bounds72 :
    (bLo72 : ℝ) / (s72 : ℝ) ≤ Real.log (25 / 24) ∧
      Real.log (25 / 24) ≤ (bHi72 : ℝ) / (s72 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 49) (K := 23) (S := s72) (by decide) (by decide)
  have h1 : (atanhNatBounds 1 49 23 s72).1 = bLo72 := by decide
  have h2 : (atanhNatBounds 1 49 23 s72).2 = bHi72 := by decide
  rw [h1, h2] at h
  have hrat : (((49 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((49 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 25 / 24 := by
    norm_num
  rwa [hrat] at h

private theorem log_81_80_bounds72 :
    (cLo72 : ℝ) / (s72 : ℝ) ≤ Real.log (81 / 80) ∧
      Real.log (81 / 80) ≤ (cHi72 : ℝ) / (s72 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 161) (K := 18) (S := s72) (by decide) (by decide)
  have h1 : (atanhNatBounds 1 161 18 s72).1 = cLo72 := by decide
  have h2 : (atanhNatBounds 1 161 18 s72).2 = cHi72 := by decide
  rw [h1, h2] at h
  have hrat : (((161 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((161 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
      81 / 80 := by norm_num
  rwa [hrat] at h

private def log2Lo72 : ℕ := 7 * aLo72 + 5 * bLo72 + 3 * cLo72
private def log2Hi72 : ℕ := 7 * aHi72 + 5 * bHi72 + 3 * cHi72
private def log3Lo72 : ℕ := 11 * aLo72 + 8 * bLo72 + 5 * cLo72
private def log3Hi72 : ℕ := 11 * aHi72 + 8 * bHi72 + 5 * cHi72
private def log5Lo72 : ℕ := 16 * aLo72 + 12 * bLo72 + 7 * cLo72
private def log5Hi72 : ℕ := 16 * aHi72 + 12 * bHi72 + 7 * cHi72
private def log10Lo72 : ℕ := log2Lo72 + log5Lo72
private def log10Hi72 : ℕ := log2Hi72 + log5Hi72

private theorem log2_bounds72 :
    (log2Lo72 : ℝ) / (s72 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi72 : ℝ) / (s72 : ℝ) := by
  have ha := log_16_15_bounds72
  have hb := log_25_24_bounds72
  have hc := log_81_80_bounds72
  rw [log_machin_eq (e1 := 7) (e2 := 5) (e3 := 3) (by norm_num)]
  simp only [log2Lo72, log2Hi72]
  push_cast
  simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log3_bounds72 :
    (log3Lo72 : ℝ) / (s72 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Hi72 : ℝ) / (s72 : ℝ) := by
  have ha := log_16_15_bounds72
  have hb := log_25_24_bounds72
  have hc := log_81_80_bounds72
  rw [log_machin_eq (e1 := 11) (e2 := 8) (e3 := 5) (by norm_num)]
  simp only [log3Lo72, log3Hi72]
  push_cast
  simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log5_bounds72 :
    (log5Lo72 : ℝ) / (s72 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (log5Hi72 : ℝ) / (s72 : ℝ) := by
  have ha := log_16_15_bounds72
  have hb := log_25_24_bounds72
  have hc := log_81_80_bounds72
  rw [log_machin_eq (e1 := 16) (e2 := 12) (e3 := 7) (by norm_num)]
  simp only [log5Lo72, log5Hi72]
  push_cast
  simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log10_bounds72 :
    (log10Lo72 : ℝ) / (s72 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (log10Hi72 : ℝ) / (s72 : ℝ) := by
  have h2 := log2_bounds72
  have h5 := log5_bounds72
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h10]
  simp only [log10Lo72, log10Hi72]
  push_cast
  simp only [add_div]
  constructor <;> linarith

private def d1Hi72 : ℕ :=
  6482498128819080927168241925949131711486485153694593830935351031254507
private def d2Lo72 : ℕ :=
  6482498128819080927168241925949131711486485153694593830935351031254489
private def logAlphaLo72 : ℕ := 2 * log2Lo72 - log3Hi72 - d1Hi72
private def logAlphaHi72 : ℕ := 2 * log2Hi72 - log3Lo72 - d2Lo72

private theorem log_ratio_four_thirds {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / (s72 : ℝ)) =
      2 * Real.log 2 - Real.log 3 - Real.log (((4 * s72 : ℕ) : ℝ) / ((3 * n : ℕ) : ℝ)) := by
  have hSpos : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) / (s72 : ℝ) := div_pos hnR hSpos
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have heq : ((4 * s72 : ℕ) : ℝ) / ((3 * n : ℕ) : ℝ) = (4 / 3 : ℝ) / ((n : ℝ) / (s72 : ℝ)) := by
    push_cast; field_simp [hSpos.ne', hnR.ne']
  conv_rhs =>
    rw [heq, Real.log_div (by norm_num) hpos.ne', Real.log_div (by norm_num) (by norm_num), h4]
  ring

private theorem logAlpha_bounds72 :
    (logAlphaLo72 : ℝ) / (s72 : ℝ) ≤ Real.log plasticAlpha ∧
      Real.log plasticAlpha ≤ (logAlphaHi72 : ℝ) / (s72 : ℝ) := by
  have hα := plasticAlpha_bounds72
  have hSpos : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have halo_pos : (0 : ℝ) < (alphaLo72 : ℝ) / (s72 : ℝ) :=
    div_pos (by exact_mod_cast (by decide : 0 < alphaLo72)) hSpos
  have hlog_lo_lt : Real.log ((alphaLo72 : ℝ) / (s72 : ℝ)) < Real.log plasticAlpha :=
    Real.log_lt_log halo_pos hα.1
  have hlog_lt_hi : Real.log plasticAlpha < Real.log ((alphaHi72 : ℝ) / (s72 : ℝ)) :=
    Real.log_lt_log (lt_trans halo_pos hα.1) hα.2
  have hd1 := (log_bounds_of_rat_ratio (a := 4 * s72) (b := 3 * alphaLo72) (K := 16) (S := s72)
    (by decide) (by decide) (by decide)).2
  rw [(by decide : (atanhNatBounds (4 * s72 - 3 * alphaLo72) (4 * s72 + 3 * alphaLo72) 16 s72).2 =
    d1Hi72)] at hd1
  have hd2 := (log_bounds_of_rat_ratio (a := 4 * s72) (b := 3 * alphaHi72) (K := 16) (S := s72)
    (by decide) (by decide) (by decide)).1
  rw [(by decide : (atanhNatBounds (4 * s72 - 3 * alphaHi72) (4 * s72 + 3 * alphaHi72) 16 s72).1 =
    d2Lo72)] at hd2
  have hlog_id1 := log_ratio_four_thirds (by decide : 0 < alphaLo72)
  have hlog_id2 := log_ratio_four_thirds (by decide : 0 < alphaHi72)
  have h2 := log2_bounds72
  have h3 := log3_bounds72
  have hsub1 : log3Hi72 + d1Hi72 ≤ 2 * log2Lo72 := by decide
  have hsub2 : log3Lo72 + d2Lo72 ≤ 2 * log2Hi72 := by decide
  have hcast1 : (logAlphaLo72 : ℝ) = 2 * (log2Lo72 : ℝ) - (log3Hi72 : ℝ) - (d1Hi72 : ℝ) := by
    simp only [logAlphaLo72]
    rw [Nat.cast_sub (by omega : d1Hi72 ≤ 2 * log2Lo72 - log3Hi72),
      Nat.cast_sub (by omega : log3Hi72 ≤ 2 * log2Lo72)]
    push_cast; ring
  have hcast2 : (logAlphaHi72 : ℝ) = 2 * (log2Hi72 : ℝ) - (log3Lo72 : ℝ) - (d2Lo72 : ℝ) := by
    simp only [logAlphaHi72]
    rw [Nat.cast_sub (by omega : d2Lo72 ≤ 2 * log2Hi72 - log3Lo72),
      Nat.cast_sub (by omega : log3Lo72 ≤ 2 * log2Hi72)]
    push_cast; ring
  constructor
  · rw [hcast1]; simp only [sub_div, mul_div_assoc]
    linarith [hlog_lo_lt, hlog_id1, h2.1, h3.2, hd1]
  · rw [hcast2]; simp only [sub_div, mul_div_assoc]
    linarith [hlog_lt_hi, hlog_id2, h2.2, h3.1, hd2]

/-- The logarithmic ratio $\tau := \log 10 / \log \alpha$. -/
noncomputable def tau : ℝ :=
  Real.log 10 / Real.log plasticAlpha

/-- Definitional equation for `tau`. -/
theorem tau_def : tau = Real.log 10 / Real.log plasticAlpha := by rfl

/-- Verified 68-digit lower numerator for $\tau = \log 10 / \log \alpha$ at scale $10^{68}$. -/
@[expose]
def tauLoNat : ℕ :=
  818843733507751630602804768632423878091326469171780327854426880637222

/-- Definitional equation for `tauLoNat`. -/
theorem tauLoNat_def :
    tauLoNat = 818843733507751630602804768632423878091326469171780327854426880637222 := by rfl

/-- Verified 68-digit upper numerator for $\tau = \log 10 / \log \alpha$ at scale $10^{68}$. -/
@[expose]
def tauHiNat : ℕ :=
  818843733507751630602804768632423878091326469171780327854426880637227

/-- Definitional equation for `tauHiNat`. -/
theorem tauHiNat_def :
    tauHiNat = 818843733507751630602804768632423878091326469171780327854426880637227 := by rfl

private theorem s68_cast : (s68 : ℝ) = (10 ^ 68 : ℝ) := by
  simp only [s68, Nat.cast_pow, Nat.cast_ofNat]

private theorem s28_cast : (s28 : ℝ) = (10 ^ 28 : ℝ) := by
  simp only [s28, Nat.cast_pow, Nat.cast_ofNat]

/-- 68-digit verified rational bounds for $\tau = \log 10 / \log \alpha$. -/
theorem tau_bounds :
    (tauLoNat : ℝ) / (10 ^ 68 : ℝ) < tau ∧ tau < (tauHiNat : ℝ) / (10 ^ 68 : ℝ) := by
  have h10 := log10_bounds72
  have hA := logAlpha_bounds72
  have hS72 : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have hS68 : (0 : ℝ) < (10 ^ 68 : ℝ) := by positivity
  have hAlo_pos : (0 : ℝ) < (logAlphaLo72 : ℝ) / (s72 : ℝ) :=
    div_pos (by exact_mod_cast (by decide : 0 < logAlphaLo72)) hS72
  have hA_pos : 0 < Real.log plasticAlpha := lt_of_lt_of_le hAlo_pos hA.1
  rw [tau_def]
  constructor
  · rw [div_lt_div_iff₀ hS68 hA_pos]
    have hR : (tauLoNat : ℝ) * (logAlphaHi72 : ℝ) < (log10Lo72 : ℝ) * (10 ^ 68 : ℝ) := by
      rw [← s68_cast]
      exact_mod_cast (by decide : tauLoNat * logAlphaHi72 < log10Lo72 * s68)
    have hmul : (tauLoNat : ℝ) * ((logAlphaHi72 : ℝ) / (s72 : ℝ)) <
        ((log10Lo72 : ℝ) / (s72 : ℝ)) * (10 ^ 68 : ℝ) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using div_lt_div_of_pos_right hR hS72
    have h1 : (tauLoNat : ℝ) * Real.log plasticAlpha ≤
        (tauLoNat : ℝ) * ((logAlphaHi72 : ℝ) / (s72 : ℝ)) :=
      mul_le_mul_of_nonneg_left hA.2 (by positivity)
    have h2 : ((log10Lo72 : ℝ) / (s72 : ℝ)) * (10 ^ 68 : ℝ) ≤ Real.log 10 * (10 ^ 68 : ℝ) :=
      mul_le_mul_of_nonneg_right h10.1 hS68.le
    linarith
  · rw [div_lt_div_iff₀ hA_pos hS68]
    have hR : (log10Hi72 : ℝ) * (10 ^ 68 : ℝ) < (tauHiNat : ℝ) * (logAlphaLo72 : ℝ) := by
      rw [← s68_cast]
      exact_mod_cast (by decide : log10Hi72 * s68 < tauHiNat * logAlphaLo72)
    have hmul : ((log10Hi72 : ℝ) / (s72 : ℝ)) * (10 ^ 68 : ℝ) <
        (tauHiNat : ℝ) * ((logAlphaLo72 : ℝ) / (s72 : ℝ)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using div_lt_div_of_pos_right hR hS72
    have h1 : Real.log 10 * (10 ^ 68 : ℝ) ≤ ((log10Hi72 : ℝ) / (s72 : ℝ)) * (10 ^ 68 : ℝ) :=
      mul_le_mul_of_nonneg_right h10.2 hS68.le
    have h2 : (tauHiNat : ℝ) * ((logAlphaLo72 : ℝ) / (s72 : ℝ)) ≤
        (tauHiNat : ℝ) * Real.log plasticAlpha :=
      mul_le_mul_of_nonneg_left hA.1 (by positivity)
    linarith

/-- The 68-digit bracket width for $\tau$ is strictly smaller than $10^{-66}$. -/
theorem tau_bounds_width :
    ((tauHiNat : ℝ) - (tauLoNat : ℝ)) / ((10 ^ 68 : ℕ) : ℝ) < (10 : ℝ) ^ (-66 : ℤ) := by
  rw [tauLoNat_def, tauHiNat_def]
  norm_num

private theorem div_bracket_narrow {x : ℝ} {lo hi a b D : ℕ} (hD : 0 < D)
    (hx : (lo : ℝ) / (s72 : ℝ) ≤ x ∧ x ≤ (hi : ℝ) / (s72 : ℝ))
    (h1 : a * s72 < D * lo) (h2 : D * hi < b * s72) :
    (a : ℝ) / (D : ℝ) < x ∧ x < (b : ℝ) / (D : ℝ) := by
  have hS : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  constructor
  · have hR : (a : ℝ) * (s72 : ℝ) < (lo : ℝ) * (D : ℝ) := by
      have : (a : ℝ) * (s72 : ℝ) < (D : ℝ) * (lo : ℝ) := by exact_mod_cast h1
      linarith
    exact lt_of_lt_of_le ((div_lt_div_iff₀ hDR hS).2 hR) hx.1
  · have hR : (hi : ℝ) * (D : ℝ) < (b : ℝ) * (s72 : ℝ) := by
      have : (D : ℝ) * (hi : ℝ) < (b : ℝ) * (s72 : ℝ) := by exact_mod_cast h2
      linarith
    exact lt_of_le_of_lt hx.2 ((div_lt_div_iff₀ hS hDR).2 hR)

/-- Coarse decimal bounds $0.2811 < \log \alpha < 0.2813$. -/
theorem log_plasticAlpha_bounds :
    (0.2811 : ℝ) < Real.log plasticAlpha ∧ Real.log plasticAlpha < 0.2813 := by
  have h := div_bracket_narrow (a := 2811) (b := 2813) (D := 10000) (by decide)
    logAlpha_bounds72 (by decide) (by decide)
  constructor <;> linarith [h.1, h.2]

/-- Coarse decimal bounds $2.3025 < \log 10 < 2.3026$. -/
theorem log_10_bounds :
    (2.3025 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3026 := by
  have h := div_bracket_narrow (a := 23025) (b := 23026) (D := 10000) (by decide)
    log10_bounds72 (by decide) (by decide)
  constructor <;> linarith [h.1, h.2]

/-- Coarse decimal bounds $1.0986 < \log 3 < 1.0987$. -/
theorem log_3_bounds :
    (1.0986 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0987 := by
  have h := div_bracket_narrow (a := 10986) (b := 10987) (D := 10000) (by decide)
    log3_bounds72 (by decide) (by decide)
  constructor <;> linarith [h.1, h.2]

/-- Coarse decimal bounds $2.1972 < \log 9 < 2.1973$. -/
theorem log_9_bounds :
    (2.1972 : ℝ) < Real.log 9 ∧ Real.log 9 < 2.1973 := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h3 := log3_bounds72
  have h9b : ((2 * log3Lo72 : ℕ) : ℝ) / (s72 : ℝ) ≤ Real.log 9 ∧
      Real.log 9 ≤ ((2 * log3Hi72 : ℕ) : ℝ) / (s72 : ℝ) := by
    rw [h9]; push_cast; simp only [mul_div_assoc]; constructor <;> linarith [h3.1, h3.2]
  have h := div_bracket_narrow (a := 21972) (b := 21973) (D := 10000) (by decide)
    h9b (by decide) (by decide)
  constructor <;> linarith [h.1, h.2]

/-- Coarse decimal bounds $8.188 < \tau < 8.189$. -/
theorem tau_coarse_bounds :
    (8.188 : ℝ) < tau ∧ tau < 8.189 := by
  have ht := tau_bounds
  have hlo : (8.188 : ℝ) < (tauLoNat : ℝ) / (10 ^ 68 : ℝ) := by rw [tauLoNat_def]; norm_num
  have hhi : (tauHiNat : ℝ) / (10 ^ 68 : ℝ) < 8.189 := by rw [tauHiNat_def]; norm_num
  exact ⟨lt_trans hlo ht.1, lt_trans ht.2 hhi⟩

/-! ### 3. Unimodular Continued-Fraction Prefix Homogeneous Lower Bound -/

/-- One recurrence step of the continued-fraction convergent state
`(p_{k-1}, q_{k-1}, p_k, q_k)`. -/
@[expose]
def cfStep (p0 q0 p1 q1 a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p1, q1, a * p1 + p0, a * q1 + q0)

/-- Definitional equation for `cfStep`. -/
theorem cfStep_def (p0 q0 p1 q1 a : ℕ) :
    cfStep p0 q0 p1 q1 a = (p1, q1, a * p1 + p0, a * q1 + q0) := by rfl

/-- Computes `(p_{N-1}, q_{N-1}, p_N, q_N)` from the partial quotients `a0 :: rest`. -/
@[expose]
def cfPrefix (a0 : ℕ) (rest : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  rest.foldl (fun s a => cfStep s.1 s.2.1 s.2.2.1 s.2.2.2 a) (1, 0, a0, 1)

/-- Definitional equation for `cfPrefix`. -/
theorem cfPrefix_def (a0 : ℕ) (rest : List ℕ) :
    cfPrefix a0 rest =
      rest.foldl (fun s a => cfStep s.1 s.2.1 s.2.2.1 s.2.2.2 a) (1, 0, a0, 1) := by rfl

private theorem cfPrefix_append (a0 : ℕ) (l1 l2 : List ℕ) :
    cfPrefix a0 (l1 ++ l2) =
      l2.foldl (fun s a => cfStep s.1 s.2.1 s.2.2.1 s.2.2.2 a) (cfPrefix a0 l1) := by
  simp [cfPrefix, List.foldl_append]

private theorem cfPrefix_invariants (a0 : ℕ) (rest : List ℕ) (hrest : ∀ a ∈ rest, 1 ≤ a) :
    (cfPrefix a0 rest).2.1 ≤ (cfPrefix a0 rest).2.2.2 ∧ 1 ≤ (cfPrefix a0 rest).2.2.2 ∧
      ((cfPrefix a0 rest).2.2.2 : ℤ) * ((cfPrefix a0 rest).1 : ℤ) -
        ((cfPrefix a0 rest).2.2.1 : ℤ) * ((cfPrefix a0 rest).2.1 : ℤ) = (-1 : ℤ) ^ rest.length := by
  induction rest using List.reverseRecOn with
  | nil => simp [cfPrefix]
  | append_singleton l a ih =>
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => hrest b (List.mem_append_left _ hb)
    have ha : 1 ≤ a := hrest a (List.mem_append_right _ (List.mem_singleton_self a))
    rcases ih hl with ⟨hqle, hq1, hdet⟩
    rw [cfPrefix_append]
    dsimp only [List.foldl, cfStep]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    simp only [List.length_append, List.length_singleton, pow_succ]
    push_cast
    linarith

private theorem unimodular_step_bound {p1 q1 p2 q2 y : ℕ} {x e : ℤ} {κ sig : ℝ}
    (hq1 : 1 ≤ q1) (hy1 : 1 ≤ y) (hyq : y < q2)
    (he2 : e * e = 1) (hsig : sig = (e : ℝ))
    (hdet : (q2 : ℤ) * (p1 : ℤ) - (p2 : ℤ) * (q1 : ℤ) = -e)
    (hpos1 : 0 < sig * ((q1 : ℝ) * κ - (p1 : ℝ)))
    (hneg2 : 0 < -(sig * ((q2 : ℝ) * κ - (p2 : ℝ)))) :
    sig * ((q1 : ℝ) * κ - (p1 : ℝ)) ≤ |(y : ℝ) * κ - (x : ℝ)| := by
  have hq1Z : (0 : ℤ) < (q1 : ℤ) := by exact_mod_cast (by omega : 0 < q1)
  have hq2Z : (0 : ℤ) < (q2 : ℤ) := by exact_mod_cast (by omega : 0 < q2)
  have hyZ : (0 : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : 0 < y)
  have hyqZ : (y : ℤ) < (q2 : ℤ) := by exact_mod_cast hyq
  have hu_ex : ∃ u v : ℤ, x = u * (p1 : ℤ) + v * (p2 : ℤ) ∧
      (y : ℤ) = u * (q1 : ℤ) + v * (q2 : ℤ) := by
    refine ⟨e * ((p2 : ℤ) * (y : ℤ) - (q2 : ℤ) * x), e * ((q1 : ℤ) * x - (p1 : ℤ) * (y : ℤ)),
      ?_, ?_⟩
    · have h1 : e * ((p2 : ℤ) * (y : ℤ) - (q2 : ℤ) * x) * (p1 : ℤ) +
          e * ((q1 : ℤ) * x - (p1 : ℤ) * (y : ℤ)) * (p2 : ℤ) =
          e * (-((q2 : ℤ) * (p1 : ℤ) - (p2 : ℤ) * (q1 : ℤ)) * x) := by ring
      rw [h1, hdet, show e * (- -e * x) = (e * e) * x by ring, he2, one_mul]
    · have h1 : e * ((p2 : ℤ) * (y : ℤ) - (q2 : ℤ) * x) * (q1 : ℤ) +
          e * ((q1 : ℤ) * x - (p1 : ℤ) * (y : ℤ)) * (q2 : ℤ) =
          e * (-((q2 : ℤ) * (p1 : ℤ) - (p2 : ℤ) * (q1 : ℤ)) * (y : ℤ)) := by ring
      rw [h1, hdet, show e * (- -e * (y : ℤ)) = (e * e) * (y : ℤ) by ring, he2, one_mul]
  rcases hu_ex with ⟨u, v, hx_eq, hy_eq⟩
  have hsig_abs : |sig| = 1 := by
    have hsq : sig * sig = 1 := by rw [hsig]; exact_mod_cast he2
    rcases mul_self_eq_one_iff.1 hsq with h | h <;> simp [h]
  have hcomb : sig * ((y : ℝ) * κ - (x : ℝ)) =
      (u : ℝ) * (sig * ((q1 : ℝ) * κ - (p1 : ℝ))) -
        (v : ℝ) * (-(sig * ((q2 : ℝ) * κ - (p2 : ℝ)))) := by
    have hxR : (x : ℝ) = (u : ℝ) * (p1 : ℝ) + (v : ℝ) * (p2 : ℝ) := by exact_mod_cast hx_eq
    have hyR : (y : ℝ) = (u : ℝ) * (q1 : ℝ) + (v : ℝ) * (q2 : ℝ) := by exact_mod_cast hy_eq
    rw [hxR, hyR]; ring
  rw [show |(y : ℝ) * κ - (x : ℝ)| = |sig * ((y : ℝ) * κ - (x : ℝ))| by
    rw [abs_mul, hsig_abs, one_mul], hcomb]
  by_cases hv : v = 0
  · have hu_pos : 1 ≤ u := by
      have : (y : ℤ) = u * (q1 : ℤ) := by simpa [hv] using hy_eq
      nlinarith
    have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    rw [hv, Int.cast_zero, zero_mul, sub_zero, abs_of_pos (by nlinarith)]
    nlinarith
  · rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
    · have hv1 : v ≤ -1 := by omega
      have hu_pos : 1 ≤ u := by nlinarith
      have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
      have hvR : (v : ℝ) ≤ -1 := by exact_mod_cast hv1
      exact le_trans (by nlinarith) (le_abs_self _)
    · have hv1 : 1 ≤ v := by omega
      have hu_neg : u ≤ -1 := by nlinarith
      have huR : (u : ℝ) ≤ -1 := by exact_mod_cast hu_neg
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      exact le_trans (by nlinarith) (neg_le_abs _)

private theorem hom_lower_bound_of_cfPrefix_aux (a0 : ℕ) (rest : List ℕ)
    (hrest : ∀ a ∈ rest, 1 ≤ a) (κ : ℝ) :
    0 < (-1 : ℝ) ^ rest.length * (((cfPrefix a0 rest).2.2.2 : ℝ) * κ -
          ((cfPrefix a0 rest).2.2.1 : ℝ)) →
      (-1 : ℝ) ^ rest.length *
          ((((cfPrefix a0 rest).2.2.2 + (cfPrefix a0 rest).2.1 : ℕ) : ℝ) * κ -
            (((cfPrefix a0 rest).2.2.1 + (cfPrefix a0 rest).1 : ℕ) : ℝ)) < 0 →
      ∀ {y : ℕ}, 1 ≤ y → y < (cfPrefix a0 rest).2.2.2 → ∀ x : ℤ,
        1 / (((rest.foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) ≤ |(y : ℝ) * κ - (x : ℝ)| := by
  induction rest using List.reverseRecOn with
  | nil =>
    intro _ _ y hy1 hyq _
    simp [cfPrefix] at hyq
    omega
  | append_singleton l a ih =>
    intro h1 h2 y hy1 hyq x
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => hrest b (List.mem_append_left _ hb)
    have ha : 1 ≤ a := hrest a (List.mem_append_right _ (List.mem_singleton_self a))
    rcases cfPrefix_invariants a0 l hl with ⟨hqle, hq1, hdet⟩
    set p0 := (cfPrefix a0 l).1
    set q0 := (cfPrefix a0 l).2.1
    set p1 := (cfPrefix a0 l).2.2.1
    set q1 := (cfPrefix a0 l).2.2.2
    set p2 := a * p1 + p0
    set q2 := a * q1 + q0
    set sig : ℝ := (-1 : ℝ) ^ l.length
    have hsig2 : sig * sig = 1 := by
      simp only [sig]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcf : cfPrefix a0 (l ++ [a]) = (p1, q1, p2, q2) := by
      rw [cfPrefix_append]; rfl
    have hsig_step : (-1 : ℝ) ^ (l ++ [a]).length = -sig := by simp [sig, pow_succ]
    rw [hcf, hsig_step] at h1 h2
    rw [hcf] at hyq
    dsimp only at h1 h2 hyq
    set δ0 : ℝ := (q0 : ℝ) * κ - (p0 : ℝ)
    set δ1 : ℝ := (q1 : ℝ) * κ - (p1 : ℝ)
    set δ2 : ℝ := (q2 : ℝ) * κ - (p2 : ℝ)
    have hδ2_eq : δ2 = (a : ℝ) * δ1 + δ0 := by simp only [δ2, δ1, δ0, p2, q2]; push_cast; ring
    have hneg_δ2 : 0 < -(sig * δ2) := by simpa [neg_mul] using h1
    have hpos_sum : 0 < sig * (δ2 + δ1) := by
      have hcast : (((q2 + q1 : ℕ) : ℝ) * κ - ((p2 + p1 : ℕ) : ℝ)) = δ2 + δ1 := by
        simp only [δ2, δ1]; push_cast; ring
      rw [hcast, neg_mul] at h2; linarith
    have hpos_δ1 : 0 < sig * δ1 := by linarith
    have hδ1_gt_δ2 : -(sig * δ2) < sig * δ1 := by linarith
    by_cases hy_lt : y < q1
    · have hih_cond : sig * (((q1 + q0 : ℕ) : ℝ) * κ - ((p1 + p0 : ℕ) : ℝ)) < 0 := by
        have hcast : (((q1 + q0 : ℕ) : ℝ) * κ - ((p1 + p0 : ℕ) : ℝ)) = δ1 + δ0 := by
          simp only [δ1, δ0]; push_cast; ring
        rw [hcast]
        have ha1 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          linarith
        have hre : sig * (δ1 + δ0) = sig * δ2 - ((a : ℝ) - 1) * (sig * δ1) := by
          rw [hδ2_eq]; ring
        rw [hre]; nlinarith
      have hprev := ih hl hpos_δ1 hih_cond hy1 hy_lt x
      have hmax_le : l.foldl max 0 ≤ (l ++ [a]).foldl max 0 := by
        simp [List.foldl_append]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hden_pos : (0 : ℝ) < (((l.foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) := by positivity
      have hden_le : (((l.foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) ≤
          ((((l ++ [a]).foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right hmax_le 2) hy_pos.le
      exact le_trans (one_div_le_one_div_of_le hden_pos hden_le) hprev
    · push Not at hy_lt
      have hdet2 : (q2 : ℤ) * (p1 : ℤ) - (p2 : ℤ) * (q1 : ℤ) = -((-1 : ℤ) ^ l.length) := by
        simp only [p2, q2]; push_cast; linarith [hdet]
      have hdet2R : (q2 : ℝ) * (p1 : ℝ) - (p2 : ℝ) * (q1 : ℝ) = -sig := by
        simpa [sig] using congrArg (Int.cast (R := ℝ)) hdet2
      have hcomb : (q2 : ℝ) * (sig * δ1) + (q1 : ℝ) * (-(sig * δ2)) = 1 := by
        have hlin : (q2 : ℝ) * δ1 - (q1 : ℝ) * δ2 = sig := by
          have : (q2 : ℝ) * δ1 - (q1 : ℝ) * δ2 = (q1 : ℝ) * (p2 : ℝ) - (p1 : ℝ) * (q2 : ℝ) := by
            simp only [δ1, δ2]; ring
          linarith [this, hdet2R]
        have hmul : sig * ((q2 : ℝ) * δ1 - (q1 : ℝ) * δ2) = sig * sig := by rw [hlin]
        linarith [hmul, hsig2]
      have hq_sum_pos : (0 : ℝ) < (q2 : ℝ) + (q1 : ℝ) := by
        exact_mod_cast (by omega : 0 < q2 + q1)
      have hδ1_lower : 1 / ((q2 : ℝ) + (q1 : ℝ)) ≤ sig * δ1 := by
        rw [div_le_iff₀ hq_sum_pos]
        have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
        nlinarith [hcomb, hδ1_gt_δ2]
      have he2 : ((-1 : ℤ) ^ l.length) * ((-1 : ℤ) ^ l.length) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hge_δ1 : sig * δ1 ≤ |(y : ℝ) * κ - (x : ℝ)| :=
        unimodular_step_bound hq1 hy1 hyq he2 (by simp [sig]) hdet2 hpos_δ1 hneg_δ2
      have hq_bound : (q2 : ℝ) + (q1 : ℝ) ≤
          ((((l ++ [a]).foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) := by
        have ha_le : a ≤ (l ++ [a]).foldl max 0 := by simp [List.foldl_append]
        have hnat : q2 + q1 ≤ ((l ++ [a]).foldl max 0 + 2) * y := by
          have h1' : q2 + q1 = (a + 1) * q1 + q0 := by simp only [q2]; ring
          have h2' : (a + 1) * q1 + q0 ≤ (a + 2) * q1 := by nlinarith
          have h3' : (a + 2) * q1 ≤ ((l ++ [a]).foldl max 0 + 2) * y :=
            Nat.mul_le_mul (Nat.add_le_add_right ha_le 2) hy_lt
          omega
        exact_mod_cast hnat
      exact le_trans (one_div_le_one_div_of_le hq_sum_pos hq_bound) (le_trans hδ1_lower hge_δ1)

/-- Elementary unimodular continued-fraction prefix homogeneous lower bound: if $\kappa$ lies
strictly between $p_N / q_N$ and $(p_N + p_{N-1}) / (q_N + q_{N-1})$, then for every integer
$1 \le y < q_N$ and every $x \in \mathbb{Z}$,
$$|y \kappa - x| \ge \frac{1}{(\max_{1 \le i \le N} a_i + 2) y}.$$ -/
theorem hom_lower_bound_of_cfPrefix (a0 : ℕ) (rest : List ℕ)
    (hrest : ∀ a ∈ rest, 1 ≤ a) (κ : ℝ)
    (hlo : min (((cfPrefix a0 rest).2.2.1 : ℝ) / ((cfPrefix a0 rest).2.2.2 : ℝ))
        ((((cfPrefix a0 rest).2.2.1 + (cfPrefix a0 rest).1 : ℕ) : ℝ) /
          (((cfPrefix a0 rest).2.2.2 + (cfPrefix a0 rest).2.1 : ℕ) : ℝ)) < κ)
    (hhi : κ < max (((cfPrefix a0 rest).2.2.1 : ℝ) / ((cfPrefix a0 rest).2.2.2 : ℝ))
        ((((cfPrefix a0 rest).2.2.1 + (cfPrefix a0 rest).1 : ℕ) : ℝ) /
          (((cfPrefix a0 rest).2.2.2 + (cfPrefix a0 rest).2.1 : ℕ) : ℝ)))
    {y : ℕ} (hy1 : 1 ≤ y) (hyq : y < (cfPrefix a0 rest).2.2.2) (x : ℤ) :
    1 / (((rest.foldl max 0 + 2 : ℕ) : ℝ) * (y : ℝ)) ≤ |(y : ℝ) * κ - (x : ℝ)| := by
  set s := cfPrefix a0 rest
  rcases cfPrefix_invariants a0 rest hrest with ⟨_, hq1, hdet⟩
  have hq_pos : (0 : ℝ) < (s.2.2.2 : ℝ) := by exact_mod_cast (by omega : 0 < s.2.2.2)
  have hqsum_pos : (0 : ℝ) < ((s.2.2.2 + s.2.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < s.2.2.2 + s.2.1)
  have hdetR : (s.2.2.2 : ℝ) * (s.1 : ℝ) - (s.2.2.1 : ℝ) * (s.2.1 : ℝ) =
      (-1 : ℝ) ^ rest.length := by simpa using congrArg (Int.cast (R := ℝ)) hdet
  have hdiff :
      (((s.2.2.1 + s.1 : ℕ) : ℝ) / ((s.2.2.2 + s.2.1 : ℕ) : ℝ)) -
        ((s.2.2.1 : ℝ) / (s.2.2.2 : ℝ)) =
      (-1 : ℝ) ^ rest.length / ((s.2.2.2 : ℝ) * ((s.2.2.2 + s.2.1 : ℕ) : ℝ)) := by
    rw [div_sub_div _ _ hqsum_pos.ne' hq_pos.ne', ← hdetR]
    push_cast; ring
  rcases Nat.even_or_odd rest.length with heven | hodd
  · have hsign : (-1 : ℝ) ^ rest.length = 1 := heven.neg_one_pow
    rw [hsign] at hdiff
    have hlt_frac : (s.2.2.1 : ℝ) / (s.2.2.2 : ℝ) <
        ((s.2.2.1 + s.1 : ℕ) : ℝ) / ((s.2.2.2 + s.2.1 : ℕ) : ℝ) := by
      have : 0 < (1 : ℝ) / ((s.2.2.2 : ℝ) * ((s.2.2.2 + s.2.1 : ℕ) : ℝ)) := by positivity
      linarith
    rw [min_eq_left hlt_frac.le] at hlo
    rw [max_eq_right hlt_frac.le] at hhi
    have h1 : 0 < (-1 : ℝ) ^ rest.length * ((s.2.2.2 : ℝ) * κ - (s.2.2.1 : ℝ)) := by
      rw [hsign, one_mul]; linarith [(div_lt_iff₀ hq_pos).1 hlo]
    have h2 : (-1 : ℝ) ^ rest.length *
        (((s.2.2.2 + s.2.1 : ℕ) : ℝ) * κ - ((s.2.2.1 + s.1 : ℕ) : ℝ)) < 0 := by
      rw [hsign, one_mul]; linarith [(lt_div_iff₀ hqsum_pos).1 hhi]
    exact hom_lower_bound_of_cfPrefix_aux a0 rest hrest κ h1 h2 hy1 hyq x
  · have hsign : (-1 : ℝ) ^ rest.length = -1 := hodd.neg_one_pow
    rw [hsign] at hdiff
    have hlt_frac : ((s.2.2.1 + s.1 : ℕ) : ℝ) / ((s.2.2.2 + s.2.1 : ℕ) : ℝ) <
        (s.2.2.1 : ℝ) / (s.2.2.2 : ℝ) := by
      have : (-1 : ℝ) / ((s.2.2.2 : ℝ) * ((s.2.2.2 + s.2.1 : ℕ) : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
    rw [min_eq_right hlt_frac.le] at hlo
    rw [max_eq_left hlt_frac.le] at hhi
    have h1 : 0 < (-1 : ℝ) ^ rest.length * ((s.2.2.2 : ℝ) * κ - (s.2.2.1 : ℝ)) := by
      rw [hsign, neg_one_mul]; linarith [(lt_div_iff₀ hq_pos).1 hhi]
    have h2 : (-1 : ℝ) ^ rest.length *
        (((s.2.2.2 + s.2.1 : ℕ) : ℝ) * κ - ((s.2.2.1 + s.1 : ℕ) : ℝ)) < 0 := by
      rw [hsign, neg_one_mul]; linarith [(div_lt_iff₀ hqsum_pos).1 hlo]
    exact hom_lower_bound_of_cfPrefix_aux a0 rest hrest κ h1 h2 hy1 hyq x

private def tauCFPrefix41 : List ℕ :=
  [5, 3, 3, 1, 5, 1, 8, 4, 6, 1, 4, 1, 1, 1, 9, 1, 4, 4, 9, 1,
   5, 1, 1, 1, 5, 1, 1, 1, 2, 1, 4, 2, 5, 1, 1, 1, 1, 5, 1, 13, 1]

private def tauCFPrefix69Tail : List ℕ :=
  [47, 18, 15, 1, 2, 49, 4, 2, 2, 1, 1, 6, 1, 2, 4, 1, 1, 1, 1,
   5, 1, 1, 1, 2, 5, 5, 1, 1]

private def tauCFPrefix69 : List ℕ :=
  tauCFPrefix41 ++ tauCFPrefix69Tail

private def cfState41 : ℕ × ℕ × ℕ × ℕ :=
  (1482673743511818451, 181069193405237513, 1589736540035431442, 194144068639975995)

private def cfState69 : ℕ × ℕ × ℕ × ℕ :=
  (151923063758478388259486939504480, 18553364645983481775981488085521,
   279286791688025658508849870525521, 34107459123075987278056929200353)

private theorem cfPrefix_tau41 : cfPrefix 8 tauCFPrefix41 = cfState41 := by decide

private theorem cfPrefix_tau69 : cfPrefix 8 tauCFPrefix69 = cfState69 := by
  rw [tauCFPrefix69, cfPrefix_append, cfPrefix_tau41]
  decide

private theorem tau_hom_bound_of_state {rest : List ℕ} {st : ℕ × ℕ × ℕ × ℕ} {M B : ℕ}
    (hst : cfPrefix 8 rest = st) (hrest : ∀ a ∈ rest, 1 ≤ a) (hmax : rest.foldl max 0 + 2 = M)
    (hq : B < st.2.2.2) (hq0 : 0 < st.2.2.2)
    (hlo_nat : (st.2.2.1 + st.1) * s68 < tauLoNat * (st.2.2.2 + st.2.1))
    (hhi_nat : tauHiNat * st.2.2.2 < st.2.2.1 * s68)
    {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ B) (x : ℤ) :
    1 / ((M : ℝ) * (y : ℝ)) ≤ |(y : ℝ) * tau - (x : ℝ)| := by
  have ht := tau_bounds
  have hS68 : (0 : ℝ) < (10 ^ 68 : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (st.2.2.2 : ℝ) := by exact_mod_cast hq0
  have hqsum_pos : (0 : ℝ) < ((st.2.2.2 + st.2.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < st.2.2.2 + st.2.1)
  have hlo_lt : ((st.2.2.1 + st.1 : ℕ) : ℝ) / ((st.2.2.2 + st.2.1 : ℕ) : ℝ) < tau := by
    have hR : ((st.2.2.1 + st.1 : ℕ) : ℝ) * (10 ^ 68 : ℝ) <
        (tauLoNat : ℝ) * ((st.2.2.2 + st.2.1 : ℕ) : ℝ) := by
      rw [← s68_cast]; exact_mod_cast hlo_nat
    exact lt_trans ((div_lt_div_iff₀ hqsum_pos hS68).2 hR) ht.1
  have hhi_lt : tau < (st.2.2.1 : ℝ) / (st.2.2.2 : ℝ) := by
    have hR : (tauHiNat : ℝ) * (st.2.2.2 : ℝ) < (st.2.2.1 : ℝ) * (10 ^ 68 : ℝ) := by
      rw [← s68_cast]; exact_mod_cast hhi_nat
    exact lt_trans ht.2 ((div_lt_div_iff₀ hS68 hq_pos).2 hR)
  have hres := hom_lower_bound_of_cfPrefix 8 rest hrest tau
    (by rw [hst]; exact lt_of_le_of_lt (min_le_right _ _) hlo_lt)
    (by rw [hst]; exact lt_of_lt_of_le hhi_lt (le_max_left _ _))
    hy1 (by rw [hst]; exact lt_of_le_of_lt hy hq) x
  rwa [hmax] at hres

/-- Homogeneous Diophantine lower bound for $\tau = \log 10 / \log \alpha$ up to
$2.1 \times 10^{31}$: $|y\tau - x| \ge 1 / (51 y)$ for all $1 \le y \le 21 \cdot 10^{30}$ and
$x \in \mathbb{Z}$. -/
theorem tau_hom_bound_M1 {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 21 * 10 ^ 30) (x : ℤ) :
    1 / ((51 : ℝ) * (y : ℝ)) ≤ |(y : ℝ) * tau - (x : ℝ)| := by
  have hrest : ∀ a ∈ tauCFPrefix69, 1 ≤ a := by
    intro a ha
    rw [tauCFPrefix69, List.mem_append] at ha
    rcases ha with ha | ha
    · exact (by decide : ∀ b ∈ tauCFPrefix41, 1 ≤ b) a ha
    · exact (by decide : ∀ b ∈ tauCFPrefix69Tail, 1 ≤ b) a ha
  have hmax : tauCFPrefix69.foldl max 0 + 2 = 51 := by
    rw [tauCFPrefix69, List.foldl_append,
      (by decide : tauCFPrefix41.foldl max 0 = 13)]
    decide
  have h := tau_hom_bound_of_state cfPrefix_tau69 hrest hmax
    (B := 21 * 10 ^ 30) (by decide) (by decide) (by decide) (by decide) hy1 hy x
  simpa only [Nat.cast_ofNat] using h

/-- Homogeneous Diophantine lower bound for $\tau = \log 10 / \log \alpha$ up to
$7 \times 10^{16}$: $|y\tau - x| \ge 1 / (15 y)$ for all $1 \le y \le 7 \cdot 10^{16}$ and
$x \in \mathbb{Z}$. -/
theorem tau_hom_bound_M2 {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 7 * 10 ^ 16) (x : ℤ) :
    1 / ((15 : ℝ) * (y : ℝ)) ≤ |(y : ℝ) * tau - (x : ℝ)| := by
  have h := tau_hom_bound_of_state cfPrefix_tau41 (M := 15) (B := 7 * 10 ^ 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy1 hy x
  simpa only [Nat.cast_ofNat] using h

/-! ### 4. Computable `Nat`-Only Binary-Reduction `logBracket` at Scale $10^{28}$ -/

/-- Scale-$10^{28}$ lower numerator for $\log 2$. -/
@[expose] def log2Lo28 : ℕ := 6931471805599453094172321214
/-- Definitional equation for `log2Lo28`. -/
theorem log2Lo28_def : log2Lo28 = 6931471805599453094172321214 := by rfl

/-- Scale-$10^{28}$ upper numerator for $\log 2$. -/
@[expose] def log2Hi28 : ℕ := 6931471805599453094172321215
/-- Definitional equation for `log2Hi28`. -/
theorem log2Hi28_def : log2Hi28 = 6931471805599453094172321215 := by rfl

/-- Scale-$10^{28}$ lower numerator for $\log 9$. -/
@[expose] def log9Lo28 : ℕ := 21972245773362193827904904738
/-- Definitional equation for `log9Lo28`. -/
theorem log9Lo28_def : log9Lo28 = 21972245773362193827904904738 := by rfl

/-- Scale-$10^{28}$ upper numerator for $\log 9$. -/
@[expose] def log9Hi28 : ℕ := 21972245773362193827904904739
/-- Definitional equation for `log9Hi28`. -/
theorem log9Hi28_def : log9Hi28 = 21972245773362193827904904739 := by rfl

/-- Scale-$10^{28}$ lower numerator for $\log \alpha$. -/
@[expose] def logAlphaLo28 : ℕ := 2811995743229618465120507640
/-- Definitional equation for `logAlphaLo28`. -/
theorem logAlphaLo28_def : logAlphaLo28 = 2811995743229618465120507640 := by rfl

/-- Scale-$10^{28}$ upper numerator for $\log \alpha$. -/
@[expose] def logAlphaHi28 : ℕ := 2811995743229618465120507641
/-- Definitional equation for `logAlphaHi28`. -/
theorem logAlphaHi28_def : logAlphaHi28 = 2811995743229618465120507641 := by rfl

private theorem div_bracket_scale28 {x : ℝ} {lo72 hi72 lo28 hi28 : ℕ}
    (hx : (lo72 : ℝ) / (s72 : ℝ) ≤ x ∧ x ≤ (hi72 : ℝ) / (s72 : ℝ))
    (h1 : lo28 * 10 ^ 44 ≤ lo72) (h2 : hi72 ≤ hi28 * 10 ^ 44) :
    (lo28 : ℝ) / (10 ^ 28 : ℝ) ≤ x ∧ x ≤ (hi28 : ℝ) / (10 ^ 28 : ℝ) := by
  have hS72 : (0 : ℝ) < (s72 : ℝ) := by exact_mod_cast (by decide : 0 < s72)
  have hS28 : (0 : ℝ) < (10 ^ 28 : ℝ) := by positivity
  have hs : (s72 : ℝ) = (10 ^ 44 : ℝ) * (10 ^ 28 : ℝ) := by
    simp only [s72, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  constructor
  · have h1R : (lo28 : ℝ) * (10 ^ 44 : ℝ) ≤ (lo72 : ℝ) := by exact_mod_cast h1
    have hR : (lo28 : ℝ) * (s72 : ℝ) ≤ (lo72 : ℝ) * (10 ^ 28 : ℝ) := by rw [hs]; nlinarith
    exact le_trans ((div_le_div_iff₀ hS28 hS72).2 hR) hx.1
  · have h2R : (hi72 : ℝ) ≤ (hi28 : ℝ) * (10 ^ 44 : ℝ) := by exact_mod_cast h2
    have hR : (hi72 : ℝ) * (10 ^ 28 : ℝ) ≤ (hi28 : ℝ) * (s72 : ℝ) := by rw [hs]; nlinarith
    exact le_trans hx.2 ((div_le_div_iff₀ hS72 hS28).2 hR)

/-- Scale-$10^{28}$ verified bracket for $\log 2$. -/
theorem log2_bounds28 :
    (log2Lo28 : ℝ) / (10 ^ 28 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi28 : ℝ) / (10 ^ 28 : ℝ) :=
  div_bracket_scale28 log2_bounds72 (by decide) (by decide)

/-- Scale-$10^{28}$ verified bracket for $\log 9$. -/
theorem log9_bounds28 :
    (log9Lo28 : ℝ) / (10 ^ 28 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ (log9Hi28 : ℝ) / (10 ^ 28 : ℝ) := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h3 := log3_bounds72
  have h9b : ((2 * log3Lo72 : ℕ) : ℝ) / (s72 : ℝ) ≤ Real.log 9 ∧
      Real.log 9 ≤ ((2 * log3Hi72 : ℕ) : ℝ) / (s72 : ℝ) := by
    rw [h9]; push_cast; simp only [mul_div_assoc]; constructor <;> linarith [h3.1, h3.2]
  exact div_bracket_scale28 h9b (by decide) (by decide)

/-- Scale-$10^{28}$ verified bracket for $\log \alpha$. -/
theorem logAlpha_bounds28 :
    (logAlphaLo28 : ℝ) / (10 ^ 28 : ℝ) ≤ Real.log plasticAlpha ∧
      Real.log plasticAlpha ≤ (logAlphaHi28 : ℝ) / (10 ^ 28 : ℝ) :=
  div_bracket_scale28 logAlpha_bounds72 (by decide) (by decide)

/-- Precomputed scale-$10^{28}$ lower numerator for $\log(1 + 2^{-k})$, $k = 1, \dots, 10$. -/
@[expose]
def logOneAddPow2Lo : ℕ → ℕ
  | 1 => 4054651081081643819780131147
  | 2 => 2231435513142097557662950897
  | 3 => 1177830356563834545387941088
  | 4 => 606246218164348425806061316
  | 5 => 307716586667536883710282073
  | 6 => 155041865359652541508540456
  | 7 => 77821404420549489474628997
  | 8 => 38986404156573230139373429
  | 9 => 19512201312617494396740492
  | 10 => 9760859730554588959608247
  | _ => 0

/-- Definitional equation for `logOneAddPow2Lo`. -/
theorem logOneAddPow2Lo_def (k : ℕ) :
    logOneAddPow2Lo k = match k with
      | 1 => 4054651081081643819780131147
      | 2 => 2231435513142097557662950897
      | 3 => 1177830356563834545387941088
      | 4 => 606246218164348425806061316
      | 5 => 307716586667536883710282073
      | 6 => 155041865359652541508540456
      | 7 => 77821404420549489474628997
      | 8 => 38986404156573230139373429
      | 9 => 19512201312617494396740492
      | 10 => 9760859730554588959608247
      | _ => 0 := by rfl

/-- Precomputed scale-$10^{28}$ upper numerator for $\log(1 + 2^{-k})$, $k = 1, \dots, 10$. -/
@[expose]
def logOneAddPow2Hi : ℕ → ℕ
  | 1 => 4054651081081643819780131167
  | 2 => 2231435513142097557662950912
  | 3 => 1177830356563834545387941100
  | 4 => 606246218164348425806061326
  | 5 => 307716586667536883710282081
  | 6 => 155041865359652541508540463
  | 7 => 77821404420549489474629004
  | 8 => 38986404156573230139373435
  | 9 => 19512201312617494396740498
  | 10 => 9760859730554588959608252
  | _ => 0

/-- Definitional equation for `logOneAddPow2Hi`. -/
theorem logOneAddPow2Hi_def (k : ℕ) :
    logOneAddPow2Hi k = match k with
      | 1 => 4054651081081643819780131167
      | 2 => 2231435513142097557662950912
      | 3 => 1177830356563834545387941100
      | 4 => 606246218164348425806061326
      | 5 => 307716586667536883710282081
      | 6 => 155041865359652541508540463
      | 7 => 77821404420549489474629004
      | 8 => 38986404156573230139373435
      | 9 => 19512201312617494396740498
      | 10 => 9760859730554588959608252
      | _ => 0 := by rfl

private theorem logOneAddPow2_step_sound (k K : ℕ)
    (h1 : (atanhNatBounds 1 (2 ^ (k + 1) + 1) K s28).1 = logOneAddPow2Lo k)
    (h2 : (atanhNatBounds 1 (2 ^ (k + 1) + 1) K s28).2 = logOneAddPow2Hi k) :
    (logOneAddPow2Lo k : ℝ) / (10 ^ 28 : ℝ) ≤
        Real.log ((((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ)) ∧
      Real.log ((((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ)) ≤
        (logOneAddPow2Hi k : ℝ) / (10 ^ 28 : ℝ) := by
  have hpq : 1 < 2 ^ (k + 1) + 1 := by
    have : 0 < 2 ^ (k + 1) := by positivity
    omega
  have h := atanhNatBounds_sound (K := K) hpq (by decide : 0 < s28)
  rw [h1, h2, s28_cast] at h
  have hrat : (((2 ^ (k + 1) + 1 : ℕ) : ℝ) + (1 : ℕ)) /
      (((2 ^ (k + 1) + 1 : ℕ) : ℝ) - (1 : ℕ)) =
      (((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
    push_cast; rw [pow_succ']
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]; ring
  rwa [hrat] at h

/-- Verified scale-$10^{28}$ brackets for $\log((2^k + 1) / 2^k)$, $1 \le k \le 10$. -/
theorem logOneAddPow2_bounds28 {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (logOneAddPow2Lo k : ℝ) / (10 ^ 28 : ℝ) ≤
        Real.log ((((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ)) ∧
      Real.log ((((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ)) ≤
        (logOneAddPow2Hi k : ℝ) / (10 ^ 28 : ℝ) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact logOneAddPow2_step_sound 1 19 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 2 14 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 3 11 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 4 9 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 5 7 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 6 6 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 7 6 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 8 5 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 9 5 (by decide) (by decide)
  · exact logOneAddPow2_step_sound 10 4 (by decide) (by decide)

/-- Single binary-reduction step for `logBracket` at shift `k`. -/
@[expose]
def logBracketStep (k : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b, lo, hi) := st
  let p := 2 ^ k
  if b * (p + 1) ≤ a * p then
    (a * p, b * (p + 1), lo + logOneAddPow2Lo k, hi + logOneAddPow2Hi k)
  else
    st

/-- Definitional equation for `logBracketStep`. -/
theorem logBracketStep_def (k : ℕ) (st : ℕ × ℕ × ℕ × ℕ) :
    logBracketStep k st =
      let (a, b, lo, hi) := st
      let p := 2 ^ k
      if b * (p + 1) ≤ a * p then
        (a * p, b * (p + 1), lo + logOneAddPow2Lo k, hi + logOneAddPow2Hi k)
      else
        st := by rfl

/-- Fold of `logBracketStep` over a list of shifts. -/
@[expose]
def logBracketLoop (ks : List ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ks.foldl (fun s k => logBracketStep k s) st

/-- Definitional equation for `logBracketLoop`. -/
theorem logBracketLoop_def (ks : List ℕ) (st : ℕ × ℕ × ℕ × ℕ) :
    logBracketLoop ks st = ks.foldl (fun s k => logBracketStep k s) st := by rfl

/-- Computable `Nat`-only binary-reduction logarithm bracket at scale $10^{28}$ for `N ≥ 1`. -/
@[expose]
def logBracket (N : ℕ) : ℕ × ℕ :=
  let e := Nat.log2 N
  let st := logBracketLoop [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (N, 2 ^ e, e * log2Lo28, e * log2Hi28)
  let tail := atanhNatBounds (st.1 - st.2.1) (st.1 + st.2.1) 4 (10 ^ 28)
  (st.2.2.1 + tail.1, st.2.2.2 + tail.2)

/-- Definitional equation for `logBracket`. -/
theorem logBracket_def (N : ℕ) :
    logBracket N =
      let e := Nat.log2 N
      let st := logBracketLoop [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
        (N, 2 ^ e, e * log2Lo28, e * log2Hi28)
      let tail := atanhNatBounds (st.1 - st.2.1) (st.1 + st.2.1) 4 (10 ^ 28)
      (st.2.2.1 + tail.1, st.2.2.2 + tail.2) := by rfl

private def logBracketInv (N : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < st.2.1 ∧ st.2.1 ≤ st.1 ∧
    (st.2.2.1 : ℝ) / (10 ^ 28 : ℝ) + Real.log ((st.1 : ℝ) / (st.2.1 : ℝ)) ≤ Real.log (N : ℝ) ∧
    Real.log (N : ℝ) ≤ (st.2.2.2 : ℝ) / (10 ^ 28 : ℝ) + Real.log ((st.1 : ℝ) / (st.2.1 : ℝ))

private theorem logBracketStep_preserves {N k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    {st : ℕ × ℕ × ℕ × ℕ} (h : logBracketInv N st) :
    logBracketInv N (logBracketStep k st) := by
  rcases st with ⟨a, b, lo, hi⟩
  rcases h with ⟨hb, hba, hlo, hhi⟩
  dsimp only [logBracketStep]
  split_ifs with hcond
  · have hp_pos : 0 < 2 ^ k := by positivity
    have hp1_pos : 0 < 2 ^ k + 1 := by omega
    have hb'_pos : 0 < b * (2 ^ k + 1) := Nat.mul_pos hb hp1_pos
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hp_posR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hp_pos
    have hp1_posR : (0 : ℝ) < ((2 ^ k + 1 : ℕ) : ℝ) := by exact_mod_cast hp1_pos
    have hlog_split : Real.log ((a : ℝ) / (b : ℝ)) =
        Real.log ((((2 ^ k + 1 : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ)) +
          Real.log (((a * 2 ^ k : ℕ) : ℝ) / ((b * (2 ^ k + 1) : ℕ) : ℝ)) := by
      rw [← Real.log_mul (div_pos hp1_posR hp_posR).ne'
        (div_pos (by exact_mod_cast Nat.mul_pos (lt_of_lt_of_le hb hba) hp_pos)
          (by exact_mod_cast hb'_pos)).ne']
      congr 1; push_cast; field_simp [hb_pos.ne', hp_posR.ne', hp1_posR.ne']
    have hk_bnds := logOneAddPow2_bounds28 hk1 hk10
    refine ⟨hb'_pos, hcond, ?_, ?_⟩
    · simp only [Nat.cast_add, add_div]; linarith [hlo, hlog_split, hk_bnds.1]
    · simp only [Nat.cast_add, add_div]; linarith [hhi, hlog_split, hk_bnds.2]
  · exact ⟨hb, hba, hlo, hhi⟩

private theorem logBracketLoop_preserves {N : ℕ} (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 10) {st : ℕ × ℕ × ℕ × ℕ} (h : logBracketInv N st) :
    logBracketInv N (logBracketLoop ks st) := by
  induction ks generalizing st with
  | nil => exact h
  | cons k rest ih =>
    have hk := hks k List.mem_cons_self
    have hrest : ∀ j ∈ rest, 1 ≤ j ∧ j ≤ 10 := fun j hj => hks j (List.mem_cons_of_mem k hj)
    exact ih hrest (logBracketStep_preserves hk.1 hk.2 h)

/-- Soundness of `logBracket`: for every `N ≥ 1`, `logBracket N` gives verified lower and upper
bounds for $\log N$ at scale $10^{28}$. -/
theorem logBracket_sound (N : ℕ) (hN : 1 ≤ N) :
    ((logBracket N).1 : ℝ) / (10 ^ 28 : ℝ) ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ ((logBracket N).2 : ℝ) / (10 ^ 28 : ℝ) := by
  set e := Nat.log2 N
  set st0 : ℕ × ℕ × ℕ × ℕ := (N, 2 ^ e, e * log2Lo28, e * log2Hi28)
  have hst0 : logBracketInv N st0 := by
    have hpow_le : 2 ^ e ≤ N := Nat.log2_self_le (by omega)
    have hpow_pos : 0 < 2 ^ e := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpow_posR : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast hpow_pos
    have hlog_split : Real.log (N : ℝ) =
        (e : ℝ) * Real.log 2 + Real.log ((N : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by
      rw [Real.log_div hN_pos.ne' hpow_posR.ne', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      ring
    have h2 := log2_bounds28
    refine ⟨hpow_pos, hpow_le, ?_, ?_⟩
    · simp only [st0, Nat.cast_mul, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α := ℝ) e)
      linarith
    · simp only [st0, Nat.cast_mul, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) e)
      linarith
  have hks : ∀ k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ), 1 ≤ k ∧ k ≤ 10 := by decide
  have hst := logBracketLoop_preserves [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] hks hst0
  set st := logBracketLoop [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] st0
  rcases hst with ⟨hb, hba, hlo, hhi⟩
  have htail := log_bounds_of_rat_ratio (a := st.1) (b := st.2.1) (K := 4) (S := 10 ^ 28)
    hb hba (by decide)
  have hS28_cast : ((10 ^ 28 : ℕ) : ℝ) = (10 ^ 28 : ℝ) := by norm_num
  rw [hS28_cast] at htail
  rw [logBracket_def]
  dsimp only [e, st0, st]
  constructor
  · simp only [Nat.cast_add, add_div]; linarith [hlo, htail.1]
  · simp only [Nat.cast_add, add_div]; linarith [hhi, htail.2]

end

end Papers.arxiv_2408_10712
