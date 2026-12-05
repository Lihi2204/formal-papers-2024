module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shalosh B. Ekhad and Doron Zeilberger, "Efficient Evaluations of Weighted Sums over the Boolean
   Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura", arXiv:2402.15063v2,
   https://arxiv.org/abs/2402.15063v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_15063.Weights

import Mathlib.Algebra.BigOperators.Field
import Papers.arxiv_2402_15063.MarkovianBooleanSum

/-!
# Closed-Form Harmonic Evaluations and Second-Order Holonomic Recurrences

This module formalizes Mark van Hoeij's closed-form rational and harmonic-sum expressions for the
decoupled Boolean-lattice sequences $B_p(x)$, $D_p(x)$, and $C_p(x)$, proves that the closed form
for $D_p(x)$ satisfies the quadratic-time Markovian dynamic-programming step, telescopes $D_p(x)$ to
$C_p(x)$ (yielding $C_p(p) = p(p + 1)^2$), and establishes explicit homogeneous second-order linear
recurrences for $D_p(X)$ and $C_p(X)$ over $\mathbb{Q}(X)$ with non-vanishing leading and trailing
coefficients.

## Main declarations

* **Closed-form carriers**: `Papers.arxiv_2402_15063.harmonicCubicSum`,
  `Papers.arxiv_2402_15063.closedFormB`, `Papers.arxiv_2402_15063.closedFormDPoly`,
  `Papers.arxiv_2402_15063.closedFormD`, `Papers.arxiv_2402_15063.closedFormCPoly`,
  `Papers.arxiv_2402_15063.closedFormC`.
* **Dynamic-programming step and telescoping evaluation**:
  `Papers.arxiv_2402_15063.closedFormD_step`, `Papers.arxiv_2402_15063.closedFormC_one`,
  `Papers.arxiv_2402_15063.closedFormC_succ_sub`,
  `Papers.arxiv_2402_15063.sum_closedFormD_eq_closedFormC`,
  `Papers.arxiv_2402_15063.sum_closedFormD_eq_closedFormC_of_two_le`,
  `Papers.arxiv_2402_15063.closedFormC_natCast`.
* **Homogeneous second-order linear recurrences over `RatFunc ℚ`**:
  `Papers.arxiv_2402_15063.closedFormDRatPart`,
  `Papers.arxiv_2402_15063.closedFormDHarmonicFactor`,
  `Papers.arxiv_2402_15063.holonomicRatioD`, `Papers.arxiv_2402_15063.holonomicCoeffD2`,
  `Papers.arxiv_2402_15063.holonomicCoeffD1`, `Papers.arxiv_2402_15063.holonomicCoeffD0`,
  `Papers.arxiv_2402_15063.closedFormCRatPart`,
  `Papers.arxiv_2402_15063.closedFormCHarmonicFactor`,
  `Papers.arxiv_2402_15063.holonomicRatioC`, `Papers.arxiv_2402_15063.holonomicCoeffC2`,
  `Papers.arxiv_2402_15063.holonomicCoeffC1`, `Papers.arxiv_2402_15063.holonomicCoeffC0`,
  `Papers.arxiv_2402_15063.closedFormD_second_order_recurrence`,
  `Papers.arxiv_2402_15063.closedFormC_second_order_recurrence`.

## Source correspondence

* Closed-form expression for $B_p(x)$ (`main.tex`, line 264):
  `Papers.arxiv_2402_15063.closedFormB`.
* Quadratic-time dynamic-programming recurrence for $D_p(x)$ and its closed-form solution via Mark
  van Hoeij's postscript (`main.tex`, lines 281–282 and 313–324):
  `Papers.arxiv_2402_15063.harmonicCubicSum`, `Papers.arxiv_2402_15063.closedFormDPoly`,
  `Papers.arxiv_2402_15063.closedFormD`, `Papers.arxiv_2402_15063.closedFormD_step`.
* Telescoping evaluation $C_p(x) = \sum_{p'=1}^{p-1} D_{p'}(x)$ and diagonal specialization
  $C_p(p) = p(p + 1)^2$ (`main.tex`, lines 295–297 and 313–324):
  `Papers.arxiv_2402_15063.closedFormCPoly`, `Papers.arxiv_2402_15063.closedFormC`,
  `Papers.arxiv_2402_15063.closedFormC_one`, `Papers.arxiv_2402_15063.closedFormC_succ_sub`,
  `Papers.arxiv_2402_15063.sum_closedFormD_eq_closedFormC`,
  `Papers.arxiv_2402_15063.sum_closedFormD_eq_closedFormC_of_two_le`,
  `Papers.arxiv_2402_15063.closedFormC_natCast`.
* Homogeneous second-order linear recurrences for $D_p(x)$ and $C_p(x)$ (`main.tex`,
  lines 283–292): `Papers.arxiv_2402_15063.closedFormD_second_order_recurrence`,
  `Papers.arxiv_2402_15063.closedFormC_second_order_recurrence`.
-/

public section

namespace Papers.arxiv_2402_15063

/-! ### Closed-form carriers over a field -/

section ClosedForms

variable {K : Type*} [Field K]

/-- Finite harmonic-type sum $\sum_{k=1}^{p-1} \frac{k}{x^3 - x + k - k^3}$ governing the
non-rational part of the decoupled sequences $D_p(x)$ and $C_p(x)$. -/
def harmonicCubicSum (x : K) (p : ℕ) : K :=
  ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) / cubicDenom x k

/-- Definitional unfolding of `harmonicCubicSum`. -/
theorem harmonicCubicSum_def (x : K) (p : ℕ) :
    harmonicCubicSum x p = ∑ k ∈ Finset.Icc 1 (p - 1), (k : K) / cubicDenom x k := by
  rfl

/-- At `p = 0`, `harmonicCubicSum x 0` vanishes. -/
@[simp, grind =]
theorem harmonicCubicSum_zero (x : K) : harmonicCubicSum x 0 = 0 := by
  simp only [harmonicCubicSum_def, Nat.zero_sub, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- At `p = 1`, `harmonicCubicSum x 1` vanishes. -/
@[simp, grind =]
theorem harmonicCubicSum_one (x : K) : harmonicCubicSum x 1 = 0 := by
  simp only [harmonicCubicSum_def, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- Forward-shift step for `harmonicCubicSum` when $p \ge 1$. -/
theorem harmonicCubicSum_succ {x : K} {p : ℕ} (hp : 1 ≤ p) :
    harmonicCubicSum x (p + 1) = harmonicCubicSum x p + (p : K) / cubicDenom x p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hle : 1 ≤ n + 1 := by omega
  simp only [harmonicCubicSum_def, Nat.add_sub_cancel, Finset.sum_Icc_succ_top hle]

/-- Closed-form rational expression $\frac{12 p^2 (p - x)}{x (x + 1) (x - 1)}$ for the decoupled
multiplicative sum $B_p(x)$. -/
def closedFormB (x : K) (p : ℕ) : K :=
  12 * (p : K) ^ 2 * ((p : K) - x) / (x * (x + 1) * (x - 1))

/-- Definitional unfolding of `closedFormB`. -/
theorem closedFormB_def (x : K) (p : ℕ) :
    closedFormB x p = 12 * (p : K) ^ 2 * ((p : K) - x) / (x * (x + 1) * (x - 1)) := by
  rfl

/-- At `p = 0`, `closedFormB x 0` vanishes. -/
@[simp, grind =]
theorem closedFormB_zero (x : K) : closedFormB x 0 = 0 := by
  simp only [closedFormB_def, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, zero_div]

/-- Auxiliary polynomial numerator in $x$ and $p$ appearing in the closed-form evaluation of
$D_p(x)$. -/
def closedFormDPoly (x : K) (p : ℕ) : K :=
  2 * (p : K) * x ^ 3 + (524 / 15 : K) * (p : K) ^ 2 * x ^ 2 +
    ((52 / 3 : K) * (p : K) ^ 3 - 2 * (p : K)) * x -
    (100 / 3 : K) * (p : K) ^ 4 + (44 / 15 : K) * (p : K) ^ 2

/-- Definitional unfolding of `closedFormDPoly`. -/
theorem closedFormDPoly_def (x : K) (p : ℕ) :
    closedFormDPoly x p =
      2 * (p : K) * x ^ 3 + (524 / 15 : K) * (p : K) ^ 2 * x ^ 2 +
        ((52 / 3 : K) * (p : K) ^ 3 - 2 * (p : K)) * x -
        (100 / 3 : K) * (p : K) ^ 4 + (44 / 15 : K) * (p : K) ^ 2 := by
  rfl

private lemma closedFormDPoly_zero (x : K) : closedFormDPoly x 0 = 0 := by
  rw [closedFormDPoly_def]
  push_cast
  ring

/-- Closed-form expression for the decoupled Markovian product-sum $D_p(x)$ as a rational function
plus a polynomial multiple of `harmonicCubicSum x p`. -/
def closedFormD (x : K) (p : ℕ) : K :=
  (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
    (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p -
    48 * (p : K) ^ 2 * (x - (p : K)) * harmonicCubicSum x p

/-- Definitional unfolding of `closedFormD`. -/
theorem closedFormD_def (x : K) (p : ℕ) :
    closedFormD x p =
      (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
        (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p -
        48 * (p : K) ^ 2 * (x - (p : K)) * harmonicCubicSum x p := by
  rfl

/-- At `p = 0`, `closedFormD x 0` vanishes. -/
@[simp, grind =]
theorem closedFormD_zero (x : K) : closedFormD x 0 = 0 := by
  rw [closedFormD_def, closedFormDPoly_zero, harmonicCubicSum_zero]
  push_cast
  simp only [zero_div, mul_zero, zero_pow (by positivity : 2 ≠ 0), zero_mul, sub_zero]

/-- Auxiliary polynomial numerator in $x$ and $p$ appearing in the closed-form evaluation of
$C_p(x)$. -/
def closedFormCPoly (x : K) (p : ℕ) : K :=
  -((p : K) ^ 2 - (p : K)) * x ^ 3 +
    ((404 / 45 : K) * (p : K) ^ 3 - (262 / 15 : K) * (p : K) ^ 2 +
      (202 / 45 : K) * (p : K)) * x ^ 2 +
    ((206 / 45 : K) * (p : K) ^ 4 - (26 / 3 : K) * (p : K) ^ 3 +
      (49 / 45 : K) * (p : K) ^ 2 - (p : K)) * x +
    (-(50 / 9 : K) * (p : K) ^ 5 + (50 / 3 : K) * (p : K) ^ 4 -
      (592 / 45 : K) * (p : K) ^ 3 - (22 / 15 : K) * (p : K) ^ 2 +
      (158 / 45 : K) * (p : K))

/-- Definitional unfolding of `closedFormCPoly`. -/
theorem closedFormCPoly_def (x : K) (p : ℕ) :
    closedFormCPoly x p =
      -((p : K) ^ 2 - (p : K)) * x ^ 3 +
        ((404 / 45 : K) * (p : K) ^ 3 - (262 / 15 : K) * (p : K) ^ 2 +
          (202 / 45 : K) * (p : K)) * x ^ 2 +
        ((206 / 45 : K) * (p : K) ^ 4 - (26 / 3 : K) * (p : K) ^ 3 +
          (49 / 45 : K) * (p : K) ^ 2 - (p : K)) * x +
        (-(50 / 9 : K) * (p : K) ^ 5 + (50 / 3 : K) * (p : K) ^ 4 -
          (592 / 45 : K) * (p : K) ^ 3 - (22 / 15 : K) * (p : K) ^ 2 +
          (158 / 45 : K) * (p : K)) := by
  rfl

private lemma closedFormCPoly_zero (x : K) : closedFormCPoly x 0 = 0 := by
  rw [closedFormCPoly_def]
  push_cast
  ring

/-- Closed-form expression for the decoupled Boolean-lattice sum $C_p(x)$, exhibiting the explicit
factor $x - p$ in front of all rational and harmonic correction terms to $p(p + 1)^2$. -/
def closedFormC (x : K) (p : ℕ) : K :=
  (p : K) * ((p : K) + 1) ^ 2 +
    (x - (p : K)) *
      (closedFormCPoly x p / (x ^ 3 - x) +
        4 * (x ^ 3 + (p : K) * x ^ 2 + ((p : K) ^ 2 - 1) * x -
          3 * (p : K) * ((p : K) - 1) ^ 2) * harmonicCubicSum x p)

/-- Definitional unfolding of `closedFormC`. -/
theorem closedFormC_def (x : K) (p : ℕ) :
    closedFormC x p =
      (p : K) * ((p : K) + 1) ^ 2 +
        (x - (p : K)) *
          (closedFormCPoly x p / (x ^ 3 - x) +
            4 * (x ^ 3 + (p : K) * x ^ 2 + ((p : K) ^ 2 - 1) * x -
              3 * (p : K) * ((p : K) - 1) ^ 2) * harmonicCubicSum x p) := by
  rfl

/-- At `p = 0`, `closedFormC x 0` vanishes. -/
@[simp, grind =]
theorem closedFormC_zero (x : K) : closedFormC x 0 = 0 := by
  rw [closedFormC_def, closedFormCPoly_zero, harmonicCubicSum_zero]
  push_cast
  simp only [zero_mul, zero_div, mul_zero, add_zero]

/-- Specializing `closedFormC` at $x = (p : K)$ annihilates the $(x - p)$-multiplied correction and
evaluates directly to $p(p + 1)^2$. -/
theorem closedFormC_natCast {p : ℕ} :
    closedFormC (p : K) p = (p : K) * ((p : K) + 1) ^ 2 := by
  rw [closedFormC_def, sub_self, zero_mul, add_zero]

private lemma bcmvF2_factor (x : K) (p' p : ℕ) :
    bcmvF2 x p' p =
      (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
        (((p : K) - (p' : K)) / (x - (p' : K))) := by
  rw [bcmvF2_def, cubicDenom_def, neg_mul, div_mul_div_comm]
  congr 2 <;> ring

private lemma inner_step_decomp {x : K} {p' p : ℕ} (hsub : x - (p' : K) ≠ 0) :
    (((p : K) - (p' : K)) / (x - (p' : K))) *
        (closedFormD x p' + closedFormB x p' * bcmvG2 x p' p) =
      (((p : K) - (p' : K)) * closedFormDPoly x p' -
          12 * (p' : K) ^ 2 * ((p : K) - (p' : K)) * bcmvG2 x p' p) /
        (x ^ 3 - x) +
      (-(12 * (p' : K) ^ 2 * ((p' : K) + 1) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x p' +
        ∑ k ∈ Finset.Icc 1 (p' - 1),
          -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k) := by
  rw [closedFormD_def, closedFormB_def, harmonicCubicSum_def]
  have hd :
      (((p : K) - (p' : K)) / (x - (p' : K))) *
          ((x - (p' : K)) * (closedFormDPoly x p' / (x ^ 3 - x))) =
        ((p : K) - (p' : K)) * closedFormDPoly x p' / (x ^ 3 - x) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hsub, mul_div_assoc]
  have hq :
      (((p : K) - (p' : K)) / (x - (p' : K))) *
          ((12 * (p' : K) ^ 2 * ((p' : K) + 1) ^ 2) / quadDenom x p') =
        (12 * (p' : K) ^ 2 * ((p' : K) + 1) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x p' := by
    rw [div_mul_div_comm, cubicDenom_eq_mul]
    congr 1
    ring
  have hh :
      (((p : K) - (p' : K)) / (x - (p' : K))) *
          (48 * (p' : K) ^ 2 * (x - (p' : K)) *
            ∑ k ∈ Finset.Icc 1 (p' - 1), (k : K) / cubicDenom x k) =
        ∑ k ∈ Finset.Icc 1 (p' - 1),
          (48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k := by
    have hcancel :
        (((p : K) - (p' : K)) / (x - (p' : K))) * (48 * (p' : K) ^ 2 * (x - (p' : K))) =
          48 * (p' : K) ^ 2 * ((p : K) - (p' : K)) := by
      calc
        (((p : K) - (p' : K)) / (x - (p' : K))) * (48 * (p' : K) ^ 2 * (x - (p' : K))) =
            (((p : K) - (p' : K)) / (x - (p' : K)) * (x - (p' : K))) * (48 * (p' : K) ^ 2) := by
          ring
        _ = 48 * (p' : K) ^ 2 * ((p : K) - (p' : K)) := by
          rw [div_mul_cancel₀ _ hsub]
          ring
    rw [← mul_assoc, hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_div_assoc]
    congr 1
    ring
  have hb :
      (((p : K) - (p' : K)) / (x - (p' : K))) *
          ((12 * (p' : K) ^ 2 * ((p' : K) - x) / (x * (x + 1) * (x - 1))) * bcmvG2 x p' p) =
        -(12 * (p' : K) ^ 2 * ((p : K) - (p' : K)) * bcmvG2 x p' p) / (x ^ 3 - x) := by
    have hfac : x * (x + 1) * (x - 1) = x ^ 3 - x := by ring
    have hnum :
        ((p : K) - (p' : K)) * (12 * (p' : K) ^ 2 * ((p' : K) - x)) =
          (x - (p' : K)) * (-(12 * (p' : K) ^ 2 * ((p : K) - (p' : K)))) := by
      ring
    rw [hfac, ← mul_assoc, div_mul_div_comm, hnum, mul_div_mul_left _ _ hsub,
      div_mul_eq_mul_div]
    congr 1
    ring
  have hsum_neg :
      -(∑ k ∈ Finset.Icc 1 (p' - 1),
          (48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k) =
        ∑ k ∈ Finset.Icc 1 (p' - 1),
          -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k := by
    simp only [neg_div, Finset.sum_neg_distrib]
  simp only [sub_div]
  linear_combination hd - hq - hh + hb + hsum_neg

end ClosedForms

/-! ### Dynamic-programming step for `closedFormD` -/

private lemma sum_Icc_sum_Icc_pred {M : Type*} [AddCommMonoid M] (p : ℕ) (H : ℕ → ℕ → M) :
    (∑ p' ∈ Finset.Icc 1 (p - 1), ∑ k ∈ Finset.Icc 1 (p' - 1), H p' k) =
      ∑ k ∈ Finset.Icc 1 (p - 1), ∑ p' ∈ Finset.Icc (k + 1) (p - 1), H p' k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
    omega
  · cases x₁
    cases x₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢
    exact ⟨h.2, h.1⟩
  · refine ⟨⟨y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hy ⊢
      omega
    · cases y
      rfl

private lemma sum_Icc_tail_sub {M : Type*} [AddCommGroup M] {k n : ℕ} (hk : k ≤ n)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc (k + 1) n, f j =
      (∑ j ∈ Finset.Icc 1 n, f j) - ∑ j ∈ Finset.Icc 1 k, f j := by
  have hunion : Finset.Icc 1 k ∪ Finset.Icc (k + 1) n = Finset.Icc 1 n := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

section StepAndTelescoping

variable {K : Type*} [Field K] [CharZero K]

private lemma harmonic_num_collapse {p k : ℕ} (hp : 1 ≤ p) (hk : k ∈ Finset.Icc 1 (p - 1)) :
    -(12 * (k : K) ^ 2 * ((k : K) + 1) ^ 2 * ((p : K) - (k : K))) +
        ∑ p' ∈ Finset.Icc (k + 1) (p - 1),
          -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) =
      -4 * (k : K) * (p : K) * ((p : K) ^ 3 - (p : K) + (k : K) - (k : K) ^ 3) := by
  have hk_le : k ≤ p - 1 := (Finset.mem_Icc.mp hk).2
  have hk1 : 1 ≤ k + 1 := by omega
  have hlin :
      (∑ p' ∈ Finset.Icc (k + 1) (p - 1),
          -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K)))) =
        (-48 * (k : K) * (p : K)) * (∑ p' ∈ Finset.Icc (k + 1) (p - 1), (p' : K) ^ 2) +
          (48 * (k : K)) * (∑ p' ∈ Finset.Icc (k + 1) (p - 1), (p' : K) ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    ring
  have hsq_k :
      ∑ j ∈ Finset.Icc 1 k, (j : K) ^ 2 =
        ((k : K) + 1) * (((k : K) + 1) - 1) * (2 * ((k : K) + 1) - 1) / 6 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      sum_Icc_pow_two (K := K) hk1
  have hcub_k :
      ∑ j ∈ Finset.Icc 1 k, (j : K) ^ 3 =
        ((k : K) + 1) ^ 2 * (((k : K) + 1) - 1) ^ 2 / 4 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      sum_Icc_pow_three (K := K) hk1
  rw [hlin, sum_Icc_tail_sub hk_le, sum_Icc_tail_sub hk_le, sum_Icc_pow_two hp, hsq_k,
    sum_Icc_pow_three hp, hcub_k]
  ring

private lemma harmonic_part_eval {x : K} {p : ℕ} (hp : 1 ≤ p)
    (hx : ∀ k ∈ Finset.Icc 1 p, cubicDenom x k ≠ 0) :
    (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
        (∑ p' ∈ Finset.Icc 1 (p - 1),
          (-(12 * (p' : K) ^ 2 * ((p' : K) + 1) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x p' +
            ∑ k ∈ Finset.Icc 1 (p' - 1),
              -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k)) =
      (∑ k ∈ Finset.Icc 1 (p - 1), 48 * (k : K) * (p : K) ^ 2 / quadDenom x p) -
        48 * (p : K) ^ 2 * (x - (p : K)) * harmonicCubicSum x p := by
  have hcp : cubicDenom x p ≠ 0 := hx p (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
  have hsub_p : x - (p : K) ≠ 0 := sub_ne_zero_of_cubicDenom_ne_zero hcp
  rw [Finset.sum_add_distrib, sum_Icc_sum_Icc_pred, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 (p - 1),
        (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
          (-(12 * (k : K) ^ 2 * ((k : K) + 1) ^ 2 * ((p : K) - (k : K))) / cubicDenom x k +
            ∑ p' ∈ Finset.Icc (k + 1) (p - 1),
              -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k)) =
        ∑ k ∈ Finset.Icc 1 (p - 1),
          (48 * (k : K) * (p : K) ^ 2 / quadDenom x p -
            48 * (p : K) ^ 2 * (x - (p : K)) * ((k : K) / cubicDenom x k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem : k ∈ Finset.Icc 1 p :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩
    have hck : cubicDenom x k ≠ 0 := hx k hk_mem
    rw [← Finset.sum_div, ← add_div, harmonic_num_collapse hp hk]
    have hdiff : (p : K) ^ 3 - (p : K) + (k : K) - (k : K) ^ 3 =
        cubicDenom x k - cubicDenom x p := by
      rw [cubicDenom_def, cubicDenom_def]
      ring
    have hquad_p : quadDenom x p ≠ 0 := quadDenom_ne_zero_of_cubicDenom_ne_zero hcp
    let xp : K := x - (p : K)
    have hxp : xp ≠ 0 := hsub_p
    have hcp_eq : cubicDenom x p = xp * quadDenom x p := cubicDenom_eq_mul x p
    rw [hdiff, hcp_eq]
    field_simp
    dsimp only [xp]
    ring
  rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← harmonicCubicSum_def]

private lemma sum_Icc_deg5 {p : ℕ} (hp : 1 ≤ p) (a₁ a₂ a₃ a₄ a₅ : K) :
    ∑ k ∈ Finset.Icc 1 (p - 1),
        (a₁ * (k : K) + a₂ * (k : K) ^ 2 + a₃ * (k : K) ^ 3 +
          a₄ * (k : K) ^ 4 + a₅ * (k : K) ^ 5) =
      a₁ * ((p : K) * ((p : K) - 1) / 2) +
        a₂ * ((p : K) * ((p : K) - 1) * (2 * (p : K) - 1) / 6) +
        a₃ * ((p : K) ^ 2 * ((p : K) - 1) ^ 2 / 4) +
        a₄ * ((p : K) * ((p : K) - 1) * (2 * (p : K) - 1) *
          (3 * (p : K) ^ 2 - 3 * (p : K) - 1) / 30) +
        a₅ * ((p : K) ^ 2 * ((p : K) - 1) ^ 2 * (2 * (p : K) ^ 2 - 2 * (p : K) - 1) / 12) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_pow_one hp, sum_Icc_pow_two hp,
    sum_Icc_pow_three hp, sum_Icc_pow_four hp, sum_Icc_pow_five hp]

private lemma rational_part_eval {x : K} {p : ℕ} (hp : 1 ≤ p)
    (hx1 : x ^ 3 - x ≠ 0) (hcp : cubicDenom x p ≠ 0) :
    bcmvF1 x p * bcmvG1 x p +
        (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
          (∑ p' ∈ Finset.Icc 1 (p - 1),
            (((p : K) - (p' : K)) * closedFormDPoly x p' -
              12 * (p' : K) ^ 2 * ((p : K) - (p' : K)) * bcmvG2 x p' p) / (x ^ 3 - x)) +
        (∑ k ∈ Finset.Icc 1 (p - 1), 48 * (k : K) * (p : K) ^ 2 / quadDenom x p) =
      (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
        (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_p : x - (p : K) ≠ 0 := sub_ne_zero_of_cubicDenom_ne_zero hcp
  have hquad_p : quadDenom x p ≠ 0 := quadDenom_ne_zero_of_cubicDenom_ne_zero hcp
  let xc : K := x ^ 3 - x
  have hxc : xc ≠ 0 := hx1
  let g0 : K :=
    (5 / 18 : K) * xc / (p : K) + 38 * (p : K) ^ 2 / 15 +
      xc * (x + (p : K)) / (5 * quadDenom x p) - 13 * (p : K) * x / 9 + 49 / 45
  let g1 : K := 13 * (x - (p : K)) / 9
  have hpoly_sum :
      (∑ p' ∈ Finset.Icc 1 (p - 1),
        (((p : K) - (p' : K)) * closedFormDPoly x p' -
          12 * (p' : K) ^ 2 * ((p : K) - (p' : K)) * bcmvG2 x p' p) / (x ^ 3 - x)) =
        ((p : K) * (2 * xc) * ((p : K) * ((p : K) - 1) / 2) +
          ((p : K) * ((524 / 15 : K) * x ^ 2 + 44 / 15) - 2 * xc -
            12 * (p : K) * g0) * ((p : K) * ((p : K) - 1) * (2 * (p : K) - 1) / 6) +
          ((52 / 3 : K) * (p : K) * x - ((524 / 15 : K) * x ^ 2 + 44 / 15) +
            12 * g0 - 12 * (p : K) * g1) * ((p : K) ^ 2 * ((p : K) - 1) ^ 2 / 4) +
          (-(100 / 3 : K) * (p : K) - (52 / 3 : K) * x + 12 * g1) *
            ((p : K) * ((p : K) - 1) * (2 * (p : K) - 1) *
              (3 * (p : K) ^ 2 - 3 * (p : K) - 1) / 30) +
          (100 / 3 : K) *
            ((p : K) ^ 2 * ((p : K) - 1) ^ 2 * (2 * (p : K) ^ 2 - 2 * (p : K) - 1) / 12)) /
          xc := by
    rw [show x ^ 3 - x = xc from rfl, ← Finset.sum_div]
    congr 1
    rw [← sum_Icc_deg5 hp]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    have hg2 : bcmvG2 x p' p = g0 + g1 * (p' : K) := by
      rw [bcmvG2_def]
      have hq5 : 5 * (p : K) ^ 2 + 5 * x * (p : K) + 5 * x ^ 2 - 5 = 5 * quadDenom x p := by
        rw [quadDenom_def]; ring
      rw [hq5]
      dsimp only [g0, g1, xc]
      ring
    rw [hg2, closedFormDPoly_def]
    dsimp only [xc]
    ring
  have hextra_sum :
      (∑ k ∈ Finset.Icc 1 (p - 1), 48 * (k : K) * (p : K) ^ 2 / quadDenom x p) =
        (48 * (p : K) ^ 2 / quadDenom x p) * ((p : K) * ((p : K) - 1) / 2) := by
    rw [← sum_Icc_pow_one hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have hf1 : bcmvF1 x p = -(12 * (p : K) ^ 2 / quadDenom x p) := by
    rw [bcmvF1_def]
    have hden : -(p : K) ^ 3 + x ^ 3 + (p : K) - x = (x - (p : K)) * quadDenom x p := by
      rw [← cubicDenom_eq_mul, cubicDenom_def]; ring
    rw [hden, mul_comm (x - (p : K)) (quadDenom x p), mul_div_mul_right _ _ hsub_p]
  have hM : -(12 * (p : K) * (x - (p : K)) / cubicDenom x p) =
      -(12 * (p : K) / quadDenom x p) := by
    rw [cubicDenom_eq_mul, mul_comm (x - (p : K)) (quadDenom x p), mul_div_mul_right _ _ hsub_p]
  have hg1_eq : bcmvG1 x p =
      -(28 * x ^ 2 / 9) + 29 / 45 + 274 * (p : K) ^ 2 / 45 - xc / (6 * (p : K)) +
        xc * (x + (p : K)) / (5 * quadDenom x p) - 13 * x * (p : K) / 9 := by
    rw [bcmvG1_def]
    have hq5 : 5 * (p : K) ^ 2 + 5 * x * (p : K) + 5 * x ^ 2 - 5 = 5 * quadDenom x p := by
      rw [quadDenom_def]; ring
    rw [hq5]
  have hrhs :
      (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) =
        (x - (p : K)) * (closedFormDPoly x p / xc) := rfl
  rw [hpoly_sum, hextra_sum, hf1, hM, hg1_eq, hrhs, closedFormDPoly_def]
  dsimp only [g0, g1]
  field_simp
  dsimp only [xc]
  rw [quadDenom_def]
  ring

/-- The closed-form rational-plus-harmonic expression `closedFormD` satisfies the Markovian
dynamic-programming recurrence for $D_p(x)$ at every $p \ge 1$ whenever $x$ avoids the roots of
`cubicDenom x k` for $1 \le k \le p$. -/
theorem closedFormD_step {x : K} {p : ℕ} (hp : 1 ≤ p)
    (hx : ∀ k ∈ Finset.Icc 1 p, cubicDenom x k ≠ 0) :
    bcmvF1 x p * bcmvG1 x p +
      ∑ p' ∈ Finset.Icc 1 (p - 1),
        bcmvF2 x p' p * (closedFormD x p' + closedFormB x p' * bcmvG2 x p' p) =
      closedFormD x p := by
  have h1 : cubicDenom x 1 ≠ 0 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)
  have hx_cub : x ^ 3 - x ≠ 0 := cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero h1
  have hcp : cubicDenom x p ≠ 0 := hx p (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
  have hsum :
      (∑ p' ∈ Finset.Icc 1 (p - 1),
        bcmvF2 x p' p * (closedFormD x p' + closedFormB x p' * bcmvG2 x p' p)) =
        (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
          (∑ p' ∈ Finset.Icc 1 (p - 1),
            (((p : K) - (p' : K)) * closedFormDPoly x p' -
              12 * (p' : K) ^ 2 * ((p : K) - (p' : K)) * bcmvG2 x p' p) / (x ^ 3 - x)) +
        (-(12 * (p : K) * (x - (p : K)) / cubicDenom x p)) *
          (∑ p' ∈ Finset.Icc 1 (p - 1),
            (-(12 * (p' : K) ^ 2 * ((p' : K) + 1) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x p' +
              ∑ k ∈ Finset.Icc 1 (p' - 1),
                -(48 * (k : K) * (p' : K) ^ 2 * ((p : K) - (p' : K))) / cubicDenom x k)) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    have hp'_mem : p' ∈ Finset.Icc 1 p :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp').1, by have := (Finset.mem_Icc.mp hp').2; omega⟩
    have hsub_p' : x - (p' : K) ≠ 0 := sub_ne_zero_of_cubicDenom_ne_zero (hx p' hp'_mem)
    rw [bcmvF2_factor, mul_assoc, inner_step_decomp hsub_p']
  rw [hsum, harmonic_part_eval hp hx, closedFormD_def]
  linear_combination rational_part_eval hp hx_cub hcp

/-! ### Telescoping sum of `closedFormD` into `closedFormC` -/

/-- At `p = 1`, `closedFormC x 1` vanishes whenever $x^3 - x \neq 0$. -/
theorem closedFormC_one {x : K} (hx : x ^ 3 - x ≠ 0) : closedFormC x 1 = 0 := by
  let xc : K := x ^ 3 - x
  have hxc : xc ≠ 0 := hx
  rw [closedFormC_def, show x ^ 3 - x = xc from rfl, closedFormCPoly_def, harmonicCubicSum_one]
  push_cast
  field_simp
  dsimp only [xc]
  ring

/-- Forward difference of `closedFormC`: for $p \ge 1$, $C_{p+1}(x) - C_p(x) = D_p(x)$ whenever
$x^3 - x \neq 0$ and `cubicDenom x p ≠ 0`. -/
theorem closedFormC_succ_sub {x : K} {p : ℕ} (hp : 1 ≤ p)
    (hx1 : x ^ 3 - x ≠ 0) (hxp : cubicDenom x p ≠ 0) :
    closedFormC x (p + 1) - closedFormC x p = closedFormD x p := by
  have hquad_p : quadDenom x p ≠ 0 := quadDenom_ne_zero_of_cubicDenom_ne_zero hxp
  let xc : K := x ^ 3 - x
  have hxc : xc ≠ 0 := hx1
  let xp : K := x - (p : K)
  have hxp_ne : xp ≠ 0 := sub_ne_zero_of_cubicDenom_ne_zero hxp
  rw [closedFormC_def, closedFormC_def, closedFormD_def, harmonicCubicSum_succ hp]
  have hharm_coeff :
      (x - ((p + 1 : ℕ) : K)) *
          (4 * (x ^ 3 + ((p + 1 : ℕ) : K) * x ^ 2 + (((p + 1 : ℕ) ^ 2 - 1) * x) -
            3 * ((p + 1 : ℕ) : K) * (((p + 1 : ℕ) : K) - 1) ^ 2)) -
        (x - (p : K)) *
          (4 * (x ^ 3 + (p : K) * x ^ 2 + ((p : K) ^ 2 - 1) * x -
            3 * (p : K) * ((p : K) - 1) ^ 2)) =
        -48 * (p : K) ^ 2 * (x - (p : K)) := by
    push_cast
    ring
  suffices hrat :
      ((p + 1 : ℕ) : K) * (((p + 1 : ℕ) : K) + 1) ^ 2 +
          (x - ((p + 1 : ℕ) : K)) *
            (closedFormCPoly x (p + 1) / (x ^ 3 - x) +
              4 * (x ^ 3 + ((p + 1 : ℕ) : K) * x ^ 2 + (((p + 1 : ℕ) ^ 2 - 1) * x) -
                3 * ((p + 1 : ℕ) : K) * (((p + 1 : ℕ) : K) - 1) ^ 2) *
                ((p : K) / cubicDenom x p)) -
          ((p : K) * ((p : K) + 1) ^ 2 + (x - (p : K)) * (closedFormCPoly x p / (x ^ 3 - x))) =
        (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
          (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p by
    linear_combination hrat + harmonicCubicSum x p * hharm_coeff
  have hcub_eq : cubicDenom x p = xp * quadDenom x p := cubicDenom_eq_mul x p
  rw [show x ^ 3 - x = xc from rfl, hcub_eq, closedFormCPoly_def, closedFormCPoly_def,
    closedFormDPoly_def]
  push_cast
  field_simp
  dsimp only [xc, xp]
  rw [quadDenom_def]
  ring

/-- Telescoping evaluation $\sum_{p'=1}^{p-1} D_{p'}(x) = C_p(x)$ for every $p \ge 1$ when
$x^3 - x \neq 0$ and `cubicDenom x k ≠ 0` for $1 \le k \le p - 1$. -/
theorem sum_closedFormD_eq_closedFormC {x : K} {p : ℕ} (hp : 1 ≤ p) (hx1 : x ^ 3 - x ≠ 0)
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    (∑ p' ∈ Finset.Icc 1 (p - 1), closedFormD x p') = closedFormC x p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  induction n with
  | zero =>
    rw [Nat.add_sub_cancel, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      closedFormC_one hx1]
  | succ n ih =>
    have hle : 1 ≤ n + 1 := by omega
    have hx_prev : ∀ k ∈ Finset.Icc 1 ((n + 1) - 1), cubicDenom x k ≠ 0 := fun k hk ↦
      hx k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hxp : cubicDenom x (n + 1) ≠ 0 := hx (n + 1) (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top hle]
    have ih' := ih hle hx_prev
    rw [Nat.add_sub_cancel] at ih'
    rw [ih', ← closedFormC_succ_sub hle hx1 hxp]
    ring

/-- For $p \ge 2$, non-vanishing of `cubicDenom x k` on $1 \le k \le p - 1$ automatically entails
$x^3 - x \neq 0$ (via $k = 1$), giving $\sum_{p'=1}^{p-1} D_{p'}(x) = C_p(x)$. -/
theorem sum_closedFormD_eq_closedFormC_of_two_le {x : K} {p : ℕ} (hp : 2 ≤ p)
    (hx : ∀ k ∈ Finset.Icc 1 (p - 1), cubicDenom x k ≠ 0) :
    (∑ p' ∈ Finset.Icc 1 (p - 1), closedFormD x p') = closedFormC x p := by
  have h1 : cubicDenom x 1 ≠ 0 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact sum_closedFormD_eq_closedFormC (by omega)
    (cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero h1) hx

end StepAndTelescoping

/-! ### Explicit homogeneous second-order linear recurrences over `RatFunc ℚ` -/

section HolonomicCarriers

variable {K : Type*} [Field K]

/-- Rational component $U_D(x, p)$ in the decomposition
$D_p(x) = U_D(x, p) + V_D(x, p) \, \mathrm{harmonicCubicSum}(x, p)$. -/
def closedFormDRatPart (x : K) (p : ℕ) : K :=
  (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
    (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p

/-- Definitional unfolding of `closedFormDRatPart`. -/
theorem closedFormDRatPart_def (x : K) (p : ℕ) :
    closedFormDRatPart x p =
      (x - (p : K)) * (closedFormDPoly x p / (x ^ 3 - x)) -
        (12 * (p : K) ^ 2 * ((p : K) + 1) ^ 2) / quadDenom x p := by
  rfl

/-- Polynomial multiplier $V_D(x, p) = -48 p^2 (x - p)$ of `harmonicCubicSum x p` in
`closedFormD x p`. -/
def closedFormDHarmonicFactor (x : K) (p : ℕ) : K :=
  -48 * (p : K) ^ 2 * (x - (p : K))

/-- Definitional unfolding of `closedFormDHarmonicFactor`. -/
theorem closedFormDHarmonicFactor_def (x : K) (p : ℕ) :
    closedFormDHarmonicFactor x p = -48 * (p : K) ^ 2 * (x - (p : K)) := by
  rfl

/-- First-order ratio difference $R_D(x, p) = \frac{U_D(x, p+1)}{V_D(x, p+1)} -
\frac{U_D(x, p)}{V_D(x, p)} + \frac{p}{x^3 - x + p - p^3}$ governing the elimination of
`harmonicCubicSum` from `closedFormD`. -/
def holonomicRatioD (x : K) (p : ℕ) : K :=
  closedFormDRatPart x (p + 1) / closedFormDHarmonicFactor x (p + 1) -
    closedFormDRatPart x p / closedFormDHarmonicFactor x p +
    (p : K) / cubicDenom x p

/-- Definitional unfolding of `holonomicRatioD`. -/
theorem holonomicRatioD_def (x : K) (p : ℕ) :
    holonomicRatioD x p =
      closedFormDRatPart x (p + 1) / closedFormDHarmonicFactor x (p + 1) -
        closedFormDRatPart x p / closedFormDHarmonicFactor x p +
        (p : K) / cubicDenom x p := by
  rfl

/-- Rational component $U_C(x, p)$ in the decomposition
$C_p(x) = U_C(x, p) + V_C(x, p) \, \mathrm{harmonicCubicSum}(x, p)$. -/
def closedFormCRatPart (x : K) (p : ℕ) : K :=
  (p : K) * ((p : K) + 1) ^ 2 + (x - (p : K)) * (closedFormCPoly x p / (x ^ 3 - x))

/-- Definitional unfolding of `closedFormCRatPart`. -/
theorem closedFormCRatPart_def (x : K) (p : ℕ) :
    closedFormCRatPart x p =
      (p : K) * ((p : K) + 1) ^ 2 + (x - (p : K)) * (closedFormCPoly x p / (x ^ 3 - x)) := by
  rfl

/-- Polynomial multiplier $V_C(x, p) = 4 (x - p) (x^3 + p x^2 + (p^2 - 1) x - 3 p (p - 1)^2)$ of
`harmonicCubicSum x p` in `closedFormC x p`. -/
def closedFormCHarmonicFactor (x : K) (p : ℕ) : K :=
  4 * (x - (p : K)) *
    (x ^ 3 + (p : K) * x ^ 2 + ((p : K) ^ 2 - 1) * x - 3 * (p : K) * ((p : K) - 1) ^ 2)

/-- Definitional unfolding of `closedFormCHarmonicFactor`. -/
theorem closedFormCHarmonicFactor_def (x : K) (p : ℕ) :
    closedFormCHarmonicFactor x p =
      4 * (x - (p : K)) *
        (x ^ 3 + (p : K) * x ^ 2 + ((p : K) ^ 2 - 1) * x - 3 * (p : K) * ((p : K) - 1) ^ 2) := by
  rfl

/-- First-order ratio difference $R_C(x, p) = \frac{U_C(x, p+1)}{V_C(x, p+1)} -
\frac{U_C(x, p)}{V_C(x, p)} + \frac{p}{x^3 - x + p - p^3}$ governing the elimination of
`harmonicCubicSum` from `closedFormC`. -/
def holonomicRatioC (x : K) (p : ℕ) : K :=
  closedFormCRatPart x (p + 1) / closedFormCHarmonicFactor x (p + 1) -
    closedFormCRatPart x p / closedFormCHarmonicFactor x p +
    (p : K) / cubicDenom x p

/-- Definitional unfolding of `holonomicRatioC`. -/
theorem holonomicRatioC_def (x : K) (p : ℕ) :
    holonomicRatioC x p =
      closedFormCRatPart x (p + 1) / closedFormCHarmonicFactor x (p + 1) -
        closedFormCRatPart x p / closedFormCHarmonicFactor x p +
        (p : K) / cubicDenom x p := by
  rfl

private lemma closedFormD_eq_affine_harmonic (x : K) (p : ℕ) :
    closedFormD x p =
      closedFormDRatPart x p + closedFormDHarmonicFactor x p * harmonicCubicSum x p := by
  rw [closedFormD_def, closedFormDRatPart_def, closedFormDHarmonicFactor_def]
  ring

private lemma closedFormC_eq_affine_harmonic (x : K) (p : ℕ) :
    closedFormC x p =
      closedFormCRatPart x p + closedFormCHarmonicFactor x p * harmonicCubicSum x p := by
  rw [closedFormC_def, closedFormCRatPart_def, closedFormCHarmonicFactor_def]
  ring

end HolonomicCarriers

/-- Leading coefficient $c_2(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear recurrence
for $D_p(X)$. -/
noncomputable def holonomicCoeffD2 (p : ℕ) : RatFunc ℚ :=
  holonomicRatioD RatFunc.X p / closedFormDHarmonicFactor RatFunc.X (p + 2)

/-- Definitional unfolding of `holonomicCoeffD2`. -/
theorem holonomicCoeffD2_def (p : ℕ) :
    holonomicCoeffD2 p =
      holonomicRatioD RatFunc.X p / closedFormDHarmonicFactor RatFunc.X (p + 2) := by
  rfl

/-- Middle coefficient $c_1(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear recurrence
for $D_p(X)$. -/
noncomputable def holonomicCoeffD1 (p : ℕ) : RatFunc ℚ :=
  -(holonomicRatioD RatFunc.X p + holonomicRatioD RatFunc.X (p + 1)) /
    closedFormDHarmonicFactor RatFunc.X (p + 1)

/-- Definitional unfolding of `holonomicCoeffD1`. -/
theorem holonomicCoeffD1_def (p : ℕ) :
    holonomicCoeffD1 p =
      -(holonomicRatioD RatFunc.X p + holonomicRatioD RatFunc.X (p + 1)) /
        closedFormDHarmonicFactor RatFunc.X (p + 1) := by
  rfl

/-- Trailing coefficient $c_0(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear
recurrence for $D_p(X)$. -/
noncomputable def holonomicCoeffD0 (p : ℕ) : RatFunc ℚ :=
  holonomicRatioD RatFunc.X (p + 1) / closedFormDHarmonicFactor RatFunc.X p

/-- Definitional unfolding of `holonomicCoeffD0`. -/
theorem holonomicCoeffD0_def (p : ℕ) :
    holonomicCoeffD0 p =
      holonomicRatioD RatFunc.X (p + 1) / closedFormDHarmonicFactor RatFunc.X p := by
  rfl

/-- Leading coefficient $c_2(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear recurrence
for $C_p(X)$. -/
noncomputable def holonomicCoeffC2 (p : ℕ) : RatFunc ℚ :=
  holonomicRatioC RatFunc.X p / closedFormCHarmonicFactor RatFunc.X (p + 2)

/-- Definitional unfolding of `holonomicCoeffC2`. -/
theorem holonomicCoeffC2_def (p : ℕ) :
    holonomicCoeffC2 p =
      holonomicRatioC RatFunc.X p / closedFormCHarmonicFactor RatFunc.X (p + 2) := by
  rfl

/-- Middle coefficient $c_1(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear recurrence
for $C_p(X)$. -/
noncomputable def holonomicCoeffC1 (p : ℕ) : RatFunc ℚ :=
  -(holonomicRatioC RatFunc.X p + holonomicRatioC RatFunc.X (p + 1)) /
    closedFormCHarmonicFactor RatFunc.X (p + 1)

/-- Definitional unfolding of `holonomicCoeffC1`. -/
theorem holonomicCoeffC1_def (p : ℕ) :
    holonomicCoeffC1 p =
      -(holonomicRatioC RatFunc.X p + holonomicRatioC RatFunc.X (p + 1)) /
        closedFormCHarmonicFactor RatFunc.X (p + 1) := by
  rfl

/-- Trailing coefficient $c_0(p) \in \mathbb{Q}(X)$ of the homogeneous second-order linear
recurrence for $C_p(X)$. -/
noncomputable def holonomicCoeffC0 (p : ℕ) : RatFunc ℚ :=
  holonomicRatioC RatFunc.X (p + 1) / closedFormCHarmonicFactor RatFunc.X p

/-- Definitional unfolding of `holonomicCoeffC0`. -/
theorem holonomicCoeffC0_def (p : ℕ) :
    holonomicCoeffC0 p =
      holonomicRatioC RatFunc.X (p + 1) / closedFormCHarmonicFactor RatFunc.X p := by
  rfl

private lemma second_order_recurrence_of_affine_sum {F : Type*} [Field F]
    (u U V S δ : ℕ → F) {p : ℕ}
    (hu0 : u p = U p + V p * S p)
    (hu1 : u (p + 1) = U (p + 1) + V (p + 1) * S (p + 1))
    (hu2 : u (p + 2) = U (p + 2) + V (p + 2) * S (p + 2))
    (hS0 : S (p + 1) = S p + δ p)
    (hS1 : S (p + 2) = S (p + 1) + δ (p + 1))
    (hV0 : V p ≠ 0) (hV1 : V (p + 1) ≠ 0) (hV2 : V (p + 2) ≠ 0)
    (hR0 : U (p + 1) / V (p + 1) - U p / V p + δ p ≠ 0)
    (hR1 : U (p + 2) / V (p + 2) - U (p + 1) / V (p + 1) + δ (p + 1) ≠ 0) :
    let R0 := U (p + 1) / V (p + 1) - U p / V p + δ p
    let R1 := U (p + 2) / V (p + 2) - U (p + 1) / V (p + 1) + δ (p + 1)
    let c₂ := R0 / V (p + 2)
    let c₁ := -(R0 + R1) / V (p + 1)
    let c₀ := R1 / V p
    c₂ ≠ 0 ∧ c₀ ≠ 0 ∧ c₂ * u (p + 2) + c₁ * u (p + 1) + c₀ * u p = 0 := by
  refine ⟨div_ne_zero hR0 hV2, div_ne_zero hR1 hV0, ?_⟩
  have hq0 : u p / V p = U p / V p + S p := by
    rw [hu0, add_div, mul_div_cancel_left₀ _ hV0]
  have hq1 : u (p + 1) / V (p + 1) = U (p + 1) / V (p + 1) + S p + δ p := by
    rw [hu1, add_div, mul_div_cancel_left₀ _ hV1, hS0, add_assoc]
  have hq2 : u (p + 2) / V (p + 2) = U (p + 2) / V (p + 2) + S p + δ p + δ (p + 1) := by
    rw [hu2, add_div, mul_div_cancel_left₀ _ hV2, hS1, hS0]
    ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc,
    mul_div_assoc, hq2, hq1, hq0]
  ring

/-! ### Compositional evaluation of `RatFunc ℚ` expressions at a pole-free rational point -/

private def HasRatEval (c : ℚ) (f : RatFunc ℚ) (v : ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.eval c ≠ 0 ∧
    f = algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ∧
    v = P.eval c / Q.eval c

private lemma hasRatEval_X (c : ℚ) : HasRatEval c RatFunc.X c :=
  ⟨Polynomial.X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp⟩

private lemma hasRatEval_one (c : ℚ) : HasRatEval c 1 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

private lemma hasRatEval_natCast (c : ℚ) (n : ℕ) : HasRatEval c (n : RatFunc ℚ) (n : ℚ) :=
  ⟨(n : Polynomial ℚ), 1, by simp, by simp, by simp⟩

private lemma hasRatEval_ofNat (c : ℚ) (n : ℕ) [n.AtLeastTwo] :
    HasRatEval c (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n, 1, by simp, by simp [map_ofNat], by simp⟩

private lemma hasRatEval_neg {c : ℚ} {f : RatFunc ℚ} {v : ℚ} (hf : HasRatEval c f v) :
    HasRatEval c (-f) (-v) := by
  obtain ⟨P, Q, hQ, rfl, rfl⟩ := hf
  exact ⟨-P, Q, hQ, by rw [map_neg, neg_div], by rw [Polynomial.eval_neg, neg_div]⟩

private lemma hasRatEval_add {c : ℚ} {f₁ f₂ : RatFunc ℚ} {v₁ v₂ : ℚ}
    (h1 : HasRatEval c f₁ v₁) (h2 : HasRatEval c f₂ v₂) :
    HasRatEval c (f₁ + f₂) (v₁ + v₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h2
  have hQ₁_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₁ ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hQ₁ (by simp [h])
  have hQ₂_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hQ₂ (by simp [h])
  refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by simp [mul_ne_zero hQ₁ hQ₂], ?_, ?_⟩
  · rw [div_add_div _ _ hQ₁_ne hQ₂_ne, map_add, map_mul, map_mul, map_mul]
  · rw [div_add_div _ _ hQ₁ hQ₂]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]

private lemma hasRatEval_sub {c : ℚ} {f₁ f₂ : RatFunc ℚ} {v₁ v₂ : ℚ}
    (h1 : HasRatEval c f₁ v₁) (h2 : HasRatEval c f₂ v₂) :
    HasRatEval c (f₁ - f₂) (v₁ - v₂) := by
  simpa only [sub_eq_add_neg] using hasRatEval_add h1 (hasRatEval_neg h2)

private lemma hasRatEval_mul {c : ℚ} {f₁ f₂ : RatFunc ℚ} {v₁ v₂ : ℚ}
    (h1 : HasRatEval c f₁ v₁) (h2 : HasRatEval c f₂ v₂) :
    HasRatEval c (f₁ * f₂) (v₁ * v₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h2
  refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [mul_ne_zero hQ₁ hQ₂], ?_, ?_⟩
  · rw [div_mul_div_comm, map_mul, map_mul]
  · rw [div_mul_div_comm]
    simp only [Polynomial.eval_mul]

private lemma hasRatEval_pow {c : ℚ} {f : RatFunc ℚ} {v : ℚ} (hf : HasRatEval c f v) (n : ℕ) :
    HasRatEval c (f ^ n) (v ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using hasRatEval_one c
  | succ n ih => simpa only [pow_succ] using hasRatEval_mul ih hf

private lemma hasRatEval_div {c : ℚ} {f₁ f₂ : RatFunc ℚ} {v₁ v₂ : ℚ}
    (h1 : HasRatEval c f₁ v₁) (h2 : HasRatEval c f₂ v₂) (hv₂ : v₂ ≠ 0) :
    HasRatEval c (f₁ / f₂) (v₁ / v₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, rfl, hv₂_eq⟩ := h2
  have hP₂ : P₂.eval c ≠ 0 := fun h ↦ hv₂ (by rw [hv₂_eq, h, zero_div])
  refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [mul_ne_zero hQ₁ hP₂], ?_, ?_⟩
  · rw [div_div_div_eq, map_mul, map_mul, mul_comm (algebraMap _ _ Q₁)]
  · rw [hv₂_eq, div_div_div_eq]
    simp only [Polynomial.eval_mul, mul_comm (Q₁.eval c)]

private lemma hasRatEval_ne_zero {c : ℚ} {f : RatFunc ℚ} {v : ℚ}
    (hf : HasRatEval c f v) (hv : v ≠ 0) : f ≠ 0 := by
  obtain ⟨P, Q, hQ, rfl, rfl⟩ := hf
  have hP : P.eval c ≠ 0 := fun h ↦ hv (by rw [h, zero_div])
  exact div_ne_zero
    (RatFunc.algebraMap_ne_zero fun h ↦ hP (by simp [h]))
    (RatFunc.algebraMap_ne_zero fun h ↦ hQ (by simp [h]))

private lemma quadDenom_neg2_pos (k : ℕ) : (0 : ℚ) < quadDenom (-2 : ℚ) k := by
  have hexp : quadDenom (-2 : ℚ) k = ((k : ℚ) - 1) ^ 2 + 2 := by
    rw [quadDenom_def]
    ring
  rw [hexp]
  positivity

private lemma cubicDenom_neg2_lt_zero (k : ℕ) : cubicDenom (-2 : ℚ) k < 0 := by
  have hq : 0 < quadDenom (-2 : ℚ) k := quadDenom_neg2_pos k
  have hlin : (-2 : ℚ) - (k : ℚ) < 0 := by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  rw [cubicDenom_eq_mul]
  exact mul_neg_of_neg_of_pos hlin hq

private lemma closedFormDHarmonicFactor_neg2_pos {q : ℕ} (hq : 1 ≤ q) :
    (0 : ℚ) < closedFormDHarmonicFactor (-2 : ℚ) q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hexp : closedFormDHarmonicFactor (-2 : ℚ) (m + 1) =
      48 * ((m : ℚ) + 1) ^ 2 * ((m : ℚ) + 3) := by
    rw [closedFormDHarmonicFactor_def]
    push_cast
    ring
  rw [hexp]
  positivity

private lemma closedFormCHarmonicFactor_neg2_pos {q : ℕ} (hq : 1 ≤ q) :
    (0 : ℚ) < closedFormCHarmonicFactor (-2 : ℚ) q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hexp : closedFormCHarmonicFactor (-2 : ℚ) (m + 1) =
      4 * ((m : ℚ) + 3) * (3 * (m : ℚ) ^ 3 + 5 * (m : ℚ) ^ 2 + 4) := by
    rw [closedFormCHarmonicFactor_def]
    push_cast
    ring
  rw [hexp]
  positivity

private lemma hasRatEval_ratLit (a b : ℕ) [a.AtLeastTwo] [b.AtLeastTwo]
    (hb : (OfNat.ofNat b : ℚ) ≠ 0) :
    HasRatEval (-2) ((OfNat.ofNat a : RatFunc ℚ) / OfNat.ofNat b)
      ((OfNat.ofNat a : ℚ) / OfNat.ofNat b) :=
  hasRatEval_div (hasRatEval_ofNat (-2) a) (hasRatEval_ofNat (-2) b) hb

private lemma hasRatEval_quadDenom_neg2 (k : ℕ) :
    HasRatEval (-2) (quadDenom RatFunc.X k) (quadDenom (-2 : ℚ) k) := by
  rw [quadDenom_def, quadDenom_def]
  exact hasRatEval_sub (hasRatEval_add
    (hasRatEval_add (hasRatEval_pow (hasRatEval_X (-2)) 2)
      (hasRatEval_mul (hasRatEval_natCast (-2) k) (hasRatEval_X (-2))))
    (hasRatEval_pow (hasRatEval_natCast (-2) k) 2)) (hasRatEval_one (-2))

private lemma hasRatEval_cubicDenom_neg2 (k : ℕ) :
    HasRatEval (-2) (cubicDenom RatFunc.X k) (cubicDenom (-2 : ℚ) k) := by
  rw [cubicDenom_def, cubicDenom_def]
  exact hasRatEval_sub (hasRatEval_add
    (hasRatEval_sub (hasRatEval_pow (hasRatEval_X (-2)) 3) (hasRatEval_X (-2)))
    (hasRatEval_natCast (-2) k)) (hasRatEval_pow (hasRatEval_natCast (-2) k) 3)

private lemma hasRatEval_closedFormDHarmonicFactor_neg2 (q : ℕ) :
    HasRatEval (-2) (closedFormDHarmonicFactor RatFunc.X q)
      (closedFormDHarmonicFactor (-2 : ℚ) q) := by
  rw [closedFormDHarmonicFactor_def, closedFormDHarmonicFactor_def]
  exact hasRatEval_mul
    (hasRatEval_mul (hasRatEval_neg (hasRatEval_ofNat (-2) 48))
      (hasRatEval_pow (hasRatEval_natCast (-2) q) 2))
    (hasRatEval_sub (hasRatEval_X (-2)) (hasRatEval_natCast (-2) q))

private lemma hasRatEval_closedFormCHarmonicFactor_neg2 (q : ℕ) :
    HasRatEval (-2) (closedFormCHarmonicFactor RatFunc.X q)
      (closedFormCHarmonicFactor (-2 : ℚ) q) := by
  rw [closedFormCHarmonicFactor_def, closedFormCHarmonicFactor_def]
  have hX := hasRatEval_X (-2); have hq := hasRatEval_natCast (-2) q
  exact hasRatEval_mul (hasRatEval_mul (hasRatEval_ofNat (-2) 4) (hasRatEval_sub hX hq))
    (hasRatEval_sub (hasRatEval_add
      (hasRatEval_add (hasRatEval_pow hX 3) (hasRatEval_mul hq (hasRatEval_pow hX 2)))
      (hasRatEval_mul (hasRatEval_sub (hasRatEval_pow hq 2) (hasRatEval_one (-2))) hX))
      (hasRatEval_mul (hasRatEval_mul (hasRatEval_ofNat (-2) 3) hq)
        (hasRatEval_pow (hasRatEval_sub hq (hasRatEval_one (-2))) 2)))

private lemma closedFormDHarmonicFactor_X_ne_zero {q : ℕ} (hq : 1 ≤ q) :
    closedFormDHarmonicFactor (RatFunc.X : RatFunc ℚ) q ≠ 0 :=
  hasRatEval_ne_zero (hasRatEval_closedFormDHarmonicFactor_neg2 q)
    (closedFormDHarmonicFactor_neg2_pos hq).ne'

private lemma closedFormCHarmonicFactor_X_ne_zero {q : ℕ} (hq : 1 ≤ q) :
    closedFormCHarmonicFactor (RatFunc.X : RatFunc ℚ) q ≠ 0 :=
  hasRatEval_ne_zero (hasRatEval_closedFormCHarmonicFactor_neg2 q)
    (closedFormCHarmonicFactor_neg2_pos hq).ne'

private lemma hasRatEval_holonomicRatioD_neg2 {p : ℕ} (hp : 1 ≤ p) :
    HasRatEval (-2) (holonomicRatioD RatFunc.X p) (holonomicRatioD (-2 : ℚ) p) := by
  have hd_rat : ∀ q : ℕ, HasRatEval (-2) (closedFormDRatPart RatFunc.X q)
      (closedFormDRatPart (-2 : ℚ) q) := fun q ↦ by
    rw [closedFormDRatPart_def, closedFormDRatPart_def, closedFormDPoly_def, closedFormDPoly_def]
    have hX := hasRatEval_X (-2); have hq := hasRatEval_natCast (-2) q
    have hd_poly := hasRatEval_add
      (hasRatEval_sub (hasRatEval_add
        (hasRatEval_add
          (hasRatEval_mul (hasRatEval_mul (hasRatEval_ofNat (-2) 2) hq) (hasRatEval_pow hX 3))
          (hasRatEval_mul (hasRatEval_mul (hasRatEval_ratLit 524 15 (by norm_num))
            (hasRatEval_pow hq 2)) (hasRatEval_pow hX 2)))
        (hasRatEval_mul (hasRatEval_sub
          (hasRatEval_mul (hasRatEval_ratLit 52 3 (by norm_num)) (hasRatEval_pow hq 3))
          (hasRatEval_mul (hasRatEval_ofNat (-2) 2) hq)) hX))
        (hasRatEval_mul (hasRatEval_ratLit 100 3 (by norm_num)) (hasRatEval_pow hq 4)))
      (hasRatEval_mul (hasRatEval_ratLit 44 15 (by norm_num)) (hasRatEval_pow hq 2))
    exact hasRatEval_sub
      (hasRatEval_mul (hasRatEval_sub hX hq)
        (hasRatEval_div hd_poly (hasRatEval_sub (hasRatEval_pow hX 3) hX) (by norm_num)))
      (hasRatEval_div
        (hasRatEval_mul (hasRatEval_mul (hasRatEval_ofNat (-2) 12) (hasRatEval_pow hq 2))
          (hasRatEval_pow (hasRatEval_add hq (hasRatEval_one (-2))) 2))
        (hasRatEval_quadDenom_neg2 q) (quadDenom_neg2_pos q).ne')
  rw [holonomicRatioD_def, holonomicRatioD_def]
  exact hasRatEval_add
    (hasRatEval_sub
      (hasRatEval_div (hd_rat (p + 1)) (hasRatEval_closedFormDHarmonicFactor_neg2 (p + 1))
        (closedFormDHarmonicFactor_neg2_pos (by omega)).ne')
      (hasRatEval_div (hd_rat p) (hasRatEval_closedFormDHarmonicFactor_neg2 p)
        (closedFormDHarmonicFactor_neg2_pos hp).ne'))
    (hasRatEval_div (hasRatEval_natCast (-2) p) (hasRatEval_cubicDenom_neg2 p)
      (cubicDenom_neg2_lt_zero p).ne)

private lemma hasRatEval_holonomicRatioC_neg2 {p : ℕ} (hp : 1 ≤ p) :
    HasRatEval (-2) (holonomicRatioC RatFunc.X p) (holonomicRatioC (-2 : ℚ) p) := by
  have hc_rat : ∀ q : ℕ, HasRatEval (-2) (closedFormCRatPart RatFunc.X q)
      (closedFormCRatPart (-2 : ℚ) q) := fun q ↦ by
    rw [closedFormCRatPart_def, closedFormCRatPart_def, closedFormCPoly_def, closedFormCPoly_def]
    have hX := hasRatEval_X (-2); have hq := hasRatEval_natCast (-2) q
    have ht3 := hasRatEval_mul (hasRatEval_neg (hasRatEval_sub (hasRatEval_pow hq 2) hq))
      (hasRatEval_pow hX 3)
    have ht2 := hasRatEval_mul (hasRatEval_add
      (hasRatEval_sub
        (hasRatEval_mul (hasRatEval_ratLit 404 45 (by norm_num)) (hasRatEval_pow hq 3))
        (hasRatEval_mul (hasRatEval_ratLit 262 15 (by norm_num)) (hasRatEval_pow hq 2)))
      (hasRatEval_mul (hasRatEval_ratLit 202 45 (by norm_num)) hq)) (hasRatEval_pow hX 2)
    have ht1 := hasRatEval_mul (hasRatEval_sub (hasRatEval_add
      (hasRatEval_sub
        (hasRatEval_mul (hasRatEval_ratLit 206 45 (by norm_num)) (hasRatEval_pow hq 4))
        (hasRatEval_mul (hasRatEval_ratLit 26 3 (by norm_num)) (hasRatEval_pow hq 3)))
      (hasRatEval_mul (hasRatEval_ratLit 49 45 (by norm_num)) (hasRatEval_pow hq 2))) hq) hX
    have ht0 := hasRatEval_add (hasRatEval_sub (hasRatEval_sub (hasRatEval_add
      (hasRatEval_mul (hasRatEval_neg (hasRatEval_ratLit 50 9 (by norm_num)))
        (hasRatEval_pow hq 5))
      (hasRatEval_mul (hasRatEval_ratLit 50 3 (by norm_num)) (hasRatEval_pow hq 4)))
      (hasRatEval_mul (hasRatEval_ratLit 592 45 (by norm_num)) (hasRatEval_pow hq 3)))
      (hasRatEval_mul (hasRatEval_ratLit 22 15 (by norm_num)) (hasRatEval_pow hq 2)))
      (hasRatEval_mul (hasRatEval_ratLit 158 45 (by norm_num)) hq)
    exact hasRatEval_add
      (hasRatEval_mul hq (hasRatEval_pow (hasRatEval_add hq (hasRatEval_one (-2))) 2))
      (hasRatEval_mul (hasRatEval_sub hX hq)
        (hasRatEval_div (hasRatEval_add (hasRatEval_add (hasRatEval_add ht3 ht2) ht1) ht0)
          (hasRatEval_sub (hasRatEval_pow hX 3) hX) (by norm_num)))
  rw [holonomicRatioC_def, holonomicRatioC_def]
  exact hasRatEval_add
    (hasRatEval_sub
      (hasRatEval_div (hc_rat (p + 1)) (hasRatEval_closedFormCHarmonicFactor_neg2 (p + 1))
        (closedFormCHarmonicFactor_neg2_pos (by omega)).ne')
      (hasRatEval_div (hc_rat p) (hasRatEval_closedFormCHarmonicFactor_neg2 p)
        (closedFormCHarmonicFactor_neg2_pos hp).ne'))
    (hasRatEval_div (hasRatEval_natCast (-2) p) (hasRatEval_cubicDenom_neg2 p)
      (cubicDenom_neg2_lt_zero p).ne)

private lemma holonomicRatioD_neg2_lt_zero {p : ℕ} (hp : 1 ≤ p) :
    holonomicRatioD (-2 : ℚ) p < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hqp0 := quadDenom_neg2_pos (m + 1)
  have hqp1 := quadDenom_neg2_pos (m + 1 + 1)
  have hVp0 := closedFormDHarmonicFactor_neg2_pos (by omega : 1 ≤ m + 1)
  have hVp1 := closedFormDHarmonicFactor_neg2_pos (by omega : 1 ≤ m + 1 + 1)
  have hcn0 := cubicDenom_neg2_lt_zero (m + 1)
  have hq0 := hqp0.ne'
  have hq1 := hqp1.ne'
  have hV0 := hVp0.ne'
  have hV1 := hVp1.ne'
  have hc0 := hcn0.ne
  let D : ℚ :=
    (3 / 32 : ℚ) * closedFormDHarmonicFactor (-2 : ℚ) (m + 1) *
      closedFormDHarmonicFactor (-2 : ℚ) (m + 1 + 1) *
      quadDenom (-2 : ℚ) (m + 1) * quadDenom (-2 : ℚ) (m + 1 + 1) *
      (-cubicDenom (-2 : ℚ) (m + 1))
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hcp_pos : 0 < -cubicDenom (-2 : ℚ) (m + 1) := neg_pos.mpr hcn0
    positivity
  have hprod :
      holonomicRatioD (-2 : ℚ) (m + 1) * D =
        -(-cubicDenom (-2 : ℚ) (m + 1)) * ((m : ℚ) + 1) * ((m : ℚ) + 2) *
          (19728 + 60966 * (m : ℚ) + 87712 * (m : ℚ) ^ 2 + 86437 * (m : ℚ) ^ 3 +
            64488 * (m : ℚ) ^ 4 + 36201 * (m : ℚ) ^ 5 + 14913 * (m : ℚ) ^ 6 +
            4212 * (m : ℚ) ^ 7 + 701 * (m : ℚ) ^ 8 + 50 * (m : ℚ) ^ 9) := by
    dsimp only [D]
    rw [holonomicRatioD_def, closedFormDRatPart_def, closedFormDRatPart_def]
    field_simp
    rw [closedFormDPoly_def, closedFormDPoly_def, closedFormDHarmonicFactor_def,
      closedFormDHarmonicFactor_def, cubicDenom_def, quadDenom_def, quadDenom_def]
    push_cast
    ring
  have hneg : holonomicRatioD (-2 : ℚ) (m + 1) * D < 0 := by
    rw [hprod]
    have hcp_pos : 0 < -cubicDenom (-2 : ℚ) (m + 1) := neg_pos.mpr hcn0
    have hpos : (0 : ℚ) < (-cubicDenom (-2 : ℚ) (m + 1)) * ((m : ℚ) + 1) * ((m : ℚ) + 2) *
        (19728 + 60966 * (m : ℚ) + 87712 * (m : ℚ) ^ 2 + 86437 * (m : ℚ) ^ 3 +
          64488 * (m : ℚ) ^ 4 + 36201 * (m : ℚ) ^ 5 + 14913 * (m : ℚ) ^ 6 +
          4212 * (m : ℚ) ^ 7 + 701 * (m : ℚ) ^ 8 + 50 * (m : ℚ) ^ 9) := by positivity
    linarith
  nlinarith

private lemma holonomicRatioC_neg2_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    holonomicRatioC (-2 : ℚ) p ≠ 0 := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [holonomicRatioC_def, closedFormCRatPart_def, closedFormCRatPart_def,
      closedFormCPoly_def, closedFormCPoly_def, closedFormCHarmonicFactor_def,
      closedFormCHarmonicFactor_def, cubicDenom_def]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    have hVp0 := closedFormCHarmonicFactor_neg2_pos (by omega : 1 ≤ m + 2)
    have hVp1 := closedFormCHarmonicFactor_neg2_pos (by omega : 1 ≤ m + 2 + 1)
    have hcn0 := cubicDenom_neg2_lt_zero (m + 2)
    have hV0 := hVp0.ne'
    have hV1 := hVp1.ne'
    have hc0 := hcn0.ne
    let D : ℚ :=
      (45 / 8 : ℚ) * closedFormCHarmonicFactor (-2 : ℚ) (m + 2) *
        closedFormCHarmonicFactor (-2 : ℚ) (m + 2 + 1) * (-cubicDenom (-2 : ℚ) (m + 2))
    have hD_pos : 0 < D := by
      dsimp only [D]
      have hcp_pos : 0 < -cubicDenom (-2 : ℚ) (m + 2) := neg_pos.mpr hcn0
      positivity
    have hprod :
        holonomicRatioC (-2 : ℚ) (m + 2) * D =
          -((m : ℚ) + 4) *
            (1546560 + 6777936 * (m : ℚ) + 13532424 * (m : ℚ) ^ 2 +
              16468630 * (m : ℚ) ^ 3 + 13646513 * (m : ℚ) ^ 4 +
              8107529 * (m : ℚ) ^ 5 + 3525218 * (m : ℚ) ^ 6 +
              1116115 * (m : ℚ) ^ 7 + 249377 * (m : ℚ) ^ 8 +
              36945 * (m : ℚ) ^ 9 + 3228 * (m : ℚ) ^ 10 + 125 * (m : ℚ) ^ 11) := by
      dsimp only [D]
      rw [holonomicRatioC_def, closedFormCRatPart_def, closedFormCRatPart_def]
      field_simp
      rw [closedFormCPoly_def, closedFormCPoly_def, closedFormCHarmonicFactor_def,
        closedFormCHarmonicFactor_def, cubicDenom_def]
      push_cast
      ring
    have hneg : holonomicRatioC (-2 : ℚ) (m + 2) * D < 0 := by
      rw [hprod]
      have hpos : (0 : ℚ) < ((m : ℚ) + 4) *
          (1546560 + 6777936 * (m : ℚ) + 13532424 * (m : ℚ) ^ 2 +
            16468630 * (m : ℚ) ^ 3 + 13646513 * (m : ℚ) ^ 4 +
            8107529 * (m : ℚ) ^ 5 + 3525218 * (m : ℚ) ^ 6 +
            1116115 * (m : ℚ) ^ 7 + 249377 * (m : ℚ) ^ 8 +
            36945 * (m : ℚ) ^ 9 + 3228 * (m : ℚ) ^ 10 + 125 * (m : ℚ) ^ 11) := by positivity
      linarith
    have hlt : holonomicRatioC (-2 : ℚ) (m + 2) < 0 := by nlinarith
    exact hlt.ne

private lemma holonomicRatioD_X_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    holonomicRatioD (RatFunc.X : RatFunc ℚ) p ≠ 0 :=
  hasRatEval_ne_zero (hasRatEval_holonomicRatioD_neg2 hp) (holonomicRatioD_neg2_lt_zero hp).ne

private lemma holonomicRatioC_X_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    holonomicRatioC (RatFunc.X : RatFunc ℚ) p ≠ 0 :=
  hasRatEval_ne_zero (hasRatEval_holonomicRatioC_neg2 hp) (holonomicRatioC_neg2_ne_zero hp)

/-- Over $\mathbb{Q}(X)$, `closedFormD RatFunc.X` satisfies an explicit homogeneous second-order
linear recurrence for all $p \ge 1$ with non-vanishing leading and trailing rational-function
coefficients. -/
theorem closedFormD_second_order_recurrence {p : ℕ} (hp : 1 ≤ p) :
    holonomicCoeffD2 p ≠ 0 ∧ holonomicCoeffD0 p ≠ 0 ∧
      holonomicCoeffD2 p * closedFormD RatFunc.X (p + 2) +
        holonomicCoeffD1 p * closedFormD RatFunc.X (p + 1) +
        holonomicCoeffD0 p * closedFormD RatFunc.X p = 0 := by
  simpa only [holonomicCoeffD2_def, holonomicCoeffD1_def, holonomicCoeffD0_def,
    holonomicRatioD_def] using
    second_order_recurrence_of_affine_sum
      (closedFormD RatFunc.X) (closedFormDRatPart RatFunc.X)
      (closedFormDHarmonicFactor RatFunc.X) (harmonicCubicSum RatFunc.X)
      (fun k : ℕ ↦ (k : RatFunc ℚ) / cubicDenom RatFunc.X k)
      (closedFormD_eq_affine_harmonic RatFunc.X p)
      (closedFormD_eq_affine_harmonic RatFunc.X (p + 1))
      (closedFormD_eq_affine_harmonic RatFunc.X (p + 2))
      (harmonicCubicSum_succ hp)
      (harmonicCubicSum_succ (by omega))
      (closedFormDHarmonicFactor_X_ne_zero hp)
      (closedFormDHarmonicFactor_X_ne_zero (by omega))
      (closedFormDHarmonicFactor_X_ne_zero (by omega))
      (holonomicRatioD_X_ne_zero hp)
      (holonomicRatioD_X_ne_zero (by omega))

/-- Over $\mathbb{Q}(X)$, `closedFormC RatFunc.X` satisfies an explicit homogeneous second-order
linear recurrence for all $p \ge 1$ with non-vanishing leading and trailing rational-function
coefficients. -/
theorem closedFormC_second_order_recurrence {p : ℕ} (hp : 1 ≤ p) :
    holonomicCoeffC2 p ≠ 0 ∧ holonomicCoeffC0 p ≠ 0 ∧
      holonomicCoeffC2 p * closedFormC RatFunc.X (p + 2) +
        holonomicCoeffC1 p * closedFormC RatFunc.X (p + 1) +
        holonomicCoeffC0 p * closedFormC RatFunc.X p = 0 := by
  simpa only [holonomicCoeffC2_def, holonomicCoeffC1_def, holonomicCoeffC0_def,
    holonomicRatioC_def] using
    second_order_recurrence_of_affine_sum
      (closedFormC RatFunc.X) (closedFormCRatPart RatFunc.X)
      (closedFormCHarmonicFactor RatFunc.X) (harmonicCubicSum RatFunc.X)
      (fun k : ℕ ↦ (k : RatFunc ℚ) / cubicDenom RatFunc.X k)
      (closedFormC_eq_affine_harmonic RatFunc.X p)
      (closedFormC_eq_affine_harmonic RatFunc.X (p + 1))
      (closedFormC_eq_affine_harmonic RatFunc.X (p + 2))
      (harmonicCubicSum_succ hp)
      (harmonicCubicSum_succ (by omega))
      (closedFormCHarmonicFactor_X_ne_zero hp)
      (closedFormCHarmonicFactor_X_ne_zero (by omega))
      (closedFormCHarmonicFactor_X_ne_zero (by omega))
      (holonomicRatioC_X_ne_zero hp)
      (holonomicRatioC_X_ne_zero (by omega))

end Papers.arxiv_2402_15063
