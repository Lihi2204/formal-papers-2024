module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.SummationFormulas

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.RingTheory.Binomial
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Terminating and Analytic Summation-Formula Branches for `ℱ₂⁽¹⁾`

Extension of `SummationFormulas.lean` covering the remaining valid terminating branches
(`a ∈ -ℕ`, `b₁, b₂ ∈ -ℕ`, and mixed cases), zero-step branches (`kᵢ = 0`), and convergent
analytic branches for the finite Chu-Vandermonde sums and infinite binomial generating formulas for
`discreteAppellF2₁` in Section 4 (`main.tex` lines 362–414), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Internal Pochhammer, Binomial, and Double-Sum Interchange Helpers -/

private lemma ascPochhammer_eval_add_one (x : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval (x + 1) =
      (ascPochhammer ℂ m).eval x + (m : ℂ) * (ascPochhammer ℂ (m - 1)).eval (x + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left, Nat.add_sub_cancel]
    push_cast
    ring

private lemma ascPochhammer_add_nat_eq_sum (b : ℂ) (r m : ℕ) :
    (ascPochhammer ℂ m).eval (b + r) =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
          (ascPochhammer ℂ (m - s)).eval (b + s) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    have hb : b + ((r + 1 : ℕ) : ℂ) = (b + 1) + (r : ℂ) := by push_cast; ring
    rw [hb, ih (b + 1)]
    have hstep : ∀ s : ℕ,
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
            (ascPochhammer ℂ (m - s)).eval ((b + 1) + s) =
          (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
              (ascPochhammer ℂ (m - s)).eval (b + s) +
            (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ)) := fun s ↦ by
      have hbs : (b + 1) + (s : ℂ) = (b + s) + 1 := by ring
      have hbs' : (b + (s : ℂ)) + 1 = b + ((s + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hbs, ascPochhammer_eval_add_one, hbs', Nat.sub_sub, Nat.descFactorial_succ]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ r, Finset.sum_range_succ _ r,
      Finset.sum_range_succ' _ (r + 1)]
    have hmid :
        (∑ s ∈ Finset.range r,
            (r.choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ))) +
          (∑ s ∈ Finset.range r,
            (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ))) =
        ∑ s ∈ Finset.range r,
          ((r + 1).choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
            (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.choose_succ_succ r s]
      push_cast
      ring
    rw [Finset.sum_range_succ _ r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    linear_combination hmid

private lemma descFactorial_add_mul_factorial (s m' : ℕ) :
    (s + m').descFactorial s * m'.factorial = (s + m').factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_add, Nat.succ_descFactorial_succ, mul_assoc, ih, Nat.factorial_succ]

private lemma descFactorial_add_cast_ne_zero (s m' : ℕ) :
    (((s + m').descFactorial s : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast left_ne_zero_of_mul
    (descFactorial_add_mul_factorial s m' ▸ Nat.factorial_ne_zero (s + m'))

private lemma ascPochhammer_shift_comm (w : ℂ) (r k : ℕ) :
    (ascPochhammer ℂ r).eval w * (ascPochhammer ℂ k).eval (w + r) =
      (ascPochhammer ℂ k).eval w * (ascPochhammer ℂ r).eval (w + k) := by
  rw [← ascPochhammer_eval_add_nat w r k, Nat.add_comm r k, ascPochhammer_eval_add_nat w k r]

private lemma hasSum_ascPochhammer_div_factorial_mul_pow (w : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun r : ℕ ↦ (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r)
      ((1 - z) ^ (-w)) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hz
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum (y := z)
    (by simpa using hmem)
  rw [zero_add, one_div, ← Complex.cpow_neg] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  have hchoose : Ring.choose (w + (r : ℂ) - 1) r =
      (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) := by
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
    have hw : w + (r : ℂ) - 1 - (r : ℂ) + 1 = w := by ring
    rw [hw, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, inv_mul_eq_div]
  rw [hchoose]

private lemma hasSum_pochhammer_shift_mul (w : ℂ) (d : ℕ) (rest : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ d).eval (w + r) * rest))
      ((ascPochhammer ℂ d).eval w * rest * (1 - z) ^ (-(w + (d : ℂ)))) := by
  have hfun : ∀ r : ℕ,
      (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ d).eval (w + r) * rest) =
        ((ascPochhammer ℂ d).eval w * rest) *
          ((ascPochhammer ℂ r).eval (w + (d : ℂ)) / (r.factorial : ℂ) * z ^ r) := fun r ↦ by
    simp only [div_eq_mul_inv]
    linear_combination (r.factorial : ℂ)⁻¹ * z ^ r * rest * ascPochhammer_shift_comm w r d
  simp_rw [hfun]
  exact (hasSum_ascPochhammer_div_factorial_mul_pow (w + (d : ℂ)) hz).mul_left
    ((ascPochhammer ℂ d).eval w * rest)

private lemma cpow_neg_add_two_mul_pow (a x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m n : ℕ) :
    (1 - z) ^ (-(a + (m : ℂ) + (n : ℂ))) * x ^ m * y ^ n =
      (1 - z) ^ (-a) * (x / (1 - z)) ^ m * (y / (1 - z)) ^ n := by
  have hw : 1 - z ≠ 0 := fun h ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    subst hz1; simp at hz
  have hexp : -(a + (m : ℂ) + (n : ℂ)) = -a + (-(m : ℂ)) + (-(n : ℂ)) := by ring
  rw [hexp, Complex.cpow_add _ _ hw, Complex.cpow_add _ _ hw, Complex.cpow_neg (1 - z) (m : ℂ),
    Complex.cpow_neg (1 - z) (n : ℂ), Complex.cpow_natCast, Complex.cpow_natCast,
    div_pow, div_pow, div_eq_mul_inv (x ^ m), div_eq_mul_inv (y ^ n)]
  ring

private lemma cpow_neg_add_one_mul_pow (b x : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    (1 - z) ^ (-(b + (m : ℂ))) * x ^ m = (1 - z) ^ (-b) * (x / (1 - z)) ^ m := by
  simpa using cpow_neg_add_two_mul_pow b x 1 hz m 0


private lemma ascPochhammer_real_nonneg {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    0 ≤ (ascPochhammer ℝ d).eval r := by
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith)

private lemma ascPochhammer_real_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (d : ℕ) :
    (ascPochhammer ℝ d).eval r₁ ≤ (ascPochhammer ℝ d).eval r₂ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_real_nonneg (hr₁.trans hle) d)

private lemma norm_ascPochhammer_le (w : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval w‖ ≤ (ascPochhammer ℝ k).eval ‖w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hle : ‖w + (k : ℂ)‖ ≤ ‖w‖ + (k : ℝ) :=
      (norm_add_le w (k : ℂ)).trans_eq (by simp)
    exact mul_le_mul ih hle (norm_nonneg _) (ascPochhammer_real_nonneg (norm_nonneg w) k)

private lemma norm_ascPochhammer_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    ‖(ascPochhammer ℂ d).eval (r : ℂ)‖ = (ascPochhammer ℝ d).eval r := by
  have hcast : (ascPochhammer ℂ d).eval (r : ℂ) = (((ascPochhammer ℝ d).eval r : ℝ) : ℂ) := by
    induction d with
    | zero => simp
    | succ d ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (ascPochhammer_real_nonneg hr d)]

private lemma ascPochhammer_real_eval_add (w : ℝ) (r k : ℕ) :
    (ascPochhammer ℝ (r + k)).eval w =
      (ascPochhammer ℝ r).eval w * (ascPochhammer ℝ k).eval (w + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast; ring

private lemma ascPochhammer_real_shift_comm (w : ℝ) (r k : ℕ) :
    (ascPochhammer ℝ r).eval w * (ascPochhammer ℝ k).eval (w + r) =
      (ascPochhammer ℝ k).eval w * (ascPochhammer ℝ r).eval (w + k) := by
  rw [← ascPochhammer_real_eval_add w r k, Nat.add_comm r k, ascPochhammer_real_eval_add w k r]

private lemma hasSum_real_ascPochhammer_div_factorial_mul_pow {w : ℝ} (_hw : 0 ≤ w)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun r : ℕ ↦ (ascPochhammer ℝ r).eval w / (r.factorial : ℝ) * u ^ r)
      ((1 - u) ^ (-w)) := by
  have hz : ‖(u : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hu0] using hu1
  have hc := hasSum_ascPochhammer_div_factorial_mul_pow (w : ℂ) hz
  have hre := Complex.reCLM.hasSum hc
  refine hre.congr_fun ?_ |>.trans_eq ?_
  · intro r
    have hpoch : (ascPochhammer ℂ r).eval (w : ℂ) = (((ascPochhammer ℝ r).eval w : ℝ) : ℂ) := by
      induction r with
      | zero => simp
      | succ r ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
    rw [hpoch]
    norm_cast
  · have hpos : 0 < 1 - u := sub_pos.mpr hu1
    have h1 : (1 - (u : ℂ)) ^ (-(w : ℂ)) = (((1 - u) ^ (-w) : ℝ) : ℂ) := by
      rw [show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; ring,
        show (-(w : ℂ)) = ((-w : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le (-w)]
    rw [h1, Complex.reCLM_apply, Complex.ofReal_re]

private lemma discreteAppellF2₁Term_symm' (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      discreteAppellF2₁Term a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₁Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₁_symm' (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppellF2₁_def, discreteAppellF2₁_def]
  simp_rw [discreteAppellF2₁Term_symm' a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq _

private lemma ascPochhammer_neg_nat_eq_zero' {N k : ℕ} (hlt : N < k) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  change (ascPochhammer ℂ ((N + 1) + m)).eval (-(N : ℂ)) = 0
  rw [ascPochhammer_eval_add_nat]
  have h0 : (ascPochhammer ℂ (N + 1)).eval (-(N : ℂ)) = 0 := by
    rw [ascPochhammer_succ_eval]; simp
  simp [h0]

private lemma tsum_shift_fst_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (s : ℕ) (f : ℕ × ℕ → α)
    (hlow : ∀ m < s, ∀ n : ℕ, f (m, n) = 0) :
    (∑' p : ℕ × ℕ, f p) = ∑' q : ℕ × ℕ, f (s + q.1, q.2) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (s + q.1, q.2)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_right_inj] at h
    ext <;> simp [h]
  refine (hg.tsum_eq (f := f) fun p hp ↦ ?_).symm
  rcases p with ⟨m, n⟩
  by_cases hms : m < s
  · exact absurd (hlow m hms n) hp
  · refine ⟨(m - s, n), Prod.ext ?_ rfl⟩
    dsimp [g]; omega

private lemma summable_shift_fst {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (s : ℕ) (f : ℕ × ℕ → α)
    (hlow : ∀ m < s, ∀ n : ℕ, f (m, n) = 0)
    (hs : Summable (fun q : ℕ × ℕ ↦ f (s + q.1, q.2))) :
    Summable f := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (s + q.1, q.2)
  have hg : Function.Injective g := fun q₁ q₂ h ↦ by
    rcases q₁ with ⟨m₁, n₁⟩; rcases q₂ with ⟨m₂, n₂⟩
    simp only [g, Prod.mk.injEq, add_right_inj] at h
    ext <;> simp [h]
  refine (hg.summable_iff (f := f) fun p hp ↦ ?_).mp hs
  rcases p with ⟨m, n⟩
  by_cases hms : m < s
  · exact hlow m hms n
  · exfalso; apply hp
    refine ⟨(m - s, n), Prod.ext ?_ rfl⟩
    dsimp [g]; omega

/-! ### Section 2: Finite Chu-Vandermonde Summation Branches for `ℱ₂⁽¹⁾` -/

private noncomputable def shiftG₁ (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ) (x y : ℂ)
    (s m n : ℕ) : ℂ :=
  (r.choose s : ℂ) *
    (((ascPochhammer ℂ (m + n)).eval a *
        ((m.descFactorial s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b₁ + s)) *
        (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)

private lemma discreteAppellF2₁Term_expand_shiftG₁ (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (x y : ℂ) (m n : ℕ) :
    discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
      ∑ s ∈ Finset.range (r + 1), shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s m n := by
  rw [discreteAppellF2₁Term_def]
  simp only [shiftG₁, ascPochhammer_add_nat_eq_sum b₁ r m, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma shiftG₁_shift_eq (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ) (x y : ℂ)
    (s m' n : ℕ) :
    shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s (s + m') n =
      (r.choose s : ℂ) *
        (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
            (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
          (ascPochhammer ℂ s).eval c₁) * x ^ s *
        discreteAppellF2₁Term (a + s) (b₁ + s) b₂ (c₁ + s) c₂
          (t₁ - (s : ℂ) * k₁) t₂ k₁ k₂ x y (m', n) := by
  dsimp only [shiftG₁]
  rw [discreteAppellF2₁Term_def]
  have hpoch_a : (ascPochhammer ℂ (s + m' + n)).eval a =
      (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) := by
    rw [Nat.add_assoc, ascPochhammer_eval_add_nat]
  have hpoch_t : (ascPochhammer ℂ ((s + m') * k₁)).eval (-t₁) =
      (ascPochhammer ℂ (s * k₁)).eval (-t₁) *
        (ascPochhammer ℂ (m' * k₁)).eval (-(t₁ - (s : ℂ) * k₁)) := by
    rw [add_mul, ascPochhammer_eval_add_nat]
    congr 2; push_cast; ring
  have hfact : (((s + m').factorial : ℕ) : ℂ) =
      (((s + m').descFactorial s : ℕ) : ℂ) * (m'.factorial : ℂ) := by
    exact_mod_cast (descFactorial_add_mul_factorial s m').symm
  have hpow1 : (-1 : ℂ) ^ ((s + m') * k₁) =
      (-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m' * k₁) := by rw [add_mul, pow_add]
  rw [Nat.add_sub_cancel_left, hpoch_a, ascPochhammer_eval_add_nat c₁ s m', hpoch_t, hfact,
    hpow1, pow_add x s m']
  set d : ℂ := ((s + m').descFactorial s : ℂ)
  have hd : d ≠ 0 := descFactorial_add_cast_ne_zero s m'
  simp only [div_eq_mul_inv, mul_inv]
  have hds : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  linear_combination
    (r.choose s : ℂ) * (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) *
      (ascPochhammer ℂ m').eval (b₁ + s) * (ascPochhammer ℂ n).eval b₂ *
      (-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m' * k₁) *
      (ascPochhammer ℂ (s * k₁)).eval (-t₁) *
      (ascPochhammer ℂ (m' * k₁)).eval (-(t₁ - (s : ℂ) * k₁)) *
      (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂) *
      ((ascPochhammer ℂ s).eval c₁)⁻¹ * ((ascPochhammer ℂ m').eval (c₁ + s))⁻¹ *
      ((ascPochhammer ℂ n).eval c₂)⁻¹ * (m'.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
      x ^ s * x ^ m' * y ^ n * hds

private lemma shiftG₁_low_zero (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ) (x y : ℂ)
    {s m n : ℕ} (hms : m < s) :
    shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s m n = 0 := by
  simp [shiftG₁, Nat.descFactorial_of_lt hms]

private lemma discreteAppellF2₁_sum_shift_b₁_of_summable_G (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (x y : ℂ)
    (hsum : ∀ s ∈ Finset.range (r + 1),
      Summable (fun p : ℕ × ℕ ↦ shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s p.1 p.2)) :
    discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (a + s) (b₁ + s) b₂ (c₁ + s) c₂
            (t₁ - s * k₁) t₂ k₁ k₂ x y := by
  rw [discreteAppellF2₁_def]
  simp_rw [discreteAppellF2₁Term_expand_shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y]
  rw [Summable.tsum_finsetSum (s := Finset.range (r + 1)) fun s hs ↦ hsum s hs]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tsum_shift_fst_eq s (fun p ↦ shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s p.1 p.2)
    fun m hm n ↦ shiftG₁_low_zero a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y hm]
  simp_rw [shiftG₁_shift_eq, tsum_mul_left]
  rw [discreteAppellF2₁_def]

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` on `a = -(L : ℂ)`
for arbitrary complex `b₁, b₂, c₁, c₂, t₁, t₂, x, y` and arbitrary `k₁, k₂ : ℕ`. -/
theorem discreteAppellF2₁_sum_shift_b₁_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (r k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-(L : ℂ)) (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval (-(L : ℂ)) * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (-(L : ℂ) + s) (b₁ + s) b₂ (c₁ + s) c₂
            (t₁ - s * k₁) t₂ k₁ k₂ x y := by
  refine discreteAppellF2₁_sum_shift_b₁_of_summable_G _ _ _ _ _ _ _ _ _ _ _ _ fun s _ ↦ ?_
  refine summable_of_ne_finset_zero (s := Finset.range (L + 1) ×ˢ Finset.range (L + 1))
    fun p hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : L < p.1 + p.2 := by omega
  simp [shiftG₁, ascPochhammer_neg_nat_eq_zero' hlt]

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` on `a = -(L : ℂ)`. -/
theorem discreteAppellF2₁_sum_shift_b₂_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (r k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ (-(L : ℂ)) b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval (-(L : ℂ)) * (-1 : ℂ) ^ (s * k₂) *
              (ascPochhammer ℂ (s * k₂)).eval (-t₂)) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₁ (-(L : ℂ) + s) b₁ (b₂ + s) c₁ (c₂ + s)
            t₁ (t₂ - s * k₂) k₁ k₂ x y := by
  rw [discreteAppellF2₁_symm',
    discreteAppellF2₁_sum_shift_b₁_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ r k₂ k₁ y x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₁_symm']

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` when
`b₁ = -((M + r : ℕ) : ℂ)` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_sum_shift_b₁_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (r k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + r : ℕ) : ℂ) + r) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (a + s) (-((M + r : ℕ) : ℂ) + s) (-(N : ℂ)) (c₁ + s) c₂
            (t₁ - s * k₁) t₂ k₁ k₂ x y := by
  refine discreteAppellF2₁_sum_shift_b₁_of_summable_G _ _ _ _ _ _ _ _ _ _ _ _ fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  refine summable_of_ne_finset_zero
    (s := Finset.range (M + r + 1) ×ˢ Finset.range (N + 1)) fun p hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with hm | hn
  · by_cases hms : p.1 < s
    · exact shiftG₁_low_zero _ _ _ _ _ _ _ _ _ _ _ _ hms
    · have hsub : M + r - s < p.1 - s := by omega
      have hcast : -((M + r : ℕ) : ℂ) + (s : ℂ) = -((M + r - s : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : s ≤ M + r)]; ring
      simp only [shiftG₁, hcast, ascPochhammer_neg_nat_eq_zero' hsub]
      ring
  · simp [shiftG₁, ascPochhammer_neg_nat_eq_zero' (by omega : N < p.2)]

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` when
`b₁ = -(M : ℂ)` and `b₂ = -((N + r : ℕ) : ℂ)`. -/
theorem discreteAppellF2₁_sum_shift_b₂_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (r k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) (-((N + r : ℕ) : ℂ) + r) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₂) *
              (ascPochhammer ℂ (s * k₂)).eval (-t₂)) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₁ (a + s) (-(M : ℂ)) (-((N + r : ℕ) : ℂ) + s) c₁ (c₂ + s)
            t₁ (t₂ - s * k₂) k₁ k₂ x y := by
  rw [discreteAppellF2₁_symm',
    discreteAppellF2₁_sum_shift_b₁_of_neg_nat_b a N M c₂ c₁ t₂ t₁ r k₂ k₁ y x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₁_symm']

/-- Mixed finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` when
`b₁ = -((M + r : ℕ) : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_sum_shift_b₁_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (r t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a (-((M + r : ℕ) : ℂ) + r) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (a + s) (-((M + r : ℕ) : ℂ) + s) b₂ (c₁ + s) c₂
            (t₁ - s * k₁) (t₂ : ℂ) k₁ k₂ x y := by
  refine discreteAppellF2₁_sum_shift_b₁_of_summable_G _ _ _ _ _ _ _ _ _ _ _ _ fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  refine summable_of_ne_finset_zero
    (s := Finset.range (M + r + 1) ×ˢ Finset.range (t₂ + 1)) fun p hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with hm | hn
  · by_cases hms : p.1 < s
    · exact shiftG₁_low_zero _ _ _ _ _ _ _ _ _ _ _ _ hms
    · have hsub : M + r - s < p.1 - s := by omega
      have hcast : -((M + r : ℕ) : ℂ) + (s : ℂ) = -((M + r - s : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : s ≤ M + r)]; ring
      simp only [shiftG₁, hcast, ascPochhammer_neg_nat_eq_zero' hsub]
      ring
  · have hlt : t₂ < p.2 * k₂ := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right p.2 hk₂)
    simp [shiftG₁, ascPochhammer_neg_natCast_mul_eq_zero hk₂ hlt]

/-- Mixed finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` when
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -((N + r : ℕ) : ℂ)`. -/
theorem discreteAppellF2₁_sum_shift_b₂_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (r t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (-((N + r : ℕ) : ℂ) + r) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₂) *
              (ascPochhammer ℂ (s * k₂)).eval (-t₂)) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₁ (a + s) b₁ (-((N + r : ℕ) : ℂ) + s) c₁ (c₂ + s)
            (t₁ : ℂ) (t₂ - s * k₂) k₁ k₂ x y := by
  rw [discreteAppellF2₁_symm',
    discreteAppellF2₁_sum_shift_b₁_of_neg_nat_b₁_nat_t₂ a N b₁ c₂ c₁ t₂ r t₁ k₂ k₁ hk₁ y x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₁_symm']

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` on `‖x‖ + ‖y‖ < 1`
under `ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` and `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`. -/
theorem discreteAppellF2₁_sum_shift_b₁_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (r k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-t₁)) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (a + s) (b₁ + s) b₂ (c₁ + s) c₂
            (t₁ - s * k₁) t₂ k₁ k₂ x y := by
  refine discreteAppellF2₁_sum_shift_b₁_of_summable_G _ _ _ _ _ _ _ _ _ _ _ _ fun s _ ↦ ?_
  refine summable_shift_fst s (fun p ↦ shiftG₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ r x y s p.1 p.2)
    (fun m hm n ↦ shiftG₁_low_zero _ _ _ _ _ _ _ _ _ _ _ _ hm) ?_
  simp_rw [shiftG₁_shift_eq]
  rcases ht₁ with rfl | ⟨n₁, rfl⟩
  · have ht₁' : (0 : ℕ) = 0 ∨ ∃ n₁ : ℕ, t₁ - ((s : ℂ) * (0 : ℕ)) = n₁ := Or.inl rfl
    exact (summable_discreteAppellF2₁Term (a + s) (b₁ + s) b₂ (c₁ + s) c₂ _ t₂ 0 k₂
      ht₁' ht₂ hxy).mul_left _
  · by_cases hsk : n₁ < s * k₁
    · have hk₁ : 1 ≤ k₁ := by
        rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
        · simp at hsk
        · exact hpos
      have h0 : (ascPochhammer ℂ (s * k₁)).eval (-(n₁ : ℂ)) = 0 :=
        ascPochhammer_neg_natCast_mul_eq_zero hk₁ hsk
      simp [h0]
    · have hle : s * k₁ ≤ n₁ := Nat.le_of_not_lt hsk
      have hsub : (n₁ : ℂ) - (s : ℂ) * (k₁ : ℂ) = ((n₁ - s * k₁ : ℕ) : ℂ) := by
        rw [← Nat.cast_mul, ← Nat.cast_sub hle]
      have ht₁' : k₁ = 0 ∨ ∃ m₁ : ℕ, (n₁ : ℂ) - (s : ℂ) * (k₁ : ℂ) = m₁ :=
        Or.inr ⟨n₁ - s * k₁, hsub⟩
      exact (summable_discreteAppellF2₁Term (a + s) (b₁ + s) b₂ (c₁ + s) c₂ _ t₂ k₁ k₂
        ht₁' ht₂ hxy).mul_left _

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` on `‖x‖ + ‖y‖ < 1`
under `ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁` and `ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`. -/
theorem discreteAppellF2₁_sum_shift_b₂_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (r k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₂) *
              (ascPochhammer ℂ (s * k₂)).eval (-t₂)) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₁ (a + s) b₁ (b₂ + s) c₁ (c₂ + s)
            t₁ (t₂ - s * k₂) k₁ k₂ x y := by
  rw [discreteAppellF2₁_symm',
    discreteAppellF2₁_sum_shift_b₁_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ r k₂ k₁ ht₂ ht₁
      (by rwa [add_comm])]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₁_symm']

/-! ### Section 4: Infinite Generating-Function Branches (`HasSum` / `tsum`) -/

private lemma hasSum_double_swap {F : ℕ → ℕ × ℕ → ℂ} {M : ℕ → ℕ × ℕ → ℝ} {L : ℂ}
    (hM0 : ∀ r p, 0 ≤ M r p) (hMF : ∀ r p, ‖F r p‖ ≤ M r p)
    (hM_col : ∀ p : ℕ × ℕ, Summable (fun r : ℕ ↦ M r p))
    (hM_outer : Summable (fun p : ℕ × ℕ ↦ ∑' r : ℕ, M r p))
    (houter : HasSum (fun p : ℕ × ℕ ↦ ∑' r : ℕ, F r p) L) :
    HasSum (fun r : ℕ ↦ ∑' p : ℕ × ℕ, F r p) L := by
  let e₁ : (Σ _ : ℕ × ℕ, ℕ) ≃ ℕ × (ℕ × ℕ) :=
    (Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).trans (Equiv.prodComm (ℕ × ℕ) ℕ)
  let e₂ : (Σ _ : ℕ, ℕ × ℕ) ≃ ℕ × (ℕ × ℕ) := Equiv.sigmaEquivProd ℕ (ℕ × ℕ)
  have hMsig : Summable (fun q : Σ _ : ℕ × ℕ, ℕ ↦ M q.2 q.1) :=
    (summable_sigma_of_nonneg (f := fun q : Σ _ : ℕ × ℕ, ℕ ↦ M q.2 q.1)
      fun q ↦ hM0 q.2 q.1).mpr ⟨hM_col, hM_outer⟩
  have hMprod : Summable (fun q : ℕ × (ℕ × ℕ) ↦ M q.1 q.2) :=
    (e₁.summable_iff (f := fun q : ℕ × (ℕ × ℕ) ↦ M q.1 q.2)).mp hMsig
  have hFprod : Summable (fun q : ℕ × (ℕ × ℕ) ↦ F q.1 q.2) :=
    hMprod.of_norm_bounded (fun q ↦ hMF q.1 q.2)
  have hFsig₂ : Summable (fun q : Σ _ : ℕ, ℕ × ℕ ↦ F q.1 q.2) :=
    (e₂.summable_iff (f := fun q : ℕ × (ℕ × ℕ) ↦ F q.1 q.2)).mpr hFprod
  have hFsig₁ : Summable (fun q : Σ _ : ℕ × ℕ, ℕ ↦ F q.2 q.1) :=
    (e₁.summable_iff (f := fun q : ℕ × (ℕ × ℕ) ↦ F q.1 q.2)).mpr hFprod
  have hrow : ∀ r : ℕ, Summable (fun p : ℕ × ℕ ↦ F r p) := fun r ↦
    hFsig₂.comp_injective (i := fun p : ℕ × ℕ ↦ (⟨r, p⟩ : Σ _ : ℕ, ℕ × ℕ))
      fun p₁ p₂ h ↦ by simpa using h
  have hcol : ∀ p : ℕ × ℕ, Summable (fun r : ℕ ↦ F r p) := fun p ↦
    hFsig₁.comp_injective (i := fun r : ℕ ↦ (⟨p, r⟩ : Σ _ : ℕ × ℕ, ℕ))
      fun r₁ r₂ h ↦ by simpa using h
  have hsum_r : Summable (fun r : ℕ ↦ ∑' p : ℕ × ℕ, F r p) := hFsig₂.sigma
  have heq : (∑' r : ℕ, ∑' p : ℕ × ℕ, F r p) = ∑' p : ℕ × ℕ, ∑' r : ℕ, F r p := by
    have heq₂ : (∑' c : Σ _ : ℕ, ℕ × ℕ, F c.1 c.2) = ∑' q : ℕ × (ℕ × ℕ), F q.1 q.2 :=
      e₂.tsum_eq (fun q ↦ F q.1 q.2)
    have heq₁ : (∑' c : Σ _ : ℕ × ℕ, ℕ, F c.2 c.1) = ∑' q : ℕ × (ℕ × ℕ), F q.1 q.2 :=
      e₁.tsum_eq (fun q ↦ F q.1 q.2)
    rw [← hFsig₂.tsum_sigma' hrow, heq₂, ← heq₁, hFsig₁.tsum_sigma' hcol]
  exact hsum_r.hasSum_iff.mpr (heq.trans houter.tsum_eq)

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_a_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂
          (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_eq_sum_of_neg_nat_b _ M N c₁ c₂ t₁ t₂ k₁ k₂, Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ m).eval (-(M : ℂ)) * (ascPochhammer ℂ n).eval (-(N : ℂ)) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₁Term (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
        (ascPochhammer ℂ (m + n)).eval (a + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul a (m + n) rest hz using 1
  simp only [discreteAppellF2₁Term_def, rest, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ *
      cpow_neg_add_two_mul_pow a x y hz m n

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_a_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂
          (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_a_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ x y z hz).tsum_eq

/-- Mixed infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with `a + r` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem hasSum_discreteAppellF2₁_shift_a_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂
          (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ _ M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂,
    Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ m).eval (-(M : ℂ)) * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₁Term (a + r) (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y (m, n) =
        (ascPochhammer ℂ (m + n)).eval (a + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul a (m + n) rest hz using 1
  simp only [discreteAppellF2₁Term_def, rest, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ *
      cpow_neg_add_two_mul_pow a x y hz m n

/-- Mixed infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with `a + r` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)`. -/
theorem hasSum_discreteAppellF2₁_shift_a_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂
          (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm' (_ : ℂ) b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂]
  exact hasSum_discreteAppellF2₁_shift_a_of_neg_nat_b₁_nat_t₂
    a N b₁ c₂ c₁ t₂ t₁ k₂ k₁ hk₁ y x z hz

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r` on
`‖x‖ + ‖y‖ + ‖z‖ < 1` under `ht₁, ht₂`. -/
theorem hasSum_discreteAppellF2₁_shift_a_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hxyz : ‖x‖ + ‖y‖ + ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) (y / (1 - z))) := by
  have hz : ‖z‖ < 1 := by linarith [norm_nonneg x, norm_nonneg y]
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hnorm_1z : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    simpa using h
  have hxy_quot : ‖x / (1 - z)‖ + ‖y / (1 - z)‖ < 1 := by
    rw [norm_div, norm_div, ← add_div]
    refine (div_lt_one (lt_of_lt_of_le h1z_pos hnorm_1z)).mpr ?_
    linarith [hxyz, hnorm_1z]
  have hxy_real : ‖x / ((1 - ‖z‖ : ℝ) : ℂ)‖ + ‖y / ((1 - ‖z‖ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le, ← add_div,
      div_lt_one h1z_pos]
    linarith
  let F : ℕ → ℕ × ℕ → ℂ := fun r p ↦
    (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
      discreteAppellF2₁Term (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p
  let C : ℕ × ℕ → ℝ := fun p ↦
    ‖((ascPochhammer ℂ p.1).eval b₁ * (ascPochhammer ℂ p.2).eval b₂ *
        ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2‖
  let M : ℕ → ℕ × ℕ → ℝ := fun r p ↦
    (ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ *
      ((ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) * C p
  have hM0 : ∀ r p, 0 ≤ M r p := fun r p ↦ by
    have ha0 : 0 ≤ (ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ :=
      ascPochhammer_real_nonneg (norm_nonneg a) (p.1 + p.2)
    have hr0 : 0 ≤ (ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ)) :=
      ascPochhammer_real_nonneg (by positivity) r
    exact mul_nonneg (mul_nonneg ha0 (mul_nonneg (div_nonneg hr0 (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg _) _))) (norm_nonneg _)
  have hMF : ∀ r p, ‖F r p‖ ≤ M r p := fun r p ↦ by
    dsimp [F, M, C]
    rw [discreteAppellF2₁Term_def]
    have hsplit : (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
        (((ascPochhammer ℂ (p.1 + p.2)).eval (a + r) * (ascPochhammer ℂ p.1).eval b₁ *
          (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
          ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) =
        ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (p.1 + p.2)).eval (a + r)) /
          (r.factorial : ℂ) * z ^ r *
        (((ascPochhammer ℂ p.1).eval b₁ * (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
          ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) := by ring
    rw [hsplit, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : ‖(ascPochhammer ℂ r).eval a‖ * ‖(ascPochhammer ℂ (p.1 + p.2)).eval (a + r)‖ ≤
        (ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ *
          (ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ)) := by
      have hcomm := ascPochhammer_real_shift_comm ‖a‖ r (p.1 + p.2)
      rw [← hcomm]
      refine mul_le_mul (norm_ascPochhammer_le a r) ?_ (norm_nonneg _) ?_
      · refine (norm_ascPochhammer_le (a + r) (p.1 + p.2)).trans ?_
        have hle : ‖a + (r : ℂ)‖ ≤ ‖a‖ + (r : ℝ) := by
          calc
            ‖a + (r : ℂ)‖ ≤ ‖a‖ + ‖(r : ℂ)‖ := norm_add_le _ _
            _ = ‖a‖ + (r : ℝ) := by simp
        exact ascPochhammer_real_mono (norm_nonneg _) hle (p.1 + p.2)
      · exact ascPochhammer_real_nonneg (norm_nonneg _) r
    have h2 : ‖(ascPochhammer ℂ r).eval a‖ * ‖(ascPochhammer ℂ (p.1 + p.2)).eval (a + r)‖ /
          (r.factorial : ℝ) * ‖z‖ ^ r ≤
        (ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ *
          ((ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) := by
      calc
        _ ≤ ((ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ *
            (ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ))) / (r.factorial : ℝ) * ‖z‖ ^ r := by
          gcongr
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hM_col : ∀ p : ℕ × ℕ, Summable (fun r : ℕ ↦ M r p) := fun p ↦ by
    have hw : 0 ≤ ‖a‖ + (p.1 + p.2 : ℕ) := by positivity
    have hs := (hasSum_real_ascPochhammer_div_factorial_mul_pow hw (norm_nonneg z) hz).summable
    exact ((hs.mul_left _).mul_right _).congr fun r ↦ by dsimp only [M]
  have hM_outer : Summable (fun p : ℕ × ℕ ↦ ∑' r : ℕ, M r p) := by
    have hbase := summable_norm_discreteAppellF2₁Term (‖a‖ : ℂ) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
      hxy_real
    refine (hbase.mul_left ((1 - ‖z‖) ^ (-‖a‖))).congr fun p ↦ ?_
    have hw : 0 ≤ ‖a‖ + (p.1 + p.2 : ℕ) := by positivity
    have hs := hasSum_real_ascPochhammer_div_factorial_mul_pow hw (norm_nonneg z) hz
    have htsum : (∑' r : ℕ, M r p) =
        (ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ * (1 - ‖z‖) ^ (-(‖a‖ + (p.1 + p.2 : ℕ))) *
          C p := by
      rw [show (fun r : ℕ ↦ M r p) = fun r : ℕ ↦
          ((ascPochhammer ℝ (p.1 + p.2)).eval ‖a‖ * C p) *
            ((ascPochhammer ℝ r).eval (‖a‖ + (p.1 + p.2 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) by
        ext r; dsimp [M]; ring]
      rw [tsum_mul_left, hs.tsum_eq]; ring
    rw [htsum, discreteAppellF2₁Term_def]
    have hpow_real : (1 - ‖z‖) ^ (-(‖a‖ + (p.1 + p.2 : ℕ))) =
        (1 - ‖z‖) ^ (-‖a‖) * ((1 - ‖z‖) ^ (p.1 + p.2))⁻¹ := by
      rw [show -(‖a‖ + (p.1 + p.2 : ℕ)) = (-‖a‖) + (-((p.1 + p.2 : ℕ) : ℝ)) by
          push_cast; ring,
        Real.rpow_add h1z_pos, Real.rpow_neg h1z_pos.le ((p.1 + p.2 : ℕ) : ℝ), Real.rpow_natCast]
    rw [hpow_real, ← norm_ascPochhammer_ofReal_nonneg (norm_nonneg a) (p.1 + p.2)]
    dsimp [C]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le,
      pow_add, mul_inv]
    ring
  have houter : HasSum (fun p : ℕ × ℕ ↦ ∑' r : ℕ, F r p)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) (y / (1 - z))) := by
    rw [discreteAppellF2₁_def]
    have hsumm := (summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
      hxy_quot).hasSum.mul_left ((1 - z) ^ (-a))
    refine hsumm.congr_fun fun p ↦ ?_
    let rest : ℂ :=
      ((ascPochhammer ℂ p.1).eval b₁ * (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
    have hF_eq : ∀ r : ℕ, F r p =
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ (p.1 + p.2)).eval (a + r) * rest) := fun r ↦ by
      simp only [F, discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
    simp_rw [hF_eq]
    rw [(hasSum_pochhammer_shift_mul a (p.1 + p.2) rest hz).tsum_eq]
    simp only [discreteAppellF2₁Term_def, rest, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
    linear_combination
      (ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
        (ascPochhammer ℂ p.2).eval b₂ *
        ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂)) *
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ *
        cpow_neg_add_two_mul_pow a x y hz p.1 p.2
  refine (hasSum_double_swap hM0 hMF hM_col hM_outer houter).congr_fun fun r ↦ ?_
  simp only [F, discreteAppellF2₁_def, tsum_mul_left]

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r` on
`‖x‖ + ‖y‖ + ‖z‖ < 1` under `ht₁, ht₂`. -/
theorem tsum_discreteAppellF2₁_shift_a_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hxyz : ‖x‖ + ‖y‖ + ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_a_of_summable a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxyz).tsum_eq

private lemma hasSum_discreteAppellF2₁_shift_b₁_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ M N : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1)
    (hrew : ∀ r : ℕ,
      (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
        ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
            discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n))
    (hrhs : discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y (m, n)) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-b₁) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y) := by
  simp_rw [hrew]
  rw [hrhs]
  simp_rw [Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) =
        (ascPochhammer ℂ m).eval (b₁ + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul b₁ m rest hz using 1
  simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ * y ^ n *
      cpow_neg_add_one_mul_pow b₁ x hz m

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
on `a = -(L : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (-(L : ℂ)) (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-b₁) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y) := by
  refine hasSum_discreteAppellF2₁_shift_b₁_of_box (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ L L x y z
    hz (fun r ↦ ?_)
    (discreteAppellF2₁_eq_sum_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y)
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a L (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
on `a = -(L : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₁_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (-(L : ℂ)) (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-b₁) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
on `a = -(L : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₂_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (-(L : ℂ)) b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-b₂) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm' (-(L : ℂ)) b₁ (_ : ℂ)]
  exact hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_a L b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x z hz

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
on `b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval (-(M : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ) + r) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-(-(M : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y) := by
  refine hasSum_discreteAppellF2₁_shift_b₁_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ M N
    x y z hz (fun r ↦ ?_)
    (discreteAppellF2₁_eq_sum_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y)
  by_cases hrm : r ≤ M
  · have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrm]; ring
    rw [hcast, discreteAppellF2₁_eq_sum_of_neg_nat_b a (M - r) N c₁ c₂ t₁ t₂ k₁ k₂ x y]
    have hbox : (∑ m ∈ Finset.range (M - r + 1), ∑ n ∈ Finset.range (N + 1),
          discreteAppellF2₁Term a (-((M - r : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n)) =
        ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          discreteAppellF2₁Term a (-((M - r : ℕ) : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y
            (m, n) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hlt : M - r < m := by simp only [Finset.mem_range, not_lt] at hm; exact hm
      exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hlt
    rw [hbox, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  · have hlt : M < r := Nat.lt_of_not_ge hrm
    simp [ascPochhammer_neg_nat_eq_zero' hlt]

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
on `b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₁_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval (-(M : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ) + r) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-(-(M : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
on `b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₂_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval (-(N : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ) + r) c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-(-(N : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm' a (-(M : ℂ)) (_ : ℂ)]
  exact hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ y x z hz

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
on `b₁ = -(M : ℂ), b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₂_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval (-(N : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ) + r) c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-(-(N : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_b₂_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ x y z hz).tsum_eq

/-- Mixed infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with `b₁ + r` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval (-(M : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ) + r) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-(-(M : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ (x / (1 - z)) y) := by
  refine hasSum_discreteAppellF2₁_shift_b₁_of_box a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ M t₂
    x y z hz (fun r ↦ ?_)
    (discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂
      (x / (1 - z)) y)
  by_cases hrm : r ≤ M
  · have hcast : -(M : ℂ) + (r : ℂ) = -((M - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrm]; ring
    rw [hcast, discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ a (M - r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂]
    have hbox : (∑ m ∈ Finset.range (M - r + 1), ∑ n ∈ Finset.range (t₂ + 1),
          discreteAppellF2₁Term a (-((M - r : ℕ) : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y (m, n)) =
        ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (t₂ + 1),
          discreteAppellF2₁Term a (-((M - r : ℕ) : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y
            (m, n) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hlt : M - r < m := by simp only [Finset.mem_range, not_lt] at hm; exact hm
      exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ _ _ _ _ _ _ _ _ _ _ _ hlt
    rw [hbox, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  · have hlt : M < r := Nat.lt_of_not_ge hrm
    simp [ascPochhammer_neg_nat_eq_zero' hlt]

/-- Mixed infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with `b₁ + r` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₁_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval (-(M : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (-(M : ℂ) + r) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-(-(M : ℂ))) *
        discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂ x y z
    hz).tsum_eq

/-- Mixed infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with `b₂ + r` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₂_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval (-(N : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (-(N : ℂ) + r) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y)
      ((1 - z) ^ (-(-(N : ℂ))) *
        discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm' a b₁ (_ : ℂ) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂]
  exact hasSum_discreteAppellF2₁_shift_b₁_of_neg_nat_b₁_nat_t₂ a N b₁ c₂ c₁ t₂ t₁ k₂ k₁ hk₁ y x z hz

/-- Mixed infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with `b₂ + r` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₂_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval (-(N : ℂ)) / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (-(N : ℂ) + r) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y) =
      (1 - z) ^ (-(-(N : ℂ))) *
        discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_b₂_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ hk₁ x y z
    hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` on
`‖z‖ < 1`, `‖x‖ / (1 - ‖z‖) + ‖y‖ < 1` under `ht₁, ht₂`. -/
theorem hasSum_discreteAppellF2₁_shift_b₁_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hz : ‖z‖ < 1) (hxy : ‖x‖ / (1 - ‖z‖) + ‖y‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-b₁) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y) := by
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hnorm_1z : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    simpa using h
  have hxy_quot : ‖x / (1 - z)‖ + ‖y‖ < 1 := by
    rw [norm_div]
    have hxle : ‖x‖ / ‖1 - z‖ ≤ ‖x‖ / (1 - ‖z‖) :=
      div_le_div_of_nonneg_left (norm_nonneg x) h1z_pos hnorm_1z
    linarith
  have hxy_real : ‖x / ((1 - ‖z‖ : ℝ) : ℂ)‖ + ‖y‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le]
    exact hxy
  let F : ℕ → ℕ × ℕ → ℂ := fun r p ↦
    (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
      discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p
  let C : ℕ × ℕ → ℝ := fun p ↦
    ‖((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.2).eval b₂ *
        ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2‖
  let M : ℕ → ℕ × ℕ → ℝ := fun r p ↦
    (ascPochhammer ℝ p.1).eval ‖b₁‖ *
      ((ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) * C p
  have hM0 : ∀ r p, 0 ≤ M r p := fun r p ↦ by
    have hb0 : 0 ≤ (ascPochhammer ℝ p.1).eval ‖b₁‖ :=
      ascPochhammer_real_nonneg (norm_nonneg b₁) p.1
    have hr0 : 0 ≤ (ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ)) :=
      ascPochhammer_real_nonneg (by positivity) r
    exact mul_nonneg (mul_nonneg hb0 (mul_nonneg (div_nonneg hr0 (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg _) _))) (norm_nonneg _)
  have hMF : ∀ r p, ‖F r p‖ ≤ M r p := fun r p ↦ by
    dsimp [F, M, C]
    rw [discreteAppellF2₁Term_def]
    have hsplit : (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
        (((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval (b₁ + r) *
          (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
          ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) =
        ((ascPochhammer ℂ r).eval b₁ * (ascPochhammer ℂ p.1).eval (b₁ + r)) /
          (r.factorial : ℂ) * z ^ r *
        (((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
          ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2) := by ring
    rw [hsplit, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : ‖(ascPochhammer ℂ r).eval b₁‖ * ‖(ascPochhammer ℂ p.1).eval (b₁ + r)‖ ≤
        (ascPochhammer ℝ p.1).eval ‖b₁‖ * (ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ)) := by
      have hcomm := ascPochhammer_real_shift_comm ‖b₁‖ r p.1
      rw [← hcomm]
      refine mul_le_mul (norm_ascPochhammer_le b₁ r) ?_ (norm_nonneg _) ?_
      · refine (norm_ascPochhammer_le (b₁ + r) p.1).trans ?_
        have hle : ‖b₁ + (r : ℂ)‖ ≤ ‖b₁‖ + (r : ℝ) := by
          calc
            ‖b₁ + (r : ℂ)‖ ≤ ‖b₁‖ + ‖(r : ℂ)‖ := norm_add_le _ _
            _ = ‖b₁‖ + (r : ℝ) := by simp
        exact ascPochhammer_real_mono (norm_nonneg _) hle p.1
      · exact ascPochhammer_real_nonneg (norm_nonneg _) r
    have h2 : ‖(ascPochhammer ℂ r).eval b₁‖ * ‖(ascPochhammer ℂ p.1).eval (b₁ + r)‖ /
          (r.factorial : ℝ) * ‖z‖ ^ r ≤
        (ascPochhammer ℝ p.1).eval ‖b₁‖ *
          ((ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) := by
      calc
        _ ≤ ((ascPochhammer ℝ p.1).eval ‖b₁‖ *
            (ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ))) / (r.factorial : ℝ) * ‖z‖ ^ r := by
          gcongr
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hM_col : ∀ p : ℕ × ℕ, Summable (fun r : ℕ ↦ M r p) := fun p ↦ by
    have hw : 0 ≤ ‖b₁‖ + (p.1 : ℕ) := by positivity
    have hs := (hasSum_real_ascPochhammer_div_factorial_mul_pow hw (norm_nonneg z) hz).summable
    exact ((hs.mul_left _).mul_right _).congr fun r ↦ by dsimp only [M]
  have hM_outer : Summable (fun p : ℕ × ℕ ↦ ∑' r : ℕ, M r p) := by
    have hbase := summable_norm_discreteAppellF2₁Term a (‖b₁‖ : ℂ) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
      hxy_real
    refine (hbase.mul_left ((1 - ‖z‖) ^ (-‖b₁‖))).congr fun p ↦ ?_
    have hw : 0 ≤ ‖b₁‖ + (p.1 : ℕ) := by positivity
    have hs := hasSum_real_ascPochhammer_div_factorial_mul_pow hw (norm_nonneg z) hz
    have htsum : (∑' r : ℕ, M r p) =
        (ascPochhammer ℝ p.1).eval ‖b₁‖ * (1 - ‖z‖) ^ (-(‖b₁‖ + (p.1 : ℕ))) * C p := by
      rw [show (fun r : ℕ ↦ M r p) = fun r : ℕ ↦
          ((ascPochhammer ℝ p.1).eval ‖b₁‖ * C p) *
            ((ascPochhammer ℝ r).eval (‖b₁‖ + (p.1 : ℕ)) / (r.factorial : ℝ) * ‖z‖ ^ r) by
        ext r; dsimp [M]; ring]
      rw [tsum_mul_left, hs.tsum_eq]; ring
    rw [htsum, discreteAppellF2₁Term_def]
    have hpow_real : (1 - ‖z‖) ^ (-(‖b₁‖ + (p.1 : ℕ))) =
        (1 - ‖z‖) ^ (-‖b₁‖) * ((1 - ‖z‖) ^ p.1)⁻¹ := by
      rw [show -(‖b₁‖ + (p.1 : ℕ)) = (-‖b₁‖) + (-((p.1 : ℕ) : ℝ)) by ring,
        Real.rpow_add h1z_pos, Real.rpow_neg h1z_pos.le ((p.1 : ℕ) : ℝ), Real.rpow_natCast]
    rw [hpow_real, ← norm_ascPochhammer_ofReal_nonneg (norm_nonneg b₁) p.1]
    dsimp [C]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le]
    ring
  have houter : HasSum (fun p : ℕ × ℕ ↦ ∑' r : ℕ, F r p)
      ((1 - z) ^ (-b₁) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y) := by
    rw [discreteAppellF2₁_def]
    have hsumm := (summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂
      hxy_quot).hasSum.mul_left ((1 - z) ^ (-b₁))
    refine hsumm.congr_fun fun p ↦ ?_
    let rest : ℂ :=
      ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.2).eval b₂ *
          ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
    have hF_eq : ∀ r : ℕ, F r p =
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ p.1).eval (b₁ + r) * rest) := fun r ↦ by
      simp only [F, discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
    simp_rw [hF_eq]
    rw [(hasSum_pochhammer_shift_mul b₁ p.1 rest hz).tsum_eq]
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]
    linear_combination
      (ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
        (ascPochhammer ℂ p.2).eval b₂ *
        ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂)) *
        ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
          (p.1.factorial : ℂ) * (p.2.factorial : ℂ))⁻¹ * y ^ p.2 *
        cpow_neg_add_one_mul_pow b₁ x hz p.1
  refine (hasSum_double_swap hM0 hMF hM_col hM_outer houter).congr_fun fun r ↦ ?_
  simp only [F, discreteAppellF2₁_def, tsum_mul_left]

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` on
`‖z‖ < 1`, `‖x‖ + ‖y‖ / (1 - ‖z‖) < 1` under `ht₁, ht₂`. -/
theorem hasSum_discreteAppellF2₁_shift_b₂_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hz : ‖z‖ < 1) (hxy : ‖x‖ + ‖y‖ / (1 - ‖z‖) < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y)
      ((1 - z) ^ (-b₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm' a b₁ (_ : ℂ)]
  exact hasSum_discreteAppellF2₁_shift_b₁_of_summable a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ ht₂ ht₁ hz
    (by linarith)


/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` (`1 ≤ k₂`) inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_a_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂
          (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_a_of_neg_nat_b₁_nat_t₂
    a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂ x y z hz).tsum_eq

/-- Mixed infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with `a + r` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_a_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂
          (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_a_of_nat_t₁_neg_nat_b₂
    a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ hk₁ x y z hz).tsum_eq

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
on `a = -(L : ℂ)` inside `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₂_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (-(L : ℂ)) b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-b₂) *
        discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_b₂_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y z hz).tsum_eq

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` on
`‖z‖ < 1`, `‖x‖ / (1 - ‖z‖) + ‖y‖ < 1` under `ht₁, ht₂`. -/
theorem tsum_discreteAppellF2₁_shift_b₁_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hz : ‖z‖ < 1) (hxy : ‖x‖ / (1 - ‖z‖) + ‖y‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-b₁) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₁_shift_b₁_of_summable
    a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hz hxy).tsum_eq

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` on
`‖z‖ < 1`, `‖x‖ + ‖y‖ / (1 - ‖z‖) < 1` under `ht₁, ht₂`. -/
theorem tsum_discreteAppellF2₁_shift_b₂_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y z : ℂ} (hz : ‖z‖ < 1) (hxy : ‖x‖ + ‖y‖ / (1 - ‖z‖) < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ t₁ t₂ k₁ k₂ x y) =
      (1 - z) ^ (-b₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_b₂_of_summable
    a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hz hxy).tsum_eq

end Papers.arxiv_2401_06501

end

