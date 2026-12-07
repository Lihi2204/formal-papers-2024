module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.DiscreteMomentsGeneral

/-!
# Krawtchouk and Dual Hahn Systems: Exact Krylov Moments and Lanczos Stopping

Formalizes Section 5.1 (`\label{sec:KrdHn}`, `main.tex:906-956`) and the Krawtchouk introductory
data (`main.tex:529-545`) of Ryu Sasaki, *Towards verifications of Krylov complexity*
(`arXiv:2403.06391v2`), under standard Lean axioms.

## Main declarations

- `krawtchoukB`, `krawtchoukD`, `krawtchoukA`, `krawtchoukC`, `krawtchoukP`: Krawtchouk rates,
  three-term coefficients, and terminating hypergeometric polynomials (`main.tex:529-545`,
  `\eqref{Kmu2}`).
- `krawtchouk_weightOfBD`, `krawtchouk_eigenbasis_norm`, `krawtchoukP_symm`,
  `krawtchoukP_threeTerm`, `krawtchoukP_diffEq`: birth-death weight, eigenbasis norms `d_n^2`,
  self-duality, three-term recurrence, and difference equation.
- `krylovMoment_krawtchouk`, `krawtchouk_erratum_five_fifteen`: exact Krawtchouk moments
  `\mu_{2m} = 2p(1-p)(N+2)/(2N+1)`, `O_2` stopping (`\eqref{mu2KdH}`, `\eqref{b30}`), and Case-1
  discrepancy against `\eqref{Kmu2}`.
- `dualHahnB`, `dualHahnD`, `dualHahnEta`, `dualHahnA`, `dualHahnC`, `dualHahnP`,
  `dualHahnMu2`, `dualHahnPaperMu2`: Dual Hahn system data and hypergeometric eigenfunctions
  (`\eqref{dH1}`).
- `dualHahnP_eval_eta`, `dualHahnP_diffEq`, `dualHahnP_threeTerm`, `krylovMoment_dualHahn`,
  `dualHahn_erratum_five_sixteen`: `₃F₂(1)` evaluation, bidiagonal difference-equation proof,
  three-term recurrence, exact moments with `O_2` stopping, and Case-1 erratum witnesses for
  `\eqref{dH1}`.

## Source correspondence

- `main.tex:529-545` (Krawtchouk introductory data).
- `main.tex` `\label{sec:KrdHn}` (`main.tex:906-956`), equations `\eqref{mu2KdH}`, `\eqref{b30}`,
  `\eqref{Kmu2}`, and `\eqref{dH1}` (`arXiv:2403.06391v2`).

## Formalization Notes

- Equation `\eqref{Kmu2}` (`main.tex:939`) states `\mu_2 = 2p(1-p)` for Krawtchouk, omitting the
  factor `(N + 2) / (2N + 1)`: for every `N ≥ 2` and `0 < p < 1`,
  `\mu_{2m} = 2p(1-p)(N + 2)/(2N + 1) ≠ 2p(1-p)` (e.g., `2/5 ≠ 1/2` at `N = 2, p = 1/2`).
- Equation `\eqref{dH1}` (`main.tex:954`) divides by `2 ∑_{x=0}^N η(x)` instead of
  `‖η‖^2 = ∑_{x=0}^N η(x)^2`: at `N = 1, a = 1, b = 2`, true `\mu_2 = 4/9 ≠ 2/3`; at
  `N = 2, a = 1, b = 1`, true `\mu_2 = 2/5 ≠ 1`.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section PrivateHelpers

private lemma ascPochhammer_eval_eq_prod_range (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ k).eval a = ∏ j ∈ range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_succ_eval_left (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
  rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range, prod_range_succ']
  simp only [Nat.cast_zero, add_zero]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  push_cast; ring

private lemma ascPochhammer_eval_neg_sub_sub_self (n k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (-(n : ℝ) - 1) -
        (ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) =
      -((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval (-(n : ℝ)) := by
  rw [ascPochhammer_succ_eval_left k (-(n : ℝ) - 1),
    show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring, ascPochhammer_succ_eval k (-(n : ℝ))]
  push_cast; ring

private lemma ascPochhammer_eval_neg_pred_sub_self {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (-((n - 1 : ℕ) : ℝ)) -
        (ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval (-(n : ℝ) + 1) := by
  have hcast : (-((n - 1 : ℕ) : ℝ)) = -(n : ℝ) + 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hcast, ascPochhammer_succ_eval k (-(n : ℝ) + 1),
    ascPochhammer_succ_eval_left k (-(n : ℝ))]
  push_cast; ring

private lemma mul_ascPochhammer_eval_neg_add_one (n k : ℕ) :
    (n : ℝ) * (ascPochhammer ℝ k).eval (-(n : ℝ) + 1) =
      -(ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) := by
  rw [ascPochhammer_succ_eval_left k (-(n : ℝ))]; ring

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  rw [ascPochhammer_eval_eq_prod_range]
  exact prod_pos fun j _ ↦ by positivity

private lemma ascPochhammer_eval_neg_nat_ne_zero {N k : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval (-(N : ℝ)) ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_range, prod_ne_zero_iff]
  intro j hj
  have hj_lt : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le (mem_range.mp hj) hk)
  linarith

private lemma sum_range_nat_pow_one (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_nat_pow_two (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) ^ 2 = ((M : ℝ) - 1) * (M : ℝ) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_nat_pow_three (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) ^ 3 = ((M : ℝ) * ((M : ℝ) - 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_nat_pow_four (M : ℕ) :
    ∑ k ∈ range M, (k : ℝ) ^ 4 =
      ((M : ℝ) - 1) * (M : ℝ) * (2 * (M : ℝ) - 1) *
        (3 * (M : ℝ) ^ 2 - 3 * (M : ℝ) - 1) / 30 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

end PrivateHelpers

section Krawtchouk

/-- Krawtchouk birth rate `B(x) = p (N - x)` (`main.tex:531`, `\eqref{Kmu2}`). -/
def krawtchoukB (N : ℕ) (p : ℝ) (x : ℕ) : ℝ := p * ((N : ℝ) - x)

/-- Definitional expansion of `krawtchoukB`. -/
lemma krawtchoukB_def (N : ℕ) (p : ℝ) (x : ℕ) :
    krawtchoukB N p x = p * ((N : ℝ) - x) := by rfl

/-- Krawtchouk death rate `D(x) = (1 - p) x` (`main.tex:532`, `\eqref{Kmu2}`). -/
def krawtchoukD (p : ℝ) (x : ℕ) : ℝ := (1 - p) * x

/-- Definitional expansion of `krawtchoukD`. -/
lemma krawtchoukD_def (p : ℝ) (x : ℕ) : krawtchoukD p x = (1 - p) * x := by rfl

/-- Krawtchouk forward three-term coefficient `A_n = -p (N - n)` (`main.tex:543`,
`\eqref{Kmu2}`). -/
def krawtchoukA (N : ℕ) (p : ℝ) (n : ℕ) : ℝ := -p * ((N : ℝ) - n)

/-- Definitional expansion of `krawtchoukA`. -/
lemma krawtchoukA_def (N : ℕ) (p : ℝ) (n : ℕ) :
    krawtchoukA N p n = -p * ((N : ℝ) - n) := by rfl

/-- Krawtchouk backward three-term coefficient `C_n = -(1 - p) n` (`main.tex:544`,
`\eqref{Kmu2}`). -/
def krawtchoukC (p : ℝ) (n : ℕ) : ℝ := -(1 - p) * n

/-- Definitional expansion of `krawtchoukC`. -/
lemma krawtchoukC_def (p : ℝ) (n : ℕ) : krawtchoukC p n = -(1 - p) * n := by rfl

/-- Krawtchouk polynomial `P_n(y) = ₂F₁(-n, -y; -N | p⁻¹)` (`main.tex:534-536`). -/
def krawtchoukP (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Hypergeometric.terminatingGeneralized n ![-(n : ℝ), -y] ![-(N : ℝ)] p⁻¹

/-- Definitional expansion of `krawtchoukP`. -/
lemma krawtchoukP_def (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) :
    krawtchoukP N p n y =
      Hypergeometric.terminatingGeneralized n ![-(n : ℝ), -y] ![-(N : ℝ)] p⁻¹ := by rfl

/-- The Krawtchouk rates satisfy the birth-death positivity and boundary conditions
(`\eqref{bdcon}`). -/
lemma krawtchouk_isBirthDeathRates (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsBirthDeathRates N (krawtchoukB N p) (krawtchoukD p) := by
  rw [isBirthDeathRates_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [krawtchoukB_def]
    exact mul_pos hp0 (sub_pos.mpr (Nat.cast_lt.mpr hx))
  · intro x hx1 _
    rw [krawtchoukD_def]
    exact mul_pos (sub_pos.mpr hp1) (Nat.cast_pos.mpr hx1)
  · simp [krawtchoukD_def]
  · simp [krawtchoukB_def]

/-- Exact binomial stationary weight `\phi_0^2(x) = C(N, x) (p / (1 - p))^x` for `x ≤ N`
(`main.tex:538-539`). -/
lemma krawtchouk_weightOfBD {N : ℕ} {p : ℝ} (hp1 : p < 1) {x : ℕ} (hx : x ≤ N) :
    weightOfBD (krawtchoukB N p) (krawtchoukD p) x =
      (N.choose x : ℝ) * (p / (1 - p)) ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
      rw [weightOfBD_succ, ih (by omega), krawtchoukB_def, krawtchoukD_def]
      have hxN : x < N := by omega
      have hch_nat : (x + 1) * N.choose (x + 1) = (N - x) * N.choose x := by
        simpa [mul_comm] using Nat.choose_succ_right_eq N x
      have hch : ((x + 1 : ℕ) : ℝ) * (N.choose (x + 1) : ℝ) =
          ((N : ℝ) - x) * (N.choose x : ℝ) := by
        have h1 : (((x + 1) * N.choose (x + 1) : ℕ) : ℝ) = (((N - x) * N.choose x : ℕ) : ℝ) :=
          congrArg Nat.cast hch_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hxN)] at h1
        exact h1
      have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
      have hx1 : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [pow_succ']
      field_simp [h1p, hx1]
      linear_combination (p * (p / (1 - p)) ^ x) * hch.symm

/-- Uniform normalization `krawtchoukP N p n 0 = 1` (`\eqref{unicon}`). -/
lemma krawtchoukP_eval_zero (N : ℕ) (p : ℝ) (n : ℕ) : krawtchoukP N p n 0 = 1 := by
  rw [krawtchoukP_def, Hypergeometric.terminatingGeneralized_def, sum_eq_single 0]
  · simp
  · intro k _ hk0
    exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt
      (i₀ := 1) (m := 0) ![-(N : ℝ)] p⁻¹ (by simp) (Nat.pos_of_ne_zero hk0)
  · simp

/-- Identification of `krawtchoukP` with `ordinaryHypergeometric` (`₂F₁`, `main.tex:534-536`). -/
lemma krawtchoukP_eq_ordinaryHypergeometric (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) :
    krawtchoukP N p n y = ordinaryHypergeometric (-(n : ℝ)) (-y) (-(N : ℝ)) p⁻¹ := by
  rw [krawtchoukP_def,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![-(N : ℝ)] p⁻¹ (by simp),
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Self-duality of Krawtchouk polynomials on integer nodes:
`krawtchoukP N p n x = krawtchoukP N p x n`. -/
theorem krawtchoukP_symm (N : ℕ) (p : ℝ) (n x : ℕ) :
    krawtchoukP N p n (x : ℝ) = krawtchoukP N p x (n : ℝ) := by
  have hswap : (![-(x : ℝ), -(n : ℝ)] : Fin 2 → ℝ) =
      ![-(n : ℝ), -(x : ℝ)] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rcases le_total n x with hnx | hxn
  · rw [krawtchoukP_def, krawtchoukP_def,
      Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 0) _ _ (by simp) hnx,
      Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hswap, Hypergeometric.generalizedCoeff_comp_perm_upper]
  · rw [krawtchoukP_def, krawtchoukP_def,
      Hypergeometric.terminatingGeneralized_def,
      Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 0) _ _ (by simp) hxn]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hswap, Hypergeometric.generalizedCoeff_comp_perm_upper]

private lemma krawtchouk_coeff_expand (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![-(n : ℝ), -y] ![-(N : ℝ)] p⁻¹ k =
      ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (p⁻¹) ^ k /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
        (ascPochhammer ℝ k).eval (-y) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Three-term recurrence for Krawtchouk polynomials on `{0, …, N}` (`\eqref{3term}`,
`\eqref{Kmu2}`). -/
theorem krawtchoukP_threeTerm {N : ℕ} {p : ℝ} (hp0 : 0 < p) {n x : ℕ}
    (hn : n ≤ N) (hx : x ≤ N) :
    (x : ℝ) * krawtchoukP N p n x =
      krawtchoukA N p n * (krawtchoukP N p (n + 1) x - krawtchoukP N p n x) +
        krawtchoukC p n * (krawtchoukP N p (n - 1) x - krawtchoukP N p n x) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hn0 : n = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hn0; subst hx0
    simp [krawtchoukA_def, krawtchoukC_def]
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  by_cases hn0 : n = 0
  · subst hn0
    have hP0 : krawtchoukP N p 0 x = 1 := by
      rw [krawtchoukP_def, Hypergeometric.terminatingGeneralized_zero]
    have hP1 : krawtchoukP N p 1 x = 1 - (x : ℝ) / (p * N) := by
      rw [krawtchoukP_def, Hypergeometric.terminatingGeneralized_def, sum_range_succ,
        sum_range_one, Hypergeometric.generalizedCoeff_zero, krawtchouk_coeff_expand]
      simp only [ascPochhammer_one, eval_X, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hp_ne, hN_ne]
      ring
    rw [hP0, hP1, krawtchoukA_def, krawtchoukC_def]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul, add_zero]
    field_simp [hp_ne, hN_ne]
    ring
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let d : ℕ → ℕ → ℝ := fun r k ↦
    (ascPochhammer ℝ k).eval (-(r : ℝ)) * (p⁻¹) ^ k /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)))
  have hP_eq : ∀ r ≤ N, krawtchoukP N p r x =
      ∑ k ∈ range (N + 1), d r k * (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
    intro r hr
    rw [krawtchoukP_def,
      Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 0) _ _ (by simp) hr]
    exact sum_congr rfl fun k _ ↦ krawtchouk_coeff_expand N p r x k
  have hLHS : (x : ℝ) * krawtchoukP N p n x =
      ∑ k ∈ range (N + 1),
        ((k : ℝ) * d n k - (if k = 0 then 0 else d n (k - 1))) *
          (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
    rw [hP_eq n hn, mul_sum]
    have hterm : ∀ k ∈ range (N + 1),
        (x : ℝ) * (d n k * (ascPochhammer ℝ k).eval (-(x : ℝ))) =
          (k : ℝ) * d n k * (ascPochhammer ℝ k).eval (-(x : ℝ)) -
            d n k * (ascPochhammer ℝ (k + 1)).eval (-(x : ℝ)) := fun k _ ↦ by
      rw [ascPochhammer_succ_eval k (-(x : ℝ))]; ring
    rw [sum_congr rfl hterm, sum_sub_distrib]
    have hkill : (ascPochhammer ℝ (N + 1)).eval (-(x : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt (by omega : x < N + 1)
    have hshift_sum :
        ∑ k ∈ range (N + 1), d n k * (ascPochhammer ℝ (k + 1)).eval (-(x : ℝ)) =
          ∑ k ∈ range (N + 1),
            (if k = 0 then 0 else d n (k - 1)) * (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
      rw [sum_range_succ, hkill, mul_zero, add_zero, sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun k _ ↦ by simp
    rw [hshift_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hA_term : krawtchoukA N p n * (krawtchoukP N p (n + 1) x - krawtchoukP N p n x) =
      ∑ k ∈ range (N + 1),
        (if k = 0 then 0 else
          p * ((N : ℝ) - n) * (k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-(n : ℝ)) *
            (p⁻¹) ^ k / ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
          (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
    by_cases hnN : n = N
    · subst hnN
      simp [krawtchoukA_def]
    · have hn_lt : n < N := lt_of_le_of_ne hn hnN
      rw [hP_eq (n + 1) (by omega), hP_eq n hn, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | m
      · simp [d]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hdiff_poch := ascPochhammer_eval_neg_sub_sub_self n m
        have hcast : -((n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 := by push_cast; ring
        dsimp only [d]
        rw [krawtchoukA_def, hcast, ← sub_mul, ← sub_div, ← sub_mul, hdiff_poch]
        ring
  have hC_term : krawtchoukC p n * (krawtchoukP N p (n - 1) x - krawtchoukP N p n x) =
      ∑ k ∈ range (N + 1),
        (if k = 0 then 0 else
          (1 - p) * (k : ℝ) * (ascPochhammer ℝ k).eval (-(n : ℝ)) * (p⁻¹) ^ k /
            ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
          (ascPochhammer ℝ k).eval (-(x : ℝ)) := by
    rw [hP_eq (n - 1) (by omega), hP_eq n hn, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | m
    · simp [d]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hdiff_poch := ascPochhammer_eval_neg_pred_sub_self hn1 m
      have hmul_poch := mul_ascPochhammer_eval_neg_add_one n m
      dsimp only [d]
      rw [krawtchoukC_def, ← sub_mul, ← sub_div, ← sub_mul, hdiff_poch]
      have hmul_lhs : -(1 - p) * (n : ℝ) *
          ((((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) + 1) * (p⁻¹) ^ (m + 1)) /
            (((m + 1).factorial : ℝ) * (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ))) *
            (ascPochhammer ℝ (m + 1)).eval (-(x : ℝ))) =
          (1 - p) * ((m + 1 : ℕ) : ℝ) *
            (-((n : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) + 1))) * (p⁻¹) ^ (m + 1) /
            (((m + 1).factorial : ℝ) * (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ))) *
            (ascPochhammer ℝ (m + 1)).eval (-(x : ℝ)) := by ring
      rw [hmul_lhs, hmul_poch]
      ring
  rw [hLHS, hA_term, hC_term, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rcases k with _ | m
  · simp [d]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp only [d]
    have hmN_ne : (ascPochhammer ℝ m).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero (by omega)
    have hm1N_ne : (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero hkN
    have hm_fac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1_fac : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_eq : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hN_step := ascPochhammer_succ_eval m (-(N : ℝ))
    have hn_step := ascPochhammer_succ_eval m (-(n : ℝ))
    rw [pow_succ']
    field_simp [hp_ne, hmN_ne, hm1N_ne, hm_fac, hm1_fac]
    rw [hfac_eq, hN_step, hn_step]
    push_cast; ring

/-- Difference-operator eigenvalue equation for Krawtchouk polynomials on `{0, …, N}`
(`\eqref{ndef1}`, `\eqref{Kmu2}`). -/
theorem krawtchoukP_diffEq {N : ℕ} {p : ℝ} (hp0 : 0 < p) {n x : ℕ}
    (hn : n ≤ N) (hx : x ≤ N) :
    krawtchoukB N p x *
        (krawtchoukP N p n (x : ℝ) - krawtchoukP N p n ((x + 1 : ℕ) : ℝ)) +
      krawtchoukD p x *
        (krawtchoukP N p n (x : ℝ) - krawtchoukP N p n ((x - 1 : ℕ) : ℝ)) =
      (n : ℝ) * krawtchoukP N p n (x : ℝ) := by
  have h3 := krawtchoukP_threeTerm hp0 hx hn
  rw [krawtchoukP_symm N p x n, krawtchoukP_symm N p (x + 1) n,
    krawtchoukP_symm N p (x - 1) n] at h3
  have hB : krawtchoukB N p x *
      (krawtchoukP N p n (x : ℝ) - krawtchoukP N p n ((x + 1 : ℕ) : ℝ)) =
      krawtchoukA N p x * (krawtchoukP N p n ((x + 1 : ℕ) : ℝ) - krawtchoukP N p n (x : ℝ)) := by
    rw [krawtchoukB_def, krawtchoukA_def]; ring
  have hD : krawtchoukD p x *
      (krawtchoukP N p n (x : ℝ) - krawtchoukP N p n ((x - 1 : ℕ) : ℝ)) =
      krawtchoukC p x * (krawtchoukP N p n ((x - 1 : ℕ) : ℝ) - krawtchoukP N p n (x : ℝ)) := by
    rw [krawtchoukD_def, krawtchoukC_def]; ring
  rw [hB, hD, ← h3]

/-- Closed-form sum of squares `∑_{x=0}^N x^2 = N (N + 1) (2 N + 1) / 6`. -/
private lemma sum_sq_range_succ (N : ℕ) :
    ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
  rw [sum_range_nat_pow_two]; push_cast; ring

/-- Closed-form Krawtchouk numerator sum
`∑_{n=0}^{N-1} p (N - n) (1 - p) (n + 1) = p (1 - p) N (N + 1) (N + 2) / 6`. -/
theorem sum_krawtchouk_AC (N : ℕ) (p : ℝ) :
    ∑ n ∈ range N, p * ((N : ℝ) - n) * ((1 - p) * (n + 1)) =
      p * (1 - p) * (N : ℝ) * (N + 1) * (N + 2) / 6 := by
  have hterm : ∀ n ∈ range N, p * ((N : ℝ) - n) * ((1 - p) * (n + 1)) =
      p * (1 - p) * ((N : ℝ) + ((N : ℝ) - 1) * n - n ^ 2) := fun n _ ↦ by ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, sum_range_nat_pow_one, sum_range_nat_pow_two]
  ring

/-- Exact eigenbasis normalization `d_n^2 = C(N, n) (p / (1 - p))^n (1 - p)^N` and orthogonality
(`\eqref{ndef2}`, `main.tex:538-541`) for the Krawtchouk system. -/
theorem krawtchouk_eigenbasis_norm {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let B := krawtchoukB N p
    let D := krawtchoukD p
    let w := weightOfBD B D
    let H := birthDeathHam N B D
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      (∀ (x n : Fin (N + 1)),
        U x n = ((Real.sqrt (w x.val) * krawtchoukP N p n.val x.val * d n.val : ℝ) : ℂ)) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (n.val : ℂ)) ∧
      (∀ n, n ≤ N →
        d n ^ 2 = (N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N) ∧
      (∀ m n, m ≤ N → n ≤ N →
        ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p n x =
          if m = n then (d n ^ 2)⁻¹ else 0) := by
  intro B D w H
  have hBD : IsBirthDeathRates N B D := krawtchouk_isBirthDeathRates N hp0 hp1
  have hw_pos : ∀ x, x ≤ N → 0 < w x := weightOfBD_pos hBD
  have hw_step : ∀ x, x < N → D (x + 1) * w (x + 1) = B x * w x :=
    fun _ hx ↦ weightOfBD_step hBD hx
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → (m : ℝ) ≠ (n : ℝ) :=
    fun _ _ _ _ hmn ↦ Nat.cast_injective.ne hmn
  have hf0 : ∀ n, n ≤ N → krawtchoukP N p n (0 : ℕ) ≠ 0 := fun n _ ↦ by
    simp only [Nat.cast_zero]; rw [krawtchoukP_eval_zero]; exact one_ne_zero
  obtain ⟨U, d, hd_pos, hU_apply, hU_left, hU_right, hHU, _⟩ :=
    orthonormal_eigenbasis_of_diffOp hBD hw_pos hw_step hE_inj hf0
      (fun n x hn hx ↦ krawtchoukP_diffEq hp0 hn hx)
  have hHU_spec : H = spectralOp U (fun n ↦ (n.val : ℂ)) :=
    hHU.trans (spectralOp_def U (fun n ↦ (n.val : ℂ))).symm
  have hsum_w : ∑ x ∈ range (N + 1), w x = ((1 - p)⁻¹) ^ N := by
    have hbin : (p / (1 - p) + 1) ^ N =
        ∑ x ∈ range (N + 1), (N.choose x : ℝ) * (p / (1 - p)) ^ x := by
      rw [add_pow]
      exact sum_congr rfl fun x _ ↦ by rw [one_pow, mul_one, mul_comm]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
    have hsum_eq : ∑ x ∈ range (N + 1), w x =
        ∑ x ∈ range (N + 1), (N.choose x : ℝ) * (p / (1 - p)) ^ x :=
      sum_congr rfl fun x hx ↦ krawtchouk_weightOfBD hp1 (Nat.lt_succ_iff.mp (mem_range.mp hx))
    rw [hsum_eq, ← hbin]
    congr 1
    calc p / (1 - p) + 1 = (p + (1 - p)) / (1 - p) := by rw [div_add_one h1p]
      _ = (1 - p)⁻¹ := by rw [add_sub_cancel, one_div]
  have horth_sum : ∀ m n, m ≤ N → n ≤ N →
      ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p n x =
        if m = n then (d n ^ 2)⁻¹ else 0 := by
    intro m n hm hn
    let mf : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    let nf : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hreal_entry : (Uᴴ * U) mf nf = ((d m * d n *
        ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p n x : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ x : Fin (N + 1),
          Uᴴ mf x * U x nf =
            ((d m * d n * (w x.val * krawtchoukP N p m x.val * krawtchoukP N p n x.val) : ℝ) :
              ℂ) := by
        intro x
        rw [Matrix.conjTranspose_apply, hU_apply x mf, hU_apply x nf, Complex.star_def,
          Complex.conj_ofReal]
        norm_cast
        have hwx : 0 ≤ w x.val := le_of_lt (hw_pos x.val (Nat.lt_succ_iff.mp x.isLt))
        calc (Real.sqrt (w x.val) * krawtchoukP N p m x.val * d m) *
              (Real.sqrt (w x.val) * krawtchoukP N p n x.val * d n)
            = d m * d n * ((Real.sqrt (w x.val) * Real.sqrt (w x.val)) *
                krawtchoukP N p m x.val * krawtchoukP N p n x.val) := by ring
          _ = d m * d n * (w x.val * krawtchoukP N p m x.val * krawtchoukP N p n x.val) := by
                rw [Real.mul_self_sqrt hwx]
      simp_rw [hterm, ← Complex.ofReal_sum,
        Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
          d m * d n * (w x * krawtchoukP N p m x * krawtchoukP N p n x)) (N + 1),
        ← mul_sum]
    have hmat' : (Uᴴ * U) mf nf = if mf = nf then (1 : ℂ) else 0 := by
      rw [hU_left, Matrix.one_apply]
    rw [hreal_entry] at hmat'
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmat' ⊢
      have hd_ne : d m ≠ 0 := ne_of_gt (hd_pos m hm)
      have hreal : d m * d m *
          ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p m x = 1 := by
        exact_mod_cast hmat'
      have hsq : d m ^ 2 *
          ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p m x = 1 := by
        linear_combination hreal
      calc ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p m x
          = (d m ^ 2)⁻¹ * (d m ^ 2 *
              ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p m x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hd_ne), one_mul]
        _ = (d m ^ 2)⁻¹ := by rw [hsq, mul_one]
    · have hne : mf ≠ nf := fun h ↦ hmn (congr_arg Fin.val h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hmat'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
      have hreal : d m * d n *
          ∑ x ∈ range (N + 1), w x * krawtchoukP N p m x * krawtchoukP N p n x = 0 := by
        exact_mod_cast hmat'
      exact (mul_eq_zero.mp hreal).resolve_left
        (mul_ne_zero (ne_of_gt (hd_pos m hm)) (ne_of_gt (hd_pos n hn)))
  have hd0_sq : d 0 ^ 2 = (1 - p) ^ N := by
    have h00 := horth_sum 0 0 (Nat.zero_le N) (Nat.zero_le N)
    simp only [↓reduceIte] at h00
    have hP0 : ∀ x, krawtchoukP N p 0 x = 1 := fun x ↦ by
      rw [krawtchoukP_def, Hypergeometric.terminatingGeneralized_zero]
    have hsum0 : ∑ x ∈ range (N + 1), w x * krawtchoukP N p 0 x * krawtchoukP N p 0 x =
        ((1 - p)⁻¹) ^ N := by
      simp_rw [hP0, mul_one]; exact hsum_w
    rw [hsum0] at h00
    exact inv_injective (h00.symm.trans (inv_pow (1 - p) N))
  have helem := three_term_matrix_elements (ap := fun _ ↦ 1) (am := fun _ ↦ -1)
    hU_apply hU_left hU_right hHU_spec hd_pos
    (fun n hn x hx ↦ krawtchoukP_threeTerm hp0 hn hx)
    (by simp [krawtchoukC_def]) (by simp [krawtchoukA_def])
    (fun n _ ↦ by push_cast; ring)
    (fun n hn1 _ ↦ by rw [Nat.cast_sub hn1]; push_cast; ring)
  have hd_sq : ∀ n, n ≤ N →
      d n ^ 2 = (N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N := by
    intro n hn
    induction n with
    | zero => simpa using hd0_sq
    | succ n ih =>
        have hnlt : n < N := by omega
        obtain ⟨hA_el, hC_el, hsym_el, _⟩ := helem.2.2.1 n hnlt
        have hratio : krawtchoukA N p n * (d n / d (n + 1)) =
            krawtchoukC p (n + 1) * (d (n + 1) / d n) := by
          have hC : ((krawtchoukA N p n * (d n / d (n + 1)) : ℝ) : ℂ) =
              ((krawtchoukC p (n + 1) * (d (n + 1) / d n) : ℝ) : ℂ) :=
            hA_el.symm.trans (hsym_el.symm.trans hC_el)
          exact_mod_cast hC
        have hd_n : d n ≠ 0 := ne_of_gt (hd_pos n (le_of_lt hnlt))
        have hd_n1 : d (n + 1) ≠ 0 := ne_of_gt (hd_pos (n + 1) hn)
        have hC_ne : krawtchoukC p (n + 1) ≠ 0 := by
          rw [krawtchoukC_def]
          have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
          have hn1' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          exact mul_ne_zero (neg_ne_zero.mpr h1p) hn1'
        have hratio' : krawtchoukA N p n * d n ^ 2 = krawtchoukC p (n + 1) * d (n + 1) ^ 2 := by
          field_simp [hd_n, hd_n1] at hratio
          rw [hratio, mul_comm]
        have hd_step : d (n + 1) ^ 2 = (krawtchoukA N p n / krawtchoukC p (n + 1)) * d n ^ 2 := by
          rw [div_mul_eq_mul_div, eq_div_iff hC_ne, hratio', mul_comm]
        rw [hd_step, ih (le_of_lt hnlt), krawtchoukA_def, krawtchoukC_def, pow_succ']
        have hch_nat : (n + 1) * N.choose (n + 1) = (N - n) * N.choose n := by
          simpa [mul_comm] using Nat.choose_succ_right_eq N n
        have hch : ((n + 1 : ℕ) : ℝ) * (N.choose (n + 1) : ℝ) =
            ((N : ℝ) - n) * (N.choose n : ℝ) := by
          have h1 : (((n + 1) * N.choose (n + 1) : ℕ) : ℝ) = (((N - n) * N.choose n : ℕ) : ℝ) :=
            congrArg Nat.cast hch_nat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hnlt)] at h1
          exact h1
        have hn1' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hneg : (-p * ((N : ℝ) - n)) / (-(1 - p) * ((n + 1 : ℕ) : ℝ)) =
            (p / (1 - p)) * (((N : ℝ) - n) / ((n + 1 : ℕ) : ℝ)) := by
          rw [neg_mul, neg_mul, neg_div_neg_eq, ← div_mul_div_comm]
        rw [hneg]
        calc (p / (1 - p)) * (((N : ℝ) - n) / ((n + 1 : ℕ) : ℝ)) *
              ((N.choose n : ℝ) * (p / (1 - p)) ^ n * (1 - p) ^ N)
            = (((N : ℝ) - n) * (N.choose n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                ((p / (1 - p)) ^ n * (p / (1 - p))) * (1 - p) ^ N := by ring
          _ = (((n + 1 : ℕ) : ℝ) * (N.choose (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                ((p / (1 - p)) ^ n * (p / (1 - p))) * (1 - p) ^ N := by rw [← hch]
          _ = (N.choose (n + 1) : ℝ) * (p / (1 - p) * (p / (1 - p)) ^ n) * (1 - p) ^ N := by
                rw [mul_div_cancel_left₀ _ hn1']; ring
  exact ⟨U, d, hd_pos, hU_apply, hU_left, hU_right, hHU_spec, hd_sq, horth_sum⟩

/-- Exact Krawtchouk Krylov moments and Lanczos `O_2` stopping (`\eqref{mu2KdH}`, `\eqref{b30}`,
and corrected `\eqref{Kmu2}`): for all `m ≥ 1`,
`\mu_{2m} = 2 p (1 - p) (N + 2) / (2 N + 1)`, `\mu_{2m-1} = 0`, `b_1^2 = \mu_2`,
`b_2^2 = 1 - \mu_2`, `b_1 ≠ 0`, `b_2 ≠ 0`, `b_3 = 0`, and `O_n = 0` for all `n ≥ 3`. -/
theorem krylovMoment_krawtchouk {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let B := krawtchoukB N p
    let D := krawtchoukD p
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ (x.val : ℝ)
    let μ₂ : ℝ := 2 * p * (1 - p) * ((N + 2 : ℝ) / (2 * N + 1))
    liouvillePow H 2 ηMat =
      ηMat * Polynomial.aeval H (1 : ℝ[X]) + liouville H ηMat * Polynomial.aeval H (0 : ℝ[X]) +
        Polynomial.aeval H (C (-p * N) + C (2 * p - 1) * X) ∧
    (∀ m : ℕ, 1 ≤ m →
      krylovMoment H ηMat (2 * m) = μ₂ ∧ krylovMoment H ηMat (2 * m - 1) = 0) ∧
    (0 < μ₂ ∧ μ₂ < 1) ∧
    lanczosB H ηMat 1 ^ 2 = μ₂ ∧
    lanczosB H ηMat 2 ^ 2 = 1 - μ₂ ∧
    lanczosB H ηMat 1 ≠ 0 ∧
    lanczosB H ηMat 2 ≠ 0 ∧
    lanczosB H ηMat 3 = 0 ∧
    (∀ n, 3 ≤ n → lanczosO H ηMat n = 0) := by
  intro B D H ηMat μ₂
  have hBD := krawtchouk_isBirthDeathRates N hp0 hp1
  let Rm1 : ℝ[X] := C (-p * N) + C (2 * p - 1) * X
  have hsys := discrete_system_moments_of_data (B := B) (D := D) (η := fun x : ℕ ↦ (x : ℝ))
    (E := fun n : ℕ ↦ (n : ℝ)) (P := krawtchoukP N p) (A := krawtchoukA N p)
    (C := krawtchoukC p) (ap := fun _ ↦ 1) (am := fun _ ↦ -1) (R0 := 1) (R1 := 0) (Rm1 := Rm1)
    hBD (realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by norm_num))
    (fun _ _ _ _ hmn ↦ Nat.cast_injective.ne hmn)
    (fun n _ ↦ by simp only [Nat.cast_zero]; rw [krawtchoukP_eval_zero]; exact one_ne_zero)
    (fun n x hn hx ↦ krawtchoukP_diffEq hp0 hn hx)
    (fun n hn x hx ↦ krawtchoukP_threeTerm hp0 hn hx)
    (by simp [krawtchoukC_def]) (by simp [krawtchoukA_def])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by push_cast; ring)
    (fun n hn1 _ ↦ by rw [Nat.cast_sub hn1]; push_cast; ring)
    (fun _ _ ↦ rfl)
    (fun n _ ↦ by
      simp only [eval_one, one_mul, Rm1, eval_add, eval_mul, eval_C, eval_X,
        krawtchoukA_def, krawtchoukC_def]
      ring)
  rcases hsys with ⟨_, _, _, _, _, _, _, htwocom, _, hmom⟩
  have hmom_eval : ∀ m : ℕ, 1 ≤ m →
      krylovMoment H ηMat (2 * m) = μ₂ ∧ krylovMoment H ηMat (2 * m - 1) = 0 := by
    intro m hm
    obtain ⟨heven, hodd⟩ := hmom m hm
    have hnum : 2 * ∑ n ∈ range N, krawtchoukA N p n * krawtchoukC p (n + 1) * (1 : ℝ) ^ (2 * m) =
        p * (1 - p) * (N : ℝ) * (N + 1) * (N + 2) / 3 := by
      have hterm : ∀ n ∈ range N, krawtchoukA N p n * krawtchoukC p (n + 1) * (1 : ℝ) ^ (2 * m) =
          p * ((N : ℝ) - n) * ((1 - p) * (n + 1)) := fun n _ ↦ by
        rw [one_pow, mul_one, krawtchoukA_def, krawtchoukC_def]; push_cast; ring
      rw [sum_congr rfl hterm, sum_krawtchouk_AC]
      ring
    have hden : ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 :=
      sum_sq_range_succ N
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2N1_ne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, hodd⟩
    rw [heven, hnum, hden]
    dsimp only [μ₂]
    field_simp [hN_ne, hN1_ne, h2N1_ne]
    ring
  have hμ_pos : 0 < μ₂ := by
    dsimp only [μ₂]
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hμ_lt : μ₂ < 1 := by
    dsimp only [μ₂]
    have h2p : 2 * p * (1 - p) ≤ 1 / 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hrat : (N + 2 : ℝ) / (2 * N + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      linarith
    have hrat_nn : 0 ≤ (N + 2 : ℝ) / (2 * N + 1) := by positivity
    calc 2 * p * (1 - p) * ((N + 2 : ℝ) / (2 * N + 1))
        ≤ (1 / 2) * 1 := mul_le_mul h2p hrat hrat_nn (by norm_num)
      _ < 1 := by norm_num
  have hscale := prop_scale_constant_sharp (birthDeathHam_isHermitian N B D)
    (realDiagOp_isHermitian _) hμ_pos hμ_lt (fun m hm ↦ (hmom_eval m hm).1)
  rcases hscale with ⟨hb1sq, hb2sq, hb1, hb2, hb3⟩
  have hstop := (lanczos_zero_of_stop (H := H) (η := ηMat) (k := 2) hb3).1
  exact ⟨htwocom, hmom_eval, ⟨hμ_pos, hμ_lt⟩, hb1sq, hb2sq, hb1, hb2, hb3,
    fun n hn ↦ (hstop n hn).1⟩

/-- **Case-1 Erratum `(5.15)` (`main.tex:939`)**: for every `N ≥ 2`, `0 < p < 1`, and `m ≥ 1`,
the Krawtchouk moment `\mu_{2m} = 2 p (1 - p) (N + 2) / (2 N + 1)` is strictly smaller than the
printed value `2 p (1 - p)` in `\eqref{Kmu2}`. Explicitly, at `N = 2, p = 1 / 2`,
`\mu_2 = 2 / 5 ≠ 1 / 2`. -/
theorem krawtchouk_erratum_five_fifteen :
    (∀ {N : ℕ}, 2 ≤ N → ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {m : ℕ}, 1 ≤ m →
      krylovMoment (birthDeathHam N (krawtchoukB N p) (krawtchoukD p))
        (realDiagOp fun x : Fin (N + 1) ↦ (x.val : ℝ)) (2 * m) ≠ 2 * p * (1 - p)) ∧
    (krylovMoment (birthDeathHam 2 (krawtchoukB 2 (1 / 2)) (krawtchoukD (1 / 2)))
        (realDiagOp fun x : Fin 3 ↦ (x.val : ℝ)) 2 = 2 / 5 ∧
      (2 : ℝ) / 5 ≠ 2 * (1 / 2 : ℝ) * (1 - 1 / 2)) := by
  refine ⟨?_, ?_⟩
  · intro N hN p hp0 hp1 m hm heq
    have hmom := ((krylovMoment_krawtchouk (N := N) (by omega) hp0 hp1).2.1 m hm).1
    rw [hmom] at heq
    have hp_prod : 2 * p * (1 - p) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hp0))
      (sub_ne_zero.mpr (ne_of_gt hp1))
    have hrat : ((N + 2 : ℝ) / (2 * N + 1)) = 1 := by
      calc ((N + 2 : ℝ) / (2 * N + 1))
          = (2 * p * (1 - p) * ((N + 2 : ℝ) / (2 * N + 1))) / (2 * p * (1 - p)) := by
              field_simp [hp_prod]
        _ = (2 * p * (1 - p)) / (2 * p * (1 - p)) := by rw [heq]
        _ = 1 := div_self hp_prod
    have h2N1 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    have hN_eq : (N : ℝ) + 2 = 2 * N + 1 := (div_eq_one_iff_eq h2N1).mp hrat
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · have hmom := ((krylovMoment_krawtchouk (N := 2) (by omega)
      (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).2.1 1 le_rfl).1
    norm_num at hmom ⊢
    exact hmom

end Krawtchouk

section DualHahn

/-- Dual Hahn birth rate `B(x) = (x+a)(x+a+b-1)(N-x) / ((2x-1+a+b)(2x+a+b))` (`\eqref{dH1}`). -/
def dualHahnB (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ((x : ℝ) + a) * ((x : ℝ) + a + b - 1) * ((N : ℝ) - x) /
    ((2 * (x : ℝ) - 1 + a + b) * (2 * (x : ℝ) + a + b))

/-- Definitional expansion of `dualHahnB`. -/
lemma dualHahnB_def (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualHahnB N a b x = ((x : ℝ) + a) * ((x : ℝ) + a + b - 1) * ((N : ℝ) - x) /
      ((2 * (x : ℝ) - 1 + a + b) * (2 * (x : ℝ) + a + b)) := by rfl

/-- Dual Hahn death rate `D(x) = x(x+b-1)(x+a+b+N-1) / ((2x-2+a+b)(2x-1+a+b))`
(`\eqref{dH1}`). -/
def dualHahnD (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  (x : ℝ) * ((x : ℝ) + b - 1) * ((x : ℝ) + a + b + (N : ℝ) - 1) /
    ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b))

/-- Definitional expansion of `dualHahnD`. -/
lemma dualHahnD_def (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualHahnD N a b x = (x : ℝ) * ((x : ℝ) + b - 1) * ((x : ℝ) + a + b + (N : ℝ) - 1) /
      ((2 * (x : ℝ) - 2 + a + b) * (2 * (x : ℝ) - 1 + a + b)) := by rfl

/-- Dual Hahn sinusoidal coordinate `\eta(x) = x (x + a + b - 1)` (`\eqref{dH1}`). -/
def dualHahnEta (a b : ℝ) (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) + a + b - 1)

/-- Definitional expansion of `dualHahnEta`. -/
lemma dualHahnEta_def (a b : ℝ) (x : ℕ) :
    dualHahnEta a b x = (x : ℝ) * ((x : ℝ) + a + b - 1) := by rfl

/-- Dual Hahn forward three-term coefficient `A_n = -(n + a)(N - n)` (`\eqref{dH1}`). -/
def dualHahnA (N : ℕ) (a : ℝ) (n : ℕ) : ℝ := -((n : ℝ) + a) * ((N : ℝ) - n)

/-- Definitional expansion of `dualHahnA`. -/
lemma dualHahnA_def (N : ℕ) (a : ℝ) (n : ℕ) :
    dualHahnA N a n = -((n : ℝ) + a) * ((N : ℝ) - n) := by rfl

/-- Dual Hahn backward three-term coefficient `C_n = -n (b + N - n)` (`\eqref{dH1}`). -/
def dualHahnC (N : ℕ) (b : ℝ) (n : ℕ) : ℝ := -(n : ℝ) * (b + (N : ℝ) - n)

/-- Definitional expansion of `dualHahnC`. -/
lemma dualHahnC_def (N : ℕ) (b : ℝ) (n : ℕ) :
    dualHahnC N b n = -(n : ℝ) * (b + (N : ℝ) - n) := by rfl

/-- Dual Hahn polynomial `R_n(y; a - 1, b - 1, N)` in the lattice variable `y = η(x)`. -/
def dualHahnP (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
      ∏ j ∈ range k, (y - (j : ℝ) * ((j : ℝ) + a + b - 1))

/-- Definitional expansion of `dualHahnP`. -/
lemma dualHahnP_def (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) :
    dualHahnP N a b n y = ∑ k ∈ range (n + 1),
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
        ∏ j ∈ range k, (y - (j : ℝ) * ((j : ℝ) + a + b - 1)) := by rfl

/-- True Dual Hahn second Krylov moment `\mu_2 = 2 ∑ A_n C_{n+1} / ∑ η(x)^2`. -/
def dualHahnMu2 (N : ℕ) (a b : ℝ) : ℝ :=
  ((N : ℝ) + 2) *
      (2 * (N : ℝ) ^ 2 + 5 * (a + b) * (N : ℝ) - 6 * (N : ℝ) + 10 * a * b - 5 * (a + b) + 4) /
    (6 * (N : ℝ) ^ 3 + 15 * (a + b) * (N : ℝ) ^ 2 - 6 * (N : ℝ) ^ 2 +
      10 * (a + b) ^ 2 * (N : ℝ) - 5 * (a + b) * (N : ℝ) - 4 * (N : ℝ) +
      5 * (a + b) ^ 2 - 10 * (a + b) + 4)

/-- Definitional expansion of `dualHahnMu2`. -/
lemma dualHahnMu2_def (N : ℕ) (a b : ℝ) :
    dualHahnMu2 N a b = ((N : ℝ) + 2) *
        (2 * (N : ℝ) ^ 2 + 5 * (a + b) * (N : ℝ) - 6 * (N : ℝ) + 10 * a * b - 5 * (a + b) + 4) /
      (6 * (N : ℝ) ^ 3 + 15 * (a + b) * (N : ℝ) ^ 2 - 6 * (N : ℝ) ^ 2 +
        10 * (a + b) ^ 2 * (N : ℝ) - 5 * (a + b) * (N : ℝ) - 4 * (N : ℝ) +
        5 * (a + b) ^ 2 - 10 * (a + b) + 4) := by rfl

/-- The formula printed for Dual Hahn `\mu_2` in `\eqref{dH1}` (`main.tex:954`). -/
def dualHahnPaperMu2 (N : ℕ) (a b : ℝ) : ℝ :=
  ((N : ℝ) + 2) / 10 *
    ((4 - 5 * (a + b) + 10 * a * b - 6 * (N : ℝ) + 5 * (a + b) * (N : ℝ) + 2 * (N : ℝ) ^ 2) /
      (2 * (N : ℝ) + 3 * (a + b) - 2))

/-- Definitional expansion of `dualHahnPaperMu2`. -/
lemma dualHahnPaperMu2_def (N : ℕ) (a b : ℝ) :
    dualHahnPaperMu2 N a b = ((N : ℝ) + 2) / 10 *
      ((4 - 5 * (a + b) + 10 * a * b - 6 * (N : ℝ) + 5 * (a + b) * (N : ℝ) +
        2 * (N : ℝ) ^ 2) / (2 * (N : ℝ) + 3 * (a + b) - 2)) := by rfl

/-- The Dual Hahn rates satisfy the birth-death positivity and boundary conditions
(`\eqref{bdcon}`, `\eqref{dH1}`). -/
lemma dualHahn_isBirthDeathRates {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) :
    IsBirthDeathRates N (dualHahnB N a b) (dualHahnD N a b) := by
  rw [isBirthDeathRates_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [dualHahnB_def]
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have hsimp : ((0 : ℕ) + a) * ((0 : ℕ) + a + b - 1) * ((N : ℝ) - (0 : ℕ)) /
          ((2 * ((0 : ℕ) : ℝ) - 1 + a + b) * (2 * ((0 : ℕ) : ℝ) + a + b)) =
          a * (N : ℝ) / (a + b) := by
        simp only [Nat.cast_zero, zero_add, sub_zero, mul_zero, zero_sub]
        have hne1 : -1 + a + b ≠ 0 := by intro h; apply hab; linarith
        have hne2 : a + b ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [hsimp]
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      positivity
    · have hx1 : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hxpos
      have hNx : (0 : ℝ) < (N : ℝ) - x := sub_pos.mpr (Nat.cast_lt.mpr hx)
      have hf1 : 0 < (x : ℝ) + a := by linarith
      have hf2 : 0 < (x : ℝ) + a + b - 1 := by linarith
      have hd1 : 0 < 2 * (x : ℝ) - 1 + a + b := by linarith
      have hd2 : 0 < 2 * (x : ℝ) + a + b := by linarith
      exact div_pos (mul_pos (mul_pos hf1 hf2) hNx) (mul_pos hd1 hd2)
  · intro x hx1 _
    rw [dualHahnD_def]
    have hx_r : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hx1
    have hN_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hf0 : (0 : ℝ) < x := by linarith
    have hf1 : 0 < (x : ℝ) + b - 1 := by linarith
    have hf2 : 0 < (x : ℝ) + a + b + N - 1 := by linarith
    have hd1 : 0 < 2 * (x : ℝ) - 2 + a + b := by linarith
    have hd2 : 0 < 2 * (x : ℝ) - 1 + a + b := by linarith
    exact div_pos (mul_pos (mul_pos hf0 hf1) hf2) (mul_pos hd1 hd2)
  · simp [dualHahnD_def]
  · simp [dualHahnB_def]

/-- Uniform origin normalization `dualHahnP N a b n 0 = 1` (`\eqref{unicon}`). -/
lemma dualHahnP_eval_zero (N : ℕ) (a b : ℝ) (n : ℕ) : dualHahnP N a b n 0 = 1 := by
  rw [dualHahnP_def, sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hzero : ∏ j ∈ range k, ((0 : ℝ) - (j : ℝ) * ((j : ℝ) + a + b - 1)) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp)
    rw [hzero, mul_zero]
  · simp

private lemma dualHahnBasis_eq_pochhammer (a b : ℝ) (k x : ℕ) :
    ∏ j ∈ range k, (dualHahnEta a b x - (j : ℝ) * ((j : ℝ) + a + b - 1)) =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(x : ℝ)) *
        (ascPochhammer ℝ k).eval ((x : ℝ) + a + b - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [prod_range_succ, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ,
        dualHahnEta_def]
      ring

/-- At lattice nodes `y = η(x)`, `dualHahnP N a b n (η x)` equals the terminating `₃F₂(1)`
hypergeometric sum. -/
theorem dualHahnP_eval_eta (N : ℕ) (a b : ℝ) (n x : ℕ) :
    dualHahnP N a b n (dualHahnEta a b x) =
      Hypergeometric.terminatingGeneralized n
        ![-(n : ℝ), -(x : ℝ), (x : ℝ) + a + b - 1] ![a, -(N : ℝ)] 1 := by
  rw [dualHahnP_def, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [dualHahnBasis_eq_pochhammer, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div]
  congr 1
  · linear_combination (ascPochhammer ℝ k).eval (-(n : ℝ)) *
      (ascPochhammer ℝ k).eval (-(x : ℝ)) *
      (ascPochhammer ℝ k).eval ((x : ℝ) + a + b - 1) * hneg
  · ring

private noncomputable def dualHahnGrid (a b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-t) * (ascPochhammer ℝ k).eval (t + a + b - 1)

private lemma dualHahnGrid_add_sub (a b : ℝ) (m : ℕ) (t : ℝ) :
    dualHahnGrid a b (m + 1) t - dualHahnGrid a b (m + 1) (t + 1) =
      (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * (2 * t + a + b) *
        (ascPochhammer ℝ m).eval (-t) * (ascPochhammer ℝ m).eval (t + a + b) := by
  dsimp only [dualHahnGrid]
  have h1 := ascPochhammer_succ_eval m (-t)
  have h2 : (ascPochhammer ℝ (m + 1)).eval (t + a + b - 1) =
      (t + a + b - 1) * (ascPochhammer ℝ m).eval (t + a + b) := by
    rw [ascPochhammer_succ_eval_left m (t + a + b - 1),
      show t + a + b - 1 + 1 = t + a + b by ring]
  have h3 : (ascPochhammer ℝ (m + 1)).eval (-(t + 1)) =
      (-t - 1) * (ascPochhammer ℝ m).eval (-t) := by
    rw [show -(t + 1) = -t - 1 by ring, ascPochhammer_succ_eval_left m (-t - 1),
      show -t - 1 + 1 = -t by ring]
  have h4 : (ascPochhammer ℝ (m + 1)).eval (t + 1 + a + b - 1) =
      (ascPochhammer ℝ m).eval (t + a + b) * (t + a + b + m) := by
    rw [show t + 1 + a + b - 1 = t + a + b by ring, ascPochhammer_succ_eval m (t + a + b)]
  rw [h1, h2, h3, h4]; push_cast; ring

private lemma dualHahnGrid_sub_sub (a b : ℝ) (m : ℕ) (t : ℝ) :
    dualHahnGrid a b (m + 1) t - dualHahnGrid a b (m + 1) (t - 1) =
      (-1 : ℝ) ^ (m + 1) * (-((m + 1 : ℕ) : ℝ)) * (2 * t - 2 + a + b) *
        (ascPochhammer ℝ m).eval (-t + 1) * (ascPochhammer ℝ m).eval (t + a + b - 1) := by
  dsimp only [dualHahnGrid]
  have h1 := ascPochhammer_succ_eval_left m (-t)
  have h2 := ascPochhammer_succ_eval m (t + a + b - 1)
  have h3 : (ascPochhammer ℝ (m + 1)).eval (-(t - 1)) =
      (ascPochhammer ℝ m).eval (-t + 1) * (-t + 1 + m) := by
    rw [show -(t - 1) = -t + 1 by ring, ascPochhammer_succ_eval m (-t + 1)]
  have h4 : (ascPochhammer ℝ (m + 1)).eval (t - 1 + a + b - 1) =
      (t + a + b - 2) * (ascPochhammer ℝ m).eval (t + a + b - 1) := by
    rw [show t - 1 + a + b - 1 = t + a + b - 2 by ring,
      ascPochhammer_succ_eval_left m (t + a + b - 2),
      show t + a + b - 2 + 1 = t + a + b - 1 by ring]
  rw [h1, h2, h3, h4]; push_cast; ring

private lemma dualHahn_basis_bidiagonal {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (k : ℕ) :
    let φ : ℕ → ℕ → ℝ :=
      fun r x ↦ ∏ j ∈ range r, (dualHahnEta a b x - (j : ℝ) * ((j : ℝ) + a + b - 1))
    ∀ x : ℕ,
      dualHahnB N a b x * (φ k x - φ k (x + 1)) +
        dualHahnD N a b x * (φ k x - φ k (x - 1)) =
        (k : ℝ) * φ k x +
          (-(k : ℝ) * (a + k - 1) * ((N : ℝ) - k + 1)) * φ (k - 1) x := by
  intro φ x
  have hφ : ∀ r y, φ r y = dualHahnGrid a b r (y : ℝ) := fun r y ↦ by
    dsimp only [φ, dualHahnGrid]; exact dualHahnBasis_eq_pochhammer a b r y
  rcases k with _ | m
  · simp [φ]
  · simp only [Nat.add_sub_cancel]
    rw [hφ (m + 1) x, hφ (m + 1) (x + 1), hφ (m + 1) (x - 1), hφ m x]
    have hx1_cast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    rw [hx1_cast, dualHahnGrid_add_sub a b m (x : ℝ)]
    have hpoch_shift_R : ((x : ℝ) + a + b - 1) * (ascPochhammer ℝ m).eval ((x : ℝ) + a + b) =
        (ascPochhammer ℝ m).eval ((x : ℝ) + a + b - 1) * ((x : ℝ) + a + b - 1 + m) := by
      rw [← show (ascPochhammer ℝ (m + 1)).eval ((x : ℝ) + a + b - 1) =
            ((x : ℝ) + a + b - 1) * (ascPochhammer ℝ m).eval ((x : ℝ) + a + b) by
          rw [ascPochhammer_succ_eval_left, show (x : ℝ) + a + b - 1 + 1 = (x : ℝ) + a + b by ring],
        ascPochhammer_succ_eval]
    have hpoch_shift_L : (x : ℝ) * (ascPochhammer ℝ m).eval (-(x : ℝ) + 1) =
        -((ascPochhammer ℝ m).eval (-(x : ℝ)) * (-(x : ℝ) + m)) := by
      rw [← ascPochhammer_succ_eval m (-(x : ℝ)), ascPochhammer_succ_eval_left m (-(x : ℝ))]; ring
    by_cases hx0 : x = 0
    · subst hx0
      have hD0 : dualHahnD N a b 0 = 0 := by simp [dualHahnD_def]
      have hB0 : dualHahnB N a b 0 = a * (N : ℝ) / (a + b) := by
        rw [dualHahnB_def]
        simp only [Nat.cast_zero, zero_add, sub_zero, mul_zero, zero_sub]
        have hd1 : -1 + a + b ≠ 0 := by intro h; apply hab; linarith
        have hd2 : a + b ≠ 0 := by linarith
        rw [div_eq_div_iff (mul_ne_zero hd1 hd2) hd2]
        ring
      have hd2 : a + b ≠ 0 := by linarith
      rw [hD0, zero_mul, add_zero, hB0]
      have hpoch_zero : ∀ r, (ascPochhammer ℝ (r + 1)).eval 0 = 0 := fun r ↦ by
        rw [ascPochhammer_succ_eval_left]; simp
      dsimp only [dualHahnGrid]
      simp only [Nat.cast_zero, zero_add, neg_zero, mul_zero]
      rcases m with _ | m'
      · simp only [zero_add, ascPochhammer_zero, eval_one, hpoch_zero, mul_zero,
          zero_mul, mul_one, pow_zero, pow_one]
        rw [div_mul_eq_mul_div, div_eq_iff hd2]
        ring
      · simp [hpoch_zero]
    · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
      have hxm_cast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub hx1]; push_cast; ring
      rw [hxm_cast, dualHahnGrid_sub_sub a b m (x : ℝ)]
      have hx_r : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hx1
      have hd0 : 2 * (x : ℝ) - 2 + a + b ≠ 0 := by linarith
      have hd1 : 2 * (x : ℝ) - 1 + a + b ≠ 0 := by linarith
      have hd2 : 2 * (x : ℝ) + a + b ≠ 0 := by linarith
      have hB_eq :
          dualHahnB N a b x *
              ((-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * (2 * (x : ℝ) + a + b) *
                (ascPochhammer ℝ m).eval (-(x : ℝ)) *
                (ascPochhammer ℝ m).eval ((x : ℝ) + a + b)) =
            ((x : ℝ) + a) * ((N : ℝ) - x) * (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) *
              (ascPochhammer ℝ m).eval (-(x : ℝ)) *
              (((x : ℝ) + a + b - 1) * (ascPochhammer ℝ m).eval ((x : ℝ) + a + b)) /
              (2 * (x : ℝ) - 1 + a + b) := by
        rw [dualHahnB_def, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hd1 hd2) hd1]
        ring
      have hD_eq :
          dualHahnD N a b x *
              ((-1 : ℝ) ^ (m + 1) * -((m + 1 : ℕ) : ℝ) * (2 * (x : ℝ) - 2 + a + b) *
                (ascPochhammer ℝ m).eval (-(x : ℝ) + 1) *
                (ascPochhammer ℝ m).eval ((x : ℝ) + a + b - 1)) =
            ((x : ℝ) + b - 1) * ((x : ℝ) + a + b + (N : ℝ) - 1) * (-1 : ℝ) ^ (m + 1) *
              -((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval ((x : ℝ) + a + b - 1) *
              ((x : ℝ) * (ascPochhammer ℝ m).eval (-(x : ℝ) + 1)) /
              (2 * (x : ℝ) - 1 + a + b) := by
        rw [dualHahnD_def, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hd0 hd1) hd1]
        ring
      rw [hB_eq, hD_eq, hpoch_shift_R, hpoch_shift_L]
      dsimp only [dualHahnGrid]
      rw [ascPochhammer_succ_eval m (-(x : ℝ)), ascPochhammer_succ_eval m ((x : ℝ) + a + b - 1)]
      rw [← add_div, div_eq_iff hd1]
      push_cast; rw [pow_succ']; ring

/-- Difference-operator eigenvalue equation for Dual Hahn polynomials (`\eqref{ndef1}`,
`\eqref{dH1}`). -/
theorem dualHahnP_diffEq {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    {n x : ℕ} (hn : n ≤ N) :
    dualHahnB N a b x *
        (dualHahnP N a b n (dualHahnEta a b x) -
          dualHahnP N a b n (dualHahnEta a b (x + 1))) +
      dualHahnD N a b x *
        (dualHahnP N a b n (dualHahnEta a b x) -
          dualHahnP N a b n (dualHahnEta a b (x - 1))) =
      (n : ℝ) * dualHahnP N a b n (dualHahnEta a b x) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f y ↦ dualHahnB N a b y * (f y - f (y + 1)) +
        dualHahnD N a b y * (f y - f (y - 1))
      map_add' := fun f g ↦ by ext y; simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let φ : ℕ → ℕ → ℝ := fun r y ↦
    ∏ j ∈ range r, (dualHahnEta a b y - (j : ℝ) * ((j : ℝ) + a + b - 1))
  let eig : ℕ → ℝ := fun k ↦ (k : ℝ)
  let sub : ℕ → ℝ := fun k ↦ -(k : ℝ) * (a + k - 1) * ((N : ℝ) - k + 1)
  let c : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-(N : ℝ)))
  have h0 : T (φ 0) = eig 0 • φ 0 := by ext y; simp [T, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n → T (φ k) = eig k • φ k + sub k • φ (k - 1) := by
    intro k _ _
    ext y
    simpa [T, φ, eig, sub] using dualHahn_basis_bidiagonal (N := N) ha hb hab k y
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hk
    have hkN : k + 1 ≤ N := by omega
    have ha_k : (ascPochhammer ℝ k).eval a ≠ 0 := ne_of_gt (ascPochhammer_eval_pos ha k)
    have ha_k1 : (ascPochhammer ℝ (k + 1)).eval a ≠ 0 :=
      ne_of_gt (ascPochhammer_eval_pos ha (k + 1))
    have hN_k : (ascPochhammer ℝ k).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero (by omega)
    have hN_k1 : (ascPochhammer ℝ (k + 1)).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero hkN
    have hfac_k : (k.factorial : ℝ) ≠ 0 := by positivity
    have hfac_k1 : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hkN_ne : -(N : ℝ) + (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < N := Nat.cast_lt.mpr (by omega)
      linarith
    have ha_step_ne : a + (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [c, eig, sub]
    rw [Nat.factorial_succ, ascPochhammer_succ_eval k a, ascPochhammer_succ_eval k (-(N : ℝ)),
      ascPochhammer_succ_eval k (-(n : ℝ)), pow_succ']
    push_cast
    field_simp [ha_k, ha_k1, hN_k, hN_k1, hfac_k, hfac_k1, hkN_ne, ha_step_ne, hk1_ne]
    ring
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal T φ eig sub c n h0 hstep hrec
  have hfn : (∑ k ∈ range (n + 1), c k • φ k) = fun y ↦ dualHahnP N a b n (dualHahnEta a b y) := by
    ext y; rw [Finset.sum_apply, dualHahnP_def]; rfl
  have heval := congr_fun heig x
  rw [hfn] at heval
  simpa [T, eig] using heval

/-- Three-term recurrence for Dual Hahn polynomials on `{0, …, N}` (`\eqref{3term}`,
`\eqref{dH1}`). -/
theorem dualHahnP_threeTerm {N : ℕ} {a b : ℝ} (ha : 0 < a) {n x : ℕ}
    (hn : n ≤ N) (hx : x ≤ N) :
    dualHahnEta a b x * dualHahnP N a b n (dualHahnEta a b x) =
      dualHahnA N a n *
          (dualHahnP N a b (n + 1) (dualHahnEta a b x) -
            dualHahnP N a b n (dualHahnEta a b x)) +
        dualHahnC N b n *
          (dualHahnP N a b (n - 1) (dualHahnEta a b x) -
            dualHahnP N a b n (dualHahnEta a b x)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hn0 : n = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hn0; subst hx0
    simp [dualHahnEta_def, dualHahnA_def, dualHahnC_def]
  by_cases hn0 : n = 0
  · subst hn0
    have hP0 : dualHahnP N a b 0 (dualHahnEta a b x) = 1 := by simp [dualHahnP_def]
    have hP1 : dualHahnP N a b 1 (dualHahnEta a b x) = 1 - dualHahnEta a b x / (a * N) := by
      rw [dualHahnP_def, sum_range_succ, sum_range_one]
      simp only [Nat.cast_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, range_zero, prod_empty, pow_one,
        ascPochhammer_one, eval_X, Nat.factorial_one, one_mul, range_one, prod_singleton,
        zero_add]
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      field_simp [ha_ne, hN_ne]; ring
    rw [hP0, hP1, dualHahnA_def, dualHahnC_def]
    simp only [Nat.cast_zero, zero_add, sub_zero, neg_mul, zero_mul]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [ha_ne, hN_ne]; ring
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let lam : ℕ → ℝ := fun j ↦ (j : ℝ) * ((j : ℝ) + a + b - 1)
  let ψ : ℕ → ℝ := fun k ↦ ∏ j ∈ range k, (dualHahnEta a b x - lam j)
  let d : ℕ → ℕ → ℝ := fun r k ↦
    (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(r : ℝ)) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-(N : ℝ)))
  have hP_eq : ∀ r ≤ N, dualHahnP N a b r (dualHahnEta a b x) =
      ∑ k ∈ range (N + 1), d r k * ψ k := by
    intro r hr
    rw [dualHahnP_def]
    refine sum_subset (range_mono (Nat.succ_le_succ hr)) fun k _ hk ↦ ?_
    have hlt : r < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    have hzero : (ascPochhammer ℝ k).eval (-(r : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt hlt
    simp [hzero]
  have hLHS : dualHahnEta a b x * dualHahnP N a b n (dualHahnEta a b x) =
      ∑ k ∈ range (N + 1),
        (lam k * d n k + (if k = 0 then 0 else d n (k - 1))) * ψ k := by
    rw [hP_eq n hn, mul_sum]
    have hterm : ∀ k ∈ range (N + 1),
        dualHahnEta a b x * (d n k * ψ k) = lam k * d n k * ψ k + d n k * ψ (k + 1) := fun k _ ↦ by
      have hψ : ψ (k + 1) = ψ k * (dualHahnEta a b x - lam k) := prod_range_succ _ k
      rw [hψ]; ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    have hkill : ψ (N + 1) = 0 := by
      refine prod_eq_zero (mem_range.mpr (by omega : x < N + 1)) ?_
      rw [dualHahnEta_def]; dsimp only [lam]; ring
    have hshift_sum : ∑ k ∈ range (N + 1), d n k * ψ (k + 1) =
        ∑ k ∈ range (N + 1), (if k = 0 then 0 else d n (k - 1)) * ψ k := by
      rw [sum_range_succ, hkill, mul_zero, add_zero, sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun k _ ↦ by simp
    rw [hshift_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hA_term : dualHahnA N a n *
        (dualHahnP N a b (n + 1) (dualHahnEta a b x) -
          dualHahnP N a b n (dualHahnEta a b x)) =
      ∑ k ∈ range (N + 1),
        (if k = 0 then 0 else
          (-1 : ℝ) ^ k * ((n : ℝ) + a) * ((N : ℝ) - n) * (k : ℝ) *
            (ascPochhammer ℝ (k - 1)).eval (-(n : ℝ)) /
            ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
              (ascPochhammer ℝ k).eval (-(N : ℝ)))) * ψ k := by
    by_cases hnN : n = N
    · subst hnN; simp [dualHahnA_def]
    · rw [hP_eq (n + 1) (by omega), hP_eq n hn, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | m
      · simp [d]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hdiff_poch := ascPochhammer_eval_neg_sub_sub_self n m
        have hcast : -((n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 := by push_cast; ring
        dsimp only [d]
        rw [dualHahnA_def, hcast, ← sub_mul, ← sub_div, ← mul_sub, hdiff_poch]
        ring
  have hC_term : dualHahnC N b n *
        (dualHahnP N a b (n - 1) (dualHahnEta a b x) -
          dualHahnP N a b n (dualHahnEta a b x)) =
      ∑ k ∈ range (N + 1),
        (if k = 0 then 0 else
          (-1 : ℝ) ^ k * (b + (N : ℝ) - n) * (k : ℝ) *
            (ascPochhammer ℝ k).eval (-(n : ℝ)) /
            ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
              (ascPochhammer ℝ k).eval (-(N : ℝ)))) * ψ k := by
    rw [hP_eq (n - 1) (by omega), hP_eq n hn, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | m
    · simp [d]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hdiff_poch := ascPochhammer_eval_neg_pred_sub_self hn1 m
      have hmul_poch := mul_ascPochhammer_eval_neg_add_one n m
      dsimp only [d]
      rw [dualHahnC_def, ← sub_mul, ← sub_div, ← mul_sub, hdiff_poch]
      have hmul_lhs : -(n : ℝ) * (b + (N : ℝ) - n) *
          ((-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) + 1)) /
            (((m + 1).factorial : ℝ) * (ascPochhammer ℝ (m + 1)).eval a *
              (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ))) * ψ (m + 1)) =
          (-1 : ℝ) ^ (m + 1) * (b + (N : ℝ) - n) * ((m + 1 : ℕ) : ℝ) *
            (-((n : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) + 1))) /
            (((m + 1).factorial : ℝ) * (ascPochhammer ℝ (m + 1)).eval a *
              (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ))) * ψ (m + 1) := by ring
      rw [hmul_lhs, hmul_poch]
      ring
  rw [hLHS, hA_term, hC_term, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rcases k with _ | m
  · simp [d, lam]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp only [d, lam]
    have ha_m : (ascPochhammer ℝ m).eval a ≠ 0 := ne_of_gt (ascPochhammer_eval_pos ha m)
    have ha_m1 : (ascPochhammer ℝ (m + 1)).eval a ≠ 0 :=
      ne_of_gt (ascPochhammer_eval_pos ha (m + 1))
    have hN_m : (ascPochhammer ℝ m).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero (by omega)
    have hN_m1 : (ascPochhammer ℝ (m + 1)).eval (-(N : ℝ)) ≠ 0 :=
      ascPochhammer_eval_neg_nat_ne_zero hkN
    have hm_fac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1_fac : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_eq : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have ha_step := ascPochhammer_succ_eval m a
    have hN_step := ascPochhammer_succ_eval m (-(N : ℝ))
    have hn_step := ascPochhammer_succ_eval m (-(n : ℝ))
    rw [pow_succ']
    field_simp [ha_m, ha_m1, hN_m, hN_m1, hm_fac, hm1_fac]
    rw [hfac_eq, ha_step, hN_step, hn_step]
    push_cast; ring

/-- Closed-form numerator sum `2 ∑_{n=0}^{N-1} A_n C_{n+1}` for Dual Hahn. -/
theorem sum_dualHahn_AC (N : ℕ) (a b : ℝ) :
    2 * ∑ n ∈ range N, dualHahnA N a n * dualHahnC N b (n + 1) =
      (N : ℝ) * (N + 1) * (N + 2) *
        (2 * (N : ℝ) ^ 2 + 5 * (a + b) * (N : ℝ) - 6 * (N : ℝ) +
          10 * a * b - 5 * (a + b) + 4) / 30 := by
  have hpoly : ∀ n : ℕ, dualHahnA N a n * dualHahnC N b (n + 1) =
      a * (N : ℝ) * (b + N - 1) +
        ((N : ℝ) * (b + N - 1 - a) + a * ((N : ℝ) - 1) * (b + N - 1)) * (n : ℝ) +
        (-a * (b + N - 1) + (b + N - 1 - a) * ((N : ℝ) - 1) - (N : ℝ)) * (n : ℝ) ^ 2 +
        (2 + a - 2 * (N : ℝ) - b) * (n : ℝ) ^ 3 + (n : ℝ) ^ 4 := by
    intro n; rw [dualHahnA_def, dualHahnC_def]; push_cast; ring
  simp_rw [hpoly, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    sum_range_nat_pow_one, sum_range_nat_pow_two, sum_range_nat_pow_three, sum_range_nat_pow_four]
  ring

/-- Closed-form norm squared `‖η‖^2 = ∑_{x=0}^N η(x)^2` for Dual Hahn. -/
theorem sum_dualHahnEta_sq (N : ℕ) (a b : ℝ) :
    ∑ x ∈ range (N + 1), dualHahnEta a b x ^ 2 =
      (N : ℝ) * (N + 1) *
        (6 * (N : ℝ) ^ 3 + 15 * (a + b) * (N : ℝ) ^ 2 - 6 * (N : ℝ) ^ 2 +
          10 * (a + b) ^ 2 * (N : ℝ) - 5 * (a + b) * (N : ℝ) - 4 * (N : ℝ) +
          5 * (a + b) ^ 2 - 10 * (a + b) + 4) / 30 := by
  have hpoly : ∀ x : ℕ, dualHahnEta a b x ^ 2 =
      (a + b - 1) ^ 2 * (x : ℝ) ^ 2 + 2 * (a + b - 1) * (x : ℝ) ^ 3 + (x : ℝ) ^ 4 := by
    intro x; rw [dualHahnEta_def]; ring
  simp_rw [hpoly, sum_add_distrib, ← mul_sum, sum_range_nat_pow_two, sum_range_nat_pow_three,
    sum_range_nat_pow_four]
  push_cast; ring

/-- Exact closed form for `2 ∑_{x=0}^N η(x)`, matching the denominator used in `\eqref{dH1}`
(`main.tex:954`). -/
theorem two_mul_sum_dualHahnEta (N : ℕ) (a b : ℝ) :
    2 * ∑ x ∈ range (N + 1), dualHahnEta a b x =
      (N : ℝ) * (N + 1) * (2 * (N : ℝ) + 3 * (a + b) - 2) / 3 := by
  have hpoly : ∀ x : ℕ, dualHahnEta a b x = (a + b - 1) * (x : ℝ) + (x : ℝ) ^ 2 := by
    intro x; rw [dualHahnEta_def]; ring
  simp_rw [hpoly, sum_add_distrib, ← mul_sum, sum_range_nat_pow_one, sum_range_nat_pow_two]
  push_cast; ring

/-- Positivity and strict upper bound `0 < dualHahnMu2 N a b < 1` for all `N ≥ 1` and `a, b > 0`. -/
theorem dualHahnMu2_pos_and_lt_one {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < dualHahnMu2 N a b ∧ dualHahnMu2 N a b < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [dualHahnMu2_def]
  let num : ℝ := ((m + 1 : ℕ) + 2) *
    (2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 5 * (a + b) * ((m + 1 : ℕ) : ℝ) -
      6 * ((m + 1 : ℕ) : ℝ) + 10 * a * b - 5 * (a + b) + 4)
  let den : ℝ := 6 * ((m + 1 : ℕ) : ℝ) ^ 3 + 15 * (a + b) * ((m + 1 : ℕ) : ℝ) ^ 2 -
    6 * ((m + 1 : ℕ) : ℝ) ^ 2 + 10 * (a + b) ^ 2 * ((m + 1 : ℕ) : ℝ) -
    5 * (a + b) * ((m + 1 : ℕ) : ℝ) - 4 * ((m + 1 : ℕ) : ℝ) +
    5 * (a + b) ^ 2 - 10 * (a + b) + 4
  change 0 < num / den ∧ num / den < 1
  have hnum_rew : num = ((m : ℝ) + 3) * (2 * (m : ℝ) * ((m : ℝ) - 1) +
      5 * (a + b) * (m : ℝ) + 10 * a * b) := by
    dsimp only [num]; push_cast; ring
  have hnum_pos : 0 < num := by
    rw [hnum_rew]
    have hquad : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) := by
      rcases m with _ | m'
      · simp
      · have : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
        push_cast; nlinarith
    have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have htail : 0 < 5 * (a + b) * (m : ℝ) + 10 * a * b := by positivity
    exact mul_pos hm3 (by linarith)
  have hdiff : den - num =
      a ^ 2 * (10 * (m : ℝ) + 15) + a * (10 * b * (m : ℝ) + 10 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) +
        b ^ 2 * (10 * (m : ℝ) + 15) + b * (10 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) +
        4 * (m : ℝ) ^ 3 + 8 * (m : ℝ) ^ 2 + 8 * (m : ℝ) := by
    dsimp only [num, den]; push_cast; ring
  have hdiff_pos : 0 < den - num := by
    rw [hdiff]
    have hlead : 0 < a ^ 2 * (10 * (m : ℝ) + 15) := by positivity
    have hrest : 0 ≤ a * (10 * b * (m : ℝ) + 10 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) +
        b ^ 2 * (10 * (m : ℝ) + 15) + b * (10 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) +
        4 * (m : ℝ) ^ 3 + 8 * (m : ℝ) ^ 2 + 8 * (m : ℝ) := by positivity
    linarith
  have hden_pos : 0 < den := by linarith
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Exact Dual Hahn Krylov moments and Lanczos `O_2` stopping (`\eqref{mu2KdH}`, `\eqref{b30}`,
and corrected `\eqref{dH1}`): for all `m ≥ 1`, `\mu_{2m} = dualHahnMu2 N a b`,
`\mu_{2m-1} = 0`, `b_1^2 = \mu_2`, `b_2^2 = 1 - \mu_2`, `b_1 ≠ 0`, `b_2 ≠ 0`, `b_3 = 0`, and
`O_n = 0` for all `n ≥ 3`. -/
theorem krylovMoment_dualHahn {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) :
    let B := dualHahnB N a b
    let D := dualHahnD N a b
    let η := dualHahnEta a b
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    let μ₂ := dualHahnMu2 N a b
    liouvillePow H 2 ηMat =
      ηMat * Polynomial.aeval H (1 : ℝ[X]) + liouville H ηMat * Polynomial.aeval H (0 : ℝ[X]) +
        Polynomial.aeval H (C (-a * N) + C (a - b - 2 * N) * X + C 2 * X ^ 2) ∧
    (∀ m : ℕ, 1 ≤ m →
      krylovMoment H ηMat (2 * m) = μ₂ ∧ krylovMoment H ηMat (2 * m - 1) = 0) ∧
    (0 < μ₂ ∧ μ₂ < 1) ∧
    lanczosB H ηMat 1 ^ 2 = μ₂ ∧
    lanczosB H ηMat 2 ^ 2 = 1 - μ₂ ∧
    lanczosB H ηMat 1 ≠ 0 ∧
    lanczosB H ηMat 2 ≠ 0 ∧
    lanczosB H ηMat 3 = 0 ∧
    (∀ n, 3 ≤ n → lanczosO H ηMat n = 0) := by
  intro B D η H ηMat μ₂
  have hBD := dualHahn_isBirthDeathRates hN ha hb hab
  let Rm1 : ℝ[X] := C (-a * N) + C (a - b - 2 * N) * X + C 2 * X ^ 2
  have hsys := discrete_system_moments_of_data (B := B) (D := D) (η := η)
    (E := fun n : ℕ ↦ (n : ℝ)) (P := dualHahnP N a b) (A := dualHahnA N a)
    (C := dualHahnC N b) (ap := fun _ ↦ 1) (am := fun _ ↦ -1) (R0 := 1) (R1 := 0) (Rm1 := Rm1)
    hBD (realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by simp [η, dualHahnEta_def]; linarith))
    (fun _ _ _ _ hmn ↦ Nat.cast_injective.ne hmn)
    (fun n _ ↦ by
      have h0 : η 0 = 0 := by simp [η, dualHahnEta_def]
      rw [h0, dualHahnP_eval_zero]; exact one_ne_zero)
    (fun n _ hn _ ↦ dualHahnP_diffEq ha hb hab hn)
    (fun n hn x hx ↦ dualHahnP_threeTerm ha hn hx)
    (by simp [dualHahnC_def]) (by simp [dualHahnA_def])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by push_cast; ring)
    (fun n hn1 _ ↦ by rw [Nat.cast_sub hn1]; push_cast; ring)
    (fun _ _ ↦ rfl)
    (fun n _ ↦ by
      simp only [eval_one, one_mul, Rm1, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        dualHahnA_def, dualHahnC_def]
      ring)
  rcases hsys with ⟨_, _, _, _, _, _, _, htwocom, _, hmom⟩
  have hmom_eval : ∀ m : ℕ, 1 ≤ m →
      krylovMoment H ηMat (2 * m) = μ₂ ∧ krylovMoment H ηMat (2 * m - 1) = 0 := by
    intro m hm
    obtain ⟨heven, hodd⟩ := hmom m hm
    have hnum : 2 * ∑ n ∈ range N, dualHahnA N a n * dualHahnC N b (n + 1) * (1 : ℝ) ^ (2 * m) =
        2 * ∑ n ∈ range N, dualHahnA N a n * dualHahnC N b (n + 1) := by
      congr 1; exact sum_congr rfl fun n _ ↦ by rw [one_pow, mul_one]
    have hden_pos : 0 < ∑ x ∈ range (N + 1), η x ^ 2 := by
      have hle : η 1 ^ 2 ≤ ∑ x ∈ range (N + 1), η x ^ 2 :=
        single_le_sum (fun x _ ↦ sq_nonneg _) (mem_range.mpr (by omega))
      have hη1 : η 1 = a + b := by simp only [η, dualHahnEta_def, Nat.cast_one, one_mul]; ring
      have hsq : 0 < η 1 ^ 2 := by rw [hη1]; positivity
      linarith
    have hden_ne : ∑ x ∈ range (N + 1), η x ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, hodd⟩
    rw [heven, hnum, sum_dualHahn_AC]
    have hsum_sq := sum_dualHahnEta_sq N a b
    have hden_inner_ne :
        6 * (N : ℝ) ^ 3 + 15 * (a + b) * (N : ℝ) ^ 2 - 6 * (N : ℝ) ^ 2 +
          10 * (a + b) ^ 2 * (N : ℝ) - 5 * (a + b) * (N : ℝ) - 4 * (N : ℝ) +
          5 * (a + b) ^ 2 - 10 * (a + b) + 4 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_div] at hsum_sq
      exact hden_ne hsum_sq
    rw [hsum_sq]
    dsimp only [μ₂]
    rw [dualHahnMu2_def]
    field_simp [hN_ne, hN1_ne, hden_inner_ne]
  obtain ⟨hμ_pos, hμ_lt⟩ := dualHahnMu2_pos_and_lt_one hN ha hb
  have hscale := prop_scale_constant_sharp (birthDeathHam_isHermitian N B D)
    (realDiagOp_isHermitian _) hμ_pos hμ_lt (fun m hm ↦ (hmom_eval m hm).1)
  rcases hscale with ⟨hb1sq, hb2sq, hb1, hb2, hb3⟩
  have hstop := (lanczos_zero_of_stop (H := H) (η := ηMat) (k := 2) hb3).1
  exact ⟨htwocom, hmom_eval, ⟨hμ_pos, hμ_lt⟩, hb1sq, hb2sq, hb1, hb2, hb3,
    fun n hn ↦ (hstop n hn).1⟩

/-- **Case-1 Erratum `(5.16)` (`main.tex:954`)**: the formula `dualHahnPaperMu2` in `\eqref{dH1}`
uses `2 ∑_{x=0}^N η(x)` instead of `‖η‖^2 = ∑_{x=0}^N η(x)^2`. Explicitly:
1. At `N = 1, a = 1, b = 2`, the true moment is `4 / 9`, whereas `\eqref{dH1}` evaluates to `2 / 3`.
2. At `N = 2, a = 1, b = 1`, the true moment is `2 / 5 < 1` (with `b_2 ≠ 0`, `O_2` stopping),
   whereas `\eqref{dH1}` evaluates to `1`. -/
theorem dualHahn_erratum_five_sixteen :
    let H₁ := birthDeathHam 1 (dualHahnB 1 1 2) (dualHahnD 1 1 2)
    let η₁ := realDiagOp fun x : Fin 2 ↦ dualHahnEta 1 2 x.val
    let H₂ := birthDeathHam 2 (dualHahnB 2 1 1) (dualHahnD 2 1 1)
    let η₂ := realDiagOp fun x : Fin 3 ↦ dualHahnEta 1 1 x.val
    krylovMoment H₁ η₁ 2 = 4 / 9 ∧
      dualHahnPaperMu2 1 1 2 = 2 / 3 ∧
      krylovMoment H₁ η₁ 2 ≠ dualHahnPaperMu2 1 1 2 ∧
      krylovMoment H₂ η₂ 2 = 2 / 5 ∧
      dualHahnPaperMu2 2 1 1 = 1 ∧
      krylovMoment H₂ η₂ 2 ≠ dualHahnPaperMu2 2 1 1 ∧
      lanczosB H₂ η₂ 2 ≠ 0 := by
  intro H₁ η₁ H₂ η₂
  rcases krylovMoment_dualHahn (N := 1) le_rfl (a := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) with ⟨_, hmom1, _⟩
  rcases krylovMoment_dualHahn (N := 2) (by omega) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) with ⟨_, hmom2, _, _, _, _, hb2_2, _, _⟩
  have h1 := (hmom1 1 le_rfl).1
  have h2 := (hmom2 1 le_rfl).1
  have htrue1 : dualHahnMu2 1 1 2 = 4 / 9 := by rw [dualHahnMu2_def]; norm_num
  have hpap1 : dualHahnPaperMu2 1 1 2 = 2 / 3 := by rw [dualHahnPaperMu2_def]; norm_num
  have htrue2 : dualHahnMu2 2 1 1 = 2 / 5 := by rw [dualHahnMu2_def]; norm_num
  have hpap2 : dualHahnPaperMu2 2 1 1 = 1 := by rw [dualHahnPaperMu2_def]; norm_num
  have hm1 : krylovMoment H₁ η₁ 2 = 4 / 9 := by
    change krylovMoment H₁ η₁ (2 * 1) = 4 / 9
    rw [h1, htrue1]
  have hm2 : krylovMoment H₂ η₂ 2 = 2 / 5 := by
    change krylovMoment H₂ η₂ (2 * 1) = 2 / 5
    rw [h2, htrue2]
  refine ⟨hm1, hpap1, ?_, hm2, hpap2, ?_, hb2_2⟩
  · rw [hm1, hpap1]; norm_num
  · rw [hm2, hpap2]; norm_num

end DualHahn

end

end Papers.arxiv_2403_06391
