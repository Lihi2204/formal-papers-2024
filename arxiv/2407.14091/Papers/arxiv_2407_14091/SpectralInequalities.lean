module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Yi Zhang, "On a $d$-degree
   Erd\H{o}s-Ko-Rado Theorem", arXiv:2407.14091 (v1), https://arxiv.org/abs/2407.14091v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence

/-!
# Spectral Inequalities for the $d$-Degree Erdős–Ko–Rado Theorem

This file formalizes the two spectral inequalities, the binomial ratio comparison, and the
alternating binomial identity underlying the spectral proof of the $d$-degree Erdős–Ko–Rado
theorem in `arXiv:2407.14091v1`:

1. **Binomial ratio bound (`choose_ratio_ge_choose`, `choose_ratio_eq_choose_iff`)**: for
   $1 \le d < k$ and $n \ge 2k + 1$,
   $$\binom{n - k - d - 1}{k - d - 1} \le \frac{k - d}{n - k} \binom{n - k}{k},$$
   with equality if and only if $n = 2k + 1$.
2. **Intersecting spectral inequality (`spectral_intersecting_ineq`)**: applying the Kneser
   quadratic form $\langle \mathbf{1}_{\mathcal{F}}, A \mathbf{1}_{\mathcal{F}} \rangle = 0$
   and the binomial ratio bound yields a Hoffman-type upper bound on the low-degree harmonic
   projections of any intersecting $k$-uniform family $\mathcal{F}$ for $n \ge 2k + 1$.
3. **Alternating binomial identity (`alt_binomial_identity`)**: evaluates the alternating sum
   over $i \in [j, d]$ arising from the Gram inclusion eigenvalues via
   `Johnson.altVandermonde_eval`.
4. **Minimum $d$-degree spectral inequality (`disjOp_inclOp_sliceIndicator_eq`,
   `spectral_minDegree_ineq`, `spectral_minDegree_ineq_strict`)**: expands the shifted
   disjointness quadratic form on $W_{d, k} \mathbf{1}_{\mathcal{F}}$ in the harmonic basis,
   establishing nonnegativity when $\delta_d(\mathcal{F}) \ge \binom{n - d - 1}{k - d - 1}$
   and strict positivity when $\delta_d(\mathcal{F}) > \binom{n - d - 1}{k - d - 1}$.
5. **Non-vacuity witness on `Fin 5` (`spectral_ineq_witness_fin_five`)**: verifies joint
   consistency of both spectral inequalities on `PaperLib.Finset.starFamily (0 : Fin 5) 2` and
   strict positivity of the degree inequality on the complete `2`-slice.

## Main declarations

- `Papers.arxiv_2407_14091.choose_ratio_ge_choose`,
  `Papers.arxiv_2407_14091.choose_ratio_eq_choose_iff`:
  binomial ratio inequality and equality characterization.
- `Papers.arxiv_2407_14091.spectral_intersecting_ineq`: Kneser-spectrum inequality for intersecting
  $k$-uniform families.
- `Papers.arxiv_2407_14091.alt_binomial_identity`: alternating binomial identity for Gram inclusion
  sums.
- `Papers.arxiv_2407_14091.disjOp_inclOp_sliceIndicator_eq`: spectral expansion of the disjointness
  quadratic form on `Johnson.inclOp d k (Johnson.sliceIndicator k ℱ)`.
- `Papers.arxiv_2407_14091.spectral_minDegree_ineq`,
  `Papers.arxiv_2407_14091.spectral_minDegree_ineq_strict`:
  minimum $d$-degree spectral inequality and its strict version.
- `Papers.arxiv_2407_14091.spectral_ineq_witness_fin_five`: joint non-vacuity witness on `Fin 5`
  (proved under standard Lean axioms).

## Source correspondence

Anchored to `arXiv:2407.14091v1`:

- Lemma 3.1 (lines 156–167): `Papers.arxiv_2407_14091.choose_ratio_ge_choose`,
  `Papers.arxiv_2407_14091.choose_ratio_eq_choose_iff`.
- Lemma 3.2 (lines 169–185): `Papers.arxiv_2407_14091.spectral_intersecting_ineq`.
- Lemma A.2 (lines 333–342): `Papers.arxiv_2407_14091.alt_binomial_identity`.
- Lemma 3.3 (lines 189–221): `Papers.arxiv_2407_14091.disjOp_inclOp_sliceIndicator_eq`,
  `Papers.arxiv_2407_14091.spectral_minDegree_ineq`,
  `Papers.arxiv_2407_14091.spectral_minDegree_ineq_strict`.
- Joint `Fin 5` non-vacuity witness: `Papers.arxiv_2407_14091.spectral_ineq_witness_fin_five`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14091

open Finset
open PaperLib
open scoped RealInnerProductSpace

/-! ### 1. Binomial ratio bound (`\label{lem_ineq}`) -/

private lemma descFactorial_mul_sub_factorial {m r : ℕ} (hrm : r ≤ m) :
    m.descFactorial r * (m - r).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial _,
    Nat.choose_mul_factorial_mul_factorial hrm]

private lemma descFactorial_lt_descFactorial {a b r : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (hab : a < b) :
    a.descFactorial r < b.descFactorial r := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.descFactorial_one, Nat.descFactorial_one]
      exact hab
    | succ m' =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_lt_mul'' (by omega) (ih (by omega) (by omega))

private lemma choose_ratio_nat_mul_eq {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d =
      (k - d) * (n - k).choose k * k.descFactorial d := by
  have hfac_pos : 0 < (k - d - 1).factorial * (n - 2 * k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.mul_right_cancel hfac_pos ?_
  have hsub1 : n - k - d - 1 - (k - d - 1) = n - 2 * k := by omega
  have hsub2 : n - k - k = n - 2 * k := by omega
  have hlhs :
      (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d *
          ((k - d - 1).factorial * (n - 2 * k).factorial) =
        (n - k).factorial := by
    calc
      (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d *
            ((k - d - 1).factorial * (n - 2 * k).factorial)
          = ((n - k - d - 1).choose (k - d - 1) * (k - d - 1).factorial *
              (n - 2 * k).factorial) * (n - k) * (n - k - 1).descFactorial d := by ring
      _ = (n - k - d - 1).factorial * (n - k) * (n - k - 1).descFactorial d := by
          rw [← hsub1, Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = (n - k) * ((n - k - 1).descFactorial d * (n - k - 1 - d).factorial) := by
          rw [show n - k - d - 1 = n - k - 1 - d by omega]; ring
      _ = (n - k) * (n - k - 1).factorial := by
          rw [descFactorial_mul_sub_factorial (by omega)]
      _ = (n - k).factorial := by
          rw [show n - k - 1 = n - k - 1 from rfl, Nat.mul_factorial_pred (by omega)]
  have hrhs :
      (k - d) * (n - k).choose k * k.descFactorial d *
          ((k - d - 1).factorial * (n - 2 * k).factorial) =
        (n - k).factorial := by
    calc
      (k - d) * (n - k).choose k * k.descFactorial d *
            ((k - d - 1).factorial * (n - 2 * k).factorial)
          = (n - k).choose k * (k.descFactorial d * ((k - d) * (k - d - 1).factorial)) *
              (n - 2 * k).factorial := by ring
      _ = (n - k).choose k * (k.descFactorial d * (k - d).factorial) *
            (n - 2 * k).factorial := by
          rw [show k - d - 1 = k - d - 1 from rfl, Nat.mul_factorial_pred (by omega)]
      _ = (n - k).choose k * k.factorial * (n - 2 * k).factorial := by
          rw [descFactorial_mul_sub_factorial (by omega)]
      _ = (n - k).factorial := by
          rw [← hsub2, Nat.choose_mul_factorial_mul_factorial (by omega)]
  rw [hlhs, hrhs]

/-- Binomial ratio inequality: for `1 ≤ d < k` and `2 * k + 1 ≤ n`,
`((n - k - d - 1).choose (k - d - 1) : ℝ) ≤`
`((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ)`. -/
theorem choose_ratio_ge_choose {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    ((n - k - d - 1).choose (k - d - 1) : ℝ) ≤
      ((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ) := by
  have hmul_nat : (n - k - d - 1).choose (k - d - 1) * (n - k) ≤ (k - d) * (n - k).choose k := by
    have heq := choose_ratio_nat_mul_eq hd hdk h2k
    have hdesc : k.descFactorial d ≤ (n - k - 1).descFactorial d :=
      Nat.descFactorial_le d (by omega)
    have hdesc_pos : 0 < (n - k - 1).descFactorial d :=
      Nat.descFactorial_pos.mpr (by omega)
    have hle : (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d ≤
        (k - d) * (n - k).choose k * (n - k - 1).descFactorial d := by
      calc
        (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d
            = (k - d) * (n - k).choose k * k.descFactorial d := heq
        _ ≤ (k - d) * (n - k).choose k * (n - k - 1).descFactorial d :=
            Nat.mul_le_mul_left _ hdesc
    exact Nat.le_of_mul_le_mul_right hle hdesc_pos
  have hmul_real :
      ((n - k - d - 1).choose (k - d - 1) : ℝ) * (n - k : ℝ) ≤
        (k - d : ℝ) * ((n - k).choose k : ℝ) := by
    have hcast :
        (((n - k - d - 1).choose (k - d - 1) * (n - k) : ℕ) : ℝ) ≤
          (((k - d) * (n - k).choose k : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    push_cast at hcast
    rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub hdk.le] at hcast
    exact hcast
  have hnk_pos : (0 : ℝ) < (n - k : ℝ) := by
    have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    linarith
  rw [mul_comm ((k - d : ℝ) / (n - k : ℝ)) _, ← mul_div_assoc, le_div_iff₀ hnk_pos]
  linarith

/-- Equality in `choose_ratio_ge_choose` holds if and only if `n = 2 * k + 1`. -/
theorem choose_ratio_eq_choose_iff {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    ((n - k - d - 1).choose (k - d - 1) : ℝ) =
        ((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ) ↔
      n = 2 * k + 1 := by
  have hnk_pos : (0 : ℝ) < (n - k : ℝ) := by
    have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    linarith
  have heq_iff :
      ((n - k - d - 1).choose (k - d - 1) : ℝ) =
          ((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ) ↔
        (n - k - d - 1).choose (k - d - 1) * (n - k) = (k - d) * (n - k).choose k := by
    rw [mul_comm ((k - d : ℝ) / (n - k : ℝ)) _, ← mul_div_assoc, eq_div_iff hnk_pos.ne']
    constructor
    · intro h
      have hcast :
          (((n - k - d - 1).choose (k - d - 1) * (n - k) : ℕ) : ℝ) =
            (((k - d) * (n - k).choose k : ℕ) : ℝ) := by
        push_cast
        rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub hdk.le]
        linarith
      exact_mod_cast hcast
    · intro h
      have hcast :
          (((n - k - d - 1).choose (k - d - 1) * (n - k) : ℕ) : ℝ) =
            (((k - d) * (n - k).choose k : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub hdk.le] at hcast
      linarith
  rw [heq_iff]
  have hmul := choose_ratio_nat_mul_eq hd hdk h2k
  have hpos_coeff : 0 < (k - d) * (n - k).choose k :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hdesc_pos : 0 < (n - k - 1).descFactorial d :=
    Nat.descFactorial_pos.mpr (by omega)
  constructor
  · intro heq
    by_contra hne
    have hlt : k < n - k - 1 := by omega
    have hdesc_lt : k.descFactorial d < (n - k - 1).descFactorial d :=
      descFactorial_lt_descFactorial hd hdk.le hlt
    have hlt_mul :
        (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d <
          (k - d) * (n - k).choose k * (n - k - 1).descFactorial d := by
      calc
        (n - k - d - 1).choose (k - d - 1) * (n - k) * (n - k - 1).descFactorial d
            = (k - d) * (n - k).choose k * k.descFactorial d := hmul
        _ < (k - d) * (n - k).choose k * (n - k - 1).descFactorial d :=
            Nat.mul_lt_mul_of_pos_left hdesc_lt hpos_coeff
    rw [heq] at hlt_mul
    exact lt_irrefl _ hlt_mul
  · intro hn
    have hdesc_eq : k.descFactorial d = (n - k - 1).descFactorial d := by
      congr 1; omega
    rw [hdesc_eq] at hmul
    exact Nat.mul_right_cancel hdesc_pos hmul

/-! ### 2. Spectral inequality for intersecting families (`\label{lem1}`) -/

/-- Spectral Hoffman-type inequality for an intersecting `k`-uniform family `ℱ`: for
`1 ≤ d < k` and `2 * k + 1 ≤ Fintype.card α`,
`-c * #ℱ + ∑ i ∈ range (d + 1), (c + (-1)^i * (n - k - i).choose (k - i)) * ‖h_i‖^2 ≤ 0`,
where `c = ((k - d) / (n - k)) * (n - k).choose k` and
`h_i = harmonicProj k i (sliceIndicator k ℱ)`. -/
theorem spectral_intersecting_ineq {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    -(((k - d : ℝ) / (Fintype.card α - k : ℝ)) * ((Fintype.card α - k).choose k : ℝ)) *
        (#ℱ : ℝ) +
      ∑ i ∈ Finset.range (d + 1),
        (((k - d : ℝ) / (Fintype.card α - k : ℝ)) * ((Fintype.card α - k).choose k : ℝ) +
          (-1 : ℝ) ^ i * ((Fintype.card α - k - i).choose (k - i) : ℝ)) *
          ‖Johnson.harmonicProj k i (Johnson.sliceIndicator k ℱ)‖ ^ 2 ≤ 0 := by
  set n := Fintype.card α
  set v := Johnson.sliceIndicator k ℱ
  set c : ℝ := ((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ)
  have hspec := Johnson.inner_kneserOp_eq_sum_harmonicProj (by omega : 1 ≤ k)
    (by omega : 2 * k ≤ n) v
  rw [Johnson.inner_sliceIndicator_kneserOp_eq_zero hint] at hspec
  have hsplit_spec :
      0 = (∑ i ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) *
              ‖Johnson.harmonicProj k i v‖ ^ 2) +
          ∑ i ∈ Finset.Ico (d + 1) (k + 1),
            (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) *
              ‖Johnson.harmonicProj k i v‖ ^ 2 := by
    rw [hspec, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (d + 1)) (by omega)).symm
  have hparseval := Johnson.norm_sq_eq_sum_harmonicProj k v
  rw [Johnson.norm_sq_sliceIndicator hsz, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (d + 1)) (by omega : d + 1 ≤ k + 1),
    ← Finset.range_eq_Ico] at hparseval
  have hratio := choose_ratio_ge_choose hd hdk h2k
  have htail_term : ∀ i ∈ Finset.Ico (d + 1) (k + 1),
      -c * ‖Johnson.harmonicProj k i v‖ ^ 2 ≤
        (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) *
          ‖Johnson.harmonicProj k i v‖ ^ 2 := fun i hi ↦ by
    have hi_bounds : d + 1 ≤ i ∧ i ≤ k := by
      have hmem := Finset.mem_Ico.mp hi
      omega
    have hchoose_le :
        (n - k - i).choose (k - i) ≤ (n - k - d - 1).choose (k - d - 1) := by
      have h1 : n - k - i - (k - i) = n - 2 * k := by omega
      have h2 : n - k - d - 1 - (k - d - 1) = n - 2 * k := by omega
      rw [← Nat.choose_symm (by omega : k - i ≤ n - k - i), h1,
        ← Nat.choose_symm (by omega : k - d - 1 ≤ n - k - d - 1), h2]
      exact Nat.choose_le_choose (n - 2 * k) (by omega)
    have hchoose_real : ((n - k - i).choose (k - i) : ℝ) ≤ c :=
      (show ((n - k - i).choose (k - i) : ℝ) ≤
        ((n - k - d - 1).choose (k - d - 1) : ℝ) from by exact_mod_cast hchoose_le).trans hratio
    have hneg_one : (-1 : ℝ) ≤ (-1 : ℝ) ^ i := by
      rcases neg_one_pow_eq_or ℝ i with h | h <;> linarith
    have hcoeff : -c ≤ (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((n - k - i).choose (k - i) : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have htail_sum :
      -c * ∑ i ∈ Finset.Ico (d + 1) (k + 1), ‖Johnson.harmonicProj k i v‖ ^ 2 ≤
        ∑ i ∈ Finset.Ico (d + 1) (k + 1),
          (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) *
            ‖Johnson.harmonicProj k i v‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum htail_term
  have htail_norm :
      ∑ i ∈ Finset.Ico (d + 1) (k + 1), ‖Johnson.harmonicProj k i v‖ ^ 2 =
        (#ℱ : ℝ) - ∑ i ∈ Finset.range (d + 1), ‖Johnson.harmonicProj k i v‖ ^ 2 := by
    linarith
  rw [htail_norm, mul_sub] at htail_sum
  have hsum_add :
      ∑ i ∈ Finset.range (d + 1),
          (c + (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ)) *
            ‖Johnson.harmonicProj k i v‖ ^ 2 =
        c * (∑ i ∈ Finset.range (d + 1), ‖Johnson.harmonicProj k i v‖ ^ 2) +
          ∑ i ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ) *
              ‖Johnson.harmonicProj k i v‖ ^ 2 := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [n] at hsplit_spec
  linarith

/-! ### 3. Alternating binomial identity (`\label{identity_1}`) -/

private lemma alt_binomial_term_nat {n k d j i : ℕ} (hji : j ≤ i) (hid : i ≤ d) (hdk : d < k)
    (h2k : 2 * k ≤ n) :
    (k - i).choose (d - i) ^ 2 * (k - j).choose (k - i) * (n - i - j).choose (k - i) =
      (k - j).choose (d - j) * (n - d - j).choose (k - d) *
        (n - i - j).choose (d - i) * (d - j).choose (i - j) := by
  have hfac_pos :
      0 < (d - i).factorial ^ 2 * (i - j).factorial * (k - d).factorial ^ 2 *
          (n - k - j).factorial * (k - i).factorial ^ 2 * (d - j).factorial *
          (n - d - j).factorial := by
    positivity
  refine Nat.mul_right_cancel hfac_pos ?_
  have h1 : k - i - (d - i) = k - d := by omega
  have h2 : k - j - (k - i) = i - j := by omega
  have h3 : n - i - j - (k - i) = n - k - j := by omega
  have h4 : k - j - (d - j) = k - d := by omega
  have h5 : n - d - j - (k - d) = n - k - j := by omega
  have h6 : n - i - j - (d - i) = n - d - j := by omega
  have h7 : d - j - (i - j) = d - i := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : d - i ≤ k - i)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : k - i ≤ k - j)
  have hc3 := Nat.choose_mul_factorial_mul_factorial (by omega : k - i ≤ n - i - j)
  have hc4 := Nat.choose_mul_factorial_mul_factorial (by omega : d - j ≤ k - j)
  have hc5 := Nat.choose_mul_factorial_mul_factorial (by omega : k - d ≤ n - d - j)
  have hc6 := Nat.choose_mul_factorial_mul_factorial (by omega : d - i ≤ n - i - j)
  have hc7 := Nat.choose_mul_factorial_mul_factorial (by omega : i - j ≤ d - j)
  rw [h1] at hc1
  rw [h2] at hc2
  rw [h3] at hc3
  rw [h4] at hc4
  rw [h5] at hc5
  rw [h6] at hc6
  rw [h7] at hc7
  calc
    (k - i).choose (d - i) ^ 2 * (k - j).choose (k - i) * (n - i - j).choose (k - i) *
          ((d - i).factorial ^ 2 * (i - j).factorial * (k - d).factorial ^ 2 *
            (n - k - j).factorial * (k - i).factorial ^ 2 * (d - j).factorial *
            (n - d - j).factorial)
        = ((k - i).choose (d - i) * (d - i).factorial * (k - d).factorial) ^ 2 *
            ((k - j).choose (k - i) * (k - i).factorial * (i - j).factorial) *
            ((n - i - j).choose (k - i) * (k - i).factorial * (n - k - j).factorial) *
            (d - j).factorial * (n - d - j).factorial := by ring
    _ = (k - i).factorial ^ 2 * (k - j).factorial * (n - i - j).factorial *
          (d - j).factorial * (n - d - j).factorial := by rw [hc1, hc2, hc3]
    _ = ((k - j).choose (d - j) * (d - j).factorial * (k - d).factorial) *
          ((n - d - j).choose (k - d) * (k - d).factorial * (n - k - j).factorial) *
          ((n - i - j).choose (d - i) * (d - i).factorial * (n - d - j).factorial) *
          ((d - j).choose (i - j) * (i - j).factorial * (d - i).factorial) *
          (k - i).factorial ^ 2 := by rw [hc4, hc5, hc6, hc7]; ring
    _ = (k - j).choose (d - j) * (n - d - j).choose (k - d) *
          (n - i - j).choose (d - i) * (d - j).choose (i - j) *
          ((d - i).factorial ^ 2 * (i - j).factorial * (k - d).factorial ^ 2 *
            (n - k - j).factorial * (k - i).factorial ^ 2 * (d - j).factorial *
            (n - d - j).factorial) := by ring

/-- Alternating binomial identity used to simplify the Gram inclusion eigenvalue sum. -/
theorem alt_binomial_identity {n k d j : ℕ} (hjd : j ≤ d) (hdk : d < k) (h2k : 2 * k ≤ n) :
    ∑ i ∈ Finset.Icc j d,
      (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
        ((k - j).choose (k - i) : ℝ) * ((n - i - j).choose (k - i) : ℝ) =
      (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) *
        ((n - d - j).choose (d - j) : ℝ) * ((n - d - j).choose (k - d) : ℝ) := by
  have hterm : ∀ i ∈ Finset.Icc j d,
      (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
          ((k - j).choose (k - i) : ℝ) * ((n - i - j).choose (k - i) : ℝ) =
        (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) * ((n - d - j).choose (k - d) : ℝ) *
          ((-1 : ℝ) ^ (i - j) * ((n - i - j).choose (d - i) : ℝ) *
            ((d - j).choose (i - j) : ℝ)) := fun i hi ↦ by
    obtain ⟨hji, hid⟩ := Finset.mem_Icc.mp hi
    have hnat :
        (((k - i).choose (d - i) ^ 2 * (k - j).choose (k - i) *
            (n - i - j).choose (k - i) : ℕ) : ℝ) =
          (((k - j).choose (d - j) * (n - d - j).choose (k - d) *
              (n - i - j).choose (d - i) * (d - j).choose (i - j) : ℕ) : ℝ) := by
      exact_mod_cast alt_binomial_term_nat hji hid hdk h2k
    push_cast at hnat
    have hpow : (-1 : ℝ) ^ i = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hji]
    calc
      (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
            ((k - j).choose (k - i) : ℝ) * ((n - i - j).choose (k - i) : ℝ)
          = (-1 : ℝ) ^ i * (((k - i).choose (d - i) : ℝ) ^ 2 *
              ((k - j).choose (k - i) : ℝ) * ((n - i - j).choose (k - i) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j) *
            (((k - j).choose (d - j) : ℝ) * ((n - d - j).choose (k - d) : ℝ) *
              ((n - i - j).choose (d - i) : ℝ) * ((d - j).choose (i - j) : ℝ)) := by
          rw [hpow, hnat]
      _ = (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) * ((n - d - j).choose (k - d) : ℝ) *
            ((-1 : ℝ) ^ (i - j) * ((n - i - j).choose (d - i) : ℝ) *
              ((d - j).choose (i - j) : ℝ)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex :
      ∑ i ∈ Finset.Icc j d,
          (-1 : ℝ) ^ (i - j) * ((n - i - j).choose (d - i) : ℝ) *
            ((d - j).choose (i - j) : ℝ) =
        (Johnson.altVandermonde (n - d - j) (d - j) (d - j) : ℝ) := by
    rw [show Finset.Icc j d = Finset.Ico j (d + 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, Johnson.altVandermonde_def]
    push_cast
    rw [show d + 1 - j = d - j + 1 by omega]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Nat.add_sub_cancel_left j u,
      show n - (j + u) - j = n - d - j + (d - j) - u by omega,
      show d - (j + u) = d - j - u by omega]
  rw [hreindex, Johnson.altVandermonde_eval]
  have hnotlt : ¬ (n - d - j < d - j) := by omega
  simp only [hnotlt, ↓reduceIte, show n - d - j - (d - j) + (d - j) = n - d - j by omega]
  push_cast
  ring

/-! ### 4. Disjointness quadratic form and minimum $d$-degree inequality (`\label{lem2}`) -/

/-- Exact spectral expansion of the disjointness quadratic form
`⟪inclOp d k (sliceIndicator k ℱ), disjOp d d (inclOp d k (sliceIndicator k ℱ))⟫`
in terms of the harmonic projections `harmonicProj k j (sliceIndicator k ℱ)`. -/
theorem disjOp_inclOp_sliceIndicator_eq {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hdk : d < k) (h2k : 2 * k ≤ Fintype.card α) :
    ⟪Johnson.inclOp d k (Johnson.sliceIndicator k ℱ),
        Johnson.disjOp d d (Johnson.inclOp d k (Johnson.sliceIndicator k ℱ))⟫ =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (k - d) : ℝ) *
          ‖Johnson.harmonicProj k j (Johnson.sliceIndicator k ℱ)‖ ^ 2 := by
  set v := Johnson.sliceIndicator k ℱ
  rw [Johnson.inner_disjOp_self_eq_sum_norm_sq_inclOp]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ i * ‖Johnson.inclOp i d (Johnson.inclOp d k v)‖ ^ 2 =
        ∑ j ∈ Finset.range (d + 1),
          if j ≤ i then
            (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
              ((k - j).choose (k - i) : ℝ) * ((Fintype.card α - i - j).choose (k - i) : ℝ) *
              ‖Johnson.harmonicProj k j v‖ ^ 2
          else 0 := fun i hi ↦ by
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Johnson.inclOp_comp_inclOp hid, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      mul_pow, Johnson.norm_sq_inclOp_eq_sum_harmonicProj h2k (by omega : i ≤ k) v, mul_sum,
      mul_sum]
    rw [← Finset.sum_filter,
      show (Finset.range (d + 1)).filter (· ≤ i) = Finset.range (i + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter,
    show (Finset.range (d + 1)).filter (j ≤ ·) = Finset.Icc j d by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega]
  simp_rw [← Finset.sum_mul]
  rw [alt_binomial_identity hjd hdk h2k]

private lemma minDegree_quadForm_eq {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hdk : d < k) (h2k : 2 * k ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    ⟪Johnson.inclOp d k (Johnson.sliceIndicator k ℱ) -
          WithLp.toLp 2 (fun _ ↦ ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ)),
        Johnson.disjOp d d (Johnson.inclOp d k (Johnson.sliceIndicator k ℱ) -
          WithLp.toLp 2 (fun _ ↦ ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ)))⟫ =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (k - d) : ℝ) *
          ‖Johnson.harmonicProj k j (Johnson.sliceIndicator k ℱ)‖ ^ 2 -
        2 * ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          ((Fintype.card α - d).choose d : ℝ) * (k.choose d : ℝ) * (#ℱ : ℝ) +
        ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) ^ 2 *
          ((Fintype.card α).choose d : ℝ) * ((Fintype.card α - d).choose d : ℝ) := by
  set n := Fintype.card α
  set m : ℝ := ((n - d - 1).choose (k - d - 1) : ℝ)
  set w : Johnson.Space α d := Johnson.inclOp d k (Johnson.sliceIndicator k ℱ)
  set e : Johnson.Space α d := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hme : WithLp.toLp 2 (fun _ : Johnson.Slice α d ↦ m) = m • e := by
    ext S; simp [e]
  have he_disj : ∀ S : Johnson.Slice α d,
      Johnson.disjOp d d e S = ((n - d).choose d : ℝ) := fun S ↦ by
    rw [Johnson.disjOp_apply]
    have hfilter :
        (∑ T : Johnson.Slice α d, if Disjoint S.1 T.1 then e T else 0) =
          (#(Finset.univ.filter fun T : Johnson.Slice α d ↦
            ∅ ⊆ T.1 ∧ T.1 ⊆ Finset.univ \ S.1) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_subset,
        Finset.subset_sdiff, Finset.subset_univ, disjoint_comm]
    rw [hfilter, Johnson.card_slice_filter_subset (Finset.empty_subset _) d, Finset.card_empty,
      Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ, S.2]
    simp [n]
  have hw_sum : ∑ S : Johnson.Slice α d, w S = (k.choose d : ℝ) * (#ℱ : ℝ) := by
    have hbij :
        ∑ S : Johnson.Slice α d, w S =
          ∑ S ∈ (Finset.univ : Finset α).powersetCard d, (#(ℱ.starAt S) : ℝ) := by
      refine Finset.sum_bij (fun S _ ↦ S.1) (fun S _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ S.1, S.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro S hS
        exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩
      · intro S _
        exact Johnson.inclOp_sliceIndicator_apply hsz S
    rw [hbij]
    exact_mod_cast Finset.sum_card_starAt_powersetCard hsz
  have hw_e : ⟪w, Johnson.disjOp d d e⟫ = ((n - d).choose d : ℝ) * (k.choose d : ℝ) * (#ℱ : ℝ) := by
    rw [Johnson.inner_space_eq]
    simp_rw [he_disj]
    rw [← Finset.sum_mul, hw_sum]
    ring
  have he_w : ⟪e, Johnson.disjOp d d w⟫ = ((n - d).choose d : ℝ) * (k.choose d : ℝ) * (#ℱ : ℝ) := by
    rw [Johnson.inner_space_eq]
    have hsymm :
        ∑ S : Johnson.Slice α d, e S * Johnson.disjOp d d w S =
          ∑ T : Johnson.Slice α d, w T * Johnson.disjOp d d e T := by
      simp only [Johnson.disjOp_apply, e, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [disjoint_comm]
      split_ifs <;> ring
    rw [hsymm, ← Johnson.inner_space_eq, hw_e]
  have he_e : ⟪e, Johnson.disjOp d d e⟫ = (n.choose d : ℝ) * ((n - d).choose d : ℝ) := by
    rw [Johnson.inner_space_eq]
    simp_rw [he_disj]
    simp [e, n]
  rw [hme, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    conj_trivial, disjOp_inclOp_sliceIndicator_eq hdk h2k, hw_e, he_w, he_e]
  dsimp only [n]
  ring

private lemma quadForm_disjOp_nonneg {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {u : Johnson.Space α d} (hu : ∀ S : Johnson.Slice α d, 0 ≤ u S) :
    0 ≤ ⟪u, Johnson.disjOp d d u⟫ := by
  rw [Johnson.inner_space_eq]
  refine Finset.sum_nonneg fun S _ ↦ mul_nonneg (hu S) ?_
  rw [Johnson.disjOp_apply]
  exact Finset.sum_nonneg fun T _ ↦ by split_ifs <;> [exact hu T; exact le_rfl]

/-- Minimum `d`-degree spectral inequality: if `ℱ` is `k`-sized and
`(Fintype.card α - d - 1).choose (k - d - 1) ≤ ℱ.minDegreeAt d` (`d < k`, `2 * k ≤ Fintype.card α`),
then the harmonic-projection quadratic expression is nonnegative. -/
theorem spectral_minDegree_ineq {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hdk : d < k) (h2k : 2 * k ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hdeg : (Fintype.card α - d - 1).choose (k - d - 1) ≤ ℱ.minDegreeAt d) :
    0 ≤
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (k - d) : ℝ) *
          ‖Johnson.harmonicProj k j (Johnson.sliceIndicator k ℱ)‖ ^ 2 -
        2 * ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          ((Fintype.card α - d).choose d : ℝ) * (k.choose d : ℝ) * (#ℱ : ℝ) +
        ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) ^ 2 *
          ((Fintype.card α).choose d : ℝ) * ((Fintype.card α - d).choose d : ℝ) := by
  rw [← minDegree_quadForm_eq hdk h2k hsz]
  refine quadForm_disjOp_nonneg fun S ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply,
    Johnson.inclOp_sliceIndicator_apply hsz S, sub_nonneg]
  exact_mod_cast hdeg.trans (Finset.minDegreeAt_le_card_starAt ℱ S.2)

/-- Strict minimum `d`-degree spectral inequality: if `ℱ` is `k`-sized and
`(Fintype.card α - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d` (`d < k`, `2 * k ≤ Fintype.card α`),
then the harmonic-projection quadratic expression is strictly positive. -/
theorem spectral_minDegree_ineq_strict {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hdk : d < k) (h2k : 2 * k ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hdeg : (Fintype.card α - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d) :
    0 <
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * ((k - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (d - j) : ℝ) *
          ((Fintype.card α - d - j).choose (k - d) : ℝ) *
          ‖Johnson.harmonicProj k j (Johnson.sliceIndicator k ℱ)‖ ^ 2 -
        2 * ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          ((Fintype.card α - d).choose d : ℝ) * (k.choose d : ℝ) * (#ℱ : ℝ) +
        ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) ^ 2 *
          ((Fintype.card α).choose d : ℝ) * ((Fintype.card α - d).choose d : ℝ) := by
  rw [← minDegree_quadForm_eq hdk h2k hsz]
  set u : Johnson.Space α d :=
    Johnson.inclOp d k (Johnson.sliceIndicator k ℱ) -
      WithLp.toLp 2 (fun _ ↦ ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ))
  have hu_pos : ∀ S : Johnson.Slice α d, 0 < u S := fun S ↦ by
    simp only [u, WithLp.ofLp_sub, Pi.sub_apply,
      Johnson.inclOp_sliceIndicator_apply hsz S, sub_pos]
    exact_mod_cast hdeg.trans_le (Finset.minDegreeAt_le_card_starAt ℱ S.2)
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
    (n := d) (by rw [Finset.card_univ]; omega)
  obtain ⟨T0, hT0sub, hT0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α) \ S0)
    (n := d)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ S0), Finset.card_univ, hS0]; omega)
  have hdisj : Disjoint S0 T0 := disjoint_sdiff_self_right.mono_right hT0sub
  let S : Johnson.Slice α d := ⟨S0, hS0⟩
  let T : Johnson.Slice α d := ⟨T0, hT0⟩
  rw [Johnson.inner_space_eq]
  have hS_pos : 0 < u S * Johnson.disjOp d d u S := by
    refine mul_pos (hu_pos S) ?_
    rw [Johnson.disjOp_apply]
    exact Finset.sum_pos' (fun R _ ↦ by split_ifs <;> [exact (hu_pos R).le; exact le_rfl])
      ⟨T, Finset.mem_univ T, by simp [S, T, hdisj, hu_pos T]⟩
  exact Finset.sum_pos' (fun R _ ↦ mul_nonneg (hu_pos R).le (by
    rw [Johnson.disjOp_apply]
    exact Finset.sum_nonneg fun Q _ ↦ by split_ifs <;> [exact (hu_pos Q).le; exact le_rfl]))
    ⟨S, Finset.mem_univ S, hS_pos⟩

/-! ### 5. Non-vacuity witness on `Fin 5` -/

/-- Joint non-vacuity witness on `Fin 5` (`k = 2`, `d = 1`, under standard Lean axioms):
1. `ℱ := Finset.starFamily (0 : Fin 5) 2` has cardinality `4` and jointly satisfies both
   `spectral_intersecting_ineq` and `spectral_minDegree_ineq`.
2. Equality holds in `choose_ratio_eq_choose_iff` at `(n, k, d) = (5, 2, 1)`, and strict
   inequality holds at `(6, 2, 1)`.
3. The complete `2`-slice `𝒢 := (Finset.univ : Finset (Fin 5)).powersetCard 2` satisfies
   `spectral_minDegree_ineq_strict`. -/
theorem spectral_ineq_witness_fin_five :
    let ℱ : Finset (Finset (Fin 5)) := Finset.starFamily (0 : Fin 5) 2;
    let 𝒢 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 2;
    #ℱ = 4 ∧
      (((5 - 2 - 1 - 1).choose (2 - 1 - 1) : ℝ) =
        ((2 - 1 : ℝ) / (5 - 2 : ℝ)) * ((5 - 2).choose 2 : ℝ)) ∧
      (((6 - 2 - 1 - 1).choose (2 - 1 - 1) : ℝ) <
        ((2 - 1 : ℝ) / (6 - 2 : ℝ)) * ((6 - 2).choose 2 : ℝ)) ∧
      -(((2 - 1 : ℝ) / (Fintype.card (Fin 5) - 2 : ℝ)) *
          ((Fintype.card (Fin 5) - 2).choose 2 : ℝ)) * (#ℱ : ℝ) +
        ∑ i ∈ Finset.range (1 + 1),
          (((2 - 1 : ℝ) / (Fintype.card (Fin 5) - 2 : ℝ)) *
              ((Fintype.card (Fin 5) - 2).choose 2 : ℝ) +
            (-1 : ℝ) ^ i * ((Fintype.card (Fin 5) - 2 - i).choose (2 - i) : ℝ)) *
            ‖Johnson.harmonicProj 2 i (Johnson.sliceIndicator 2 ℱ)‖ ^ 2 ≤ 0 ∧
      0 ≤
        ∑ j ∈ Finset.range (1 + 1),
          (-1 : ℝ) ^ j * ((2 - j).choose (1 - j) : ℝ) *
            ((Fintype.card (Fin 5) - 1 - j).choose (1 - j) : ℝ) *
            ((Fintype.card (Fin 5) - 1 - j).choose (2 - 1) : ℝ) *
            ‖Johnson.harmonicProj 2 j (Johnson.sliceIndicator 2 ℱ)‖ ^ 2 -
          2 * ((Fintype.card (Fin 5) - 1 - 1).choose (2 - 1 - 1) : ℝ) *
            ((Fintype.card (Fin 5) - 1).choose 1 : ℝ) * (((2 : ℕ).choose 1) : ℝ) * (#ℱ : ℝ) +
          ((Fintype.card (Fin 5) - 1 - 1).choose (2 - 1 - 1) : ℝ) ^ 2 *
            ((Fintype.card (Fin 5)).choose 1 : ℝ) *
            ((Fintype.card (Fin 5) - 1).choose 1 : ℝ) ∧
      0 <
        ∑ j ∈ Finset.range (1 + 1),
          (-1 : ℝ) ^ j * ((2 - j).choose (1 - j) : ℝ) *
            ((Fintype.card (Fin 5) - 1 - j).choose (1 - j) : ℝ) *
            ((Fintype.card (Fin 5) - 1 - j).choose (2 - 1) : ℝ) *
            ‖Johnson.harmonicProj 2 j (Johnson.sliceIndicator 2 𝒢)‖ ^ 2 -
          2 * ((Fintype.card (Fin 5) - 1 - 1).choose (2 - 1 - 1) : ℝ) *
            ((Fintype.card (Fin 5) - 1).choose 1 : ℝ) * (((2 : ℕ).choose 1) : ℝ) * (#𝒢 : ℝ) +
          ((Fintype.card (Fin 5) - 1 - 1).choose (2 - 1 - 1) : ℝ) ^ 2 *
            ((Fintype.card (Fin 5)).choose 1 : ℝ) *
            ((Fintype.card (Fin 5) - 1).choose 1 : ℝ) := by
  intro ℱ 𝒢
  have hℱ_sz : (ℱ : Set (Finset (Fin 5))).Sized 2 := fun _A hA ↦ (Finset.mem_starFamily.mp hA).1
  have hℱ_int : (ℱ : Set (Finset (Fin 5))).Intersecting := fun _A hA _B hB ↦
    Finset.not_disjoint_iff.mpr
      ⟨0, (Finset.mem_starFamily.mp hA).2, (Finset.mem_starFamily.mp hB).2⟩
  have h𝒢_sz : (𝒢 : Set (Finset (Fin 5))).Sized 2 := fun _A hA ↦
    (Finset.mem_powersetCard.mp hA).2
  have hmin_eq := Finset.minDegreeAt_witness_fin_five
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · have heq := (choose_ratio_eq_choose_iff (n := 5) (k := 2) (d := 1)
      le_rfl (by decide) (by decide)).mpr rfl
    norm_num at heq ⊢
  · have hle := choose_ratio_ge_choose (n := 6) (k := 2) (d := 1) le_rfl (by decide) (by decide)
    have hne := choose_ratio_eq_choose_iff (n := 6) (k := 2) (d := 1) le_rfl (by decide) (by decide)
    norm_num at hle hne ⊢
    exact lt_of_le_of_ne hle (by simpa using hne)
  · simpa using spectral_intersecting_ineq (k := 2) (d := 1) le_rfl (by decide)
      (by simp) hℱ_sz hℱ_int
  · exact spectral_minDegree_ineq (k := 2) (d := 1) (by decide) (by simp) hℱ_sz
      (by rw [Fintype.card_fin, hmin_eq.1]; decide)
  · exact spectral_minDegree_ineq_strict (k := 2) (d := 1) (by decide) (by simp) h𝒢_sz
      (by rw [Fintype.card_fin, hmin_eq.2]; decide)

end Papers.arxiv_2407_14091
