module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2407_03660.MainTheorem

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Logarithmic Polynomial Structure of Residual Terms and Rational Ramanujan–Grosswald Identities

This module establishes two consequences of the general number-field modular transformation for
the Dedekind–Steen series $\mathfrak{F}_{K, 2k+1}(z)$, proved under standard Lean axioms:

1. **Logarithmic polynomial structure of higher-order residual terms**: on the open upper
   half-plane $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, the principal-branch relation
   $\log(-i z) = \log z - \frac{\pi}{2} i$ together with exact polar-order Laurent-coefficient
   extraction shows that for $k > 0$:
   * $\mathfrak{R}_0(z) = P(\log z)$ for a nonzero complex polynomial $P$ of exact degree $r_2$;
   * $\mathfrak{R}_{-(2j-1)}(z) = z^{2j-1} g(\log z)$ for $1 \le j \le k$, where $g$ is a nonzero
     complex polynomial of exact degree $r_1 + r_2 - 1$;
   * $\mathfrak{R}_{-2j}(z) = z^{2j} h(\log z)$ for $r_2 \ge 1$ and $1 \le j \le k - 1$, where
     $h$ is a nonzero complex polynomial of exact degree $r_2 - 1$.
2. **Specialization to $\mathbb{Q}$ (Grosswald's and Ramanujan's identities)**: explicit
   evaluations of the residual terms over $\mathbb{Q}$ in terms of Riemann zeta values and
   Bernoulli numbers, deduction of Grosswald's upper-half-plane transformation formula for all
   nonzero integers $k \in \mathbb{Z} \setminus \{0\}$ as well as its finite-sum-free modular
   form when $k < -1$, and Ramanujan's classical identity for $\zeta(2k + 1)$ across all positive
   pairs $\alpha, \beta > 0$ with $\alpha \beta = \pi^2$.

## Main declarations

* `Papers.arxiv_2407_03660.log_neg_I_mul_of_im_pos`: branch relation
  `Complex.log (-I * z) = Complex.log z - (π / 2) * I` on `{z : ℂ | 0 < z.im}`.
* `Papers.arxiv_2407_03660.exists_poly_log_resTermZero`,
  `Papers.arxiv_2407_03660.exists_poly_log_resTermNegOdd`,
  `Papers.arxiv_2407_03660.exists_poly_log_resTermNegEven`: existence of nonzero polynomials in
  `Complex.log z` of exact `natDegree` equal to `nrComplexPlaces K`,
  `nrRealPlaces K + nrComplexPlaces K - 1`, and `nrComplexPlaces K - 1` representing the higher
  order residual terms on `{z : ℂ | 0 < z.im}`.
* `Papers.arxiv_2407_03660.resTermZero_rat`, `Papers.arxiv_2407_03660.resTermOne_rat`,
  `Papers.arxiv_2407_03660.resTermNegOdd_rat`: closed-form rational evaluations of
  $\mathfrak{R}_0(z)$, $\mathfrak{R}_1(z)$, and $\mathfrak{R}_{-(2j-1)}(z)$.
* `Papers.arxiv_2407_03660.grosswald_identity` and
  `Papers.arxiv_2407_03660.grosswald_identity_of_lt_neg_one`: Grosswald's identity for all
  `k ≠ 0` and its finite-sum-free specialization for `k < -1`.
* `Papers.arxiv_2407_03660.ramanujanH`, `Papers.arxiv_2407_03660.ramanujanH_def`,
  `Papers.arxiv_2407_03660.ramanujanH_eq_grosswaldSeries`, and
  `Papers.arxiv_2407_03660.ramanujan_formula`: Ramanujan's series $H_{2k+1}(x)$ and Ramanujan's
  identity for $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2$ and $k \in \mathbb{Z}
  \setminus \{0\}$.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  * Remark 1 (lines 358–363) and Section 4 discussion (`\eqref{residue at -(2j-1)}`,
    `\eqref{residue at -2j}`, lines 992–999): `log_neg_I_mul_of_im_pos`,
    `exists_poly_log_resTermZero`, `exists_poly_log_resTermNegOdd`,
    `exists_poly_log_resTermNegEven`.
  * Corollary 2.2 (`\label{When F equals Q}`, lines 366–368; proof lines 1081–1106) and
    Introduction identities `\eqref{Ramanujan's Formula}`, `\eqref{Grosswald identity}`,
    `\eqref{Grosswald's id without finite sum}` (lines 136–193): `resTermZero_rat`,
    `resTermOne_rat`, `resTermNegOdd_rat`, `grosswald_identity`,
    `grosswald_identity_of_lt_neg_one`, `ramanujanH`, `ramanujanH_def`,
    `ramanujanH_eq_grosswaldSeries`, `ramanujan_formula`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti.LFunctions
open scoped BigOperators Topology

/-! ### Logarithmic polynomial structure of higher-order residual terms -/

/-- Principal-branch logarithm identity on the open upper half-plane: for `z : ℂ` with
`0 < z.im`, rotating by `-I` shifts the argument into `(-π / 2, π / 2)` without crossing the
branch cut, so `log (-I * z) = log z - (π / 2) * I`. -/
theorem log_neg_I_mul_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-Complex.I * z) = Complex.log z - (Real.pi / 2 : ℂ) * Complex.I := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsin_pos : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz hnz
  have hz_arg_pos : 0 < z.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h0 ↦ by simp [← h0] at hsin_pos
  have hz_arg_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi ↦ by simp [hpi] at hsin_pos
  set φ : ℝ := z.arg - Real.pi / 2
  have hpolar : (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = -Complex.I * z := by
    rw [show (φ : ℂ) * Complex.I =
        (z.arg : ℂ) * Complex.I + (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          dsimp [φ]; push_cast; ring,
      Complex.exp_add,
      show Complex.exp ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I by
        rw [Complex.exp_mul_I]; simp]
    linear_combination -Complex.I * Complex.norm_mul_exp_arg_mul_I z
  have harg : (-Complex.I * z).arg = φ := by
    rw [← hpolar, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hnz ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hnorm : ‖-Complex.I * z‖ = ‖z‖ := by simp
  apply Complex.ext
  · rw [Complex.log_re, hnorm, Complex.sub_re, Complex.log_re]
    simp
  · rw [Complex.log_im, harg, Complex.sub_im, Complex.log_im]
    dsimp [φ]
    simp

private lemma nrReal_add_two_nrComplex_eq_rank (K : Type*) [Field K] [NumberField K] :
    nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := by
  simpa [nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
    card_add_two_mul_card_eq_rank K

private lemma one_le_nrReal_add_nrComplex_nf (K : Type*) [Field K] [NumberField K] :
    1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have := nrReal_add_two_nrComplex_eq_rank K
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma coeff_finset_sum_range (f : ℕ → Polynomial ℂ) (k n : ℕ) :
    (∑ j ∈ Finset.range k, f j).coeff n = ∑ j ∈ Finset.range k, (f j).coeff n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_range (f : ℕ → Polynomial ℂ) (k : ℕ) (x : ℂ) :
    (∑ j ∈ Finset.range k, f j).eval x = ∑ j ∈ Finset.range k, (f j).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]

private lemma exists_poly_log_residue_of_meromorphicOrderAt_eq_neg
    (K : Type*) [Field K] [NumberField K] (k : ℤ) {s₀ c : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hc : c ≠ 0)
    (hord : meromorphicOrderAt (lambdaProd K k) s₀ = (-(m : ℤ) : WithTop ℤ)) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree = m - 1 ∧
      ∀ z : ℂ, 0 < z.im →
        c * ((-Complex.I * z) ^ (-s₀))⁻¹ *
          TauCeti.Contour.residue
            (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ =
          P.eval (Complex.log z) := by
  have hmero : MeromorphicAt (lambdaProd K k) s₀ :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt
  obtain ⟨φ, hφ_an, hφ0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hord
  have heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * lambdaProd K k s = φ s := by
    filter_upwards [hfg, self_mem_nhdsWithin] with s hs hne
    rw [hs, smul_eq_mul, zpow_neg, zpow_natCast,
      mul_inv_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]
  set α : ℂ := -((Real.pi / 2 : ℂ) * Complex.I)
  let a : ℕ → ℂ := fun j ↦
    c * ((m - 1).factorial : ℂ)⁻¹ * ((m - 1).choose j : ℂ) *
      iteratedDeriv (m - 1 - j) φ s₀ * (-1 : ℂ) ^ j
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.range m, Polynomial.C (a j) * (Polynomial.X + Polynomial.C α) ^ j
  have hdeg_le : P.natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp [P]
    rw [coeff_finset_sum_range]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul]
    have hj_lt : ((Polynomial.X + Polynomial.C α) ^ j).natDegree < n := by
      rw [Polynomial.natDegree_pow_X_add_C]
      have := Finset.mem_range.mp hj
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_lt, mul_zero]
  have hcoeff_top : P.coeff (m - 1) ≠ 0 := by
    have hm_succ : m = m - 1 + 1 := by omega
    have hsplit : P = ∑ j ∈ Finset.range (m - 1),
        Polynomial.C (a j) * (Polynomial.X + Polynomial.C α) ^ j +
        Polynomial.C (a (m - 1)) * (Polynomial.X + Polynomial.C α) ^ (m - 1) := by
      dsimp [P]
      conv_lhs => arg 1; rw [hm_succ]
      exact Finset.sum_range_succ _ _
    rw [hsplit, Polynomial.coeff_add, coeff_finset_sum_range]
    have hlow : ∑ j ∈ Finset.range (m - 1),
        (Polynomial.C (a j) * (Polynomial.X + Polynomial.C α) ^ j).coeff (m - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hj_lt : ((Polynomial.X + Polynomial.C α) ^ j).natDegree < m - 1 := by
        rw [Polynomial.natDegree_pow_X_add_C]
        exact Finset.mem_range.mp hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_lt, mul_zero]
    have hmonic : ((Polynomial.X + Polynomial.C α) ^ (m - 1)).coeff (m - 1) = 1 := by
      have hlc := Polynomial.leadingCoeff_pow_X_add_C α (m - 1)
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_pow_X_add_C] at hlc
    rw [hlow, zero_add, Polynomial.coeff_C_mul, hmonic, mul_one]
    dsimp [a]
    rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero, mul_one]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hc ?_) hφ0)
      (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hP_ne : P ≠ 0 := fun h0 ↦ hcoeff_top (by simp [h0])
  have hP_deg : P.natDegree = m - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_top
  refine ⟨P, hP_ne, hP_deg, fun z hz ↦ ?_⟩
  have hu : -Complex.I * z ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (fun h ↦ by simp [h] at hz)
  have hcpow_ne : (-Complex.I * z) ^ (-s₀) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hu)
  rw [residue_lambdaProd_mul_cpow_eq_sum K k hm hφ_an heq hz]
  set S : ℂ := ∑ j ∈ Finset.range m,
    ((m - 1).choose j : ℂ) * iteratedDeriv (m - 1 - j) φ s₀ *
      (-Complex.log (-Complex.I * z)) ^ j
  have hcancel : c * ((-Complex.I * z) ^ (-s₀))⁻¹ *
      (((m - 1).factorial : ℂ)⁻¹ * (-Complex.I * z) ^ (-s₀) * S) =
      c * ((m - 1).factorial : ℂ)⁻¹ * S := by
    calc
      c * ((-Complex.I * z) ^ (-s₀))⁻¹ *
          (((m - 1).factorial : ℂ)⁻¹ * (-Complex.I * z) ^ (-s₀) * S)
        = c * ((m - 1).factorial : ℂ)⁻¹ *
            (((-Complex.I * z) ^ (-s₀))⁻¹ * (-Complex.I * z) ^ (-s₀)) * S := by ring
      _ = c * ((m - 1).factorial : ℂ)⁻¹ * S := by rw [inv_mul_cancel₀ hcpow_ne, mul_one]
  rw [hcancel]
  dsimp [S, P]
  rw [Finset.mul_sum, eval_finset_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [log_neg_I_mul_of_im_pos hz, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  dsimp [a, α]
  have hlog : -(Complex.log z - (Real.pi / 2 : ℂ) * Complex.I) =
      (-1 : ℂ) * (Complex.log z + -((Real.pi / 2 : ℂ) * Complex.I)) := by ring
  rw [hlog, mul_pow]
  ring

private lemma meromorphicOrderAt_lambdaProd_zero_eq_of_pos (K : Type*) [Field K] [NumberField K]
    {k : ℤ} (hk : 0 < k) :
    meromorphicOrderAt (lambdaProd K k) 0 =
      (-((nrComplexPlaces K + 1 : ℕ) : ℤ) : WithTop ℤ) := by
  have h := meromorphicOrderAt_lambdaProd_int K k 0
  rw [Int.cast_zero] at h
  rw [h,
    show (-((nrComplexPlaces K + 1 : ℕ) : ℤ) : WithTop ℤ) =
      ((-(nrComplexPlaces K + 1 : ℤ) : ℤ) : WithTop ℤ) by simp,
    WithTop.coe_inj]
  have hd := nrReal_add_two_nrComplex_eq_rank K
  have h1 := one_le_nrReal_add_nrComplex_nf K
  have hne1 : (0 : ℤ) + 2 * k + 1 ≠ 1 := by omega
  have hne0 : (0 : ℤ) + 2 * k + 1 ≠ 0 := by omega
  have hnlt : ¬ ((0 : ℤ) + 2 * k + 1 < 0) := by omega
  simp only [le_refl, zero_ne_one, hne1, hne0, hnlt, ↓reduceIte]
  omega

/-- For any number field `K` and integer `k > 0`, there exists a nonzero polynomial
`P : Polynomial ℂ` of exact degree `nrComplexPlaces K` such that
`resTermZero K k z = P.eval (Complex.log z)` for all `z` in the open upper half-plane. -/
theorem exists_poly_log_resTermZero (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : 0 < k) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree = nrComplexPlaces K ∧
      ∀ z : ℂ, 0 < z.im → resTermZero K k z = P.eval (Complex.log z) := by
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ :=
    exists_poly_log_residue_of_meromorphicOrderAt_eq_neg K k (s₀ := 0) (c := 1)
      (m := nrComplexPlaces K + 1) (Nat.succ_pos _) one_ne_zero
      (meromorphicOrderAt_lambdaProd_zero_eq_of_pos K hk)
  refine ⟨P, hP_ne, by simpa using hP_deg, fun z hz ↦ ?_⟩
  have h := hP_eval z hz
  rw [neg_zero, Complex.cpow_zero, inv_one, one_mul, one_mul, ← resTermZero_eq_residue K hk hz]
    at h
  exact h

private lemma meromorphicOrderAt_lambdaProd_negOdd_eq (K : Type*) [Field K] [NumberField K]
    {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) :
    meromorphicOrderAt (lambdaProd K k) (-(2 * (j : ℂ) - 1)) =
      (-((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) := by
  set n : ℤ := -(2 * (j : ℤ) - 1)
  have hcast : (-(2 * (j : ℂ) - 1)) = (n : ℂ) := by simp [n]
  rw [hcast, meromorphicOrderAt_lambdaProd_int K k n,
    show (-((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) =
      ((-(nrRealPlaces K + nrComplexPlaces K : ℤ) : ℤ) : WithTop ℤ) by simp,
    WithTop.coe_inj]
  have hd := nrReal_add_two_nrComplex_eq_rank K
  have hn_le : n ≤ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_lt : n < 0 := by omega
  have hodd : ¬ Even (-n).toNat := by
    rintro ⟨t, ht⟩
    have : (-n).toNat = 2 * j - 1 := by omega
    omega
  have hs1 : n + 2 * k + 1 ≠ 1 := by omega
  have hs0 : n + 2 * k + 1 ≠ 0 := by omega
  have hslt : ¬ (n + 2 * k + 1 < 0) := by omega
  simp only [hn_le, hn1, hn0, hn_lt, hodd, hs1, hs0, hslt, ↓reduceIte]
  omega

/-- For any number field `K`, integer `k`, and index `1 ≤ j` with `(j : ℤ) ≤ k`, there exists a
nonzero polynomial `g : Polynomial ℂ` of exact degree `nrRealPlaces K + nrComplexPlaces K - 1`
such that `resTermNegOdd K k j z = z ^ (2 * j - 1) * g.eval (Complex.log z)` on the open upper
half-plane. -/
theorem exists_poly_log_resTermNegOdd (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ g.natDegree = nrRealPlaces K + nrComplexPlaces K - 1 ∧
      ∀ z : ℂ, 0 < z.im →
        resTermNegOdd K k j z = z ^ (2 * j - 1) * g.eval (Complex.log z) := by
  set c : ℂ := (-Complex.I) ^ (2 * j - 1)
  have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨g, hg_ne, hg_deg, hg_eval⟩ :=
    exists_poly_log_residue_of_meromorphicOrderAt_eq_neg K k
      (s₀ := -(2 * (j : ℂ) - 1)) (c := c)
      (m := nrRealPlaces K + nrComplexPlaces K) (one_le_nrReal_add_nrComplex_nf K) hc
      (meromorphicOrderAt_lambdaProd_negOdd_eq K hj1 hjk)
  refine ⟨g, hg_ne, hg_deg, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hexp : -(-(2 * (j : ℂ) - 1)) = ((2 * j - 1 : ℕ) : ℂ) := by
    have hle : 1 ≤ 2 * j := by omega
    rw [neg_neg, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcpow : (-Complex.I * z) ^ (-(-(2 * (j : ℂ) - 1))) = c * z ^ (2 * j - 1) := by
    rw [hexp, Complex.cpow_natCast, mul_pow]
  have h := hg_eval z hz
  rw [hcpow, ← resTermNegOdd_eq_residue K hj1 hjk hz] at h
  have hzpow : z ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ hz0
  rw [← h]
  field_simp [hc, hzpow]

private lemma meromorphicOrderAt_lambdaProd_negEven_eq (K : Type*) [Field K] [NumberField K]
    {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) :
    meromorphicOrderAt (lambdaProd K k) (-2 * (j : ℂ)) =
      (-((nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) := by
  set n : ℤ := -2 * (j : ℤ)
  have hcast : (-2 * (j : ℂ)) = (n : ℂ) := by simp [n]
  rw [hcast, meromorphicOrderAt_lambdaProd_int K k n,
    show (-((nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) =
      ((-(nrComplexPlaces K : ℤ) : ℤ) : WithTop ℤ) by simp,
    WithTop.coe_inj]
  have hd := nrReal_add_two_nrComplex_eq_rank K
  have hn_le : n ≤ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_lt : n < 0 := by omega
  have hev : Even (-n).toNat := ⟨j, by omega⟩
  have hs1 : n + 2 * k + 1 ≠ 1 := by omega
  have hs0 : n + 2 * k + 1 ≠ 0 := by omega
  have hslt : ¬ (n + 2 * k + 1 < 0) := by omega
  simp only [hn_le, hn1, hn0, hn_lt, hev, hs1, hs0, hslt, ↓reduceIte]
  omega

/-- For any number field `K` with `1 ≤ nrComplexPlaces K`, integer `k`, and index `1 ≤ j` with
`(j : ℤ) ≤ k - 1`, there exists a nonzero polynomial `h : Polynomial ℂ` of exact degree
`nrComplexPlaces K - 1` such that `resTermNegEven K k j z = z ^ (2 * j) * h.eval (Complex.log z)`
on the open upper half-plane. -/
theorem exists_poly_log_resTermNegEven (K : Type*) [Field K] [NumberField K]
    (hr₂ : 1 ≤ nrComplexPlaces K) {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) :
    ∃ h : Polynomial ℂ, h ≠ 0 ∧ h.natDegree = nrComplexPlaces K - 1 ∧
      ∀ z : ℂ, 0 < z.im →
        resTermNegEven K k j z = z ^ (2 * j) * h.eval (Complex.log z) := by
  set c : ℂ := (-1 : ℂ) ^ j
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)
  obtain ⟨h, hh_ne, hh_deg, hh_eval⟩ :=
    exists_poly_log_residue_of_meromorphicOrderAt_eq_neg K k
      (s₀ := -2 * (j : ℂ)) (c := c) (m := nrComplexPlaces K) hr₂ hc
      (meromorphicOrderAt_lambdaProd_negEven_eq K hj1 hjk)
  refine ⟨h, hh_ne, hh_deg, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hexp : -(-2 * (j : ℂ)) = ((2 * j : ℕ) : ℂ) := by push_cast; ring
  have hcpow : (-Complex.I * z) ^ (-(-2 * (j : ℂ))) = c * z ^ (2 * j) := by
    rw [hexp, Complex.cpow_natCast, mul_pow, pow_mul (-Complex.I) 2 j,
      show (-Complex.I) ^ 2 = (-1 : ℂ) by norm_num]
  have hev := hh_eval z hz
  rw [hcpow, ← resTermNegEven_eq_residue K hj1 hjk hz] at hev
  have hzpow : z ^ (2 * j) ≠ 0 := pow_ne_zero _ hz0
  rw [← hev]
  field_simp [hc, hzpow]

/-! ### Explicit rational residual-term evaluations -/

private lemma nrRealPlaces_rat : nrRealPlaces ℚ = 1 :=
  nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma nrComplexPlaces_rat : nrComplexPlaces ℚ = 0 :=
  nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma not_int_of_ball_half (m : ℤ) {s : ℂ}
    (hball : s ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : s ≠ (m : ℂ)) (n : ℤ) : s ≠ (n : ℂ) := by
  rintro rfl
  have hmn : n ≠ m := fun h ↦ hne (by simp [h])
  rw [Metric.mem_ball, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hball
  push_cast at hball
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  linarith

private lemma analyticAt_cpow_neg_const {u : ℂ} (hu : u ≠ 0) (s₀ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ u ^ (-w)) s₀ := by
  have heq : (fun w : ℂ ↦ u ^ (-w)) = fun w : ℂ ↦ Complex.exp (-Complex.log u * w) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero hu]
    congr 1
    ring
  rw [heq]
  exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).analyticAt s₀

private lemma tendsto_sub_neg_nat_mul_Gamma (m : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (-(m : ℂ))) * Complex.Gamma s) (𝓝[≠] (-(m : ℂ)))
      (𝓝 (((-1 : ℂ) ^ m * (m.factorial : ℂ))⁻¹)) := by
  have hd := (Complex.hasDerivAt_inv_Gamma_neg_nat m).tendsto_slope_zero
  have hc : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  have hslope : Tendsto (fun s : ℂ ↦ (s - (-(m : ℂ)))⁻¹ * (Complex.Gamma s)⁻¹)
      (𝓝[≠] (-(m : ℂ))) (𝓝 ((-1 : ℂ) ^ m * (m.factorial : ℂ))) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ s - (-(m : ℂ))) (-(m : ℂ)) :=
      continuousAt_id.sub continuousAt_const
    have hmap : Tendsto (fun s : ℂ ↦ s - (-(m : ℂ))) (𝓝[≠] (-(m : ℂ))) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s hs ↦ sub_ne_zero.mpr hs⟩
    have hcomp := hd.comp hmap
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    dsimp [Function.comp]
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero,
      show -(m : ℂ) + (s - -(m : ℂ)) = s by ring]
  refine (hslope.inv₀ hc).congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  dsimp
  rw [mul_inv, inv_inv, inv_inv]

/-- Over `ℚ`, for `0 < k` and `0 < z.im`, the residual term at `s = 0` evaluates to the constant
`-1 / 2 * riemannZeta (2 * k + 1)`. -/
theorem resTermZero_rat {k : ℤ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.im) :
    resTermZero ℚ k z = -1 / 2 * riemannZeta (2 * (k : ℂ) + 1) := by
  rw [resTermZero_eq_residue ℚ hk hz]
  have hu : -Complex.I * z ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (fun h ↦ by simp [h] at hz)
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
  have h2k1_ne : (2 * (k : ℂ) + 1) ≠ 1 := by
    intro h
    have hre : 2 * (k : ℝ) + 1 = 1 := by simpa using congrArg Complex.re h
    have : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
    omega
  have hAn : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      AnalyticAt ℂ (fun w ↦ lambdaProd ℚ k w * (-Complex.I * z) ^ (-w)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int ℚ k
      (not_int_of_ball_half 0 (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg_const hu s)
  have hlim_G : Tendsto (fun s : ℂ ↦ (s - 0) * Complex.Gamma s) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_sub_neg_nat_mul_Gamma 0
  have hlim_ζ0 : Tendsto riemannZeta (𝓝[≠] 0) (𝓝 (-1 / 2 : ℂ)) := by
    simpa [riemannZeta_zero] using
      (differentiableAt_riemannZeta zero_ne_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ζk : Tendsto (fun s : ℂ ↦ riemannZeta (s + 2 * (k : ℂ) + 1)) (𝓝[≠] 0)
      (𝓝 (riemannZeta (2 * (k : ℂ) + 1))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ riemannZeta (s + 2 * (k : ℂ) + 1)) 0 := by
      refine ContinuousAt.comp (g := riemannZeta)
        (f := fun s : ℂ ↦ s + 2 * (k : ℂ) + 1) ?_
        ((continuousAt_id.add continuousAt_const).add continuousAt_const)
      simpa using (differentiableAt_riemannZeta h2k1_ne).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_pi : Tendsto (fun s : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg_const h2pi_ne 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_u : Tendsto (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg_const hu 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hlim_G.mul hlim_ζ0).mul hlim_ζk).mul hlim_pi).mul hlim_u
  have hlim : Tendsto (fun s : ℂ ↦ (s - 0) * (lambdaProd ℚ k s * (-Complex.I * z) ^ (-s)))
      (𝓝[≠] 0) (𝓝 (-1 / 2 * riemannZeta (2 * (k : ℂ) + 1))) := by
    rw [show (-1 / 2 * riemannZeta (2 * (k : ℂ) + 1) : ℂ) =
        1 * (-1 / 2) * riemannZeta (2 * (k : ℂ) + 1) * 1 * 1 by ring]
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    have hnotint := not_int_of_ball_half 0 (by simpa using hball) (by simpa using hne)
    have hs1 : s ≠ 1 := by simpa using hnotint 1
    have hs2 : s + 2 * (k : ℂ) + 1 ≠ 1 :=
      fun h ↦ hnotint (-2 * k) (by push_cast; linear_combination h)
    rw [lambdaProd_eq_of_ne_poles ℚ k hs1 hs2 (fun m ↦ by simpa using hnotint (-m)),
      Module.finrank_self, NumberField.discr_rat, dedekindZetaC_rat_eq_riemannZeta hs1,
      dedekindZetaC_rat_eq_riemannZeta hs2]
    simp only [pow_one, Int.natAbs_one, Nat.cast_one, div_one]
    ring
  exact residue_eq_of_tendsto_mul_sub hAn hlim

/-- Over `ℚ`, for any `k : ℕ` and `z : ℂ`, the simple-pole residual term at `s = 1` evaluates to
`(2 * π * I) ^ (2 * k + 1) / (2 * z) * (bernoulli (2 * k + 2) / (2 * k + 2)!)`. -/
theorem resTermOne_rat (k : ℕ) (z : ℂ) :
    resTermOne ℚ (k : ℤ) z =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) *
        ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ)) := by
  have h2k2_ne : (2 * ((k : ℤ) : ℂ) + 2) ≠ 1 := by
    intro h
    have hre : 2 * (k : ℝ) + 2 = 1 := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [resTermOne_def, dedekindZeta_residue_rat, Module.finrank_self, NumberField.discr_rat,
    dedekindZetaC_rat_eq_riemannZeta h2k2_ne,
    show (2 * ((k : ℤ) : ℂ) + 2) = 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_two_mul_nat (Nat.succ_ne_zero k),
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  simp only [Complex.ofReal_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one, pow_one,
    show 2 * (k + 1) = 2 * k + 2 by ring]
  have hI_pow : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
    rw [pow_add, pow_one, pow_mul Complex.I 2 k, Complex.I_sq]
  have hsign : (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k := by
    rw [show k + 1 + 1 = k + 2 by ring, pow_add]
    norm_num
  have hpi_split : (Real.pi : ℂ) ^ (2 * k + 2) = (Real.pi : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_add, pow_one]
  rw [hsign, hpi_split, mul_pow, mul_pow, hI_pow]
  have hcancel_pi : ∀ a : ℂ,
      a * (Real.pi : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * z)) =
        a * (Complex.I / (2 * z)) := fun a ↦ by
    rw [mul_assoc, ← mul_div_assoc, show 2 * (Real.pi : ℂ) * z = (Real.pi : ℂ) * (2 * z) by ring,
      mul_div_mul_left _ _ hpi_ne]
  calc
    (-1 : ℂ) ^ k * 2 ^ (2 * k + 1) * ((Real.pi : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ)) *
        (bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ) *
        (Complex.I / (2 * (Real.pi : ℂ) * z))
      = ((-1 : ℂ) ^ k * 2 ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1) *
          ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ))) * (Real.pi : ℂ) *
          (Complex.I / (2 * (Real.pi : ℂ) * z)) := by ring
    _ = ((-1 : ℂ) ^ k * 2 ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1) *
          ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ))) *
          (Complex.I / (2 * z)) := hcancel_pi _
    _ = 2 ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I) / (2 * z) *
          ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ)) := by ring

/-- Over `ℚ`, for `1 ≤ j ≤ k` and `0 < z.im`, the negative-odd residual term at `s = -(2j - 1)`
evaluates to `(2 * π * I) ^ (2 * k + 1) / (2 * z) * z ^ (2 * j) * (B_{2j} / (2j)!) *
(B_{2(k + 1 - j)} / (2(k + 1 - j))!)`. -/
theorem resTermNegOdd_rat {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {z : ℂ} (hz : 0 < z.im) :
    resTermNegOdd ℚ (k : ℤ) j z =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) *
        (z ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (k + 1 - j)) : ℂ) / ((2 * (k + 1 - j)).factorial : ℂ))) := by
  rw [resTermNegOdd_eq_residue ℚ hj1 (by exact_mod_cast hjk) hz]
  set m : ℕ := 2 * j - 1
  set n : ℕ := k + 1 - j
  have hm_cast : (m : ℂ) = 2 * (j : ℂ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hs₀ : -(2 * (j : ℂ) - 1) = -(m : ℂ) := by rw [hm_cast]
  rw [hs₀]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hu : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
  have hn_ne : n ≠ 0 := by dsimp [n]; omega
  have hshift_val : -(m : ℂ) + 2 * ((k : ℤ) : ℂ) + 1 = 2 * (n : ℂ) := by
    have : -(m : ℤ) + 2 * (k : ℤ) + 1 = 2 * (n : ℤ) := by dsimp [m, n]; omega
    exact_mod_cast this
  have h2n_ne : (2 * (n : ℂ)) ≠ 1 := by
    intro h
    have hre : 2 * (n : ℝ) = 1 := by simpa using congrArg Complex.re h
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn_ne)
    linarith
  have hm_ne_one : -(m : ℂ) ≠ 1 := by
    intro h
    have hre : -(m : ℝ) = 1 := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hAn : ∀ᶠ s in 𝓝[≠] (-(m : ℂ)),
      AnalyticAt ℂ (fun w ↦ lambdaProd ℚ (k : ℤ) w * (-Complex.I * z) ^ (-w)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (-(m : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int ℚ (k : ℤ)
      (not_int_of_ball_half (-(m : ℤ)) (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg_const hu s)
  have hlim_G := tendsto_sub_neg_nat_mul_Gamma m
  have hlim_ζ1 : Tendsto riemannZeta (𝓝[≠] (-(m : ℂ))) (𝓝 (riemannZeta (-(m : ℂ)))) :=
    (differentiableAt_riemannZeta hm_ne_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ζ2 : Tendsto (fun s : ℂ ↦ riemannZeta (s + 2 * ((k : ℤ) : ℂ) + 1)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 (riemannZeta (2 * (n : ℂ)))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ riemannZeta (s + 2 * ((k : ℤ) : ℂ) + 1)) (-(m : ℂ)) := by
      refine ContinuousAt.comp (g := riemannZeta)
        (f := fun s : ℂ ↦ s + 2 * ((k : ℤ) : ℂ) + 1) ?_
        ((continuousAt_id.add continuousAt_const).add continuousAt_const)
      rw [hshift_val]
      exact (differentiableAt_riemannZeta h2n_ne).continuousAt
    rw [← hshift_val]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_pi : Tendsto (fun s : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-s)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 (((2 * Real.pi : ℝ) : ℂ) ^ (m : ℂ))) := by
    simpa [neg_neg] using
      (analyticAt_cpow_neg_const h2pi_ne (-(m : ℂ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim_u : Tendsto (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-Complex.I * z) ^ (m : ℂ))) := by
    simpa [neg_neg] using
      (analyticAt_cpow_neg_const hu (-(m : ℂ))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hlim_G.mul hlim_ζ1).mul hlim_ζ2).mul hlim_pi).mul hlim_u
  have hval : ((-1 : ℂ) ^ m * (m.factorial : ℂ))⁻¹ * riemannZeta (-(m : ℂ)) *
      riemannZeta (2 * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) ^ (m : ℂ) *
      (-Complex.I * z) ^ (m : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) *
        (z ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ))) := by
    rw [riemannZeta_neg_nat_eq_bernoulli m, riemannZeta_two_mul_nat hn_ne,
      Complex.cpow_natCast, Complex.cpow_natCast,
      show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl]
    have hm1 : m + 1 = 2 * j := by dsimp [m]; omega
    have hm1_cast : (m : ℂ) + 1 = ((2 * j : ℕ) : ℂ) := by exact_mod_cast hm1
    have hfac_2j : ((2 * j).factorial : ℂ) = ((2 * j : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [← hm1, Nat.factorial_succ, Nat.cast_mul]
    have hm_odd : (-1 : ℂ) ^ m = -1 := by
      have : m = 2 * (j - 1) + 1 := by dsimp [m]; omega
      rw [this, pow_add, pow_mul]; norm_num
    have hnegI_m : (-Complex.I) ^ m = (-1 : ℂ) ^ j * Complex.I := by
      have : m = 2 * (j - 1) + 1 := by dsimp [m]; omega
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [this, pow_add, pow_one, pow_mul (-Complex.I) 2 (j - 1),
        show (-Complex.I) ^ 2 = (-1 : ℂ) by norm_num]
      conv_rhs => rw [hj_eq, pow_add, pow_one]
      ring
    have h2_combine : (2 : ℂ) ^ (2 * n - 1) * (2 : ℂ) ^ m = (2 : ℂ) ^ (2 * k) := by
      rw [← pow_add, show 2 * n - 1 + m = 2 * k by dsimp [m, n]; omega]
    have h2_succ : (2 : ℂ) ^ (2 * k + 1) = 2 * (2 : ℂ) ^ (2 * k) := by rw [pow_succ']
    have hpi_combine : (Real.pi : ℂ) ^ (2 * n) * (Real.pi : ℂ) ^ m =
        (Real.pi : ℂ) ^ (2 * k + 1) := by
      rw [← pow_add, show 2 * n + m = 2 * k + 1 by dsimp [m, n]; omega]
    have hI_2k1 : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
      rw [pow_add, pow_one, pow_mul Complex.I 2 k, Complex.I_sq]
    have hsign_combine : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ k := by
      rw [← pow_add, show n + 1 + j = k + 2 by dsimp [n]; omega, pow_add]; norm_num
    have hz_split : z ^ (2 * j) = z ^ m * z := by
      rw [← hm1, pow_succ]
    rw [hm1, hm1_cast, hm_odd, mul_pow (2 : ℂ) (Real.pi : ℂ) m, mul_pow (-Complex.I) z m,
      hnegI_m, mul_pow (2 * (Real.pi : ℂ)) Complex.I (2 * k + 1),
      mul_pow (2 : ℂ) (Real.pi : ℂ) (2 * k + 1), hI_2k1, h2_succ, hz_split, hfac_2j]
    have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2j_ne : ((2 * j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2nf_ne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ((-1 : ℂ) * (m.factorial : ℂ))⁻¹ *
          ((-1 : ℂ) * (bernoulli (2 * j) : ℂ) / ((2 * j : ℕ) : ℂ)) =
          (bernoulli (2 * j) : ℂ) / (((2 * j : ℕ) : ℂ) * (m.factorial : ℂ)) by
        field_simp [hmf_ne, h2j_ne]]
    calc
      (bernoulli (2 * j) : ℂ) / (((2 * j : ℕ) : ℂ) * (m.factorial : ℂ)) *
          ((-1 : ℂ) ^ (n + 1) * 2 ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) *
            (bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ)) *
          (2 ^ m * (Real.pi : ℂ) ^ m) * ((-1 : ℂ) ^ j * Complex.I * z ^ m)
        = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ j) * (2 ^ (2 * n - 1) * 2 ^ m) *
            ((Real.pi : ℂ) ^ (2 * n) * (Real.pi : ℂ) ^ m) * Complex.I * z ^ m *
            ((bernoulli (2 * j) : ℂ) / (((2 * j : ℕ) : ℂ) * (m.factorial : ℂ))) *
            ((bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ)) := by ring
      _ = (-1 : ℂ) ^ k * 2 ^ (2 * k) * (Real.pi : ℂ) ^ (2 * k + 1) * Complex.I * z ^ m *
            ((bernoulli (2 * j) : ℂ) / (((2 * j : ℕ) : ℂ) * (m.factorial : ℂ))) *
            ((bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ)) := by
          rw [hsign_combine, h2_combine, hpi_combine]
      _ = 2 * 2 ^ (2 * k) * (Real.pi : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I) / (2 * z) *
            (z ^ m * z * ((bernoulli (2 * j) : ℂ) / (((2 * j : ℕ) : ℂ) * (m.factorial : ℂ))) *
              ((bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ))) := by
          field_simp [hz0]
  have hlim : Tendsto
      (fun s : ℂ ↦ (s - (-(m : ℂ))) * (lambdaProd ℚ (k : ℤ) s * (-Complex.I * z) ^ (-s)))
      (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) *
        (z ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ))))) := by
    rw [← hval]
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (-(m : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    have hnotint := not_int_of_ball_half (-(m : ℤ)) (by simpa using hball) (by simpa using hne)
    have hs1 : s ≠ 1 := by simpa using hnotint 1
    have hs2 : s + 2 * ((k : ℤ) : ℂ) + 1 ≠ 1 :=
      fun h ↦ hnotint (-2 * (k : ℤ)) (by push_cast; linear_combination h)
    rw [lambdaProd_eq_of_ne_poles ℚ (k : ℤ) hs1 hs2 (fun r ↦ by simpa using hnotint (-r)),
      Module.finrank_self, NumberField.discr_rat, dedekindZetaC_rat_eq_riemannZeta hs1,
      dedekindZetaC_rat_eq_riemannZeta hs2]
    simp only [pow_one, Int.natAbs_one, Nat.cast_one, div_one]
    ring
  exact residue_eq_of_tendsto_mul_sub hAn hlim

/-! ### Grosswald's identity for all nonzero integers `k` -/

private lemma im_neg_one_div_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im,
    show -(-z.im / Complex.normSq z) = z.im / Complex.normSq z by ring]
  exact div_pos hz (Complex.normSq_pos.mpr hz_ne)

private lemma ramanujanPoly_natCast_eq_sum_z_pow (m : ℕ) (z : ℂ) :
    ramanujanPoly (m : ℤ) z =
      ∑ j ∈ Finset.range (m + 2),
        z ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)) := by
  rw [ramanujanPoly_natCast, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 2 - 1 - j = m + 1 - j := rfl
  rw [hsub, Nat.sub_sub_self hj_le]
  ring

private lemma grosswald_identity_pos {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries (2 * ((k : ℤ) : ℂ) + 1) z -
        z ^ (2 * k) * grosswaldSeries (2 * ((k : ℤ) : ℂ) + 1) (-1 / z) =
      1 / 2 * riemannZeta (2 * ((k : ℤ) : ℂ) + 1) * (z ^ (2 * k) - 1) +
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly (k : ℤ) z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos_of_im_pos hz
  have hk_int : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have hmod := transformedSeriesPos_modular_relation_nat ℚ hk hz
  have heven : ∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven ℚ (k : ℤ) j z = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      resTermNegEven_of_nrComplexPlaces_eq_zero ℚ nrComplexPlaces_rat (k : ℤ) j z
  have hsign : (-1 : ℂ) ^ (k * (nrRealPlaces ℚ + 1) + nrComplexPlaces ℚ) = 1 := by
    rw [nrRealPlaces_rat, nrComplexPlaces_rat, add_zero, show (1 + 1 : ℕ) = 2 from rfl,
      mul_comm k 2, pow_mul]; norm_num
  rw [heven, add_zero, hsign, one_mul, transformedSeriesPos_def, transformedSeriesPos_def,
    dedekindSteenSeries_rat _ hz, dedekindSteenSeries_rat _ hz_inv,
    resTermZero_rat hk_int hz, resTermZero_rat hk_int hz_inv,
    resTermOne_rat k z, resTermOne_rat k (-1 / z)] at hmod
  let g : ℕ → ℂ := fun j ↦
    z ^ (2 * j) *
      ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
      ((bernoulli (2 * (k + 1 - j)) : ℂ) / ((2 * (k + 1 - j)).factorial : ℂ))
  set C : ℂ := (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z)
  have hodd : ∑ j ∈ Finset.Icc 1 k, resTermNegOdd ℚ (k : ℤ) j z =
      C * ∑ j ∈ Finset.Icc 1 k, g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact resTermNegOdd_rat hj.1 hj.2 hz
  have hsplit_poly : ramanujanPoly (k : ℤ) z = g 0 + (∑ j ∈ Finset.Icc 1 k, g j) + g (k + 1) := by
    rw [ramanujanPoly_natCast_eq_sum_z_pow, show k + 2 = (k + 1) + 1 from rfl,
      Finset.sum_range_succ]
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    rw [hrange, Finset.sum_insert h0_not]
  have hg0 : C * g 0 = C * ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ)) := by
    dsimp [g]
    rw [pow_zero, bernoulli_zero, show 2 * (k + 1) = 2 * k + 2 by ring]
    simp
  have hgk1 : -z ^ (2 * k) *
      ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * (-1 / z)) *
        ((bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ))) = C * g (k + 1) := by
    dsimp [C, g]
    rw [Nat.sub_self, mul_zero, bernoulli_zero]
    simp only [Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add z (2 * k) 2, sq z]
    field_simp [hz0]
  rw [hodd] at hmod
  rw [hsplit_poly, mul_add, mul_add, hg0, ← hgk1]
  dsimp [C] at hmod ⊢
  linear_combination hmod

private lemma grosswald_identity_neg {k : ℤ} (hk : k < 0) {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries (2 * (k : ℂ) + 1) z -
        z ^ (2 * k) * grosswaldSeries (2 * (k : ℂ) + 1) (-1 / z) =
      1 / 2 * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) +
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos_of_im_pos hz
  have h2k1_ne : (2 * (k : ℂ) + 1) ≠ 1 := by
    intro h
    have hre : 2 * (k : ℝ) + 1 = 1 := by simpa using congrArg Complex.re h
    have : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
    omega
  have hmod := transformedSeriesNeg_modular_relation ℚ hk hz
  have hsign : (-1 : ℂ) ^ (k * ((nrRealPlaces ℚ : ℤ) + 1) + (nrComplexPlaces ℚ : ℤ)) = 1 := by
    rw [nrRealPlaces_rat, nrComplexPlaces_rat, Nat.cast_one, Nat.cast_zero, add_zero,
      show ((1 : ℤ) + 1) = 2 from rfl, mul_comm k 2, zpow_mul]
    norm_num
  rw [hsign, one_mul, transformedSeriesNeg_def, transformedSeriesNeg_def,
    dedekindSteenSeries_rat _ hz, dedekindSteenSeries_rat _ hz_inv,
    nrComplexPlaces_rat, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    zetaZeroLeadCoeff_rat, dedekindZetaC_rat_eq_riemannZeta h2k1_ne] at hmod
  push_cast at hmod
  have hres : resTermNegCase ℚ k z =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z := by
    rw [resTermNegCase_def]
    by_cases hk1 : k = -1
    · subst hk1
      rw [ite_eq_left ⟨rfl, nrRealPlaces_rat, nrComplexPlaces_rat⟩, ramanujanPoly_neg_one]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show (2 * (-1 : ℤ) + 1 : ℤ) = -1 by norm_num, zpow_neg_one, mul_one]
      field_simp [hpi_ne, Complex.I_ne_zero, hz0]
      rw [Complex.I_sq]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk1,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk1,
        ramanujanPoly_of_lt_neg_one (by omega : k < -1) z, mul_zero]
  rw [hres] at hmod
  linear_combination hmod

/-- Grosswald's upper-half-plane transformation formula for all nonzero integers `k ≠ 0` and
`0 < z.im`:
$F_{2k+1}(z) - z^{2k} F_{2k+1}(-1/z) = \frac{1}{2}\zeta(2k+1)(z^{2k} - 1) +
\frac{(2\pi i)^{2k+1}}{2z} R_{2k+1}(z)$. -/
theorem grosswald_identity {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries (2 * (k : ℂ) + 1) z -
        z ^ (2 * k) * grosswaldSeries (2 * (k : ℂ) + 1) (-1 / z) =
      1 / 2 * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) +
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · exact grosswald_identity_neg hneg hz
  · exact absurd rfl hk
  · set m : ℕ := k.toNat
    have hm1 : 1 ≤ m := by omega
    have hmk : (m : ℤ) = k := Int.toNat_of_nonneg hpos.le
    rw [← hmk, show (2 : ℤ) * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
      show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
    exact grosswald_identity_pos hm1 hz

/-- Finite-sum-free specialization of Grosswald's identity for `k < -1` and `0 < z.im`:
$F_{2k+1}(z) - z^{2k} F_{2k+1}(-1/z) = \frac{1}{2}\zeta(2k+1)(z^{2k} - 1)$. -/
theorem grosswald_identity_of_lt_neg_one {k : ℤ} (hk : k < -1) {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries (2 * (k : ℂ) + 1) z -
        z ^ (2 * k) * grosswaldSeries (2 * (k : ℂ) + 1) (-1 / z) =
      1 / 2 * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) := by
  rw [grosswald_identity (by omega : k ≠ 0) hz, ramanujanPoly_of_lt_neg_one hk z, mul_zero,
    add_zero]

/-! ### Ramanujan's formula for odd zeta values -/

/-- Ramanujan's function $H_{2k+1}(x) = (4x)^{-k}\bigl(\frac{1}{2}\zeta(2k+1) +
\sum_{n=1}^\infty \sigma_{-(2k+1)}(n) e^{-2xn}\bigr)$ for `k : ℤ` and `x : ℝ`. -/
def ramanujanH (k : ℤ) (x : ℝ) : ℂ :=
  ((4 * x : ℝ) : ℂ) ^ (-k) *
    (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
      ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) *
        Complex.exp (-2 * (x : ℂ) * ((n + 1 : ℕ) : ℂ)))

/-- Definitional unfolding of `ramanujanH`. -/
theorem ramanujanH_def (k : ℤ) (x : ℝ) :
    ramanujanH k x =
      ((4 * x : ℝ) : ℂ) ^ (-k) *
        (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
          ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) *
            Complex.exp (-2 * (x : ℂ) * ((n + 1 : ℕ) : ℂ))) := by
  rfl

/-- Bridge expressing `ramanujanH k x` in terms of `grosswaldSeries (2 * k + 1)` along the
positive imaginary axis `I * (x / π)`. -/
theorem ramanujanH_eq_grosswaldSeries (k : ℤ) (x : ℝ) :
    ramanujanH k x =
      ((4 * x : ℝ) : ℂ) ^ (-k) *
        (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
          grosswaldSeries (2 * (k : ℂ) + 1) (Complex.I * ((x / Real.pi : ℝ) : ℂ))) := by
  rw [ramanujanH_def, grosswaldSeries_def]
  congr 2
  refine tsum_congr fun n ↦ ?_
  congr 2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi_ne]
  rw [Complex.I_sq]
  ring

/-- Ramanujan's identity for $\zeta(2k+1)$: for any nonzero integer `k ≠ 0` and positive real
numbers `α, β > 0` satisfying `α * β = π ^ 2`,
$H_{2k+1}(\alpha) + (-1)^{k+1} H_{2k+1}(\beta) = \sum_{j=0}^{k+1} (-1)^{j-1}
\frac{B_{2j}}{(2j)!} \frac{B_{2(k+1-j)}}{(2(k+1-j))!} \alpha^{k+1-j} \beta^j$
(where the upper index `(k + 2).toNat` yields `1` term at `k = -1` and `0` for `k < -1`). -/
theorem ramanujan_formula {k : ℤ} (hk : k ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    ramanujanH k α + (-1 : ℂ) ^ (k + 1) * ramanujanH k β =
      ∑ j ∈ Finset.range (k + 2).toNat,
        (-1 : ℂ) ^ ((j : ℤ) - 1) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * ((k + 1).toNat - j)) : ℂ) /
            ((2 * ((k + 1).toNat - j)).factorial : ℂ)) *
          (α : ℂ) ^ (k + 1 - (j : ℤ)) * (β : ℂ) ^ j := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hαβ_c : (α : ℂ) * (β : ℂ) = (Real.pi : ℂ) ^ 2 := by exact_mod_cast hαβ
  set z : ℂ := Complex.I * ((α / Real.pi : ℝ) : ℂ)
  have hz_im : 0 < z.im := by
    dsimp [z]
    simpa using div_pos hα hpi_pos
  have hneg_inv_z : -1 / z = Complex.I * ((β / Real.pi : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    field_simp [Complex.I_ne_zero, hα_ne, hpi_ne]
    rw [Complex.I_sq, ← hαβ_c]
    ring
  have hz_2k : z ^ (2 * k) = (-1 : ℂ) ^ k * ((α : ℂ) / (Real.pi : ℂ)) ^ (2 * k) := by
    dsimp [z]
    push_cast
    rw [mul_zpow, zpow_mul Complex.I 2 k, show Complex.I ^ (2 : ℤ) = -1 by norm_num]
  have hscale_β : ((4 * α : ℝ) : ℂ) ^ (-k) * ((-1 : ℂ) ^ k * ((α : ℂ) / (Real.pi : ℂ)) ^ (2 * k)) =
      -((-1 : ℂ) ^ (k + 1) * ((4 * β : ℝ) : ℂ) ^ (-k)) := by
    push_cast
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hsign : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k + 1)) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    have hratio : (α : ℂ) ^ (-k) * ((α : ℂ) / (Real.pi : ℂ)) ^ (2 * k) = (β : ℂ) ^ (-k) := by
      rw [div_zpow, zpow_mul (Real.pi : ℂ) 2 k, show (Real.pi : ℂ) ^ (2 : ℤ) = (Real.pi : ℂ) ^ 2
        from zpow_ofNat _ 2, ← hαβ_c, mul_zpow, div_eq_mul_inv, mul_inv,
        ← zpow_neg (α : ℂ), ← zpow_neg (β : ℂ)]
      calc
        (α : ℂ) ^ (-k) * ((α : ℂ) ^ (2 * k) * ((α : ℂ) ^ (-k) * (β : ℂ) ^ (-k)))
          = ((α : ℂ) ^ (-k) * (α : ℂ) ^ (-k) * (α : ℂ) ^ (2 * k)) * (β : ℂ) ^ (-k) := by ring
        _ = (β : ℂ) ^ (-k) := by
            rw [← zpow_add₀ hα_ne, ← zpow_add₀ hα_ne, show -k + -k + 2 * k = 0 by ring,
              zpow_zero, one_mul]
    rw [mul_zpow, mul_zpow, hsign]
    calc
      (4 : ℂ) ^ (-k) * (α : ℂ) ^ (-k) * (-(-1 : ℂ) ^ (k + 1) * ((α : ℂ) / (Real.pi : ℂ)) ^ (2 * k))
        = -((-1 : ℂ) ^ (k + 1) * ((4 : ℂ) ^ (-k) *
            ((α : ℂ) ^ (-k) * ((α : ℂ) / (Real.pi : ℂ)) ^ (2 * k)))) := by ring
      _ = -((-1 : ℂ) ^ (k + 1) * ((4 : ℂ) ^ (-k) * (β : ℂ) ^ (-k))) := by rw [hratio]
  have hgw := grosswald_identity hk hz_im
  rw [hneg_inv_z] at hgw
  have hlhs : ramanujanH k α + (-1 : ℂ) ^ (k + 1) * ramanujanH k β =
      ((4 * α : ℝ) : ℂ) ^ (-k) *
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z) := by
    rw [ramanujanH_eq_grosswaldSeries, ramanujanH_eq_grosswaldSeries]
    have hgw' : (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
          grosswaldSeries (2 * (k : ℂ) + 1) z) -
        z ^ (2 * k) * (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
          grosswaldSeries (2 * (k : ℂ) + 1) (Complex.I * ((β / Real.pi : ℝ) : ℂ))) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z := by
      linear_combination hgw
    calc
      ((4 * α : ℝ) : ℂ) ^ (-k) *
          (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) + grosswaldSeries (2 * (k : ℂ) + 1) z) +
        (-1 : ℂ) ^ (k + 1) * (((4 * β : ℝ) : ℂ) ^ (-k) *
          (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
            grosswaldSeries (2 * (k : ℂ) + 1) (Complex.I * ((β / Real.pi : ℝ) : ℂ))))
        = ((4 * α : ℝ) : ℂ) ^ (-k) *
            (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) + grosswaldSeries (2 * (k : ℂ) + 1) z) -
          (((4 * α : ℝ) : ℂ) ^ (-k) * z ^ (2 * k)) *
            (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
              grosswaldSeries (2 * (k : ℂ) + 1) (Complex.I * ((β / Real.pi : ℝ) : ℂ))) := by
            rw [hz_2k, hscale_β]; ring
      _ = ((4 * α : ℝ) : ℂ) ^ (-k) *
            ((1 / 2 * riemannZeta (2 * (k : ℂ) + 1) + grosswaldSeries (2 * (k : ℂ) + 1) z) -
              z ^ (2 * k) * (1 / 2 * riemannZeta (2 * (k : ℂ) + 1) +
                grosswaldSeries (2 * (k : ℂ) + 1) (Complex.I * ((β / Real.pi : ℝ) : ℂ)))) := by
            ring
      _ = ((4 * α : ℝ) : ℂ) ^ (-k) *
            ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) / (2 * z) * ramanujanPoly k z) := by
            rw [hgw']
  rw [hlhs]
  rcases lt_trichotomy k (-1) with hlt | rfl | hgt
  · have htoNat : (k + 2).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [ramanujanPoly_of_lt_neg_one hlt z, htoNat, Finset.range_zero, Finset.sum_empty,
      mul_zero, mul_zero]
  · simp only [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
      Int.toNat_one, Int.toNat_zero, Finset.range_one, Finset.sum_singleton,
      ramanujanPoly_neg_one, mul_one, zero_sub, pow_zero, Nat.sub_zero,
      Nat.mul_zero, bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one]
    dsimp [z]
    push_cast
    rw [zpow_one, zpow_zero, zpow_neg_one, zpow_neg_one]
    field_simp [hpi_ne, hα_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  · have hk_pos : 0 < k := by omega
    set m : ℕ := k.toNat
    have hmk : (m : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
    rw [← hmk, ramanujanPoly_natCast,
      show ((m : ℤ) + 2).toNat = m + 2 by omega,
      show ((m : ℤ) + 1).toNat = m + 1 by omega,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_cast : (m : ℤ) + 1 - (j : ℤ) = ((m + 1 - j : ℕ) : ℤ) := by omega
    rw [hsub_cast, zpow_natCast,
      show 2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, show -(m : ℤ) = -((m : ℕ) : ℤ) from rfl]
    dsimp [z]
    push_cast
    rw [mul_zpow (4 : ℂ) (α : ℂ) (-(m : ℤ)),
      show (4 : ℂ) ^ (-(m : ℤ)) = ((2 : ℂ) ^ (2 * m))⁻¹ by
        rw [zpow_neg, zpow_natCast, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul],
      zpow_neg, zpow_natCast,
      mul_pow (2 * (Real.pi : ℂ)) Complex.I (2 * m + 1),
      mul_pow (2 : ℂ) (Real.pi : ℂ) (2 * m + 1),
      mul_pow Complex.I ((α : ℂ) / (Real.pi : ℂ)) (2 * (m + 1 - j)),
      div_pow (α : ℂ) (Real.pi : ℂ) (2 * (m + 1 - j))]
    have h2_cancel : ((2 : ℂ) ^ (2 * m))⁻¹ * (2 : ℂ) ^ (2 * m + 1) = 2 := by
      rw [pow_succ, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
    have hI_1 : Complex.I ^ (2 * m + 1) = (-1 : ℂ) ^ m * Complex.I := by
      rw [pow_add, pow_one, pow_mul Complex.I 2 m, Complex.I_sq]
    have hI_2 : Complex.I ^ (2 * (m + 1 - j)) = (-1 : ℂ) ^ (m + 1 - j) := by
      rw [pow_mul Complex.I 2 (m + 1 - j), Complex.I_sq]
    have hsign_j : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + 1 - j) = (-1 : ℂ) ^ ((j : ℤ) - 1) := by
      rw [← pow_add, ← zpow_natCast,
        show ((m + (m + 1 - j) : ℕ) : ℤ) = 2 * ((m : ℤ) + 1 - (j : ℤ)) + ((j : ℤ) - 1) by omega,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1 : ℂ) 2]
      norm_num
    have hpi_j : (Real.pi : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) /
        (Real.pi : ℂ) ^ (2 * (m + 1 - j)) = (α : ℂ) ^ j * (β : ℂ) ^ j := by
      have hexp : 2 * m + 2 = 2 * j + 2 * (m + 1 - j) := by omega
      rw [← pow_succ, show 2 * m + 1 + 1 = 2 * m + 2 by ring, hexp, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hpi_ne), pow_mul (Real.pi : ℂ) 2 j,
        ← hαβ_c, mul_pow]
    have hα_j : ((α : ℂ) ^ m)⁻¹ * ((α : ℂ) ^ (2 * (m + 1 - j)) / (α : ℂ)) * (α : ℂ) ^ j =
        (α : ℂ) ^ (m + 1 - j) := by
      have hexp : 2 * (m + 1 - j) + j = (m + 1 - j) + (m + 1) := by omega
      rw [inv_mul_eq_div, div_div, ← pow_succ', div_mul_eq_mul_div, ← pow_add, hexp, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hα_ne)]
    rw [hI_1, hI_2]
    set B₁ : ℂ := (bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)
    set B₂ : ℂ := (bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)
    have hcore : ((2 : ℂ) ^ (2 * m))⁻¹ * ((α : ℂ) ^ m)⁻¹ *
        ((2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I) /
          (2 * (Complex.I * ((α : ℂ) / (Real.pi : ℂ)))) *
          ((-1 : ℂ) ^ (m + 1 - j) * ((α : ℂ) ^ (2 * (m + 1 - j)) /
            (Real.pi : ℂ) ^ (2 * (m + 1 - j))) * B₁ * B₂)) =
        ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + 1 - j)) *
          ((((2 : ℂ) ^ (2 * m))⁻¹ * (2 : ℂ) ^ (2 * m + 1)) / 2) *
          (((Real.pi : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) /
            (Real.pi : ℂ) ^ (2 * (m + 1 - j))) *
            (((α : ℂ) ^ m)⁻¹ * ((α : ℂ) ^ (2 * (m + 1 - j)) / (α : ℂ)))) * B₁ * B₂ := by
      field_simp [hpi_ne, hα_ne, Complex.I_ne_zero,
        pow_ne_zero (2 * (m + 1 - j)) hpi_ne, pow_ne_zero m hα_ne,
        pow_ne_zero (2 * m) (two_ne_zero (α := ℂ))]
    rw [hcore, hsign_j, h2_cancel, div_self two_ne_zero, mul_one, hpi_j]
    calc
      (-1 : ℂ) ^ ((j : ℤ) - 1) *
          (((α : ℂ) ^ j * (β : ℂ) ^ j) *
            (((α : ℂ) ^ m)⁻¹ * ((α : ℂ) ^ (2 * (m + 1 - j)) / (α : ℂ)))) * B₁ * B₂
        = (-1 : ℂ) ^ ((j : ℤ) - 1) * B₁ * B₂ *
            (((α : ℂ) ^ m)⁻¹ * ((α : ℂ) ^ (2 * (m + 1 - j)) / (α : ℂ)) * (α : ℂ) ^ j) *
            (β : ℂ) ^ j := by ring
      _ = (-1 : ℂ) ^ ((j : ℤ) - 1) * B₁ * B₂ * (α : ℂ) ^ (m + 1 - j) * (β : ℂ) ^ j := by
          rw [hα_j]

end Papers.arxiv_2407_03660

end
