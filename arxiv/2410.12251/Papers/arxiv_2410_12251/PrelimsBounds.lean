module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.Prelims
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Quantitative sparsity, divisibility, and support lower bounds (Section 2 & Appendix B)

This module proves the higher-order algebraic lower bounds used across Sections 3–5 and
Appendices A–B of `arXiv:2410.12251`:

- **3-variable linear-form power lower bounds** (`Gap_ETSparse.tex`):
  `polySparsity_linearForm_ge_three_pow_largeChar`,
  `polySparsity_linearForm_ge_three_pow_charP_odd` (`≥ (d+1)^{1.63}`), and
  `polySparsity_linearForm_ge_three_pow_charTwo` (`≥ (d+1)^{1.58}`).
- **2-variable affine-form power lower bounds** (`Appendix.tex` §A.2):
  `polySparsity_affineForm_ge_two_pow_largeChar`, `polySparsity_affineForm_ge_two_pow_charP`,
  `polySparsity_affineForm_ge_two_pow_charP_odd`, and `polySparsity_affineForm_ge_two_pow_charTwo`.
- **Claim 2.1 (`Prem.tex:38-40`, `lem_div`)**: `polySparsity_ge_of_linearForm_pow_dvd`.
- **Claim 2.2 (`Prem.tex:42-44`, `FullSupport`)**: `polySupport_prod_linearForm_pow_ge`.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial Finset

/-! ### 3-variable linear and 2-variable affine sparsity bounds -/

section GapSparsityBounds

variable {σ R : Type*}

/-- Helper inequality for `m ≥ 3`: `(e + 1) * (e + 2) / 2 ≤ (e + m - 1).choose (m - 1)`. -/
private theorem tri_le_choose_of_three_le (e : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    (e + 1) * (e + 2) / 2 ≤ (e + m - 1).choose (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 : e + 3 - 1 = e + 2 := by omega
    rw [h1, show 3 - 1 = 2 from rfl, Nat.choose_two_right]
    have : e + 2 - 1 = e + 1 := by omega
    rw [this, mul_comm]
  | succ m hm ih =>
    have h1 : e + (m + 1) - 1 = (e + m - 1) + 1 := by omega
    have h2 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    omega

/-- **3-variable lower bound (char 0 or `d < p`)** used in Section 4 (`Gap_ETSparse.tex`):
if `ℓ` has at least 3 variables, then $\mathcal{S}(\ell^d) \ge \frac{(d+1)(d+2)}{2}$. -/
theorem polySparsity_linearForm_ge_three_pow_largeChar [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h3 : 3 ≤ ℓ.vars.card)
    {d : ℕ} (hd : CharZero R ∨ ∃ p : ℕ, CharP R p ∧ p.Prime ∧ d < p) :
    (d + 1) * (d + 2) / 2 ≤ polySparsity (ℓ ^ d) := by
  classical
  rcases hd with h0 | ⟨p, hcp, hp, hdp⟩
  · have : CharZero R := h0
    rw [polySparsity_linearForm_pow_charZero hℓ (by omega) d]
    exact tri_le_choose_of_three_le d h3
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [polySparsity_linearForm_pow_lt_charP hℓ (by omega) hdp]
    exact tri_le_choose_of_three_le d h3

/-- Numerical inequality used in Section 4 (`Gap_ETSparse.tex`): for every `p ≥ 3`,
`p ^ (163 / 100 : ℝ) ≤ p * (p + 1) / 2`. -/
theorem rpow_163_le_mul_succ_div_two {p : ℕ} (hp : 3 ≤ p) :
    (p : ℝ) ^ ((163 : ℝ) / 100) ≤ (p : ℝ) * ((p : ℝ) + 1) / 2 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have h1 : (p : ℝ) ^ ((63 : ℝ) / 100) ≤ ((p : ℝ) + 1) / 2 := by
    have hlog : (63 : ℝ) / 100 * Real.log p ≤ Real.log (((p : ℝ) + 1) / 2) := by
      let g : ℝ → ℝ := fun x => Real.log ((x + 1) / 2) - (63 : ℝ) / 100 * Real.log x
      have hderiv : ∀ x ∈ Set.Icc (3 : ℝ) (p : ℝ),
          HasDerivAt g (1 / (x + 1) - (63 : ℝ) / 100 * (1 / x)) x := by
        intro x hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        have hx1 : (x + 1) / 2 ≠ 0 := by linarith [hx.1]
        have hd1 : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) x := by
          simpa using ((hasDerivAt_id x).add_const 1).div_const 2
        have hlog1 : HasDerivAt (fun t : ℝ => Real.log ((t + 1) / 2))
            ((1 / 2) / ((x + 1) / 2)) x := hd1.log hx1
        have hsimp : (1 / 2) / ((x + 1) / 2) = 1 / (x + 1) := by field_simp
        rw [hsimp] at hlog1
        have hlog2 : HasDerivAt (fun t : ℝ => (63 : ℝ) / 100 * Real.log t)
            ((63 : ℝ) / 100 * (1 / x)) x := by
          simpa [one_div] using (Real.hasDerivAt_log hx0).const_mul ((63 : ℝ) / 100)
        exact hlog1.sub hlog2
      have hmono : g 3 ≤ g p := by
        by_cases h3p : (3 : ℝ) = p
        · rw [h3p]
        · have hlt : (3 : ℝ) < p := lt_of_le_of_ne (by exact_mod_cast hp) h3p
          have hcont : ContinuousOn g (Set.Icc 3 p) := fun x hx =>
            (hderiv x hx).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g
            (fun x => 1 / (x + 1) - (63 : ℝ) / 100 * (1 / x)) hlt hcont
            (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
          have hc_pos : 0 < 1 / (c + 1) - (63 : ℝ) / 100 * (1 / c) := by
            have hc3 : 3 < c := hc.1
            have hnum : 0 < 37 * c - 63 := by linarith
            have hden : 0 < 100 * c * (c + 1) := by positivity
            have : 1 / (c + 1) - (63 : ℝ) / 100 * (1 / c) =
                (37 * c - 63) / (100 * c * (c + 1)) := by field_simp; ring
            rw [this]
            exact div_pos hnum hden
          have hsub : 0 < g p - g 3 := by
            have := hgc.symm ▸ hc_pos
            have hdp : 0 < (p : ℝ) - 3 := sub_pos.2 hlt
            exact (div_pos_iff_of_pos_right hdp).1 this
          linarith
      have hg3 : 0 ≤ g 3 := by
        dsimp only [g]
        have hpow_nat : (3 : ℕ) ^ 63 ≤ 2 ^ 100 := by decide
        have hpow_real : ((3 : ℝ) ^ 63) ≤ (2 : ℝ) ^ 100 := by exact_mod_cast hpow_nat
        have hlog_ineq : 63 * Real.log 3 ≤ 100 * Real.log 2 := by
          have := Real.log_le_log (by positivity) hpow_real
          simpa [Real.log_pow] using this
        have h2 : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
        rw [h2]
        linarith
      have hgp : 0 ≤ g p := hg3.trans hmono
      dsimp only [g] at hgp
      linarith
    have hexp := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (by positivity), mul_comm ((63 : ℝ) / 100),
      ← Real.rpow_def_of_pos hp_pos] at hexp
    exact hexp
  have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
  have hpow : (p : ℝ) * (p : ℝ) ^ ((63 : ℝ) / 100) = (p : ℝ) ^ ((163 : ℝ) / 100) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
    rw [← Real.rpow_add hp_pos]
    norm_num
  rw [hpow] at hmul
  linarith

/-- Numerical inequality used in Section 4 (`Gap_ETSparse.tex`): `2 ^ (158 / 100 : ℝ) ≤ 3`. -/
theorem rpow_158_two_le_three : (2 : ℝ) ^ ((158 : ℝ) / 100) ≤ 3 := by
  have hpow_nat : (2 : ℕ) ^ 158 ≤ 3 ^ 100 := by decide
  have hpow_real : ((2 : ℝ) ^ 158) ≤ (3 : ℝ) ^ 100 := by exact_mod_cast hpow_nat
  have hlog_ineq : 158 * Real.log 2 ≤ 100 * Real.log 3 := by
    have := Real.log_le_log (by positivity) hpow_real
    simpa [Real.log_pow] using this
  have hlog : (158 : ℝ) / 100 * Real.log 2 ≤ Real.log 3 := by linarith
  have hexp := Real.exp_le_exp.2 hlog
  rw [Real.exp_log (by positivity), mul_comm ((158 : ℝ) / 100),
    ← Real.rpow_def_of_pos (by positivity)] at hexp
  exact hexp

/-- **3-variable lower bound (odd prime char `p ≥ 3`, `d = p ^ k - 1`)** (`Gap_ETSparse.tex`
Lemma `unsat gap char p`): $\mathcal{S}(\ell^d) \ge (d + 1)^{1.63}$. -/
theorem polySparsity_linearForm_ge_three_pow_charP_odd [CommRing R] [IsDomain R] {p : ℕ}
    [CharP R p] [Fact p.Prime] (hp3 : 3 ≤ p)
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h3 : 3 ≤ ℓ.vars.card) (k : ℕ) :
    (((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100)) ≤ (polySparsity (ℓ ^ (p ^ k - 1)) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hlt : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
  rw [polySparsity_linearForm_pow_charP hℓ (by omega) hlt]
  have hfactor : ∀ i ∈ Finset.range k,
      p * (p + 1) / 2 ≤
        (((p ^ k - 1) / p ^ i % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
    intro i hi
    rw [digit_pow_sub_one hp.one_lt (Finset.mem_range.1 hi)]
    have htri := tri_le_choose_of_three_le (p - 1) h3
    have h1 : p - 1 + 1 = p := by omega
    have h2 : p - 1 + 2 = p + 1 := by omega
    rw [h1, h2] at htri
    exact htri
  have hnat : (p * (p + 1) / 2) ^ k ≤
      ∏ i ∈ Finset.range k,
        (((p ^ k - 1) / p ^ i % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
    calc (p * (p + 1) / 2) ^ k = ∏ _i ∈ Finset.range k, (p * (p + 1) / 2) := by simp
      _ ≤ _ := Finset.prod_le_prod hfactor
  have heven : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
  have hreal_div : ((p * (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    obtain ⟨t, ht⟩ := heven
    rw [ht, Nat.mul_div_cancel_left t (by norm_num)]
    have ht_real : (p : ℝ) * ((p : ℝ) + 1) = 2 * (t : ℝ) := by exact_mod_cast ht
    linarith
  calc (((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100))
      = ((p : ℝ) ^ k) ^ ((163 : ℝ) / 100) := by push_cast; rfl
    _ = ((p : ℝ) ^ ((163 : ℝ) / 100)) ^ k := by
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ ((p : ℝ) * ((p : ℝ) + 1) / 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (rpow_163_le_mul_succ_div_two hp3) k
    _ = (((p * (p + 1) / 2 : ℕ) ^ k : ℕ) : ℝ) := by
        rw [Nat.cast_pow, hreal_div]
    _ ≤ _ := by exact_mod_cast hnat

/-- **3-variable lower bound (char 2, `d = 2 ^ k - 1`)** (`Gap_ETSparse.tex` Lemma
`unsat gap char 2`): $\mathcal{S}(\ell^d) \ge (d + 1)^{1.58}$. -/
theorem polySparsity_linearForm_ge_three_pow_charTwo [CommRing R] [IsDomain R]
    [CharP R 2]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h3 : 3 ≤ ℓ.vars.card) (k : ℕ) :
    (((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100)) ≤ (polySparsity (ℓ ^ (2 ^ k - 1)) : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (pow_pos (by norm_num) k) Nat.one_pos
  rw [polySparsity_linearForm_pow_charP (p := 2) hℓ (by omega) hlt]
  have hfactor : ∀ i ∈ Finset.range k,
      3 ≤ (((2 ^ k - 1) / 2 ^ i % 2) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
    intro i hi
    rw [digit_pow_sub_one (by norm_num) (Finset.mem_range.1 hi)]
    exact tri_le_choose_of_three_le 1 h3
  have hnat : 3 ^ k ≤
      ∏ i ∈ Finset.range k,
        (((2 ^ k - 1) / 2 ^ i % 2) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
    calc 3 ^ k = ∏ _i ∈ Finset.range k, 3 := by simp
      _ ≤ _ := Finset.prod_le_prod hfactor
  calc (((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100))
      = ((2 : ℝ) ^ k) ^ ((158 : ℝ) / 100) := by push_cast; rfl
    _ = ((2 : ℝ) ^ ((158 : ℝ) / 100)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) rpow_158_two_le_three k
    _ = ((3 ^ k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast hnat

/-- **2-variable affine lower bound (char 0 or `d < p`)** (`Appendix.tex:207`): if `ℓ` has at
least 2 variables and `c₀ ≠ 0`, then $\mathcal{S}((\ell + c_0)^d) \ge \frac{(d+1)(d+2)}{2}$. -/
theorem polySparsity_affineForm_ge_two_pow_largeChar [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {c₀ : R} (hc₀ : c₀ ≠ 0) {d : ℕ}
    (hd : CharZero R ∨ ∃ p : ℕ, CharP R p ∧ p.Prime ∧ d < p) :
    (d + 1) * (d + 2) / 2 ≤ polySparsity ((ℓ + C c₀) ^ d) := by
  classical
  have hgood : GoodBinomDeg R d := by
    rcases hd with h0 | ⟨p, hcp, hp, hdp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨p, hcp, hp, Or.inl hdp⟩
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ d]
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (i + 1) = (m + 1) * (m + 2) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have heven : 2 ∣ (n + 1) * (n + 2) := (Nat.even_mul_succ_self (n + 1)).two_dvd
      obtain ⟨t, ht⟩ := heven
      have h1 : (n + 1 + 1) * (n + 1 + 2) = 2 * (t + (n + 2)) := by linarith
      rw [ht, h1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  rw [← hsum_id d]
  refine Finset.sum_le_sum fun i hi => ?_
  have hle : i ≤ d := Finset.mem_range_succ_iff.1 hi
  have hcoef : (d.choose i : R) * c₀ ^ (d - i) ≠ 0 :=
    mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hgood hle) (pow_ne_zero _ hc₀)
  have hgood_i : GoodBinomDeg R i := by
    rcases hd with h0 | ⟨p, hcp, hp, hdp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨p, hcp, hp, Or.inl (hle.trans_lt hdp)⟩
  rw [← MvPolynomial.monomial_zero', polySparsity_monomial_mul 0 hcoef]
  exact polySparsity_linearForm_ge_two_pow hℓ h2 hgood_i

/-- Exact identity from `Appendix.tex:252-256`: summing the product of `(digit + 1)` over all
`i ∈ {0, ..., p^k - 1}` yields `(p * (p + 1) / 2) ^ k`. -/
private theorem sum_range_pow_prod_digit_succ (p k : ℕ) (hp : 0 < p) :
    ∑ i ∈ Finset.range (p ^ k), ∏ l ∈ Finset.range k, ((i / p ^ l) % p + 1) =
      (p * (p + 1) / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ i ∈ Finset.range (p ^ (k + 1)),
          ∏ l ∈ Finset.range (k + 1), ((i / p ^ l) % p + 1) =
        ∑ r ∈ Finset.range (p ^ k), ∑ t ∈ Finset.range p,
          ∏ l ∈ Finset.range (k + 1), (((r * p + t) / p ^ l) % p + 1) := by
      rw [pow_succ, ← Finset.sum_product']
      refine Finset.sum_nbij (fun i => (i / p, i % p)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨(Nat.div_lt_iff_lt_mul hp).2 (Finset.mem_range.1 hi), Nat.mod_lt i hp⟩
      · intro a _ b _ hab
        have h1 : a / p = b / p := congrArg Prod.fst hab
        have h2 : a % p = b % p := congrArg Prod.snd hab
        have hmul : p * (a / p) = p * (b / p) := congrArg (p * ·) h1
        have := Nat.div_add_mod a p
        have := Nat.div_add_mod b p
        omega
      · intro ⟨r, t⟩ hrt
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrt
        refine ⟨r * p + t, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]
          have : (r + 1) * p ≤ p ^ k * p := Nat.mul_le_mul_right p hrt.1
          nlinarith
        · ext
          · dsimp only
            rw [mul_comm r p, Nat.mul_add_div hp, Nat.div_eq_of_lt hrt.2, add_zero]
          · dsimp only
            rw [mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt.2]
      · intro i _
        have hdiv : i / p * p + i % p = i := by
          rw [mul_comm]; exact Nat.div_add_mod i p
        simp [hdiv]
    rw [hsplit]
    have hinner : ∀ r ∈ Finset.range (p ^ k),
        ∑ t ∈ Finset.range p,
            ∏ l ∈ Finset.range (k + 1), (((r * p + t) / p ^ l) % p + 1) =
          (p * (p + 1) / 2) * ∏ l ∈ Finset.range k, ((r / p ^ l) % p + 1) := by
      intro r _
      have hterm : ∀ t ∈ Finset.range p,
          ∏ l ∈ Finset.range (k + 1), (((r * p + t) / p ^ l) % p + 1) =
            (t + 1) * ∏ l ∈ Finset.range k, ((r / p ^ l) % p + 1) := by
        intro t ht
        rw [Finset.prod_range_succ']
        simp only [pow_zero, Nat.div_one, mul_comm r p, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (Finset.mem_range.1 ht), mul_comm (∏ _ ∈ _, _)]
        congr 1
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul,
          show (p * r + t) / p = r by
            rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (Finset.mem_range.1 ht), add_zero]]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      have htri : ∀ m : ℕ, ∑ t ∈ Finset.range m, (t + 1) = m * (m + 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          have heven : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
          obtain ⟨q, hq⟩ := heven
          have h1 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by linarith
          rw [hq, h1, Nat.mul_div_cancel_left _ (by norm_num),
            Nat.mul_div_cancel_left _ (by norm_num)]
      exact htri p
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih, pow_succ']

/-- **2-variable affine lower bound (prime char `p`, `d = p ^ k - 1`)** (`Appendix.tex:250-258`):
if `ℓ` has at least 2 variables and `c₀ ≠ 0`, then
$\mathcal{S}((\ell + c_0)^{p^k - 1}) \ge (p (p + 1) / 2)^k$. -/
theorem polySparsity_affineForm_ge_two_pow_charP [CommRing R] [IsDomain R] {p : ℕ}
    [CharP R p] [Fact p.Prime]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {c₀ : R} (hc₀ : c₀ ≠ 0) (k : ℕ) :
    (p * (p + 1) / 2) ^ k ≤ polySparsity ((ℓ + C c₀) ^ (p ^ k - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  have hgood : GoodBinomDeg R (p ^ k - 1) := Or.inr ⟨p, inferInstance, hp, Or.inr ⟨k, rfl⟩⟩
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ (p ^ k - 1),
    Nat.sub_add_cancel (Nat.one_le_pow k p hp.pos), ← sum_range_pow_prod_digit_succ p k hp.pos]
  refine Finset.sum_le_sum fun i hi => ?_
  have hlt : i < p ^ k := Finset.mem_range.1 hi
  have hle : i ≤ p ^ k - 1 := Nat.le_sub_one_of_lt hlt
  have hcoef : ((p ^ k - 1).choose i : R) * c₀ ^ (p ^ k - 1 - i) ≠ 0 :=
    mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hgood hle) (pow_ne_zero _ hc₀)
  rw [← MvPolynomial.monomial_zero', polySparsity_monomial_mul 0 hcoef,
    polySparsity_linearForm_pow_charP hℓ (by omega) hlt]
  exact Finset.prod_le_prod fun l _ => succ_le_choose_of_two_le (i / p ^ l % p) h2

/-- Corollary for odd prime `p ≥ 3`: $\mathcal{S}((\ell + c_0)^{p^k - 1}) \ge (p^k)^{1.63}$. -/
theorem polySparsity_affineForm_ge_two_pow_charP_odd [CommRing R] [IsDomain R] {p : ℕ}
    [CharP R p] [Fact p.Prime] (hp3 : 3 ≤ p)
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {c₀ : R} (hc₀ : c₀ ≠ 0) (k : ℕ) :
    (((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100)) ≤ (polySparsity ((ℓ + C c₀) ^ (p ^ k - 1)) : ℝ) := by
  have hnat := polySparsity_affineForm_ge_two_pow_charP hℓ h2 hc₀ k
  have heven : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
  have hreal_div : ((p * (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    obtain ⟨t, ht⟩ := heven
    rw [ht, Nat.mul_div_cancel_left t (by norm_num)]
    have ht_real : (p : ℝ) * ((p : ℝ) + 1) = 2 * (t : ℝ) := by exact_mod_cast ht
    linarith
  calc (((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100))
      = ((p : ℝ) ^ k) ^ ((163 : ℝ) / 100) := by push_cast; rfl
    _ = ((p : ℝ) ^ ((163 : ℝ) / 100)) ^ k := by
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ ((p : ℝ) * ((p : ℝ) + 1) / 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (rpow_163_le_mul_succ_div_two hp3) k
    _ = (((p * (p + 1) / 2 : ℕ) ^ k : ℕ) : ℝ) := by
        rw [Nat.cast_pow, hreal_div]
    _ ≤ _ := by exact_mod_cast hnat

/-- Corollary for char 2: $\mathcal{S}((\ell + c_0)^{2^k - 1}) \ge (2^k)^{1.58}$. -/
theorem polySparsity_affineForm_ge_two_pow_charTwo [CommRing R] [IsDomain R]
    [CharP R 2]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {c₀ : R} (hc₀ : c₀ ≠ 0) (k : ℕ) :
    (((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100)) ≤ (polySparsity ((ℓ + C c₀) ^ (2 ^ k - 1)) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnat := polySparsity_affineForm_ge_two_pow_charP (p := 2) hℓ h2 hc₀ k
  calc (((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100))
      = ((2 : ℝ) ^ k) ^ ((158 : ℝ) / 100) := by push_cast; rfl
    _ = ((2 : ℝ) ^ ((158 : ℝ) / 100)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) rpow_158_two_le_three k
    _ = (((2 * (2 + 1) / 2 : ℕ) ^ k : ℕ) : ℝ) := by norm_num
    _ ≤ _ := by exact_mod_cast hnat

end GapSparsityBounds

/-! ### Divisibility sparsity lower bound (Claim 2.1) -/

section DivisibilityBound

variable {σ R : Type*}

private theorem aeval_update_zero_eq_zero_iff_X_dvd [CommRing R] [DecidableEq σ]
    (j : σ) (f : MvPolynomial σ R) :
    aeval (Function.update (X : σ → MvPolynomial σ R) j 0) f = 0 ↔ X j ∣ f := by
  classical
  constructor
  · intro hf0
    have hcoeff0 : ∀ m ∈ f.support, 0 < m j := by
      intro m hm
      by_contra hnot
      have hmj : m j = 0 := Nat.eq_zero_of_not_pos hnot
      have hval : (aeval (Function.update (X : σ → MvPolynomial σ R) j 0) f).coeff m =
          f.coeff m := by
        conv_lhs => rw [f.as_sum, map_sum]
        rw [MvPolynomial.coeff_sum]
        have hterm : ∀ m' ∈ f.support,
            (aeval (Function.update (X : σ → MvPolynomial σ R) j 0)
              (monomial m' (f.coeff m'))).coeff m =
            if m' j = 0 ∧ m' = m then f.coeff m' else 0 := by
          intro m' _
          rw [aeval_monomial, algebraMap_eq]
          by_cases h0 : m' j = 0
          · have hprod : (m'.prod fun i e =>
                Function.update (X : σ → MvPolynomial σ R) j 0 i ^ e) = monomial m' 1 := by
              rw [Finsupp.prod]
              have heq : ∀ i ∈ m'.support,
                  Function.update (X : σ → MvPolynomial σ R) j 0 i ^ m' i = X i ^ m' i := by
                intro i hi
                have hij : i ≠ j := fun h => (Finsupp.mem_support_iff.1 hi) (h ▸ h0)
                rw [Function.update_of_ne hij]
              rw [Finset.prod_congr rfl heq, MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod]
            rw [hprod, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            simp [h0]
          · have hjmem : j ∈ m'.support := Finsupp.mem_support_iff.2 h0
            have hprod0 : (m'.prod fun i e =>
                Function.update (X : σ → MvPolynomial σ R) j 0 i ^ e) = 0 := by
              rw [Finsupp.prod]
              exact Finset.prod_eq_zero hjmem (by simp [zero_pow h0])
            simp [hprod0, h0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m]
        · simp [hmj]
        · intro m' _ hne; simp [hne]
        · intro hnot; exact absurd hm hnot
      rw [hf0, AddMonoidAlgebra.coeff_zero] at hval
      exact mem_support_iff.1 hm hval.symm
    refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single j 1) (f.coeff m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hpos : 0 < m j := hcoeff0 m hm
    have hadd : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [mul_comm, ← pow_one (X j : MvPolynomial σ R), ← MvPolynomial.monomial_add_single, hadd]
  · rintro ⟨g, rfl⟩
    simp

private theorem not_X_dvd_linearForm_of_two_le [CommRing R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card) (j : σ) :
    ¬ X j ∣ ℓ := by
  classical
  intro hdvd
  have h0 := (aeval_update_zero_eq_zero_iff_X_dvd j ℓ).2 hdvd
  have hne : (ℓ.vars.erase j).Nonempty := by
    have hcard : 1 ≤ (ℓ.vars.erase j).card := by
      have := Finset.pred_card_le_card_erase (s := ℓ.vars) (a := j)
      omega
    exact Finset.card_pos.1 hcard
  obtain ⟨k, hk⟩ := hne
  have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
  have hkmem : k ∈ ℓ.vars := (Finset.mem_erase.1 hk).2
  have hcoeff : (aeval (Function.update (X : σ → MvPolynomial σ R) j 0) ℓ).coeff
      (Finsupp.single k 1) = ℓ.coeff (Finsupp.single k 1) := by
    conv_lhs => rw [hℓ.eq_sum_vars, map_sum]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single k]
    · rw [map_mul, aeval_C, algebraMap_eq, aeval_X, Function.update_of_ne hkj,
        C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro i _ hik
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij, C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
        have hne_s : Finsupp.single i 1 ≠ Finsupp.single k 1 := by
          intro heq
          have h1 := congrArg (fun m : σ →₀ ℕ => m i) heq
          simp [hik.symm] at h1
        simp [hne_s]
    · intro hnot; exact absurd hkmem hnot
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact hℓ.coeff_single_ne_zero hkmem hcoeff.symm

private theorem X_dvd_mul_iff [CommRing R] [IsDomain R]
    (j : σ) (a b : MvPolynomial σ R) :
    X j ∣ a * b ↔ X j ∣ a ∨ X j ∣ b := by
  classical
  rw [← aeval_update_zero_eq_zero_iff_X_dvd, ← aeval_update_zero_eq_zero_iff_X_dvd,
    ← aeval_update_zero_eq_zero_iff_X_dvd, map_mul, mul_eq_zero]

private theorem exists_not_X_dvd_factor [CommRing R] [IsDomain R]
    (j : σ) {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∃ (r : ℕ) (f' : MvPolynomial σ R),
      f = X j ^ r * f' ∧ f' ≠ 0 ∧ ¬ X j ∣ f' ∧
      polySparsity f' = polySparsity f ∧ f'.totalDegree ≤ f.totalDegree := by
  classical
  have hne : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (MvPolynomial.support_eq_empty.not.2 hf)
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image f.support (fun m => m j) hne
  let r := m₀ j
  let f' : MvPolynomial σ R := ∑ m ∈ f.support, monomial (m - Finsupp.single j r) (f.coeff m)
  have hmul : X j ^ r * f' = f := by
    rw [Finset.mul_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hr : r ≤ m j := hmin m hm
    have hadd : m - Finsupp.single j r + Finsupp.single j r = m := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    rw [mul_comm, ← MvPolynomial.monomial_add_single, hadd]
  have hf'0 : f' ≠ 0 := fun h0 => hf (by rw [← hmul, h0, mul_zero])
  have hsp : polySparsity f' = polySparsity f := by
    rw [← hmul, polySparsity_X_pow_mul]
  have hndvd : ¬ X j ∣ f' := by
    rw [← aeval_update_zero_eq_zero_iff_X_dvd]
    intro h0
    have hm₀' : (m₀ - Finsupp.single j r) ∈ f'.support := by
      rw [mem_support_iff]
      dsimp only [f']
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m₀]
      · simp [mem_support_iff.1 hm₀]
      · intro m hm hne'
        rw [MvPolynomial.coeff_monomial]
        have hne_s : m - Finsupp.single j r ≠ m₀ - Finsupp.single j r := by
          intro heq
          apply hne'
          have hr1 : r ≤ m j := hmin m hm
          ext i
          have hi := congrArg (fun u : σ →₀ ℕ => u i) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
          split_ifs at hi with hij
          · subst hij; omega
          · omega
        simp [hne_s]
      · intro hnot; exact absurd hm₀ hnot
    have hzero_j : (m₀ - Finsupp.single j r) j = 0 := by simp [r]
    have hval : (aeval (Function.update (X : σ → MvPolynomial σ R) j 0) f').coeff
        (m₀ - Finsupp.single j r) = f'.coeff (m₀ - Finsupp.single j r) := by
      conv_lhs => rw [f'.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ m' ∈ f'.support,
          (aeval (Function.update (X : σ → MvPolynomial σ R) j 0)
            (monomial m' (f'.coeff m'))).coeff (m₀ - Finsupp.single j r) =
          if m' j = 0 ∧ m' = m₀ - Finsupp.single j r then f'.coeff m' else 0 := by
        intro m' _
        rw [aeval_monomial, algebraMap_eq]
        by_cases h0j : m' j = 0
        · have hprod : (m'.prod fun i e =>
              Function.update (X : σ → MvPolynomial σ R) j 0 i ^ e) = monomial m' 1 := by
            rw [Finsupp.prod]
            have heq : ∀ i ∈ m'.support,
                Function.update (X : σ → MvPolynomial σ R) j 0 i ^ m' i = X i ^ m' i := by
              intro i hi
              have hij : i ≠ j := fun h => (Finsupp.mem_support_iff.1 hi) (h ▸ h0j)
              rw [Function.update_of_ne hij]
            rw [Finset.prod_congr rfl heq, MvPolynomial.monomial_eq, map_one, one_mul,
              Finsupp.prod]
          rw [hprod, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp [h0j]
        · have hjmem : j ∈ m'.support := Finsupp.mem_support_iff.2 h0j
          have hprod0 : (m'.prod fun i e =>
              Function.update (X : σ → MvPolynomial σ R) j 0 i ^ e) = 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_eq_zero hjmem (by simp [zero_pow h0j])
          simp [hprod0, h0j]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (m₀ - Finsupp.single j r)]
      · simp [hzero_j]
      · intro m' _ hne'; simp [hne']
      · intro hnot; exact absurd hm₀' hnot
    rw [h0, AddMonoidAlgebra.coeff_zero] at hval
    exact mem_support_iff.1 hm₀' hval.symm
  have hdeg : f'.totalDegree ≤ f.totalDegree := by
    refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_monomial_le _ _).trans ?_
    have hle_m : ((m - Finsupp.single j r).sum fun _ e => e) ≤ (m.sum fun _ e => e) := by
      rw [Finsupp.sum, Finsupp.sum, ← Finsupp.degree_apply, ← Finsupp.degree_apply]
      exact Finsupp.degree_mono (tsub_le_self : m - Finsupp.single j r ≤ m)
    exact hle_m.trans (le_totalDegree hm)
  exact ⟨r, f', hmul.symm, hf'0, hndvd, hsp, hdeg⟩

private theorem polySparsity_pderiv_add_one_le [CommRing R]
    (j : σ) {f : MvPolynomial σ R} (hndvd : ¬ X j ∣ f) :
    polySparsity (pderiv j f) + 1 ≤ polySparsity f := by
  classical
  have hzero_exists : ∃ m ∈ f.support, m j = 0 := by
    by_contra hall
    push Not at hall
    apply hndvd
    rw [← aeval_update_zero_eq_zero_iff_X_dvd]
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [aeval_monomial, algebraMap_eq]
    have hmj : m j ≠ 0 := hall m hm
    have hprod0 : (m.prod fun i e =>
        Function.update (X : σ → MvPolynomial σ R) j 0 i ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hmj) (by simp [zero_pow hmj])
    simp [hprod0]
  obtain ⟨m₀, hm₀, hm₀j⟩ := hzero_exists
  have hsub : (pderiv j f).support ⊆
      (f.support.erase m₀).image (fun m => m - Finsupp.single j 1) := by
    intro k hk
    rw [mem_support_iff] at hk
    conv_lhs at hk => rw [f.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum] at hk
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [pderiv_monomial, MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hmk
    · have hmj : m j ≠ 0 := fun h0 => hne (by simp [h0])
      have hne₀ : m ≠ m₀ := fun heq => hmj (heq ▸ hm₀j)
      exact Finset.mem_image.2 ⟨m, Finset.mem_erase.2 ⟨hne₀, hm⟩, hmk⟩
    · exact absurd rfl hne
  have hcard1 : polySparsity (pderiv j f) ≤ (f.support.erase m₀).card := by
    rw [polySparsity_eq_card_support]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard2 : (f.support.erase m₀).card + 1 = f.support.card :=
    Finset.card_erase_add_one hm₀
  rw [polySparsity_eq_card_support f]
  omega

/-- **Claim 2.1 (`Prem.tex:38-40`, `lem_div`)**: over an integral domain `R` of characteristic 0
(or characteristic `p > f.totalDegree`), if `f ≠ 0` is divisible by `ℓ ^ d` for a linear form `ℓ`
in at least 2 variables, then $\mathcal{S}(f) \ge d + 1$. -/
theorem polySparsity_ge_of_linearForm_pow_dvd [CommRing R] [IsDomain R]
    {f ℓ : MvPolynomial σ R} {d : ℕ}
    (hchar : CharZero R ∨ ∃ p : ℕ, CharP R p ∧ f.totalDegree < p)
    (hf : f ≠ 0) (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card) (hdvd : ℓ ^ d ∣ f) :
    d + 1 ≤ polySparsity f := by
  classical
  induction d generalizing f with
  | zero =>
    exact polySparsity_pos_iff.2 hf
  | succ d ih =>
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < ℓ.vars.card)
    obtain ⟨r, f', hf_eq, hf'0, hndvd, hsp, hdeg⟩ := exists_not_X_dvd_factor j hf
    have hnot_X_ℓ : ¬ X j ∣ ℓ := not_X_dvd_linearForm_of_two_le hℓ h2 j
    have hdvd' : ℓ ^ (d + 1) ∣ f' := by
      have h1 : ℓ ^ (d + 1) ∣ X j ^ r * f' := hf_eq ▸ hdvd
      obtain ⟨h, hh⟩ := h1
      have hXr_dvd_h : ∀ t (g : MvPolynomial σ R), X j ^ t ∣ ℓ ^ (d + 1) * g → X j ^ t ∣ g := by
        intro t
        induction t with
        | zero => intro g _; simp
        | succ t iht =>
          intro g htg
          have h1dvd : X j ∣ ℓ ^ (d + 1) * g := dvd_trans ⟨X j ^ t, by rw [pow_succ']⟩ htg
          have hX_ndvd_pow : ¬ X j ∣ ℓ ^ (d + 1) := by
            intro hpow
            have : ∀ k, X j ∣ ℓ ^ k → X j ∣ ℓ := by
              intro k
              induction k with
              | zero =>
                intro h1
                have h0 := (aeval_update_zero_eq_zero_iff_X_dvd j 1).2 h1
                simp at h0
              | succ k ihk =>
                intro hk
                rw [pow_succ, X_dvd_mul_iff] at hk
                exact hk.elim ihk id
            exact hnot_X_ℓ (this _ hpow)
          have hXg : X j ∣ g := (X_dvd_mul_iff j _ _).1 h1dvd |>.resolve_left hX_ndvd_pow
          obtain ⟨g', rfl⟩ := hXg
          have htg' : X j ^ t ∣ ℓ ^ (d + 1) * g' := by
            obtain ⟨q, hq⟩ := htg
            refine ⟨q, ?_⟩
            have hXne : (X j : MvPolynomial σ R) ≠ 0 := X_ne_zero j
            apply mul_left_cancel₀ hXne
            calc X j * (ℓ ^ (d + 1) * g') = ℓ ^ (d + 1) * (X j * g') := by ring
              _ = X j ^ (t + 1) * q := hq
              _ = X j * (X j ^ t * q) := by rw [pow_succ', mul_assoc]
          obtain ⟨q', hq'⟩ := iht g' htg'
          exact ⟨q', by rw [hq', pow_succ', mul_assoc]⟩
      have hXrf : X j ^ r ∣ ℓ ^ (d + 1) * h := ⟨f', hh.symm⟩
      obtain ⟨h', hh'⟩ := hXr_dvd_h r h hXrf
      refine ⟨h', mul_left_cancel₀ (pow_ne_zero r (X_ne_zero j)) ?_⟩
      calc X j ^ r * f' = ℓ ^ (d + 1) * h := hh
        _ = ℓ ^ (d + 1) * (X j ^ r * h') := by rw [hh']
        _ = X j ^ r * (ℓ ^ (d + 1) * h') := by ring
    obtain ⟨h', hh'⟩ := hdvd'
    have hh'0 : h' ≠ 0 := fun h0 => hf'0 (by rw [hh', h0, mul_zero])
    have hpd_dvd : ℓ ^ d ∣ pderiv j f' := by
      rw [hh', pderiv_mul, pderiv_pow]
      refine dvd_add ?_ ?_
      · refine ⟨((d + 1 : ℕ) : MvPolynomial σ R) * pderiv j ℓ * h', ?_⟩
        simp only [Nat.add_sub_cancel]
        ring
      · refine ⟨ℓ * pderiv j h', ?_⟩
        rw [pow_succ]; ring
    have hpd_deg : (pderiv j f').totalDegree ≤ f'.totalDegree := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun k hk => ?_
      rw [mem_support_iff] at hk
      conv_lhs at hk => rw [f'.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum] at hk
      obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [pderiv_monomial, MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hmk
      · have hle : (k.sum fun _ e => e) ≤ (m.sum fun _ e => e) := by
          rw [← hmk, Finsupp.sum, Finsupp.sum, ← Finsupp.degree_apply, ← Finsupp.degree_apply]
          exact Finsupp.degree_mono (tsub_le_self : m - Finsupp.single j 1 ≤ m)
        exact hle.trans (le_totalDegree hm)
      · exact absurd rfl hne
    have hpd_ne0 : pderiv j f' ≠ 0 := by
      have hdegj : 0 < f'.degreeOf j := by
        have hℓ_degj : ℓ.degreeOf j = 1 := hℓ.degreeOf_eq_one hj
        have hℓ_ne0 : ℓ ≠ 0 := fun h0 => by simp [h0] at hj
        rw [hh', MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ hℓ_ne0) hh'0]
        have hpow_deg : ∀ k, (ℓ ^ k).degreeOf j = k * ℓ.degreeOf j := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ hℓ_ne0) hℓ_ne0, ihk]
            ring
        rw [hpow_deg, hℓ_degj]
        omega
      obtain ⟨m, hm, hmj⟩ : ∃ m ∈ f'.support, 0 < m j := by
        by_contra hall
        push Not at hall
        have hle0 : f'.degreeOf j ≤ 0 :=
          degreeOf_le_iff.2 fun m hm => hall m hm
        omega
      intro hpd0
      have hcoeff := congrArg (fun p : MvPolynomial σ R => p.coeff (m - Finsupp.single j 1)) hpd0
      rw [AddMonoidAlgebra.coeff_zero] at hcoeff
      have hpd_coeff : (pderiv j f').coeff (m - Finsupp.single j 1) =
          f'.coeff m * (m j : R) := by
        conv_lhs => rw [f'.as_sum, map_sum]
        rw [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [pderiv_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro m' hm' hne'
          rw [pderiv_monomial, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · by_cases hm'j : m' j = 0
            · simp [hm'j]
            · exfalso
              apply hne'
              ext i
              have hi := congrArg (fun u : σ →₀ ℕ => u i) heq
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
              split_ifs at hi with hij
              · subst hij; omega
              · omega
          · rfl
        · intro hnot; exact absurd hm hnot
      rw [hpd_coeff] at hcoeff
      have hcast_ne0 : (m j : R) ≠ 0 := by
        rcases hchar with h0 | ⟨p, hcp, hfp⟩
        · exact Nat.cast_ne_zero.2 hmj.ne'
        · have : CharP R p := hcp
          rw [ne_eq, CharP.cast_eq_zero_iff R p]
          have hmj_lt : m j < p := by
            have h1 : m j ≤ m.sum fun _ e => e :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hmj.ne')
            have h2 := le_totalDegree hm
            omega
          exact Nat.not_dvd_of_pos_of_lt hmj hmj_lt
      exact mul_ne_zero (mem_support_iff.1 hm) hcast_ne0 hcoeff
    have hchar' : CharZero R ∨ ∃ p : ℕ, CharP R p ∧ (pderiv j f').totalDegree < p := by
      rcases hchar with h0 | ⟨p, hcp, hfp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨p, hcp, (hpd_deg.trans hdeg).trans_lt hfp⟩
    have hih := ih hchar' hpd_ne0 hpd_dvd
    have hstep := polySparsity_pderiv_add_one_le j hndvd
    rw [← hsp]
    omega

end DivisibilityBound

/-! ### Full-support lower bound for products of linearly independent linear forms (Claim 2.2) -/

section FullSupportBound

variable {ι F : Type*}

/-- Repeated partial derivative along a list of variables. -/
private noncomputable def pderivList [CommRing F] (L : List ι) (f : MvPolynomial ι F) :
    MvPolynomial ι F :=
  L.foldr (fun x p => pderiv x p) f

private theorem pderivList_nil [CommRing F] (f : MvPolynomial ι F) : pderivList [] f = f := rfl

private theorem pderivList_cons [CommRing F] (x : ι) (L : List ι) (f : MvPolynomial ι F) :
    pderivList (x :: L) f = pderiv x (pderivList L f) := rfl

private theorem pderiv_linearForm [CommRing F]
    {ℓ : MvPolynomial ι F} (hℓ : IsLinearForm ℓ) (x : ι) :
    pderiv x ℓ = C (ℓ.coeff (Finsupp.single x 1)) := by
  classical
  conv_lhs => rw [hℓ.eq_sum_vars, map_sum]
  by_cases hx : x ∈ ℓ.vars
  · rw [Finset.sum_eq_single x]
    · rw [pderiv_C_mul, pderiv_X, Pi.single_eq_same, mul_one]
    · intro i _ hix
      rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hix, mul_zero]
    · intro hnot; exact absurd hx hnot
  · have h0 : ℓ.coeff (Finsupp.single x 1) = 0 := by
      by_contra hc
      exact hx ((MvPolynomial.mem_vars_iff_mem_support x).2
        ⟨Finsupp.single x 1, mem_support_iff.2 hc, by simp⟩)
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hix, mul_zero]

private theorem pderivList_linearForm_pow [CommRing F]
    {ℓ : MvPolynomial ι F} (hℓ : IsLinearForm ℓ) (L : List ι) {d : ℕ} (hL : L.length ≤ d) :
    pderivList L (ℓ ^ d) =
      C (((d.choose L.length * L.length.factorial : ℕ) : F) *
        (L.map fun x => ℓ.coeff (Finsupp.single x 1)).prod) * ℓ ^ (d - L.length) := by
  classical
  induction L with
  | nil => simp [pderivList]
  | cons x L ih =>
    rw [pderivList_cons, ih (by simp only [List.length_cons] at hL; omega)]
    rw [pderiv_C_mul, pderiv_pow, pderiv_linearForm hℓ x]
    have hlen : (x :: L).length = L.length + 1 := rfl
    have hle : L.length + 1 ≤ d := hL
    have hsub : d - L.length - 1 = d - (L.length + 1) := by omega
    have hcoeff : ((d.choose L.length * L.length.factorial : ℕ) : F) * ((d - L.length : ℕ) : F) =
        ((d.choose (L.length + 1) * (L.length + 1).factorial : ℕ) : F) := by
      have hnat : d.choose L.length * L.length.factorial * (d - L.length) =
          d.choose (L.length + 1) * (L.length + 1).factorial := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : L.length ≤ d)
        have h2 := Nat.choose_mul_factorial_mul_factorial hle
        have h3 : (d - L.length).factorial = (d - L.length) * (d - (L.length + 1)).factorial := by
          have : d - L.length = (d - (L.length + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hpos : 0 < (d - (L.length + 1)).factorial := Nat.factorial_pos _
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc d.choose L.length * L.length.factorial * (d - L.length) *
                (d - (L.length + 1)).factorial
            = d.choose L.length * L.length.factorial * (d - L.length).factorial := by
              rw [h3]; ring
          _ = d.factorial := h1
          _ = d.choose (L.length + 1) * (L.length + 1).factorial *
                (d - (L.length + 1)).factorial := h2.symm
      rw [← Nat.cast_mul]
      exact congrArg Nat.cast hnat
    rw [hlen, hsub, List.map_cons, List.prod_cons]
    simp only [map_mul]
    rw [← map_natCast C (d - L.length)]
    have hmul : (C (((d.choose L.length * L.length.factorial : ℕ) : F)) : MvPolynomial ι F) *
          C ((d - L.length : ℕ) : F) =
        C (((d.choose (L.length + 1) * (L.length + 1).factorial : ℕ) : F)) := by
      rw [← map_mul, hcoeff]
    calc C (((d.choose L.length * L.length.factorial : ℕ) : F)) *
            C (L.map fun x => ℓ.coeff (Finsupp.single x 1)).prod *
            (C ((d - L.length : ℕ) : F) * ℓ ^ (d - (L.length + 1)) *
              C (ℓ.coeff (Finsupp.single x 1)))
        = (C (((d.choose L.length * L.length.factorial : ℕ) : F)) * C ((d - L.length : ℕ) : F)) *
            (C (ℓ.coeff (Finsupp.single x 1)) *
              C (L.map fun x => ℓ.coeff (Finsupp.single x 1)).prod) *
            ℓ ^ (d - (L.length + 1)) := by ring
      _ = _ := by rw [hmul]

private theorem pderiv_finset_prod [CommRing F] {α : Type*} [DecidableEq α]
    (x : ι) (s : Finset α) (g : α → MvPolynomial ι F) :
    pderiv x (∏ r ∈ s, g r) =
      ∑ r₀ ∈ s, ∏ r ∈ s, if r = r₀ then pderiv x (g r) else g r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert ha, ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ a := fun h => ha (h ▸ hr)
      simp [hne]
    · refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      rw [Finset.prod_insert ha]
      have hne : a ≠ r₀ := fun h => ha (h ▸ hr₀)
      simp [hne]

private def subList {n : ℕ} (L : List ι) (φ : Fin L.length → Fin n) (r : Fin n) : List ι :=
  (List.finRange L.length).filterMap (fun t => if φ t = r then some (L.get t) else none)

private theorem subList_nil {n : ℕ} (φ : Fin ([] : List ι).length → Fin n) (r : Fin n) :
    subList [] φ r = [] := rfl

private theorem subList_cons {n : ℕ} (x : ι) (L : List ι) (r₀ : Fin n)
    (φ : Fin L.length → Fin n) (r : Fin n) :
    subList (x :: L) (Fin.cons r₀ φ) r =
      if r = r₀ then x :: subList L φ r else subList L φ r := by
  dsimp only [subList]
  change (List.finRange (L.length + 1)).filterMap
      (fun t => if Fin.cons (α := fun _ => Fin n) r₀ φ t = r then
        some ((x :: L).get t) else none) = _
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  simp only [Fin.cons_zero, List.get_eq_getElem]
  have htail : (List.finRange L.length).filterMap
      ((fun t : Fin (L.length + 1) =>
          if Fin.cons (α := fun _ => Fin n) r₀ φ t = r then some (x :: L)[t.1] else none) ∘
        Fin.succ) =
      (List.finRange L.length).filterMap
        (fun t => if φ t = r then some L[t.1] else none) := rfl
  rw [htail]
  by_cases h : r = r₀
  · simp [h]
  · simp [h, Ne.symm h]

private theorem subList_length_le {n : ℕ} (L : List ι) (φ : Fin L.length → Fin n) (r : Fin n) :
    (subList L φ r).length ≤ L.length := by
  dsimp only [subList]
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem subList_length_eq_card {n : ℕ} (L : List ι) (φ : Fin L.length → Fin n) (r : Fin n) :
    (subList L φ r).length = (Finset.univ.filter fun t : Fin L.length => φ t = r).card := by
  have h1 : ∀ l : List (Fin L.length),
      (l.filterMap (fun t => if φ t = r then some (L.get t) else none)).length =
        (l.filter (fun t => decide (φ t = r))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : φ a = r
      · simp only [List.filterMap_cons, List.filter_cons, h, ↓reduceIte, decide_true,
          List.length_cons, ih]
      · simp only [List.filterMap_cons, List.filter_cons, h, ↓reduceIte, decide_false,
          Bool.false_eq_true, ih]
  rw [subList, h1]
  have hnd : ((List.finRange L.length).filter (fun t => decide (φ t = r))).Nodup :=
    (List.nodup_finRange L.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext t
  simp

private theorem pderivList_prod [CommRing F] {n : ℕ} (L : List ι)
    (f : Fin n → MvPolynomial ι F) :
    pderivList L (∏ r : Fin n, f r) =
      ∑ φ : Fin L.length → Fin n, ∏ r : Fin n, pderivList (subList L φ r) (f r) := by
  induction L with
  | nil =>
    rw [pderivList_nil]
    have huniq : (∑ φ : Fin ([] : List ι).length → Fin n,
        ∏ r : Fin n, pderivList (subList [] φ r) (f r)) = ∏ r : Fin n, f r := by
      have : Unique (Fin ([] : List ι).length → Fin n) :=
        ⟨⟨Fin.elim0⟩, fun g => funext fun t => Fin.elim0 t⟩
      simp [subList_nil, pderivList_nil]
    exact huniq.symm
  | cons x L ih =>
    rw [pderivList_cons, ih, map_sum]
    simp_rw [pderiv_finset_prod]
    rw [Finset.sum_comm]
    have heq : (∑ r₀ : Fin n, ∑ φ : Fin L.length → Fin n,
        ∏ r : Fin n, if r = r₀ then pderiv x (pderivList (subList L φ r) (f r))
          else pderivList (subList L φ r) (f r)) =
        ∑ p : Fin n × (Fin L.length → Fin n),
          ∏ r : Fin n, pderivList (subList (x :: L) (Fin.cons p.1 p.2) r) (f r) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun φ _ => ?_
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [subList_cons]
      split_ifs <;> rfl
    rw [heq]
    let e : Fin n × (Fin L.length → Fin n) ≃ (Fin (x :: L).length → Fin n) :=
      Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin n)
    exact Fintype.sum_equiv e _ _ fun p => rfl

private theorem pderivList_ne_zero_implies_polySupport_ge [CommRing F]
    {L : List ι} (hnd : L.Nodup) {f : MvPolynomial ι F} (hne : pderivList L f ≠ 0) :
    L.length ≤ polySupport f := by
  classical
  have hex : ∀ (L' : List ι) (g : MvPolynomial ι F) (m : ι →₀ ℕ),
      m ∈ (pderivList L' g).support →
        ∃ m' ∈ g.support, (∀ y, m y ≤ m' y) ∧ (∀ y ∈ L', 0 < m' y) := by
    intro L'
    induction L' with
    | nil =>
      intro g m hm
      exact ⟨m, hm, fun _ => le_rfl, fun _ h => nomatch h⟩
    | cons x L' ih =>
      intro g m hm
      rw [pderivList_cons, mem_support_iff] at hm
      conv_lhs at hm => rw [(pderivList L' g).as_sum, map_sum]
      rw [MvPolynomial.coeff_sum] at hm
      obtain ⟨m₁, hm₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [pderiv_monomial, MvPolynomial.coeff_monomial] at hne₁
      split_ifs at hne₁ with hmk
      · have hm₁x : 0 < m₁ x := Nat.pos_of_ne_zero (fun h0 => hne₁ (by simp [h0]))
        obtain ⟨m', hm', hle, hall⟩ := ih g m₁ hm₁
        refine ⟨m', hm', fun y => ?_, fun y hy => ?_⟩
        · rw [← hmk, Finsupp.tsub_apply]
          exact (Nat.sub_le _ _).trans (hle y)
        · rcases List.mem_cons.1 hy with rfl | hy'
          · exact hm₁x.trans_le (hle y)
          · exact hall y hy'
      · exact absurd rfl hne₁
  have hsupp_ne : (pderivList L f).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (MvPolynomial.support_eq_empty.not.2 hne)
  obtain ⟨m, hm⟩ := hsupp_ne
  obtain ⟨m', hm', _, hall⟩ := hex L f m hm
  have hsub : L.toFinset ⊆ m'.support := by
    intro y hy
    exact Finsupp.mem_support_iff.2 (hall y (List.mem_toFinset.1 hy)).ne'
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ m'.support.card := Finset.card_le_card hsub
    _ = monomialSupport m' := rfl
    _ ≤ polySupport f := Finset.le_sup (f := monomialSupport) hm'

private theorem aeval_injective_of_linearIndependent [Field F] {n : ℕ}
    (ℓ : Fin n → MvPolynomial ι F) (hlin : ∀ i, IsLinearForm (ℓ i))
    (hli : LinearIndependent F ℓ) :
    Function.Injective (aeval ℓ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial ι F) := by
  classical
  let V : Finset ι := Finset.univ.biUnion fun i => (ℓ i).vars
  have hℓ_sum : ∀ i : Fin n,
      ℓ i = ∑ y ∈ V, C ((ℓ i).coeff (Finsupp.single y 1)) * X y := by
    intro i
    conv_lhs => rw [(hlin i).eq_sum_vars]
    refine Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun k => (ℓ k).vars) (Finset.mem_univ i)) ?_
    intro y _ hy
    have h0 : (ℓ i).coeff (Finsupp.single y 1) = 0 := by
      by_contra hc
      exact hy ((MvPolynomial.mem_vars_iff_mem_support y).2
        ⟨Finsupp.single y 1, mem_support_iff.2 hc, by simp⟩)
    simp [h0]
  let M : (Fin n → F) →ₗ[F] (V → F) :=
    { toFun := fun c y => ∑ i : Fin n, c i * (ℓ i).coeff (Finsupp.single y.1 1)
      map_add' := fun c₁ c₂ => by
        ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext y; simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker M = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hcomb : ∑ i : Fin n, c i • ℓ i = 0 := by
      have h1 : ∀ i : Fin n, c i • ℓ i =
          ∑ y ∈ V, C (c i * (ℓ i).coeff (Finsupp.single y 1)) * X y := by
        intro i
        conv_lhs => rw [hℓ_sum i]
        rw [smul_eq_C_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, ← map_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [← Finset.sum_mul, ← map_sum]
      have hy0 : (M c) ⟨y, hy⟩ = 0 := congrFun hc ⟨y, hy⟩
      dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk] at hy0
      rw [hy0, map_zero, zero_mul]
    funext i
    exact Fintype.linearIndependent_iff.1 hli c hcomb i
  obtain ⟨N, hNM⟩ := LinearMap.exists_leftInverse_of_injective M hker
  let g : ι → MvPolynomial (Fin n) F := fun y =>
    if hy : y ∈ V then ∑ k : Fin n, C (N (Pi.single ⟨y, hy⟩ 1) k) * X k else 0
  have hcomp : ∀ i : Fin n, aeval g (ℓ i) = X i := by
    intro i
    rw [hℓ_sum i, map_sum]
    have h1 : ∑ y ∈ V, aeval g (C ((ℓ i).coeff (Finsupp.single y 1)) * X y) =
        ∑ y : V, ∑ k : Fin n,
          C ((ℓ i).coeff (Finsupp.single y.1 1) * N (Pi.single y 1) k) * X k := by
      rw [← Finset.sum_coe_sort V]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
      dsimp only [g]
      rw [dite_eq_left y.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← map_mul]
    rw [h1, Finset.sum_comm]
    have hvec : (∑ y : V, (ℓ i).coeff (Finsupp.single y.1 1) •
        (Pi.single y (1 : F) : V → F)) = M (Pi.single i 1) := by
      ext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single z]
      · simp [Pi.single_apply]
      · intro y _ hyz
        simp [Pi.single_eq_of_ne hyz.symm]
      · intro hnot; exact absurd (Finset.mem_univ z) hnot
    have hNvec : N (∑ y : V, (ℓ i).coeff (Finsupp.single y.1 1) •
        (Pi.single y (1 : F) : V → F)) = Pi.single i 1 := by
      rw [hvec]
      exact congrFun (congrArg DFunLike.coe hNM) (Pi.single i 1)
    have h2 : ∀ k : Fin n,
        ∑ y : V, C ((ℓ i).coeff (Finsupp.single y.1 1) * N (Pi.single y 1) k) * X k =
          C ((Pi.single i (1 : F) : Fin n → F) k) * X k := by
      intro k
      rw [← Finset.sum_mul, ← map_sum]
      congr 2
      have hk := congrFun hNvec k
      rw [map_sum] at hk
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      exact hk
    simp_rw [h2]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hleft : ∀ p : MvPolynomial (Fin n) F, aeval g (aeval ℓ p) = p := by
    have hhom : (aeval g).comp (aeval ℓ) = AlgHom.id F (MvPolynomial (Fin n) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [hcomp i]
    intro p
    exact congrArg (fun f => f p) hhom
  exact Function.LeftInverse.injective hleft

/-- **Claim 2.2 (`Prem.tex:42-44`, `FullSupport`)**: over a field `F`, let `σ ≤ d`, let
`ℓ : Fin n → MvPolynomial ι F` be linearly independent linear forms with at least `σ` variables in
the union of their variable sets, and suppose `CharZero F`, or `CharP F p` with `d < p` or
(`σ < p` and `d = p ^ k - 1`). Then $\mathrm{Supp}(\prod_{i=1}^n \ell_i^d) \ge \sigma$. -/
theorem polySupport_prod_linearForm_pow_ge [Field F] [DecidableEq ι]
    {σ d n : ℕ} (hd : σ ≤ d) (ℓ : Fin n → MvPolynomial ι F)
    (hlin : ∀ i, IsLinearForm (ℓ i))
    (hli : LinearIndependent F ℓ)
    (hvars : σ ≤ (Finset.univ.biUnion fun i => (ℓ i).vars).card)
    (hchar : CharZero F ∨ ∃ p : ℕ, CharP F p ∧ p.Prime ∧
      (d < p ∨ (σ < p ∧ ∃ k : ℕ, d = p ^ k - 1))) :
    σ ≤ polySupport (∏ i : Fin n, ℓ i ^ d) := by
  classical
  let V : Finset ι := Finset.univ.biUnion fun i => (ℓ i).vars
  obtain ⟨T, hTV, hTcard⟩ := Finset.exists_subset_card_eq hvars
  let U : Fin n → Finset ι := fun r =>
    (ℓ r).vars \ (Finset.univ.filter (· < r)).biUnion (fun a => (ℓ a).vars)
  let S : Fin n → Finset ι := fun r => T ∩ U r
  have hS_sub_vars : ∀ r, S r ⊆ (ℓ r).vars := fun r =>
    Finset.inter_subset_right.trans Finset.sdiff_subset
  have hS_disj_lt : ∀ a b : Fin n, a < b → Disjoint ((ℓ a).vars) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hxU : x ∈ U b := (Finset.mem_inter.1 hxb).2
    have hnotin := (Finset.mem_sdiff.1 hxU).2
    exact hnotin (Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, hxa⟩)
  have hS_pw : Pairwise (fun a b : Fin n => Disjoint (S a) (S b)) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hS_disj_lt a b hlt).mono_left (hS_sub_vars a)
    · exact ((hS_disj_lt b a hgt).mono_left (hS_sub_vars b)).symm
  have hS_union : Finset.univ.biUnion S = T := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      exact (Finset.mem_inter.1 hr).1
    · intro hxT
      have hxV : x ∈ V := hTV hxT
      obtain ⟨r₀, _, hr₀⟩ := Finset.mem_biUnion.1 hxV
      have hne : (Finset.univ.filter fun r : Fin n => x ∈ (ℓ r).vars).Nonempty :=
        ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr₀⟩⟩
      let rmin := (Finset.univ.filter fun r : Fin n => x ∈ (ℓ r).vars).min' hne
      have hrmin_mem : x ∈ (ℓ rmin).vars :=
        (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      refine ⟨rmin, Finset.mem_inter.2 ⟨hxT, Finset.mem_sdiff.2 ⟨hrmin_mem, ?_⟩⟩⟩
      intro hxprev
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hxprev
      have halt : a < rmin := (Finset.mem_filter.1 ha).2
      have hle : rmin ≤ a := Finset.min'_le _ a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩)
      exact not_lt_of_ge hle halt
  let L : List ι := T.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList T
  have hL_len : L.length = σ := by rw [Finset.length_toList, hTcard]
  have hL_mem : ∀ t : Fin L.length, L.get t ∈ T := fun t =>
    Finset.mem_toList.1 (List.get_mem L t)
  have hL_inj : Function.Injective L.get :=
    (List.nodup_iff_injective_get.1 hL_nodup)
  let jStar : Fin n → ℕ := fun r => (S r).card
  let cTerm : (Fin L.length → Fin n) → F := fun φ =>
    ∏ r : Fin n, ((d.choose (subList L φ r).length *
        (subList L φ r).length.factorial : ℕ) : F) *
      ((subList L φ r).map fun x => (ℓ r).coeff (Finsupp.single x 1)).prod
  let mOf : (Fin L.length → Fin n) → (Fin n →₀ ℕ) := fun φ =>
    Finsupp.equivFunOnFinite.symm fun r => d - (subList L φ r).length
  let P : MvPolynomial (Fin n) F := ∑ φ : Fin L.length → Fin n, monomial (mOf φ) (cTerm φ)
  have haeval_P : aeval ℓ P = pderivList L (∏ r : Fin n, ℓ r ^ d) := by
    rw [pderivList_prod, map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [aeval_monomial, algebraMap_eq]
    have hprod_rhs : (∏ r : Fin n, pderivList (subList L φ r) (ℓ r ^ d)) =
        C (cTerm φ) * ∏ r : Fin n, ℓ r ^ (d - (subList L φ r).length) := by
      have hle_r : ∀ r : Fin n, (subList L φ r).length ≤ d := fun r =>
        (subList_length_le L φ r).trans (hL_len.symm ▸ hd)
      have hrew : ∀ r : Fin n,
          pderivList (subList L φ r) (ℓ r ^ d) =
            C (((d.choose (subList L φ r).length *
                (subList L φ r).length.factorial : ℕ) : F) *
              ((subList L φ r).map fun x => (ℓ r).coeff (Finsupp.single x 1)).prod) *
            ℓ r ^ (d - (subList L φ r).length) := fun r =>
        pderivList_linearForm_pow (hlin r) (subList L φ r) (hle_r r)
      simp_rw [hrew, Finset.prod_mul_distrib, ← map_prod]
      rfl
    rw [hprod_rhs]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  let mStar : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r => d - jStar r
  have hex_r : ∀ t : Fin L.length, ∃ r : Fin n, L.get t ∈ S r := fun t => by
    have ht : L.get t ∈ Finset.univ.biUnion S := hS_union.symm ▸ hL_mem t
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 ht
    exact ⟨r, hr⟩
  let φStar : Fin L.length → Fin n := fun t => Classical.choose (hex_r t)
  have hφStar_mem : ∀ t : Fin L.length, L.get t ∈ S (φStar t) := fun t =>
    Classical.choose_spec (hex_r t)
  have hφStar_iff : ∀ (r : Fin n) (t : Fin L.length), φStar t = r ↔ L.get t ∈ S r := by
    intro r t
    constructor
    · rintro rfl; exact hφStar_mem t
    · intro hmem
      by_contra hne
      exact Finset.disjoint_left.1 (hS_pw hne) (hφStar_mem t) hmem
  have hφStar_len : ∀ r : Fin n, (subList L φStar r).length = jStar r := by
    intro r
    rw [subList_length_eq_card]
    have himg : (Finset.univ.filter fun t : Fin L.length => φStar t = r).image L.get = S r := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (hφStar_iff r t).1 ht
      · intro hx
        have hxT : x ∈ T := (Finset.mem_inter.1 hx).1
        obtain ⟨t, ht⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hxT)
        exact ⟨t, (hφStar_iff r t).2 (ht.symm ▸ hx), ht⟩
    rw [← Finset.card_image_of_injective _ hL_inj, himg]
  have hφStar_m : mOf φStar = mStar := by
    ext r
    simp [mOf, mStar, hφStar_len r]
  have hcoeff_pos : ∀ k : ℕ, k ≤ σ → ((d.choose k * k.factorial : ℕ) : F) ≠ 0 := by
    intro k hk
    have hkd : k ≤ d := hk.trans hd
    rcases hchar with h0 | ⟨p, hcp, hp, hdp | ⟨hσp, e, rfl⟩⟩
    · exact Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.choose_pos hkd) (Nat.factorial_pos k)).ne'
    · have : CharP F p := hcp
      rw [ne_eq, CharP.cast_eq_zero_iff F p]
      intro hdvd
      have hfac := Nat.choose_mul_factorial_mul_factorial hkd
      have hdvd_fac : p ∣ d.factorial := by
        rw [← hfac]
        exact dvd_mul_of_dvd_left hdvd _
      exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)
    · have : CharP F p := hcp
      have hgood : GoodBinomDeg F (p ^ e - 1) := Or.inr ⟨p, hcp, hp, Or.inr ⟨e, rfl⟩⟩
      rw [Nat.cast_mul]
      refine mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hgood hkd) ?_
      rw [ne_eq, CharP.cast_eq_zero_iff F p]
      intro hdvd
      exact absurd (hp.dvd_factorial.1 hdvd) (by omega)
  have hcStar_ne0 : cTerm φStar ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun r _ => mul_ne_zero ?_ ?_
    · exact hcoeff_pos _ ((subList_length_le L φStar r).trans hL_len.le)
    · refine List.prod_ne_zero ?_
      intro hmem0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.1 hmem0
      dsimp only [subList] at hx
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 hx
      split_ifs at ht with htr
      simp only [Option.some.injEq] at ht
      rw [← ht] at hx0
      exact (hlin r).coeff_single_ne_zero (hS_sub_vars r ((hφStar_iff r t).1 htr)) hx0
  have hunique : ∀ φ : Fin L.length → Fin n, mOf φ = mStar → cTerm φ ≠ 0 → φ = φStar := by
    intro φ hmφ hcφ
    have hlen_φ : ∀ r : Fin n, (subList L φ r).length = jStar r := by
      intro r
      have hr : d - (subList L φ r).length = d - jStar r :=
        congrArg (fun m : Fin n →₀ ℕ => m r) hmφ
      have h1 : (subList L φ r).length ≤ d := (subList_length_le L φ r).trans (hL_len.symm ▸ hd)
      have h2 : jStar r ≤ d := by
        have hsub : S r ⊆ T := Finset.inter_subset_left
        exact ((Finset.card_le_card hsub).trans hTcard.le).trans hd
      omega
    have hmem_vars : ∀ t : Fin L.length, L.get t ∈ (ℓ (φ t)).vars := by
      intro t
      have hprod_ne : ((subList L φ (φ t)).map
          fun x => (ℓ (φ t)).coeff (Finsupp.single x 1)).prod ≠ 0 :=
        (mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hcφ (φ t) (Finset.mem_univ _))).2
      have hx_mem : L.get t ∈ subList L φ (φ t) := by
        dsimp only [subList]
        refine List.mem_filterMap.2 ⟨t, List.mem_finRange t, by simp⟩
      have hc_ne : (ℓ (φ t)).coeff (Finsupp.single (L.get t) 1) ≠ 0 :=
        fun h0 => hprod_ne (List.prod_eq_zero (List.mem_map.2 ⟨L.get t, hx_mem, h0⟩))
      exact (MvPolynomial.mem_vars_iff_mem_support _).2
        ⟨Finsupp.single (L.get t) 1, mem_support_iff.2 hc_ne, by simp⟩
    have hrec : ∀ k : ℕ, (hk : k < n) →
        ∀ t : Fin L.length, φ t = ⟨k, hk⟩ ↔ L.get t ∈ S ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let r : Fin n := ⟨k, hk⟩
        let Ar : Finset ι := (Finset.univ.filter fun t : Fin L.length => φ t = r).image L.get
        have hAr_sub : Ar ⊆ S r := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
          have hφt : φ t = r := (Finset.mem_filter.1 ht).2
          have hxT : L.get t ∈ Finset.univ.biUnion S := hS_union.symm ▸ hL_mem t
          obtain ⟨r', _, hxr'⟩ := Finset.mem_biUnion.1 hxT
          rcases lt_trichotomy r' r with hlt | rfl | hgt
          · exfalso
            have hφ_eq := (ih r'.1 hlt r'.2 t).2 hxr'
            exact hlt.ne (hφ_eq.symm.trans hφt)
          · exact hxr'
          · exfalso
            have hxv : L.get t ∈ (ℓ r).vars := hφt ▸ hmem_vars t
            exact Finset.disjoint_left.1 (hS_disj_lt r r' hgt) hxv hxr'
        have hAr_card : Ar.card = (S r).card := by
          dsimp only [Ar]
          rw [Finset.card_image_of_injective _ hL_inj, ← subList_length_eq_card, hlen_φ r]
        have hAr_eq : Ar = S r := Finset.eq_of_subset_of_card_le hAr_sub hAr_card.ge
        intro t
        rw [← hAr_eq]
        simp only [Ar, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hφt; exact ⟨t, hφt, rfl⟩
        · rintro ⟨t', ht', heq⟩
          exact (hL_inj heq) ▸ ht'
    funext t
    have hmem : L.get t ∈ S (φStar t) := hφStar_mem t
    exact (hrec (φStar t).1 (φStar t).2 t).2 hmem
  have hP_ne0 : P ≠ 0 := by
    intro hP0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin n) F => q.coeff mStar) hP0
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    dsimp only [P] at hcoeff
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single φStar] at hcoeff
    · rw [MvPolynomial.coeff_monomial, ite_eq_left hφStar_m] at hcoeff
      exact hcStar_ne0 hcoeff
    · intro φ _ hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hm
      · by_contra hc0
        exact hne (hunique φ hm hc0)
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ φStar) hnot
  have hpd_ne0 : pderivList L (∏ r : Fin n, ℓ r ^ d) ≠ 0 := by
    rw [← haeval_P]
    intro h0
    have hinj := aeval_injective_of_linearIndependent ℓ hlin hli
    exact hP_ne0 (hinj (by rw [h0, map_zero]))
  rw [← hL_len]
  exact pderivList_ne_zero_implies_polySupport_ge hL_nodup hpd_ne0

end FullSupportBound

end Papers.arxiv_2410_12251
