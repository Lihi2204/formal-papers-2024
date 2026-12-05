module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.HigherDegreeSCR
public import Papers.arxiv_2404_00927.MobiusSCR

/-!
# Explicit Permutation Polynomials with Few Terms

This module formalizes Section 4 results `\label{4.1}` through `\label{4.4}` of
`arXiv:2404.00927v1`, constructing explicit families of permutation trinomials, quadrinomials,
and pentanomials over `E` (`[E : F] = 2`) from three families of admissible polynomials `B(x)`:
- `B(x) = x ^ m` with `Nat.Coprime (m * (q - 1) + 1) (q + 1)` (`\label{4.1}` parts (1)–(6));
- `B(x) = x ^ (q + 1) + x ^ 2` in even characteristic (`\label{4.2}`, showing that `-1` is
  always a square in `mu F E` and the pentanomial vanishes at `0` and `1`);
- `B(x) = a' * x ^ (q + 1) + 1` with `a' + 1 ≠ 0` (`\label{4.3}` parts (1)–(3));
- `B(x) = x ^ q + x ^ (q - 2)` in odd characteristic (`\label{4.4}`, repaired to require
  `Nat.Coprime 5 (q + 1)`, `Nat.Coprime 3 (q - 1)`, `b ∈ F*`, and `b ^ 2 - 4 * Algebra.norm F a`
  to be a nonzero square in `F`).

## Main declarations

- `Papers.«arxiv-2404.00927».isAdmissibleB_monomial`: admissibility of `X ^ m`.
- `Papers.«arxiv-2404.00927».isAdmissibleB_linear`: admissibility of `C a' * X ^ (q + 1) + 1`.
- `Papers.«arxiv-2404.00927».isAdmissibleB_odd_recip`: admissibility of `X ^ q + X ^ (q - 2)`.
- `Papers.«arxiv-2404.00927».cor_4_1_1` through `Papers.«arxiv-2404.00927».cor_4_1_6`:
  explicit trinomial and quadrinomial families (`\label{4.1}`).
- `Papers.«arxiv-2404.00927».cor_4_2_neg_one_is_square_mu` and
  `Papers.«arxiv-2404.00927».cor_4_2_not_bijective`: even-char pentanomial analysis
  (`\label{4.2}`).
- `Papers.«arxiv-2404.00927».cor_4_3_1` through `Papers.«arxiv-2404.00927».cor_4_3_3`:
  binomial and trinomial families (`\label{4.3}`).
- `Papers.«arxiv-2404.00927».cor_4_4`: odd-char pentanomial family (`\label{4.4}`, repaired).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 4:
  `\label{4.1}`–`\label{4.4}`.

## Formalization notes

- Corollary 4.1(2), (4), (5) (`\label{4.1}`) and Corollary 4.3(3) (`\label{4.3}`) omit the
  condition `Nat.Coprime 3 (q - 1)` (`gcd(s, q - 1) = 1` for `s = 3` or `s = q + 2`) and inherit
  the square vs. non-square sign flip of Lemma 3.8 (`\label{3.8}`).
- Corollary 4.1(3) (`\label{4.1}`) has a typographical factor `(a ^ q + a) ^ 3` instead of
  `(a ^ q + b) ^ 3` in the numerator and `(a ^ (q + 1) + b ^ 2) ^ q` instead of
  `(a ^ (q + 1) + b ^ 2) ^ 2` in the denominator of the trace argument.
- Corollary 4.1(6) (`\label{4.1}`) and Corollary 4.3(2) (`\label{4.3}`) omit `Odd m`
  (`Odd (Module.finrank (ZMod 2) F)`, coming from `Nat.Coprime (q + 2) (q - 1) = 1`) and `b ≠ 0`
  (in 4.1(6)), and 4.1(6) has exponent `(q - 1) * (m + 2) + q + 2` for `(q - 1) * (m + q) + q + 2`.
- Corollary 4.2 (`\label{4.2}`) assumes `-1` is a non-square in `mu F E` in even characteristic,
  which never holds since `-1 = 1 = 1 ^ 2`, and the pentanomial vanishes at `0` and `1`.
- Corollary 4.4 (`\label{4.4}`) evaluates `x * B(x) ^ q / B(x)` as `x ^ 3` instead of `x ^ 5`
  (omitting `Nat.Coprime 5 (q + 1)`), states `b ∈ mu F E` instead of `b ∈ F*`, omits
  `Nat.Coprime 3 (q - 1)`, and inherits the non-square vs. square sign flip of Lemma 3.8.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section AdmissibleFamilies

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

omit [Field F] [Finite E] [Algebra F E] in
/-- Helper: on `mu F E`, `x ↦ x ^ k` is a bijection whenever `Nat.Coprime k (qCard F + 1)`. -/
private theorem bijOn_mu_pow_of_coprime {k : ℕ} (hcop : Nat.Coprime k (qCard F + 1)) :
    Set.BijOn (fun x : E ↦ x ^ k) (mu F E) (mu F E) := by
  let N := qCard F + 1
  let c : ℤ := Nat.gcdA k N
  let d : ℤ := Nat.gcdB k N
  have hbez : (k : ℤ) * c + (N : ℤ) * d = 1 := by
    have := Nat.gcd_eq_gcd_ab k N
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
    exact this.symm
  have hpow_inv : ∀ x ∈ mu F E,
      ∃ y ∈ mu F E, y ^ k = x ∧ x ^ k ∈ mu F E ∧
        ∀ z ∈ mu F E, z ^ k = x ^ k → z = x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
    let xu : Eˣ := Units.mk0 x hx0
    have hxuN : xu ^ (N : ℤ) = 1 := by
      ext
      simp only [xu, zpow_natCast, Units.val_one]
      exact hx
    let yu : Eˣ := xu ^ c
    let y : E := (yu : E)
    have hy_mu : y ∈ mu F E := by
      rw [mem_mu_iff]
      have hu : yu ^ N = 1 := by
        calc yu ^ N = (xu ^ (N : ℤ)) ^ c := by
              dsimp only [yu]
              rw [← zpow_natCast, ← zpow_mul, mul_comm c (N : ℤ), zpow_mul]
          _ = 1 ^ c := by rw [hxuN]
          _ = 1 := one_zpow c
      simpa [y] using congr_arg Units.val hu
    have hyk : y ^ k = x := by
      have huk : yu ^ (k : ℕ) = xu := by
        calc yu ^ (k : ℕ) = yu ^ (k : ℤ) * (xu ^ (N : ℤ)) ^ d := by
              rw [zpow_natCast, hxuN, one_zpow, mul_one]
          _ = xu ^ ((k : ℤ) * c + (N : ℤ) * d) := by
              dsimp only [yu]
              rw [← zpow_mul, ← zpow_mul, mul_comm c (k : ℤ), ← zpow_add]
          _ = xu ^ (1 : ℤ) := by rw [hbez]
          _ = xu := zpow_one _
      simpa [y, xu] using congr_arg Units.val huk
    have hxk_mu : x ^ k ∈ mu F E := by
      rw [mem_mu_iff, ← pow_mul, mul_comm k _, pow_mul, hx, one_pow]
    refine ⟨y, hy_mu, hyk, hxk_mu, fun z hz hzk ↦ ?_⟩
    have hz0 : z ≠ 0 := ne_zero_of_mem_mu F E hz
    let zu : Eˣ := Units.mk0 z hz0
    have hzuN : zu ^ (N : ℤ) = 1 := by
      ext
      simp only [zu, zpow_natCast, Units.val_one]
      exact hz
    have hzuk : zu ^ (k : ℕ) = xu ^ (k : ℕ) := by
      ext
      simpa [zu, xu] using hzk
    have hzu_eq : zu = xu := by
      calc zu = zu ^ (1 : ℤ) := (zpow_one _).symm
        _ = zu ^ ((k : ℤ) * c + (N : ℤ) * d) := by rw [hbez]
        _ = (zu ^ (k : ℕ)) ^ c * (zu ^ (N : ℤ)) ^ d := by
            rw [zpow_add, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        _ = (xu ^ (k : ℕ)) ^ c * (xu ^ (N : ℤ)) ^ d := by rw [hzuk, hzuN, hxuN]
        _ = xu ^ ((k : ℤ) * c + (N : ℤ) * d) := by
            rw [zpow_add, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        _ = xu ^ (1 : ℤ) := by rw [hbez]
        _ = xu := zpow_one _
    simpa [zu, xu] using congr_arg Units.val hzu_eq
  refine ⟨fun x hx ↦ (hpow_inv x hx).choose_spec.2.2.1,
    fun x₁ hx₁ x₂ hx₂ h ↦ (hpow_inv x₂ hx₂).choose_spec.2.2.2 x₁ hx₁ h,
    fun x hx ↦ ⟨(hpow_inv x hx).choose, (hpow_inv x hx).choose_spec.1,
      (hpow_inv x hx).choose_spec.2.1⟩⟩

omit [Finite E] in
/-- Admissibility of `B(x) = X ^ m` of index `r = 1` when
`Nat.Coprime (m * (q - 1) + 1) (q + 1)` (`\label{4.1}`). -/
theorem isAdmissibleB_monomial {m : ℕ}
    (hcop : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1)) :
    IsAdmissibleB F E 1 (X ^ m) := by
  refine ⟨fun ζ hζ ↦ ?_, ?_⟩
  · simp [pow_ne_zero m (ne_zero_of_mem_mu F E hζ)]
  · refine (bijOn_mu_pow_of_coprime F E hcop).congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
    have hxm0 : x ^ m ≠ 0 := pow_ne_zero m hx0
    have hq_pos : 1 ≤ qCard F := Fintype.card_pos
    simp only [Polynomial.map_pow, map_X, eval_pow, eval_X, pow_one]
    rw [inv_eq_frobq_of_mem_mu F E hx, frobq_apply, ← pow_mul]
    apply mul_right_cancel₀ hxm0
    rw [div_mul_cancel₀ _ hxm0, ← pow_succ', ← pow_add]
    congr 1
    zify [hq_pos]
    ring

/-- Admissibility of `B(x) = C a' * X ^ (q + 1) + 1` of index `r = 1` when `a' + 1 ≠ 0`
(`\label{4.3}`). -/
theorem isAdmissibleB_linear (hdeg : Module.finrank F E = 2)
    {a' : E} (ha' : a' + 1 ≠ 0) :
    IsAdmissibleB F E 1 (Polynomial.C a' * X ^ (qCard F + 1) + 1) := by
  refine ⟨fun ζ hζ ↦ ?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    rw [hζ, mul_one]
    exact ha'
  · have hfa'_ne : frobq F E a' + 1 ≠ 0 := by
      have heq : frobq F E (a' + 1) = frobq F E a' + 1 := by simp [map_add]
      rw [← heq]
      exact fun h0 ↦ ha' ((frobq F E).injective (by simpa using h0))
    let c : E := (frobq F E a' + 1) / (a' + 1)
    have hc_mu : c ∈ mu F E := by
      rw [mem_mu_iff, pow_succ', ← frobq_apply]
      dsimp only [c]
      simp only [map_div₀, map_add, map_one, frobq_frobq F E hdeg a']
      field_simp [ha', hfa'_ne]
    have hc0 : c ≠ 0 := ne_zero_of_mem_mu F E hc_mu
    have hmul_bij : Set.BijOn (fun x : E ↦ x * c) (mu F E) (mu F E) := by
      refine ⟨fun x hx ↦ mul_mem_mu F E hx hc_mu,
        fun x₁ _ x₂ _ h ↦ mul_right_cancel₀ hc0 h,
        fun y hy ↦ ⟨y * c⁻¹, mul_mem_mu F E hy (inv_mem_mu F E hc_mu), ?_⟩⟩
      dsimp only
      rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    refine hmul_bij.congr fun x hx ↦ ?_
    have hx_inv : x⁻¹ ∈ mu F E := inv_mem_mu F E hx
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      Polynomial.map_one, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, pow_one]
    rw [hx_inv, hx, mul_one, mul_one]
    dsimp only [c]
    field_simp [ha']

/-- Admissibility of `B(x) = X ^ q + X ^ (q - 2)` of index `r = 1` in odd characteristic when
`-1` is a non-square in `mu F E` and `Nat.Coprime 5 (q + 1)` (`\label{4.4}`, repaired). -/
theorem isAdmissibleB_odd_recip (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    (hneg1 : ∀ u ∈ mu F E, u ^ 2 ≠ -1)
    (hcop5 : Nat.Coprime 5 (qCard F + 1)) :
    IsAdmissibleB F E 1 (X ^ qCard F + X ^ (qCard F - 2)) := by
  have hq_odd : Odd (qCard F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  have hq3 : 3 ≤ qCard F := by
    have h1 : 1 < qCard F := Fintype.one_lt_card (α := F)
    rcases hq_odd with ⟨k, hk⟩
    omega
  refine ⟨fun ζ hζ ↦ ?_, ?_⟩
  · have hζ0 : ζ ≠ 0 := ne_zero_of_mem_mu F E hζ
    have hfac : ζ ^ qCard F + ζ ^ (qCard F - 2) = ζ ^ (qCard F - 2) * (ζ ^ 2 + 1) := by
      rw [mul_add, ← pow_add, mul_one, Nat.sub_add_cancel (by omega)]
    simp only [eval_add, eval_pow, eval_X, hfac]
    refine mul_ne_zero (pow_ne_zero _ hζ0) ?_
    intro h0
    apply hneg1 ζ hζ
    exact eq_neg_of_add_eq_zero_left h0
  · refine (bijOn_mu_pow_of_coprime F E hcop5).congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
    have hBx0 : x ^ qCard F + x ^ (qCard F - 2) ≠ 0 := by
      have hfac : x ^ qCard F + x ^ (qCard F - 2) = x ^ (qCard F - 2) * (x ^ 2 + 1) := by
        rw [mul_add, ← pow_add, mul_one, Nat.sub_add_cancel (by omega)]
      rw [hfac]
      refine mul_ne_zero (pow_ne_zero _ hx0) ?_
      intro h0
      exact hneg1 x hx (eq_neg_of_add_eq_zero_left h0)
    have hxq : x ^ qCard F = x⁻¹ := by
      rw [← frobq_apply, ← inv_eq_frobq_of_mem_mu F E hx]
    have hx_inv_q : (x⁻¹) ^ qCard F = x := by
      rw [← frobq_apply, inv_eq_frobq_of_mem_mu F E hx, frobq_frobq F E hdeg x]
    have hx_inv_qm2 : (x⁻¹) ^ (qCard F - 2) = x ^ 3 := by
      have hmul : (x⁻¹) ^ (qCard F - 2) * (x ^ (qCard F + 1)) ^ 2 = x ^ 3 := by
        have h1 : x ^ (qCard F + 1) = 1 := hx
        have h2 : (x⁻¹) ^ (qCard F - 2) * x ^ (qCard F - 2) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
        calc (x⁻¹) ^ (qCard F - 2) * (x ^ (qCard F + 1)) ^ 2
            = (x⁻¹) ^ (qCard F - 2) * x ^ ((qCard F + 1) * 2) := by rw [← pow_mul]
          _ = (x⁻¹) ^ (qCard F - 2) * x ^ ((qCard F - 2) + (qCard F + 4)) := by
              congr 2
              zify [show 2 ≤ qCard F by omega]
              ring
          _ = ((x⁻¹) ^ (qCard F - 2) * x ^ (qCard F - 2)) * x ^ (qCard F + 4) := by
              rw [pow_add, mul_assoc]
          _ = 1 * (x ^ (qCard F + 1) * x ^ 3) := by
              rw [h2, ← pow_add]
          _ = x ^ 3 := by rw [h1, one_mul, one_mul]
      rwa [hx, one_pow, mul_one] at hmul
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, eval_add, eval_pow, eval_X,
      pow_one, hx_inv_q, hx_inv_qm2]
    apply mul_right_cancel₀ hBx0
    rw [div_mul_cancel₀ _ hBx0]
    have hx2q : x ^ 2 * x ^ (qCard F - 2) = x ^ qCard F := by
      rw [← pow_add]
      congr 1
      omega
    calc x ^ 5 * (x ^ qCard F + x ^ (qCard F - 2))
        = x ^ 4 * (x * x ^ qCard F) + x ^ 3 * (x ^ 2 * x ^ (qCard F - 2)) := by ring
      _ = x ^ 4 * x ^ (qCard F + 1) + x ^ 3 * x ^ qCard F := by
          rw [← pow_succ', hx2q]
      _ = x ^ 4 * 1 + x ^ 3 * x⁻¹ := by rw [hx, hxq]
      _ = x * (x + x ^ 3) := by
          field_simp [hx0]
          ring

end AdmissibleFamilies

section ArithmeticHelpers

/-- Helper: `Nat.Coprime 3 (2 ^ k - 1) ↔ Odd k`. -/
private theorem coprime_three_two_pow_sub_one_iff_odd (k : ℕ) :
    Nat.Coprime 3 (2 ^ k - 1) ↔ Odd k := by
  have hmod : ∀ n : ℕ, (2 ^ n) % 3 = if Even n then 1 else 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hn : Even n
      · have hnot : ¬ Even (n + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hn
        simp [hn, hnot]
      · have hev : Even (n + 1) := Nat.even_add_one.mpr hn
        simp [hn, hev]
  rw [Nat.Prime.coprime_iff_not_dvd (by decide), Nat.dvd_iff_mod_eq_zero,
    ← Nat.not_even_iff_odd]
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    have h1 : 1 ≤ 2 ^ (m + m) := Nat.one_le_two_pow
    have hm : (2 ^ (m + m)) % 3 = 1 := by simpa [Even.add_self] using hmod (m + m)
    simp only [Even.add_self, not_true_eq_false, iff_false]
    generalize 2 ^ (m + m) = x at h1 hm ⊢
    omega
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
    have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hm : (2 ^ (2 * m + 1)) % 3 = 2 := by simpa [hnot] using hmod (2 * m + 1)
    exact ⟨fun _ ↦ hnot, fun _ ↦ by generalize 2 ^ (2 * m + 1) = x at h1 hm ⊢; omega⟩

/-- Helper: for `2 ≤ q`, `Nat.Coprime (q + 2) (q - 1) ↔ Nat.Coprime 3 (q - 1)`. -/
private theorem coprime_add_two_sub_one_iff {q : ℕ} (hq : 2 ≤ q) :
    Nat.Coprime (q + 2) (q - 1) ↔ Nat.Coprime 3 (q - 1) := by
  have hid : q + 2 = (q - 1) + 3 := by omega
  rw [hid]
  exact Nat.coprime_self_add_left

end ArithmeticHelpers

section Corollaries

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- Corollary 4.1(1) (`\label{4.1}`): in even characteristic `q = 2 ^ k`, for `m : ℕ` with
`Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a ∉ F`, and `b ∈ F*`,
`a * x ^ ((2 + m) * (q - 1) + 3) + b * x ^ ((m + 1) * (q - 1) + 3) + a ^ q * x ^ (m * (q - 1) + 3)`
permutes `E` if and only if `Odd k` and
`Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1`. -/
theorem cor_4_1_1 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ a * x ^ ((2 + m) * (qCard F - 1) + 3) +
          algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 3) +
          a ^ qCard F * x ^ (m * (qCard F - 1) + 3)) ↔
      Odd (Module.finrank (ZMod 2) F) ∧
        Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1 := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have heq_fn :
      (fun x : E ↦ a * x ^ ((2 + m) * (qCard F - 1) + 3) +
        algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 3) +
        a ^ qCard F * x ^ (m * (qCard F - 1) + 3)) =
        (fun x : E ↦ x ^ 3 * (X ^ m : E[X]).eval (x ^ (qCard F - 1)) *
          (a * (x ^ (qCard F - 1)) ^ 2 + algebraMap F E b * x ^ (qCard F - 1) +
            a ^ qCard F)) := by
    ext x
    simp only [eval_pow, eval_X, ← pow_mul, ← pow_add]
    have he1 : (2 + m) * (qCard F - 1) + 3 =
        3 + (qCard F - 1) * m + (qCard F - 1) * 2 := by ring
    have he2 : (m + 1) * (qCard F - 1) + 3 =
        3 + (qCard F - 1) * m + (qCard F - 1) := by ring
    have he3 : m * (qCard F - 1) + 3 = 3 + (qCard F - 1) * m := by ring
    rw [he1, he2, he3]
    ring
  rw [heq_fn, permutes_mul_quad_even_iff F E hdeg hchar (by omega)
    (isAdmissibleB_monomial F E hm) (Nat.ModEq.refl 3) ha hb]
  have hq_pow : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  rw [qCard_def, hq_pow, coprime_three_two_pow_sub_one_iff_odd]

/-- Corollary 4.1(2) (`\label{4.1}`, repaired): in odd characteristic, for `m : ℕ` with
`Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a ∉ F`, `b ∈ F*`, and
`(a ^ q + b + a) * (a ^ q - b + a) ≠ 0`,
`a * x ^ ((2 + m) * (q - 1) + 3) + b * x ^ ((m + 1) * (q - 1) + 3) + a ^ q * x ^ (m * (q - 1) + 3)`
permutes `E` if and only if `Nat.Coprime 3 (q - 1)` and `b ^ 2 - 4 * Algebra.norm F a` is a
nonzero square in `F`. -/
theorem cor_4_1_2 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne1 : (a ^ qCard F + algebraMap F E b + a) * (a ^ qCard F - algebraMap F E b + a) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ a * x ^ ((2 + m) * (qCard F - 1) + 3) +
          algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 3) +
          a ^ qCard F * x ^ (m * (qCard F - 1) + 3)) ↔
      Nat.Coprime 3 (qCard F - 1) ∧
        (b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)) := by
  have heq_fn :
      (fun x : E ↦ a * x ^ ((2 + m) * (qCard F - 1) + 3) +
        algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 3) +
        a ^ qCard F * x ^ (m * (qCard F - 1) + 3)) =
        (fun x : E ↦ x ^ 3 * (X ^ m : E[X]).eval (x ^ (qCard F - 1)) *
          (a ^ qCard F + algebraMap F E b * x ^ (qCard F - 1) +
            a * (x ^ (qCard F - 1)) ^ 2)) := by
    ext x
    simp only [eval_pow, eval_X, ← pow_mul, ← pow_add]
    have he1 : (2 + m) * (qCard F - 1) + 3 =
        3 + (qCard F - 1) * m + (qCard F - 1) * 2 := by ring
    have he2 : (m + 1) * (qCard F - 1) + 3 =
        3 + (qCard F - 1) * m + (qCard F - 1) := by ring
    have he3 : m * (qCard F - 1) + 3 = 3 + (qCard F - 1) * m := by ring
    rw [he1, he2, he3]
    ring
  rw [heq_fn, permutes_mul_quad_odd_iff F E hdeg hchar (by omega)
    (isAdmissibleB_monomial F E hm) (Nat.ModEq.refl 3) ha hb hne1]

/-- Corollary 4.1(3) (`\label{4.1}`, repaired): in even characteristic `q = 2 ^ k`, for `m : ℕ`
with `Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a ∉ F`, `b ∈ F*`, and `Algebra.norm F a + b ^ 2 ≠ 0`,
`a * x ^ ((m + 3) * (q - 1) + 4) + b * x ^ ((m + 2) * (q - 1) + 4) +`
`b * x ^ ((m + 1) * (q - 1) + 4) + a ^ q * x ^ (m * (q - 1) + 4)`
permutes `E` if and only if the trace and cubic non-cube conditions of Theorem 3.13 hold. -/
theorem cor_4_1_3 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hab : Algebra.norm F a + b ^ 2 ≠ 0) :
    Function.Bijective
        (fun x : E ↦ a * x ^ ((m + 3) * (qCard F - 1) + 4) +
          algebraMap F E b * x ^ ((m + 2) * (qCard F - 1) + 4) +
          algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 4) +
          a ^ qCard F * x ^ (m * (qCard F - 1) + 4)) ↔
      Algebra.trace (ZMod 2) F
          ((Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) ^ 3 /
            ((Algebra.trace F E a) ^ 2 * (Algebra.norm F a + b ^ 2) ^ 2)) =
        Algebra.trace (ZMod 2) F 1 ∧
      ∀ δ : E, δ ∉ Set.range (algebraMap F E) →
        (Even (Module.finrank (ZMod 2) F) →
          ∀ t : F,
            algebraMap F E (t ^ 2) +
              ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                (a + frobq F E a) ^ 2) * algebraMap F E t +
              ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
            ∀ u : F, u ^ 3 ≠ t) ∧
        (Odd (Module.finrank (ZMod 2) F) →
          ∀ t : E,
            t ^ 2 +
              ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                (a + frobq F E a) ^ 2) * t +
              ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
            ∀ u : E, u ^ 3 ≠ t) := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have heq_fn :
      (fun x : E ↦ a * x ^ ((m + 3) * (qCard F - 1) + 4) +
        algebraMap F E b * x ^ ((m + 2) * (qCard F - 1) + 4) +
        algebraMap F E b * x ^ ((m + 1) * (qCard F - 1) + 4) +
        a ^ qCard F * x ^ (m * (qCard F - 1) + 4)) =
        (fun x : E ↦ x ^ 4 * (X ^ m : E[X]).eval (x ^ (qCard F - 1)) *
          (frobq F E a + algebraMap F E b * x ^ (qCard F - 1) +
            algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
            a * (x ^ (qCard F - 1)) ^ 3)) := by
    ext x
    simp only [eval_pow, eval_X, frobq_apply, ← pow_mul, ← pow_add]
    have he1 : (m + 3) * (qCard F - 1) + 4 =
        4 + (qCard F - 1) * m + (qCard F - 1) * 3 := by ring
    have he2 : (m + 2) * (qCard F - 1) + 4 =
        4 + (qCard F - 1) * m + (qCard F - 1) * 2 := by ring
    have he3 : (m + 1) * (qCard F - 1) + 4 =
        4 + (qCard F - 1) * m + (qCard F - 1) := by ring
    have he4 : m * (qCard F - 1) + 4 = 4 + (qCard F - 1) * m := by ring
    rw [he1, he2, he3, he4]
    ring
  rw [heq_fn, permutes_mul_cubic_even_iff F E hdeg (by omega)
    (isAdmissibleB_monomial F E hm) (Nat.ModEq.refl 4) ha hb hab]
  have hcop4 : Nat.Coprime 4 (qCard F - 1) := by
    have hq_even : Even (qCard F) := Nat.even_iff.mpr (FiniteField.even_card_of_char_two hchar)
    obtain ⟨k, hk⟩ := hq_even
    have h1 : 1 < qCard F := Fintype.one_lt_card (α := F)
    have hq_sub_odd : Odd (qCard F - 1) := ⟨k - 1, by omega⟩
    have h2 : Nat.Coprime 2 (qCard F - 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hq_sub_odd)
    simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h2.mul_left h2
  exact and_iff_right hcop4

omit [Field F] [Finite E] [Algebra F E] in
private lemma trinomial_q_plus_two_eq (m : ℕ) (c₀ b : E) :
    (fun x : E ↦ c₀ * x ^ (m * (qCard F - 1) + qCard F + 2) +
      b * x ^ ((qCard F - 1) * (m + qCard F) + qCard F + 2) +
      b * x ^ ((qCard F - 1) * (m + 1) + qCard F + 2)) =
      (fun x : E ↦ x ^ (qCard F + 2) * (X ^ m : E[X]).eval (x ^ (qCard F - 1)) *
        (c₀ + b * (x ^ (qCard F - 1)) ^ qCard F + b * x ^ (qCard F - 1))) := by
  ext x
  simp only [eval_pow, eval_X, ← pow_mul, ← pow_add]
  have he1 : m * (qCard F - 1) + qCard F + 2 =
      (qCard F + 2) + (qCard F - 1) * m := by ring
  have he2 : (qCard F - 1) * (m + qCard F) + qCard F + 2 =
      (qCard F + 2) + (qCard F - 1) * m + (qCard F - 1) * qCard F := by ring
  have he3 : (qCard F - 1) * (m + 1) + qCard F + 2 =
      (qCard F + 2) + (qCard F - 1) * m + (qCard F - 1) := by ring
  rw [he1, he2, he3]
  ring

/-- Corollary 4.1(4) (`\label{4.1}`, repaired): in odd characteristic, for `m : ℕ` with
`Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a, b ∈ F*`, and `(a + b) * (a - b) ≠ 0`,
`2 * a * x ^ (m * (q - 1) + q + 2) + b * x ^ ((q - 1) * (m + q) + q + 2) +`
`b * x ^ ((q - 1) * (m + 1) + q + 2)`
permutes `E` if and only if `Nat.Coprime 3 (q - 1)` and `a ^ 2 - b ^ 2` is a nonzero square
in `F`. -/
theorem cor_4_1_4 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a b : F} (hb : b ≠ 0) (hne : (a + b) * (a - b) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ 2 * algebraMap F E a * x ^ (m * (qCard F - 1) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + qCard F) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + 1) + qCard F + 2)) ↔
      Nat.Coprime 3 (qCard F - 1) ∧
        (a ^ 2 - b ^ 2 ≠ 0 ∧ IsSquare (a ^ 2 - b ^ 2)) := by
  rw [trinomial_q_plus_two_eq F E m (2 * algebraMap F E a) (algebraMap F E b),
    permutes_mul_recip_quad_base_odd_iff F E hdeg hchar (by omega)
      (isAdmissibleB_monomial F E hm) (by rw [add_comm 1 (qCard F + 1)])
      hb hne, coprime_add_two_sub_one_iff Fintype.one_lt_card]

/-- Corollary 4.1(5) (`\label{4.1}`, repaired): in odd characteristic, for `m : ℕ` with
`Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a ∉ F`, `b ∈ F*`, and
`(a + a ^ q + 2 * b) * (a + a ^ q - 2 * b) ≠ 0`,
`(a ^ q + a) * x ^ (m * (q - 1) + q + 2) + b * x ^ ((q - 1) * (m + q) + q + 2) +`
`b * x ^ ((q - 1) * (m + 1) + q + 2)`
permutes `E` if and only if `Nat.Coprime 3 (q - 1)` and
`(Algebra.trace F E a) ^ 2 - (2 * b) ^ 2` is a nonzero square in `F`. -/
theorem cor_4_1_5 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne : (a + a ^ qCard F + 2 * algebraMap F E b) *
      (a + a ^ qCard F - 2 * algebraMap F E b) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ (a ^ qCard F + a) * x ^ (m * (qCard F - 1) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + qCard F) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + 1) + qCard F + 2)) ↔
      Nat.Coprime 3 (qCard F - 1) ∧
        ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2 ≠ 0 ∧
          IsSquare ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2)) := by
  rw [trinomial_q_plus_two_eq F E m (a ^ qCard F + a) (algebraMap F E b),
    add_comm (a ^ qCard F) a,
    permutes_mul_recip_quad_ext_odd_iff F E hdeg hchar (by omega)
      (isAdmissibleB_monomial F E hm) (by rw [add_comm 1 (qCard F + 1)])
      ha hb hne, coprime_add_two_sub_one_iff Fintype.one_lt_card]

/-- Corollary 4.1(6) (`\label{4.1}`, repaired): in even characteristic `q = 2 ^ k`, for `m : ℕ`
with `Nat.Coprime (m * (q - 1) + 1) (q + 1)`, `a ∉ F`, and `b ∈ F*`,
`(a ^ q + a) * x ^ (m * (q - 1) + q + 2) + b * x ^ ((q - 1) * (m + q) + q + 2) +`
`b * x ^ ((q - 1) * (m + 1) + q + 2)`
permutes `E` if and only if `Odd k` and
`Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1`. -/
theorem cor_4_1_6 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {m : ℕ} (hm : Nat.Coprime (m * (qCard F - 1) + 1) (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ (a ^ qCard F + a) * x ^ (m * (qCard F - 1) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + qCard F) + qCard F + 2) +
          algebraMap F E b * x ^ ((qCard F - 1) * (m + 1) + qCard F + 2)) ↔
      Odd (Module.finrank (ZMod 2) F) ∧
        Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1 := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  rw [trinomial_q_plus_two_eq F E m (a ^ qCard F + a) (algebraMap F E b),
    add_comm (a ^ qCard F) a,
    permutes_mul_recip_quad_ext_even_iff F E hdeg hchar (by omega)
      (isAdmissibleB_monomial F E hm) (by rw [add_comm 1 (qCard F + 1)])
      ha hb, coprime_add_two_sub_one_iff Fintype.one_lt_card]
  have hq_pow : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  rw [hq_pow, coprime_three_two_pow_sub_one_iff_odd]

omit [Finite E] in
/-- Corollary 4.2 (`\label{4.2}`, vacuity of hypothesis): in even characteristic, `-1 = 1 = 1 ^ 2`
is always a square in `mu F E`, so `-1` is never a non-square in `mu F E`. -/
theorem cor_4_2_neg_one_is_square_mu (hchar : ringChar F = 2) :
    ∃ u ∈ mu F E, u ^ 2 = -1 := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  refine ⟨1, one_mem_mu F E, ?_⟩
  rw [one_pow]
  have h1 : (1 : E) + 1 = 0 := by linear_combination h2E
  exact eq_neg_of_add_eq_zero_left h1

omit [Finite E] in
/-- Corollary 4.2 (`\label{4.2}`, non-permutation): in even characteristic, the pentanomial
`a ^ q * x ^ 5 + b * x ^ (q + 4) + (a + a ^ q) * x ^ (2 * q + 3) +`
`a * x ^ (4 * q + 1) + b * x ^ (3 * q + 2)`
vanishes at both `0` and `1` and therefore never permutes `E`. -/
theorem cor_4_2_not_bijective (hchar : ringChar F = 2) (a : E) (b : F) :
    ¬ Function.Bijective
      (fun x : E ↦ a ^ qCard F * x ^ 5 + algebraMap F E b * x ^ (qCard F + 4) +
        (a + a ^ qCard F) * x ^ (2 * qCard F + 3) + a * x ^ (4 * qCard F + 1) +
        algebraMap F E b * x ^ (3 * qCard F + 2)) := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  intro hbij
  have h0 : a ^ qCard F * (0 : E) ^ 5 + algebraMap F E b * (0 : E) ^ (qCard F + 4) +
      (a + a ^ qCard F) * (0 : E) ^ (2 * qCard F + 3) + a * (0 : E) ^ (4 * qCard F + 1) +
      algebraMap F E b * (0 : E) ^ (3 * qCard F + 2) = 0 := by
    simp
  have h1 : a ^ qCard F * (1 : E) ^ 5 + algebraMap F E b * (1 : E) ^ (qCard F + 4) +
      (a + a ^ qCard F) * (1 : E) ^ (2 * qCard F + 3) + a * (1 : E) ^ (4 * qCard F + 1) +
      algebraMap F E b * (1 : E) ^ (3 * qCard F + 2) = 0 := by
    simp only [one_pow, mul_one]
    have hsum : a ^ qCard F + algebraMap F E b + (a + a ^ qCard F) + a + algebraMap F E b =
        (a + a ^ qCard F + algebraMap F E b) * 2 := by ring
    rw [hsum, h2E, mul_zero]
  exact zero_ne_one (hbij.injective (h0.trans h1.symm))

/-- Corollary 4.3(1) (`\label{4.3}`): in even characteristic, for `a' : E` with `a' + 1 ≠ 0` and
`a ∉ F`, `(a' + 1) * (a * x ^ (3 * q + 1) + a ^ q * x ^ 4)` permutes `E` if and only if
`(-a ^ (q - 1)) ^ ((q + 1) / Nat.gcd (q + 1) 3) ≠ 1`. -/
theorem cor_4_3_1 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) {a' : E} (ha' : a' + 1 ≠ 0)
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) :
    Function.Bijective
        (fun x : E ↦ (a' + 1) * (a * x ^ (3 * qCard F + 1) + a ^ qCard F * x ^ 4)) ↔
      (-a ^ (qCard F - 1)) ^ ((qCard F + 1) / Nat.gcd (qCard F + 1) 3) ≠ 1 := by
  have hq_pos : 1 ≤ qCard F := Fintype.card_pos
  have heq_fn :
      (fun x : E ↦ (a' + 1) * (a * x ^ (3 * qCard F + 1) + a ^ qCard F * x ^ 4)) =
        (fun x : E ↦ x ^ 4 *
          (Polynomial.C a' * X ^ (qCard F + 1) + 1).eval (x ^ (qCard F - 1)) *
          (a * (x ^ (qCard F - 1)) ^ 3 + a ^ qCard F)) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hpow_q1 : (x ^ (qCard F - 1)) ^ (qCard F + 1) = 1 :=
        pow_sub_one_mem_mu F E hdeg hx0
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, hpow_q1, mul_one,
        ← pow_mul]
      have he1 : 3 * qCard F + 1 = 4 + (qCard F - 1) * 3 := by
        zify [hq_pos]
        ring
      rw [he1, pow_add]
      ring
  rw [heq_fn, permutes_mul_binom_deg_three_iff F E hdeg (by omega)
    (isAdmissibleB_linear F E hdeg ha') (Nat.ModEq.refl 4) ha]
  have hcop4 : Nat.Coprime 4 (qCard F - 1) := by
    have hq_even : Even (qCard F) := Nat.even_iff.mpr (FiniteField.even_card_of_char_two hchar)
    obtain ⟨k, hk⟩ := hq_even
    have h1 : 1 < qCard F := Fintype.one_lt_card (α := F)
    have hq_sub_odd : Odd (qCard F - 1) := ⟨k - 1, by omega⟩
    have h2 : Nat.Coprime 2 (qCard F - 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hq_sub_odd)
    simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h2.mul_left h2
  exact and_iff_right hcop4

/-- Corollary 4.3(2) (`\label{4.3}`, repaired): in even characteristic `q = 2 ^ k`, for `a' : E`
with `a' + 1 ≠ 0`, `a ∉ F`, and `b ∈ F*`,
`(a' + 1) * (a + a ^ q) * x ^ (q + 2) + (a' + 1) * b * x ^ (q ^ 2 + 2) +`
`(a' + 1) * b * x ^ (2 * q + 1)`
permutes `E` if and only if `Odd k` and
`Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1`. -/
theorem cor_4_3_2 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {a' : E} (ha' : a' + 1 ≠ 0)
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ (a' + 1) * (a + a ^ qCard F) * x ^ (qCard F + 2) +
          (a' + 1) * algebraMap F E b * x ^ (qCard F * qCard F + 2) +
          (a' + 1) * algebraMap F E b * x ^ (2 * qCard F + 1)) ↔
      Odd (Module.finrank (ZMod 2) F) ∧
        Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1 := by
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have hq_pos : 1 ≤ qCard F := Fintype.card_pos
  have heq_fn :
      (fun x : E ↦ (a' + 1) * (a + a ^ qCard F) * x ^ (qCard F + 2) +
        (a' + 1) * algebraMap F E b * x ^ (qCard F * qCard F + 2) +
        (a' + 1) * algebraMap F E b * x ^ (2 * qCard F + 1)) =
        (fun x : E ↦ x ^ (qCard F + 2) *
          (Polynomial.C a' * X ^ (qCard F + 1) + 1).eval (x ^ (qCard F - 1)) *
          (a + a ^ qCard F + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hpow_q1 : (x ^ (qCard F - 1)) ^ (qCard F + 1) = 1 :=
        pow_sub_one_mem_mu F E hdeg hx0
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, hpow_q1, mul_one,
        ← pow_mul]
      have he1 : qCard F * qCard F + 2 = (qCard F + 2) + (qCard F - 1) * qCard F := by
        zify [hq_pos]
        ring
      have he2 : 2 * qCard F + 1 = (qCard F + 2) + (qCard F - 1) := by
        zify [hq_pos]
        ring
      rw [he1, he2, pow_add, pow_add]
      ring
  rw [heq_fn, permutes_mul_recip_quad_ext_even_iff F E hdeg hchar (by omega)
    (isAdmissibleB_linear F E hdeg ha') (by rw [add_comm 1 (qCard F + 1)])
    ha hb, coprime_add_two_sub_one_iff Fintype.one_lt_card]
  have hq_pow : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  rw [hq_pow, coprime_three_two_pow_sub_one_iff_odd]

/-- Corollary 4.3(3) (`\label{4.3}`, repaired): in odd characteristic, for `a' : E` with
`a' + 1 ≠ 0`, `a ∉ F`, `b ∈ F*`, and `(a + a ^ q + 2 * b) * (a + a ^ q - 2 * b) ≠ 0`,
`(a' + 1) * (a + a ^ q) * x ^ (q + 2) + (a' + 1) * b * x ^ (q ^ 2 + 2) +`
`(a' + 1) * b * x ^ (2 * q + 1)`
permutes `E` if and only if `Nat.Coprime 3 (q - 1)` and
`(Algebra.trace F E a) ^ 2 - (2 * b) ^ 2` is a nonzero square in `F`. -/
theorem cor_4_3_3 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2) {a' : E} (ha' : a' + 1 ≠ 0)
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne : (a + a ^ qCard F + 2 * algebraMap F E b) *
      (a + a ^ qCard F - 2 * algebraMap F E b) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ (a' + 1) * (a + a ^ qCard F) * x ^ (qCard F + 2) +
          (a' + 1) * algebraMap F E b * x ^ (qCard F * qCard F + 2) +
          (a' + 1) * algebraMap F E b * x ^ (2 * qCard F + 1)) ↔
      Nat.Coprime 3 (qCard F - 1) ∧
        ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2 ≠ 0 ∧
          IsSquare ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2)) := by
  have hq_pos : 1 ≤ qCard F := Fintype.card_pos
  have heq_fn :
      (fun x : E ↦ (a' + 1) * (a + a ^ qCard F) * x ^ (qCard F + 2) +
        (a' + 1) * algebraMap F E b * x ^ (qCard F * qCard F + 2) +
        (a' + 1) * algebraMap F E b * x ^ (2 * qCard F + 1)) =
        (fun x : E ↦ x ^ (qCard F + 2) *
          (Polynomial.C a' * X ^ (qCard F + 1) + 1).eval (x ^ (qCard F - 1)) *
          (a + a ^ qCard F + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hpow_q1 : (x ^ (qCard F - 1)) ^ (qCard F + 1) = 1 :=
        pow_sub_one_mem_mu F E hdeg hx0
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, hpow_q1, mul_one,
        ← pow_mul]
      have he1 : qCard F * qCard F + 2 = (qCard F + 2) + (qCard F - 1) * qCard F := by
        zify [hq_pos]
        ring
      have he2 : 2 * qCard F + 1 = (qCard F + 2) + (qCard F - 1) := by
        zify [hq_pos]
        ring
      rw [he1, he2, pow_add, pow_add]
      ring
  rw [heq_fn, permutes_mul_recip_quad_ext_odd_iff F E hdeg hchar (by omega)
    (isAdmissibleB_linear F E hdeg ha') (by rw [add_comm 1 (qCard F + 1)])
    ha hb hne, coprime_add_two_sub_one_iff Fintype.one_lt_card]

/-- Corollary 4.4 (`\label{4.4}`, repaired): in odd characteristic, when `-1` is a non-square in
`mu F E`, `Nat.Coprime 5 (q + 1)`, `a ∉ F`, `b ∈ F*`, and `(a ^ q + b + a) * (a ^ q - b + a) ≠ 0`,
`a * x ^ ((q + 2) * (q - 1) + 3) + (a ^ q + a) * x ^ ((q - 1) * q + 3) +`
`b * x ^ ((q - 1) ^ 2 + 3) + a ^ q * x ^ ((q - 1) * (q - 2) + 3) + b * x ^ 3`
permutes `E` if and only if `Nat.Coprime 3 (q - 1)` and `b ^ 2 - 4 * Algebra.norm F a` is a
nonzero square in `F`. -/
theorem cor_4_4 (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    (hneg1 : ∀ u ∈ mu F E, u ^ 2 ≠ -1)
    (hcop5 : Nat.Coprime 5 (qCard F + 1))
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne : (a ^ qCard F + algebraMap F E b + a) * (a ^ qCard F - algebraMap F E b + a) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ a * x ^ ((qCard F + 2) * (qCard F - 1) + 3) +
          (a ^ qCard F + a) * x ^ ((qCard F - 1) * qCard F + 3) +
          algebraMap F E b * x ^ ((qCard F - 1) ^ 2 + 3) +
          a ^ qCard F * x ^ ((qCard F - 1) * (qCard F - 2) + 3) +
          algebraMap F E b * x ^ 3) ↔
      Nat.Coprime 3 (qCard F - 1) ∧
        (b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)) := by
  have : Fintype E := Fintype.ofFinite E
  have hq_odd : Odd (qCard F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  have hq3 : 3 ≤ qCard F := by
    have h1 : 1 < qCard F := Fintype.one_lt_card (α := F)
    rcases hq_odd with ⟨k, hk⟩
    omega
  have heq_fn :
      (fun x : E ↦ a * x ^ ((qCard F + 2) * (qCard F - 1) + 3) +
        (a ^ qCard F + a) * x ^ ((qCard F - 1) * qCard F + 3) +
        algebraMap F E b * x ^ ((qCard F - 1) ^ 2 + 3) +
        a ^ qCard F * x ^ ((qCard F - 1) * (qCard F - 2) + 3) +
        algebraMap F E b * x ^ 3) =
        (fun x : E ↦ x ^ 3 *
          (X ^ qCard F + X ^ (qCard F - 2) : E[X]).eval (x ^ (qCard F - 1)) *
          (a ^ qCard F + algebraMap F E b * x ^ (qCard F - 1) +
            a * (x ^ (qCard F - 1)) ^ 2)) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_q2 : x ^ (qCard F ^ 2 - 1) = 1 := by
        rw [← card_ext_eq_sq F E hdeg]
        exact FiniteField.pow_card_sub_one_eq_one x hx0
      have hx3_eq : x ^ 3 = x ^ (3 + (qCard F - 1) * qCard F + (qCard F - 1)) := by
        have hq_sq : 1 ≤ qCard F ^ 2 := by nlinarith
        have hexp : 3 + (qCard F - 1) * qCard F + (qCard F - 1) =
            (qCard F ^ 2 - 1) + 3 := by
          zify [show 1 ≤ qCard F by omega, hq_sq]
          ring
        rw [hexp, pow_add, hx_q2, one_mul]
      have hb3 : algebraMap F E b * x ^ 3 =
          algebraMap F E b * x ^ (3 + (qCard F - 1) * qCard F + (qCard F - 1)) := by
        rw [hx3_eq]
      simp only [eval_add, eval_pow, eval_X, ← pow_mul]
      have he1 : (qCard F + 2) * (qCard F - 1) + 3 =
          3 + (qCard F - 1) * qCard F + (qCard F - 1) * 2 := by
        zify [show 1 ≤ qCard F by omega]
        ring
      have he2 : (qCard F - 1) * qCard F + 3 =
          3 + (qCard F - 1) * qCard F := by ring
      have he3 : (qCard F - 1) ^ 2 + 3 =
          3 + (qCard F - 1) * (qCard F - 2) + (qCard F - 1) := by
        zify [show 1 ≤ qCard F by omega, show 2 ≤ qCard F by omega]
        ring
      have he4 : (qCard F - 1) * (qCard F - 2) + 3 =
          3 + (qCard F - 1) * (qCard F - 2) := by ring
      have hpow_eq : x ^ ((qCard F - 1) * (qCard F - 2)) * x ^ ((qCard F - 1) * 2) =
          x ^ ((qCard F - 1) * qCard F) := by
        rw [← pow_add]
        congr 1
        zify [show 2 ≤ qCard F by omega]
        ring
      rw [he1, he2, he3, he4, hb3]
      simp only [pow_add]
      calc a * (x ^ 3 * x ^ ((qCard F - 1) * qCard F) * x ^ ((qCard F - 1) * 2)) +
            (a ^ qCard F + a) * (x ^ 3 * x ^ ((qCard F - 1) * qCard F)) +
            algebraMap F E b * (x ^ 3 * x ^ ((qCard F - 1) * (qCard F - 2)) * x ^ (qCard F - 1)) +
            a ^ qCard F * (x ^ 3 * x ^ ((qCard F - 1) * (qCard F - 2))) +
            algebraMap F E b * (x ^ 3 * x ^ ((qCard F - 1) * qCard F) * x ^ (qCard F - 1))
          = a * x ^ 3 * x ^ ((qCard F - 1) * qCard F) * x ^ ((qCard F - 1) * 2) +
              a * x ^ 3 * (x ^ ((qCard F - 1) * (qCard F - 2)) * x ^ ((qCard F - 1) * 2)) +
              algebraMap F E b * x ^ 3 * x ^ ((qCard F - 1) * qCard F) * x ^ (qCard F - 1) +
              algebraMap F E b * x ^ 3 * x ^ ((qCard F - 1) * (qCard F - 2)) * x ^ (qCard F - 1) +
              a ^ qCard F * x ^ 3 * x ^ ((qCard F - 1) * qCard F) +
              a ^ qCard F * x ^ 3 * x ^ ((qCard F - 1) * (qCard F - 2)) := by
            rw [hpow_eq]
            ring
        _ = x ^ 3 * (x ^ ((qCard F - 1) * qCard F) + x ^ ((qCard F - 1) * (qCard F - 2))) *
              (a ^ qCard F + algebraMap F E b * x ^ (qCard F - 1) +
                a * x ^ ((qCard F - 1) * 2)) := by
            ring
  rw [heq_fn, permutes_mul_quad_odd_iff F E hdeg hchar (by omega)
    (isAdmissibleB_odd_recip F E hdeg hchar hneg1 hcop5) (Nat.ModEq.refl 3) ha hb hne]

end Corollaries

end Papers.arxiv_2404_00927
