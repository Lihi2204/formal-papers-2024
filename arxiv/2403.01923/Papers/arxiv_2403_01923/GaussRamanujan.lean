module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.GaussSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
public import PaperLib.NumberTheory.GaussSum.Basic
public import Papers.arxiv_2403_01923.Preliminaries

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Dirichlet Gauss Sums, Primitive Reduction, and Ramanujan Sums

This module develops Dirichlet Gauss sums, primitive-character reduction with counterexamples to
the unedited shift-divisor and non-coprime norm claims, Gauss's quadratic sign evaluation, and
Ramanujan's trigonometric sum with Hölder's formula and right-multiplicativity characterization,
directly on canonical `Mathlib` and `PaperLib` carriers (`gaussSum`, `ZMod.stdAddChar`,
`GaussSum.oddGaussSign`, `ZMod.ramanujanSum`, and `ZMod.intRamanujanSum`).

## Main declarations

* `Papers.«arxiv-2403.01923».sum_Icc_mul_expChar_eq_gaussSum_mulShift`,
  `Papers.«arxiv-2403.01923».sum_Icc_mul_expChar_eq_gaussSum`,
  `Papers.«arxiv-2403.01923».sum_Icc_isCoprime_expChar_eq_ramanujanSum`,
  `Papers.«arxiv-2403.01923».sum_Icc_isCoprime_expChar_eq_intRamanujanSum`: exponential-sum
  bridges to canonical `gaussSum` and Ramanujan sums.
* `Papers.«arxiv-2403.01923».gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd`,
  `Papers.«arxiv-2403.01923».gaussSum_mulShift_stdAddChar_of_dvd`,
  `Papers.«arxiv-2403.01923».gaussSum_mulShift_stdAddChar_of_coprime`,
  `Papers.«arxiv-2403.01923».norm_gaussSum_stdAddChar_of_isPrimitive`,
  `Papers.«arxiv-2403.01923».norm_gaussSum_mulShift_stdAddChar_of_isPrimitive_of_coprime`,
  `Papers.«arxiv-2403.01923».counterexample_gen_sum_lem_r_def`,
  `Papers.«arxiv-2403.01923».counterexample_gen_sum_lem_noncoprime_norm`: repaired primitive
  reduction (Lemma 1) and counterexamples.
* `Papers.«arxiv-2403.01923».gaussSum_of_real_isPrimitive_odd`: Gauss's sign evaluation
  (Lemma 2) for odd real primitive characters on `GaussSum.oddGaussSign` (squarefreeness holds
  automatically).
* `Papers.«arxiv-2403.01923».ramanujanSum_mem_int`,
  `Papers.«arxiv-2403.01923».ramanujanSum_mul_left_of_coprime`,
  `Papers.«arxiv-2403.01923».multiplicative_ramanujanSum_right_iff_moebius_eq_one`,
  `Papers.«arxiv-2403.01923».multiplicative_nat_ramanujanSum_right_iff_moebius_eq_one`,
  `Papers.«arxiv-2403.01923».ramanujanSum_eq_gcd`,
  `Papers.«arxiv-2403.01923».ramanujanSum_eq_holder`: properties (i)–(v) of Ramanujan sums.
-/

@[expose] public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### Section 3.2: Exponential-Sum Bridges to Canonical Carriers -/

/-- Bridge identifying the shifted exponential Gauss sum $\sum_{m=1}^n \chi(m) e(bm/n)$ with
Mathlib's canonical `gaussSum χ (ZMod.stdAddChar.mulShift (b : ZMod n))`. -/
theorem sum_Icc_mul_expChar_eq_gaussSum_mulShift {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (b : ℤ) :
    ∑ m ∈ Finset.Icc (1 : ℤ) n, χ m * expChar ((b * m : ℝ) / n) =
      gaussSum χ (ZMod.stdAddChar.mulShift (b : ZMod n)) := by
  rw [gaussSum]
  have hcongr : ∑ m ∈ Finset.Icc (1 : ℤ) n, χ m * expChar ((b * m : ℝ) / n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) n,
        χ (m : ZMod n) * (ZMod.stdAddChar.mulShift (b : ZMod n)) (m : ZMod n) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbm : (b * m : ℝ) / n = ((b * m : ℤ) : ℝ) / n := by push_cast; rfl
    rw [hbm, expChar_div_natCast_eq_stdAddChar, AddChar.mulShift_apply, Int.cast_mul]
  rw [hcongr]
  exact sum_Icc_one_nat_eq_sum_zmod
    (fun x : ZMod n ↦ χ x * (ZMod.stdAddChar.mulShift (b : ZMod n)) x)

/-- Bridge identifying $\sum_{m=1}^n \chi(m) e(m/n)$ with `gaussSum χ ZMod.stdAddChar`. -/
theorem sum_Icc_mul_expChar_eq_gaussSum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    ∑ m ∈ Finset.Icc (1 : ℤ) n, χ m * expChar ((m : ℝ) / n) = gaussSum χ ZMod.stdAddChar := by
  simpa using sum_Icc_mul_expChar_eq_gaussSum_mulShift χ 1

/-- Bridge identifying $\sum_{m=1}^n \chi(m) e(bm/n)$ with `arithDFT n (fun m ↦ χ m) (-b)`. -/
theorem sum_Icc_mul_expChar_eq_arithDFT {n : ℕ} (χ : DirichletCharacter ℂ n) (b : ℤ) :
    ∑ m ∈ Finset.Icc (1 : ℤ) n, χ m * expChar ((b * m : ℝ) / n) =
      arithDFT n (fun m : ℤ ↦ χ (m : ZMod n)) (-b) := by
  rw [arithDFT_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; push_cast; ring

/-- Bridge identifying $\sum_{1 \le j \le n, (j, n) = 1} e(jb/n)$ with
`ZMod.ramanujanSum n (b : ZMod n)` for `[NeZero n]`. -/
theorem sum_Icc_isCoprime_expChar_eq_ramanujanSum {n : ℕ} [NeZero n] (b : ℤ) :
    ∑ j ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), expChar ((j * b : ℝ) / n) =
      ZMod.ramanujanSum n (b : ZMod n) := by
  rw [ZMod.ramanujanSum_def,
    ← sum_Icc_mul_expChar_eq_gaussSum_mulShift (1 : DirichletCharacter ℂ n) b,
    Finset.sum_filter]
  refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro j _; exact Int.toNat_natCast j
  · intro m hm; rw [Finset.mem_Icc] at hm; exact Int.toNat_of_nonneg (by omega)
  · intro j _
    rw [Int.cast_natCast]
    by_cases hcop : j.Coprime n
    · have hu : IsUnit (j : ZMod n) := (ZMod.isUnit_iff_coprime j n).mpr hcop
      rw [ite_eq_left hcop, MulChar.one_apply hu, one_mul]
      congr 2; push_cast; ring
    · have hnu : ¬ IsUnit (j : ZMod n) := mt (ZMod.isUnit_iff_coprime j n).mp hcop
      rw [ite_eq_right hcop, MulChar.map_nonunit _ hnu, zero_mul]

/-- Bridge identifying $\sum_{1 \le j \le n, (j, n) = 1} e(jb/n)$ with
`(ZMod.intRamanujanSum n b : ℂ)` for all $n \in \mathbb{N}$ (including $n = 0$). -/
theorem sum_Icc_isCoprime_expChar_eq_intRamanujanSum (n : ℕ) (b : ℤ) :
    ∑ j ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), expChar ((j * b : ℝ) / n) =
      (ZMod.intRamanujanSum n b : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ZMod.intRamanujanSum_zero_left]
  · have : NeZero n := ⟨hn⟩
    rw [sum_Icc_isCoprime_expChar_eq_ramanujanSum, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-! ### Section 3.2: Induced Primitive Reduction (Lemma 1) and Gauss's Sign Theorem (Lemma 2) -/

/-- Uniqueness of the inducing primitive character: if $\chi$ modulo $n$ is induced via
`changeLevel hdvd ψ` from a primitive character $\psi$ modulo $n^\star$, then
$\chi.\mathrm{conductor} = n^\star$ and $\chi.\mathrm{primitiveCharacter}$ agrees with $\psi$ on all
integers. -/
theorem conductor_and_primitiveCharacter_of_changeLevel_isPrimitive {n nStar : ℕ} [NeZero n]
    {hdvd : nStar ∣ n} {ψ : DirichletCharacter ℂ nStar} (hprim : ψ.IsPrimitive)
    {χ : DirichletCharacter ℂ n} (hχ : χ = DirichletCharacter.changeLevel hdvd ψ) :
    χ.conductor = nStar ∧ ∀ a : ℤ, χ.primitiveCharacter a = ψ a := by
  have hc : χ.conductor = nStar := by
    rw [hχ, DirichletCharacter.conductor_changeLevel,
      (DirichletCharacter.isPrimitive_def ψ).mp hprim]
  refine ⟨hc, fun a ↦ ?_⟩
  subst hχ
  rw [DirichletCharacter.primitiveCharacter_changeLevel_apply hdvd ψ a]
  have hchg := ψ.changeLevel_primitiveCharacter
  have hself : ∀ (d : ℕ) (hd : d = nStar) (hd' : d ∣ nStar) (ξ : DirichletCharacter ℂ d),
      DirichletCharacter.changeLevel hd' ξ = ψ → ξ a = ψ a := by
    rintro d rfl hd' ξ hξ
    rw [DirichletCharacter.changeLevel_self] at hξ
    rw [hξ]
  exact hself ψ.conductor ((DirichletCharacter.isPrimitive_def ψ).mp hprim)
    ψ.conductor_dvd_level ψ.primitiveCharacter hchg

/-- Vanishing of the shifted Dirichlet Gauss sum $\tau_m(\chi)$ when the conductor $n^\star$ does
not divide $r = n / \gcd(m, n)$. -/
theorem gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (m : ℤ) (hf : ¬ χ.conductor ∣ n / Int.gcd m n) :
    gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod n)) = 0 :=
  DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_eq_zero_of_not_dvd χ m hf

/-- Closed-form reduction of the shifted Dirichlet Gauss sum $\tau_m(\chi)$ to the inducing
primitive character $\chi^\star$ modulo $n^\star = \chi.\mathrm{conductor}$ when $n^\star$ divides
$r = n / \gcd(m, n)$. -/
theorem gaussSum_mulShift_stdAddChar_of_dvd {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (m : ℤ) (hf : χ.conductor ∣ n / Int.gcd m n) :
    gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod n)) =
      star (χ.primitiveCharacter ((m / (Int.gcd n m : ℤ) : ℤ) : ZMod χ.conductor)) *
        (μ ((n / Int.gcd m n) / χ.conductor) : ℂ) *
        χ.primitiveCharacter ((n / Int.gcd m n) / χ.conductor) *
        ((n.totient : ℂ) / ((n / Int.gcd m n).totient : ℂ)) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  rw [DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_of_dvd χ m hf]
  have hgcd : Int.gcd n m = Int.gcd m n := Int.gcd_comm (n : ℤ) m
  have hstar : star (χ.primitiveCharacter ((m / (Int.gcd n m : ℤ) : ℤ) : ZMod χ.conductor)) =
      χ.primitiveCharacter⁻¹ ((m / (Int.gcd m n : ℤ) : ℤ) : ZMod χ.conductor) := by
    rw [hgcd]
    exact MulChar.star_apply' χ.primitiveCharacter _
  have hdvd_n : n / Int.gcd m n ∣ n :=
    Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m n))
  have hdvd_tot : (n / Int.gcd m n).totient ∣ n.totient := Nat.totient_dvd_of_dvd hdvd_n
  have htot_ne : ((n / Int.gcd m n).totient : ℂ) ≠ 0 := by
    have hr_ne : n / Int.gcd m n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hdvd_n
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr_ne)).ne'
  have htot_eq : ((n.totient / (n / Int.gcd m n).totient : ℕ) : ℂ) =
      (n.totient : ℂ) / ((n / Int.gcd m n).totient : ℂ) := by
    rw [eq_div_iff htot_ne]
    exact_mod_cast Nat.div_mul_cancel hdvd_tot
  rw [hstar, htot_eq]
  ring

/-- Specialization of `gaussSum_mulShift_stdAddChar_of_dvd` to shifts $m$ coprime to $n$:
$\tau_m(\chi) = \overline{\chi(m)}\,\mu(n / n^\star)\,\chi^\star(n / n^\star)\,\tau(\chi^\star)$. -/
theorem gaussSum_mulShift_stdAddChar_of_coprime {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    {m : ℤ} (hcop : Int.gcd m n = 1) :
    gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod n)) =
      star (χ m) * (μ (n / χ.conductor) : ℂ) *
        χ.primitiveCharacter (n / χ.conductor) * gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  have hf : χ.conductor ∣ n / Int.gcd m n := by
    rw [hcop, Nat.div_one]; exact χ.conductor_dvd_level
  have hgcd_nm : Int.gcd (n : ℤ) m = 1 := by rw [Int.gcd_comm]; exact hcop
  have hprim_m : χ.primitiveCharacter (m : ZMod χ.conductor) = χ (m : ZMod n) :=
    χ.primitiveCharacter_apply_of_isCoprime (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  have htot_ne : (n.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  rw [gaussSum_mulShift_stdAddChar_of_dvd χ m hf, hcop, hgcd_nm, Nat.div_one, Int.ofNat_one,
    Int.ediv_one, div_self htot_ne, hprim_m]
  ring

/-- Euclidean norm of the unshifted Gauss sum of a primitive character $\chi^\star$ modulo
$n^\star$: $\lvert \tau(\chi^\star) \rvert = \sqrt{n^\star}$. -/
theorem norm_gaussSum_stdAddChar_of_isPrimitive {nStar : ℕ} [NeZero nStar]
    {χStar : DirichletCharacter ℂ nStar} (hprim : χStar.IsPrimitive) :
    ‖gaussSum χStar ZMod.stdAddChar‖ = Real.sqrt nStar := by
  have hc : χStar.conductor = nStar := (DirichletCharacter.isPrimitive_def χStar).mp hprim
  rw [DirichletCharacter.norm_gaussSum_stdAddChar_of_squarefree_of_coprime (χ := χStar)
    (by rw [hc, Nat.div_self (NeZero.pos nStar)]; exact squarefree_one)
    (by rw [hc, Nat.div_self (NeZero.pos nStar)]; exact Nat.coprime_one_left _), hc]

/-- Euclidean norm of the shifted Gauss sum of a primitive character $\chi^\star$ modulo $n^\star$
at a shift $m$ coprime to $n^\star$: $\lvert \tau_m(\chi^\star) \rvert = \sqrt{n^\star}$. -/
theorem norm_gaussSum_mulShift_stdAddChar_of_isPrimitive_of_coprime {nStar : ℕ} [NeZero nStar]
    {χStar : DirichletCharacter ℂ nStar} (hprim : χStar.IsPrimitive) {m : ℤ}
    (hcop : Int.gcd m nStar = 1) :
    ‖gaussSum χStar (ZMod.stdAddChar.mulShift (m : ZMod nStar))‖ = Real.sqrt nStar := by
  have hc : χStar.conductor = nStar := (DirichletCharacter.isPrimitive_def χStar).mp hprim
  have hdiv : nStar / χStar.conductor = 1 := by rw [hc, Nat.div_self (NeZero.pos nStar)]
  rw [gaussSum_mulShift_stdAddChar_of_coprime χStar hcop, hdiv,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, map_one,
    mul_one, mul_one, norm_mul, norm_star,
    norm_gaussSum_stdAddChar_of_isPrimitive χStar.primitiveCharacter_isPrimitive, hc]
  have hunit : IsUnit (m : ZMod nStar) :=
    (ZMod.isUnit_intCast_iff_isCoprime m nStar).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm nStar m ▸ hcop))
  obtain ⟨u, hu⟩ := hunit
  have hpow : (χStar (m : ZMod nStar)) ^ Fintype.card (ZMod nStar)ˣ = 1 := by
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  rw [Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero, one_mul]

private def quadCharThreeInt : DirichletCharacter ℤ 3 where
  toFun x := if x = 1 then 1 else if x = 2 then -1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

private noncomputable def quadCharThree : DirichletCharacter ℂ 3 :=
  quadCharThreeInt.ringHomComp (Int.castRingHom ℂ)

private lemma isPrimitive_quadCharThree : quadCharThree.IsPrimitive := by
  have hne1 : quadCharThree ≠ 1 := by
    intro h1
    have h2 : quadCharThree (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) :=
      DFunLike.congr_fun h1 2
    have hval : quadCharThree (2 : ZMod 3) = -1 := by
      change (Int.castRingHom ℂ) (quadCharThreeInt 2) = -1
      have : quadCharThreeInt 2 = -1 := by decide
      rw [this]; simp
    have hone : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 :=
      MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))
    rw [hval, hone] at h2
    norm_num at h2
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : quadCharThree.conductor ∣ 3 := quadCharThree.conductor_dvd_level
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with hc1 | hc3
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1) hne1
  · exact hc3

/-- Counterexample on genuine Dirichlet characters modulo $9$ showing that defining
$r_{\mathrm{bad}} = n / \gcd(m, n^\star)$ instead of $r = n / \gcd(m, n)$ fails at $n = 9$,
$n^\star = 3$, and $m = 9$: $\tau_9(\chi) = 0$, whereas $n^\star \mid r_{\mathrm{bad}}$ and the
printed nonzero-branch product evaluates to a nonzero complex number. -/
theorem counterexample_gen_sum_lem_r_def :
    ∃ χ : DirichletCharacter ℂ 9,
      χ ≠ 1 ∧ χ.conductor = 3 ∧ χ.primitiveCharacter.IsPrimitive ∧
      let rBad : ℕ := 9 / Int.gcd (9 : ℤ) χ.conductor
      gaussSum χ (ZMod.stdAddChar.mulShift (9 : ZMod 9)) = 0 ∧
      χ.conductor ∣ rBad ∧
      star (χ.primitiveCharacter ((9 / (Int.gcd (9 : ℕ) (9 : ℤ) : ℤ) : ℤ) : ZMod χ.conductor)) *
          (μ (rBad / χ.conductor) : ℂ) *
          χ.primitiveCharacter (rBad / χ.conductor) *
          (((9 : ℕ).totient : ℂ) / (rBad.totient : ℂ)) *
          gaussSum χ.primitiveCharacter ZMod.stdAddChar ≠ 0 := by
  let χ : DirichletCharacter ℂ 9 :=
    DirichletCharacter.changeLevel (by decide : 3 ∣ 9) quadCharThree
  have hc3 : χ.conductor = 3 :=
    (conductor_and_primitiveCharacter_of_changeLevel_isPrimitive isPrimitive_quadCharThree rfl).1
  have hne1 : χ ≠ 1 := by
    rw [ne_eq, DirichletCharacter.eq_one_iff_conductor_eq_one, hc3]; decide
  have hz : gaussSum χ (ZMod.stdAddChar.mulShift (9 : ZMod 9)) = 0 := by
    apply gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd χ 9
    rw [hc3]; decide
  have hrBad : 9 / Int.gcd (9 : ℤ) χ.conductor = 3 := by rw [hc3]; decide
  refine ⟨χ, hne1, hc3, χ.primitiveCharacter_isPrimitive, hz, ?_, ?_⟩
  · rw [hrBad, hc3]
  · have hgcd9 : (Int.gcd (9 : ℕ) (9 : ℤ) : ℤ) = 9 := by decide
    have hdiv9 : ((9 : ℤ) / (9 : ℤ)) = 1 := by decide
    have hrdiv : (9 / Int.gcd (9 : ℤ) χ.conductor) / χ.conductor = 1 := by rw [hrBad, hc3]
    rw [hgcd9, hdiv9, hrdiv, hrBad, Int.cast_one, map_one, star_one, one_mul,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, map_one, one_mul,
      show (9 : ℕ).totient = 6 by decide, show (3 : ℕ).totient = 2 by decide]
    have htau_ne : gaussSum χ.primitiveCharacter ZMod.stdAddChar ≠ 0 := by
      rw [← norm_ne_zero_iff,
        norm_gaussSum_stdAddChar_of_isPrimitive χ.primitiveCharacter_isPrimitive, hc3]
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine mul_ne_zero (by norm_num) htau_ne

/-- Counterexample on a primitive character modulo $3$ showing that the equality
$\lvert \tau_m(\chi^\star) \rvert = \sqrt{n^\star}$ fails when $\gcd(m, n^\star) > 1$: at
$n^\star = 3$ and $m = 3$, $\tau_3(\chi^\star) = 0 \ne \sqrt{3}$. -/
theorem counterexample_gen_sum_lem_noncoprime_norm :
    ∃ χStar : DirichletCharacter ℂ 3,
      χStar.IsPrimitive ∧ gaussSum χStar (ZMod.stdAddChar.mulShift (3 : ZMod 3)) = 0 ∧
        ‖gaussSum χStar (ZMod.stdAddChar.mulShift (3 : ZMod 3))‖ ≠ Real.sqrt 3 := by
  have hz : gaussSum quadCharThree (ZMod.stdAddChar.mulShift (3 : ZMod 3)) = 0 := by
    apply gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd quadCharThree 3
    rw [(DirichletCharacter.isPrimitive_def _).mp isPrimitive_quadCharThree]
    decide
  refine ⟨quadCharThree, isPrimitive_quadCharThree, hz, ?_⟩
  rw [hz, norm_zero]
  exact (Real.sqrt_pos.mpr (by norm_num)).ne

/-- **Gauss's sign evaluation for odd real primitive characters (Lemma 2)**: if $n \ge 1$ is
odd and $\chi$ is a primitive complex Dirichlet character modulo $n$ whose integer values have
zero imaginary part, then $\tau(\chi) = \varepsilon_n \sqrt{n}$ (squarefreeness of $n$ holds
automatically for any odd real primitive character). -/
theorem gaussSum_of_real_isPrimitive_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    {χ : DirichletCharacter ℂ n} (hprim : χ.IsPrimitive)
    (hreal : ∀ m : ℤ, (χ m).im = 0) :
    gaussSum χ ZMod.stdAddChar = GaussSum.oddGaussSign (n : ℤ) * (Real.sqrt n : ℂ) := by
  classical
  have hquad : χ.IsQuadratic := by
    rw [DirichletCharacter.isQuadratic_iff_forall_im_eq_zero]
    intro a
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    exact hreal m
  have hD : χ.associatedFundamentalDiscr.IsFundamentalDiscr :=
    DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have hmod4 : χ.associatedFundamentalDiscr % 4 = 1 := by
    have h4 := hD.modEq_four
    rcases h4 with h0 | h1
    · exfalso
      rw [Int.ModEq, Int.zero_emod] at h0
      have hdvd4 : (4 : ℤ) ∣ χ.associatedFundamentalDiscr := Int.dvd_of_emod_eq_zero h0
      have hdvd_nat : 4 ∣ n := by
        have habs := Int.dvd_natAbs.mpr hdvd4
        rw [DirichletCharacter.natAbs_associatedFundamentalDiscr] at habs
        exact Int.ofNat_dvd.mp habs
      obtain ⟨k, hk⟩ := hodd
      omega
    · rw [Int.ModEq] at h1
      simpa using h1
  have hpow : (n : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt n : ℂ) := by
    have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos, Real.sqrt_eq_rpow]
  rw [DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive hprim hquad, hpow]
  congr 1
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with hn1 | hn3
  · have hev : χ.Even := by
      by_contra hne
      rw [DirichletCharacter.associatedFundamentalDiscr_def, ite_eq_right hne] at hmod4
      omega
    rw [ite_eq_left hev, pow_zero,
      GaussSum.oddGaussSign_of_emod_four_eq_one (by exact_mod_cast hn1)]
  · have hnev : ¬ χ.Even := by
      intro hev
      rw [DirichletCharacter.associatedFundamentalDiscr_of_even hev] at hmod4
      omega
    rw [ite_eq_right hnev, pow_one,
      GaussSum.oddGaussSign_of_emod_four_eq_three (by exact_mod_cast hn3)]

/-! ### Section 3.2: Properties (i)–(v) of Ramanujan Sums on Canonical Carriers -/

/-- `fun b ↦ ZMod.ramanujanSum n (b : ZMod n)` is periodic with period $n$. -/
theorem isPeriodicArith_ramanujanSum (n : ℕ) [NeZero n] :
    IsPeriodicArith n fun b : ℤ ↦ ZMod.ramanujanSum n (b : ZMod n) := by
  intro b
  change ZMod.ramanujanSum n ((b + n : ℤ) : ZMod n) = ZMod.ramanujanSum n (b : ZMod n)
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- **Integrality of Ramanujan sums (Property i)**: for `[NeZero n]` and $b \in \mathbb{Z}$,
$C_n(b)$ is an integer. -/
theorem ramanujanSum_mem_int (n : ℕ) [NeZero n] (b : ℤ) :
    ∃ z : ℤ, ZMod.ramanujanSum n (b : ZMod n) = (z : ℂ) :=
  ⟨ZMod.intRamanujanSum n b, ZMod.ramanujanSum_intCast_eq_intRamanujanSum n b⟩

/-- **Modulus multiplicativity of Ramanujan sums (Property ii)**: if $n_1, n_2 > 0$ are coprime,
then $C_{n_1 n_2}(b) = C_{n_1}(b) C_{n_2}(b)$ for every $b \in \mathbb{Z}$. -/
theorem ramanujanSum_mul_left_of_coprime {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hcop : n₁.Coprime n₂) (b : ℤ) :
    ZMod.ramanujanSum (n₁ * n₂) (b : ZMod (n₁ * n₂)) =
      ZMod.ramanujanSum n₁ (b : ZMod n₁) * ZMod.ramanujanSum n₂ (b : ZMod n₂) :=
  ZMod.ramanujanSum_mul_of_coprime hcop b

/-- **Evenness ($n$-even property) of `ZMod.intRamanujanSum` (Property iv)**: for $n > 0$ and
$b \in \mathbb{Z}$, $C_n(b) = C_n(\gcd(b, n))$. -/
theorem intRamanujanSum_eq_gcd {n : ℕ} (hn : 0 < n) (b : ℤ) :
    ZMod.intRamanujanSum n b = ZMod.intRamanujanSum n (Int.gcd b n) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.intRamanujanSum_def, ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (Int.gcd b n : ℤ) n = Int.gcd b n := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_left (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b n))
  rw [hgcd]

/-- **Evenness ($n$-even property) of `ZMod.ramanujanSum` (Property iv)**: for `[NeZero n]` and
$b \in \mathbb{Z}$, $C_n(b) = C_n(\gcd(b, n))$. -/
theorem ramanujanSum_eq_gcd {n : ℕ} [NeZero n] (b : ℤ) :
    ZMod.ramanujanSum n (b : ZMod n) = ZMod.ramanujanSum n ((Int.gcd b n : ℤ) : ZMod n) := by
  rw [ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
    intRamanujanSum_eq_gcd (NeZero.pos n) b]

/-- **Hölder's formula for `ZMod.ramanujanSum` (Property v)**: for `[NeZero n]` and
$b \in \mathbb{Z}$, $C_n(b) = \frac{\varphi(n)}{\varphi(n / \gcd(b, n))} \mu(n / \gcd(b, n))$. -/
theorem ramanujanSum_eq_holder {n : ℕ} [NeZero n] (b : ℤ) :
    ZMod.ramanujanSum n (b : ZMod n) =
      ((n.totient : ℂ) / ((n / Int.gcd b n).totient : ℂ)) * (μ (n / Int.gcd b n) : ℂ) := by
  rw [ZMod.ramanujanSum_intCast_eq_holder]
  have hdvd_n : n / Int.gcd b n ∣ n :=
    Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b n))
  have hdvd_tot : (n / Int.gcd b n).totient ∣ n.totient := Nat.totient_dvd_of_dvd hdvd_n
  have htot_ne : ((n / Int.gcd b n).totient : ℂ) ≠ 0 := by
    have hr_ne : n / Int.gcd b n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hdvd_n
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr_ne)).ne'
  have htot_eq : ((n.totient / (n / Int.gcd b n).totient : ℕ) : ℂ) =
      (n.totient : ℂ) / ((n / Int.gcd b n).totient : ℂ) := by
    rw [eq_div_iff htot_ne]
    exact_mod_cast Nat.div_mul_cancel hdvd_tot
  rw [htot_eq, mul_comm]

private lemma ramanujanSum_mul_right_of_moebius_eq_one {n : ℕ} [NeZero n] (hμ : μ n = 1) :
    ZMod.ramanujanSum n (1 : ZMod n) = 1 ∧
      ∀ b₁ b₂ : ℤ, IsCoprime b₁ b₂ →
        ZMod.ramanujanSum n ((b₁ * b₂ : ℤ) : ZMod n) =
          ZMod.ramanujanSum n (b₁ : ZMod n) * ZMod.ramanujanSum n (b₂ : ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  have hsf : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)
  have hc1 : ZMod.ramanujanSum n (1 : ZMod n) = 1 := by
    rw [ZMod.ramanujanSum_one, hμ, Int.cast_one]
  refine ⟨hc1, fun b₁ b₂ hcop ↦ ?_⟩
  set g₁ := Int.gcd b₁ n
  set g₂ := Int.gcd b₂ n
  have hg₁_dvd : g₁ ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b₁ n)
  have hg₂_dvd : g₂ ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b₂ n)
  have hg_cop : g₁.Coprime g₂ := by
    have h1 : (g₁ : ℤ) ∣ b₁ := Int.gcd_dvd_left b₁ n
    have h2 : (g₂ : ℤ) ∣ b₂ := Int.gcd_dvd_left b₂ n
    exact Nat.isCoprime_iff_coprime.mp
      ((hcop.of_isCoprime_of_dvd_left h1).of_isCoprime_of_dvd_right h2)
  have hg_mul : Int.gcd (b₁ * b₂) n = g₁ * g₂ := by
    have hcop_abs : b₁.natAbs.Coprime b₂.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
    apply Nat.dvd_antisymm
    · have h1 : Int.gcd (b₁ * b₂) n ∣ b₁.natAbs * b₂.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp (Int.gcd_dvd_left _ _)
      have h2 : Int.gcd (b₁ * b₂) n ∣ n :=
        Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop_abs).mpr h1
      rw [← hsplit]
      exact mul_dvd_mul
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans h2))
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans h2))
    · exact hg_cop.mul_dvd_of_dvd_of_dvd
        (Int.dvd_gcd ((Int.gcd_dvd_left b₁ n).trans (dvd_mul_right b₁ b₂)) (Int.gcd_dvd_right b₁ n))
        (Int.dvd_gcd ((Int.gcd_dvd_left b₂ n).trans (dvd_mul_left b₂ b₁)) (Int.gcd_dvd_right b₂ n))
  set q := n / (g₁ * g₂)
  have hg₁₂_dvd : g₁ * g₂ ∣ n := hg_cop.mul_dvd_of_dvd_of_dvd hg₁_dvd hg₂_dvd
  have hn_eq : n = g₁ * g₂ * q := (Nat.mul_div_cancel' hg₁₂_dvd).symm
  have hcop_g₁_g₂q : g₁.Coprime (g₂ * q) := by
    refine Nat.coprime_of_dvd fun p hp hpg₁ hpg₂q ↦ hp.not_isUnit (hsf p ?_)
    rw [hn_eq, show g₁ * g₂ * q = g₁ * (g₂ * q) by ring]
    exact mul_dvd_mul hpg₁ hpg₂q
  have hcop_g₂_g₁q : g₂.Coprime (g₁ * q) := by
    refine Nat.coprime_of_dvd fun p hp hpg₂ hpg₁q ↦ hp.not_isUnit (hsf p ?_)
    rw [hn_eq, show g₁ * g₂ * q = g₂ * (g₁ * q) by ring]
    exact mul_dvd_mul hpg₂ hpg₁q
  have hcop_g₁_q : g₁.Coprime q := hcop_g₁_g₂q.coprime_dvd_right (dvd_mul_left q g₂)
  have hcop_g₂_q : g₂.Coprime q := hcop_g₂_g₁q.coprime_dvd_right (dvd_mul_left q g₁)
  have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁_dvd hn
  have hg₂_pos : 0 < g₂ := Nat.pos_of_dvd_of_pos hg₂_dvd hn
  have hn_div_g₁ : n / g₁ = g₂ * q := by
    rw [hn_eq, show g₁ * g₂ * q = g₁ * (g₂ * q) by ring, Nat.mul_div_cancel_left _ hg₁_pos]
  have hn_div_g₂ : n / g₂ = g₁ * q := by
    rw [hn_eq, show g₁ * g₂ * q = g₂ * (g₁ * q) by ring, Nat.mul_div_cancel_left _ hg₂_pos]
  have hmu_prod : μ n = μ g₁ * μ g₂ * μ q := by
    rw [hn_eq, show g₁ * g₂ * q = g₁ * (g₂ * q) by ring,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_g₁_g₂q,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_g₂_q, mul_assoc]
  have hmu_b1 : μ (n / g₁) = μ g₂ * μ q := by
    rw [hn_div_g₁, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_g₂_q]
  have hmu_b2 : μ (n / g₂) = μ g₁ * μ q := by
    rw [hn_div_g₂, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_g₁_q]
  have hq_sq : μ q * μ q = 1 := by
    have hsf_q : Squarefree q := hsf.squarefree_of_dvd ⟨g₁ * g₂, by rw [hn_eq]; ring⟩
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsf_q, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  have hmu_eq : μ q = μ (n / g₁) * μ (n / g₂) := by
    calc μ q = 1 * μ q := (one_mul _).symm
      _ = (μ g₁ * μ g₂ * μ q) * μ q := by rw [← hmu_prod, hμ]
      _ = (μ g₂ * μ q) * (μ g₁ * μ q) := by
        calc (μ g₁ * μ g₂ * μ q) * μ q = μ g₁ * μ g₂ * (μ q * μ q) := by ring
          _ = μ g₁ * μ g₂ * 1 := by rw [hq_sq]
          _ = μ g₁ * μ g₂ * (μ q * μ q) := by rw [hq_sq]
          _ = (μ g₂ * μ q) * (μ g₁ * μ q) := by ring
      _ = μ (n / g₁) * μ (n / g₂) := by rw [hmu_b1, hmu_b2]
  have htot_n : n.totient = g₁.totient * g₂.totient * q.totient := by
    rw [hn_eq, show g₁ * g₂ * q = g₁ * (g₂ * q) by ring, Nat.totient_mul hcop_g₁_g₂q,
      Nat.totient_mul hcop_g₂_q, mul_assoc]
  have htot_b1 : (n / g₁).totient = g₂.totient * q.totient := by
    rw [hn_div_g₁, Nat.totient_mul hcop_g₂_q]
  have htot_b2 : (n / g₂).totient = g₁.totient * q.totient := by
    rw [hn_div_g₂, Nat.totient_mul hcop_g₁_q]
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hn_eq; omega)
  have hphi_q : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have hphi_g₁ : (g₁.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg₁_pos).ne'
  have hphi_g₂ : (g₂.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg₂_pos).ne'
  rw [ramanujanSum_eq_holder (b₁ * b₂), ramanujanSum_eq_holder b₁,
    ramanujanSum_eq_holder b₂, hg_mul]
  change ((n.totient : ℂ) / (q.totient : ℂ)) * (μ q : ℂ) =
    ((n.totient : ℂ) / ((n / g₁).totient : ℂ) * (μ (n / g₁) : ℂ)) *
      ((n.totient : ℂ) / ((n / g₂).totient : ℂ) * (μ (n / g₂) : ℂ))
  rw [hmu_eq, Int.cast_mul, htot_n, htot_b1, htot_b2]
  push_cast
  field_simp

/-- **Characterization of right-multiplicativity of `ZMod.ramanujanSum` (Property iii, coprime
`ℤ` form)**: for `[NeZero n]`, $b \mapsto C_n(b)$ satisfies $C_n(1) = 1$ and
$C_n(b_1 b_2) = C_n(b_1) C_n(b_2)$ for all coprime integers $b_1, b_2 \in \mathbb{Z}$ if and only
if $\mu(n) = 1$. -/
theorem multiplicative_ramanujanSum_right_iff_moebius_eq_one {n : ℕ} [NeZero n] :
    (ZMod.ramanujanSum n (1 : ZMod n) = 1 ∧
      ∀ b₁ b₂ : ℤ, IsCoprime b₁ b₂ →
        ZMod.ramanujanSum n ((b₁ * b₂ : ℤ) : ZMod n) =
          ZMod.ramanujanSum n (b₁ : ZMod n) * ZMod.ramanujanSum n (b₂ : ZMod n)) ↔
      μ n = 1 := by
  refine ⟨fun ⟨hc1, _⟩ ↦ ?_, ramanujanSum_mul_right_of_moebius_eq_one⟩
  rw [ZMod.ramanujanSum_one] at hc1
  exact_mod_cast hc1

/-- **Characterization of right-multiplicativity of `ZMod.ramanujanSum` (Property iii, positive
`ℕ` form)**: for `[NeZero n]`, $b \mapsto C_n(b)$ is multiplicative on positive natural numbers
($C_n(1) = 1$ and $C_n(b_1 b_2) = C_n(b_1) C_n(b_2)$ for coprime $b_1, b_2 > 0$) if and only if
$\mu(n) = 1$. -/
theorem multiplicative_nat_ramanujanSum_right_iff_moebius_eq_one {n : ℕ} [NeZero n] :
    (ZMod.ramanujanSum n (1 : ZMod n) = 1 ∧
      ∀ b₁ b₂ : ℕ, 0 < b₁ → 0 < b₂ → b₁.Coprime b₂ →
        ZMod.ramanujanSum n ((b₁ * b₂ : ℕ) : ZMod n) =
          ZMod.ramanujanSum n (b₁ : ZMod n) * ZMod.ramanujanSum n (b₂ : ZMod n)) ↔
      μ n = 1 := by
  refine ⟨fun ⟨hc1, _⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · rw [ZMod.ramanujanSum_one] at hc1
    exact_mod_cast hc1
  · obtain ⟨hc1, hmul⟩ := ramanujanSum_mul_right_of_moebius_eq_one (n := n) hμ
    refine ⟨hc1, fun b₁ b₂ _ _ hcop ↦ ?_⟩
    have h := hmul b₁ b₂ (Nat.isCoprime_iff_coprime.mpr hcop)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h ⊢
    exact h

/-- **Characterization of right-multiplicativity of `ZMod.intRamanujanSum` (Property iii)**: for
$n > 0$, $b \mapsto C_n(b)$ on $\mathbb{Z}$ satisfies $C_n(1) = 1$ and
$C_n(b_1 b_2) = C_n(b_1) C_n(b_2)$ for coprime $b_1, b_2 \in \mathbb{Z}$ iff $\mu(n) = 1$. -/
theorem multiplicative_intRamanujanSum_right_iff_moebius_eq_one {n : ℕ} (hn : 0 < n) :
    (ZMod.intRamanujanSum n 1 = 1 ∧
      ∀ b₁ b₂ : ℤ, IsCoprime b₁ b₂ →
        ZMod.intRamanujanSum n (b₁ * b₂) =
          ZMod.intRamanujanSum n b₁ * ZMod.intRamanujanSum n b₂) ↔
      μ n = 1 := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hC := multiplicative_ramanujanSum_right_iff_moebius_eq_one (n := n)
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm] at hC
  simp only [ZMod.ramanujanSum_intCast_eq_intRamanujanSum] at hC
  exact_mod_cast hC

end Papers.arxiv_2403_01923
