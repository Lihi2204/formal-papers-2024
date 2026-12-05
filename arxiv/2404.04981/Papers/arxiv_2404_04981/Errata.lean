module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2404_04981.Examples

/-!
# Verified Counterexamples and Repairs for Source Discrepancies

Formal counterexamples on genuine carriers for the two mathematical discrepancies identified in
Yichen You, *On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`):

1. **`erratum_lengthFourFamilyFun_at_two`**: In Section 1 (line 160), the paper constructs
   infinitely many length-$4$ functions $f_q$ (`lengthFourFamilyFun q`) by taking the modified
   Legendre character modulo $5$ with $f_q(5) = +1$ and flipping the sign at a prime
   $q \equiv 2 \pmod 5$, omitting the side condition $q > 4$. At $q = 2$ (which is prime and
   satisfies $2 \equiv 2 \pmod 5$), $f_2$ takes value $+1$ on the five consecutive integers
   $\{18, 19, 20, 21, 22\}$, so `lengthFourFamilyFun 2` is not a length-$4$ function. The
   repaired statement (`isLengthFunction_lengthFourFamilyFun` in `Examples.lean`) adds $q > 4$.
2. **`erratum_modifiedCharacter_euler_factor_at_three`**: In Section 2, Lemma 2.2 (lines 245,
   267, 278), the Euler product identity relating $L(z, \tilde{\chi}_q)$ to $L(z, \chi_q)$ omits
   the $^{-1}$ exponent on the local factor $(1 - \tilde{\chi}_q(p) p^{-z})$. At $q = 3$,
   $\eta(3) = +1$, and $z = 1$, the stated factor evaluates to $2/3$ whereas the true local
   Euler factor is $(1 - 3^{-1})^{-1} = 3/2 \ne 2/3$.

## Main declarations

* `Papers.«arxiv-2404.04981».erratum_lengthFourFamilyFun_at_two`
* `Papers.«arxiv-2404.04981».erratum_modifiedCharacter_euler_factor_at_three`

## Source correspondence

* `main.tex` (`arXiv:2404.04981v1`):
  * Section 1 (lines 151–160): `erratum_lengthFourFamilyFun_at_two`.
  * Section 2, Lemma 2.2 (lines 245, 267, 278):
    `erratum_modifiedCharacter_euler_factor_at_three`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2404_04981

private lemma jacobiSym_eq_neg_one_of_pow' (q : ℕ) [Fact q.Prime] (hq_ne0 : (0 : ZMod q) ≠ -1)
    (hq_one : (1 : ZMod q) ≠ -1) (a : ℤ) (hpow : (a : ZMod q) ^ (q / 2) = -1) :
    jacobiSym a q = -1 := by
  have heq : ((jacobiSym a q : ℤ) : ZMod q) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, hpow]
  rcases jacobiSym.trichotomy a q with h0 | h1 | hneg1
  · rw [h0, Int.cast_zero] at heq; exact absurd heq hq_ne0
  · rw [h1, Int.cast_one] at heq; exact absurd heq hq_one
  · exact hneg1

private lemma jacobiSym_eq_one_of_sq' (q : ℕ) (hq : q.Prime) (a : ZMod q) (m : ℕ)
    (hsq : a ^ 2 = (m : ZMod q)) (hcop : Nat.Coprime m q) :
    jacobiSym ((m : ZMod q).val : ℤ) q = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmod_a : (((a.val * a.val) % q : ℕ) : ℤ) = ((a.val * a.val : ℕ) : ℤ) % (q : ℤ) := by
    omega
  have hval_eq : ((m : ZMod q).val : ℤ) = (((a.val * a.val) % q : ℕ) : ℤ) := by
    have h1 : (m : ZMod q) = ((a.val * a.val : ℕ) : ZMod q) := by
      rw [← hsq, sq, Nat.cast_mul, ZMod.natCast_zmod_val]
    have h2 : (m : ZMod q).val = ((a.val * a.val : ℕ) : ZMod q).val := congrArg ZMod.val h1
    rw [h2, ZMod.val_natCast]
  rw [hval_eq, hmod_a, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left]
  rcases jacobiSym.trichotomy (a.val : ℤ) q with h0 | h1 | hneg1
  · exfalso
    have hdvd_a : q ∣ a.val := by
      rw [jacobiSym.eq_zero_iff_not_coprime] at h0
      have hdvd_z : (q : ℤ) ∣ (a.val : ℤ) := by
        by_contra hndvd
        have hcop_z : Int.gcd (a.val : ℤ) q = 1 := by
          have hcop_n : Nat.Coprime a.val q :=
            (hq.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.ofNat_dvd.mpr h)).symm
          rw [Int.gcd_natCast_natCast, hcop_n.gcd_eq_one]
        exact h0 hcop_z
      exact Int.ofNat_dvd.mp hdvd_z
    have hdvd_m : q ∣ m := by
      have hcast0 : (m : ZMod q) = 0 := by
        rw [← hsq, sq, ← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val q).mpr hdvd_a]
        simp
      exact (ZMod.natCast_eq_zero_iff m q).mp hcast0
    have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hdvd_m (dvd_refl q)
    rw [hcop.gcd_eq_one] at hg
    exact hq.not_dvd_one hg
  · rw [h1]; norm_num
  · rw [hneg1]; norm_num

/-- **Counterexample for Section 1 (line 160)**: $q = 2$ is prime and satisfies
$2 \equiv 2 \pmod 5$, yet `lengthFourFamilyFun 2` takes value $+1$ on $\{18, 19, 20, 21, 22\}$
(`HasPlusOneRun · 5`), so it is not a length-$4$ function
(`¬ IsLengthFunction (lengthFourFamilyFun 2) 4`). -/
theorem erratum_lengthFourFamilyFun_at_two :
    Nat.Prime 2 ∧ 2 ≡ 2 [MOD 5] ∧ HasPlusOneRun (lengthFourFamilyFun 2) 5 ∧
      ¬ IsLengthFunction (lengthFourFamilyFun 2) 4 := by
  let base := @hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)
  have hbase_mem : IsPmOneCompletelyMultiplicative base :=
    isPmOneCompletelyMultiplicative_modifiedCharacter
      (@isQuadratic_legendreCharOddPrime 5 ⟨by decide⟩ (by decide)) fun _ _ _ ↦ Or.inl (by norm_num)
  have hmem : IsPmOneCompletelyMultiplicative (lengthFourFamilyFun 2) :=
    hbase_mem.pmul (isPmOneCompletelyMultiplicative_primeFlip {2})
  have hleg_neg : ∀ r : ℕ, ((r : ZMod 5) : ZMod 5) ^ (5 / 2) = -1 →
      @legendreCharOddPrime 5 ⟨by decide⟩ (by decide) (r : ZMod 5) = -1 := by
    intro r hpow
    dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hjac : jacobiSym (((r : ZMod 5).val : ℤ)) 5 = -1 := by
      refine @jacobiSym_eq_neg_one_of_pow' 5 ⟨by decide⟩ (by decide) (by decide) _ ?_
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hpow
    exact_mod_cast hjac
  have hleg_one : ∀ (a : ZMod 5) (r : ℕ), a ^ 2 = (r : ZMod 5) → Nat.Coprime r 5 →
      @legendreCharOddPrime 5 ⟨by decide⟩ (by decide) (r : ZMod 5) = 1 := by
    intro a r hsq hcop
    dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact_mod_cast jacobiSym_eq_one_of_sq' 5 (by decide) a r hsq hcop
  have hf2 : lengthFourFamilyFun 2 2 = 1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_left (Set.mem_singleton 2), hleg_neg 2 (by decide)]
    norm_num
  have hf3 : lengthFourFamilyFun 2 3 = -1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_right (by decide : (3 : ℕ) ∉ ({2} : Set ℕ)), hleg_neg 3 (by decide)]
    norm_num
  have hf5 : lengthFourFamilyFun 2 5 = 1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 5),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_right (by decide : (5 : ℕ) ∉ ({2} : Set ℕ))]
    norm_num
  have hf7 : lengthFourFamilyFun 2 7 = -1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_right (by decide : (7 : ℕ) ∉ ({2} : Set ℕ)), hleg_neg 7 (by decide)]
    norm_num
  have hf11 : lengthFourFamilyFun 2 11 = 1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_right (by decide : (11 : ℕ) ∉ ({2} : Set ℕ)),
      hleg_one (1 : ZMod 5) 11 (by decide) (by decide)]
    norm_num
  have hf19 : lengthFourFamilyFun 2 19 = 1 := by
    rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      primeFlip_prime {2} (by decide)]
    rw [ite_eq_right (by decide : (19 : ℕ) ∉ ({2} : Set ℕ)),
      hleg_one (2 : ZMod 5) 19 (by decide) (by decide)]
    norm_num
  have hrun5 : HasPlusOneRun (lengthFourFamilyFun 2) 5 := by
    refine ⟨17, fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 17 + 1 = 2 * (3 * 3) by norm_num, hmem.1.map_mul, hmem.1.map_mul, hf2, hf3]
      norm_num
    · rw [show 17 + 2 = 19 by norm_num, hf19]
    · rw [show 17 + 3 = (2 * 2) * 5 by norm_num, hmem.1.map_mul, hmem.1.map_mul, hf2, hf5]
      norm_num
    · rw [show 17 + 4 = 3 * 7 by norm_num, hmem.1.map_mul, hf3, hf7]
      norm_num
    · rw [show 17 + 5 = 2 * 11 by norm_num, hmem.1.map_mul, hf2, hf11]
      norm_num
  refine ⟨by decide, by decide, hrun5, fun hlen ↦ hlen.2.2.2 hrun5⟩

/-- **Counterexample for Lemma 2.2 (lines 245, 267, 278)**: at $q = 3$, $\chi_3 = (·/3)$,
$\eta(3) = +1$, and $z = 1$, the paper's local Euler factor
$\prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-z})$ equals $2/3$, whereas the true local Euler
factor $\prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-z})^{-1}$ relating $L(z, \tilde{\chi}_q)$
to $L(z, \chi_q)$ equals $3/2 \ne 2/3$. -/
theorem erratum_modifiedCharacter_euler_factor_at_three :
    let χtilde := modifiedCharacter legendreChar3 (fun _ ↦ (1 : ℂ))
    (∏ p ∈ (3 : ℕ).primeFactors, (1 - χtilde p * (p : ℂ) ^ (-(1 : ℂ)))) = (2 / 3 : ℂ) ∧
    (∏ p ∈ (3 : ℕ).primeFactors, (1 - χtilde p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) = (3 / 2 : ℂ) ∧
    (2 / 3 : ℂ) ≠ (3 / 2 : ℂ) := by
  intro χtilde
  have hpf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
  have hval3 : χtilde 3 = 1 :=
    modifiedCharacter_prime_of_dvd legendreChar3 (fun _ ↦ (1 : ℂ)) (by decide) (dvd_refl 3)
  have hcpow : ((3 : ℕ) : ℂ) ^ (-(1 : ℂ)) = (3 : ℂ)⁻¹ := by
    rw [Complex.cpow_neg_one]
    norm_num
  rw [hpf3, Finset.prod_singleton, Finset.prod_singleton, hval3, hcpow]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2404_04981
