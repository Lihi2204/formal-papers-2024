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

public import «Papers».arxiv_2404_04981.Defs

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Concrete Length-$k$ Witnesses and Theorem 1.1 Classification ($k = 2, 3, 4$)

Formalizes the concrete examples and the length-$3$ classification (Theorem 1.1) in Section 1 of
Yichen You, *On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`, lines 120–160):

* **Schur's length-$2$ functions** (`schurFun 1`, `schurFun 2`): modified Legendre symbols modulo
  $3$ with value $(-1)^i$ at $3$, proved unconditionally to be length-$2$ functions
  (`isLengthFunction_schurFun_one`, `isLengthFunction_schurFun_two`).
* **Hudson's length-$3$ family and classification** (Theorem 1.1, Klurman–Mangerel–Teräväinen
  *Forum Math. Pi* **13** (2025), Theorem 2.4): the modified characters `hudsonOddPrimeFun q i`
  for $q \in \{5, 7, 11, 13, 53\}$, `hudsonFourFun i` for $i \in \{1, 2\}$, and `hudsonTwoFun`,
  with unconditional proofs that all thirteen listed functions satisfy `IsLengthFunction · 3`
  (`isLengthFunction_hudsonOddPrimeFun`, `isLengthFunction_hudsonFourFun_one`,
  `isLengthFunction_hudsonFourFun_two`, `isLengthFunction_hudsonTwoFun`) together with the
  classification theorem `theorem_1_1`.
* **Infinitely many length-$4$ functions** (`lengthFourFamilyFun q`): modified Legendre characters
  modulo $5$ flipped at a prime $q \equiv 2 \pmod 5$ with $q > 4$, proved unconditionally to be
  length-$4$ functions (`isLengthFunction_lengthFourFamilyFun`) and infinite in number via
  Dirichlet's theorem on primes in arithmetic progressions (`infinite_lengthFourFamilyFun`).

## Main declarations

* `Papers.«arxiv-2404.04981».legendreChar3`
* `Papers.«arxiv-2404.04981».schurFun`
* `Papers.«arxiv-2404.04981».isLengthFunction_schurFun_one`
* `Papers.«arxiv-2404.04981».isLengthFunction_schurFun_two`
* `Papers.«arxiv-2404.04981».hudsonOddPrimeFun`
* `Papers.«arxiv-2404.04981».hudsonFourFun`
* `Papers.«arxiv-2404.04981».hudsonTwoFun`
* `Papers.«arxiv-2404.04981».isLengthFunction_hudsonOddPrimeFun`
* `Papers.«arxiv-2404.04981».isLengthFunction_hudsonFourFun_one`
* `Papers.«arxiv-2404.04981».isLengthFunction_hudsonFourFun_two`
* `Papers.«arxiv-2404.04981».isLengthFunction_hudsonTwoFun`
* `Papers.«arxiv-2404.04981».HudsonClassification`
* `Papers.«arxiv-2404.04981».theorem_1_1`
* `Papers.«arxiv-2404.04981».lengthFourFamilyFun`
* `Papers.«arxiv-2404.04981».isLengthFunction_lengthFourFamilyFun`
* `Papers.«arxiv-2404.04981».infinite_lengthFourFamilyFun`

## Source correspondence

* `main.tex` (Section 1, lines 120–160):
  * Schur's length-$2$ functions (lines 120–128): `legendreChar3`, `schurFun`,
    `isLengthFunction_schurFun_one`, `isLengthFunction_schurFun_two`.
  * Theorem 1.1 (lines 129–149): `hudsonOddPrimeFun`, `hudsonFourFun`, `hudsonTwoFun`,
    `isLengthFunction_hudsonOddPrimeFun`, `isLengthFunction_hudsonFourFun_one`,
    `isLengthFunction_hudsonFourFun_two`, `isLengthFunction_hudsonTwoFun`, `theorem_1_1`.
  * Infinitely many length-$4$ functions (lines 151–160): `lengthFourFamilyFun`,
    `isLengthFunction_lengthFourFamilyFun`, `infinite_lengthFourFamilyFun`.
-/

@[expose] public section

open scoped BigOperators NumberTheorySymbols

namespace Papers.arxiv_2404_04981

/-! ### Section 1: Schur's length-$2$ functions -/

section SchurLengthTwo

/-- The Legendre symbol modulo $3$ as a `DirichletCharacter ℂ 3`. -/
def legendreChar3 : DirichletCharacter ℂ 3 where
  toFun a := if a.val = 0 then 0 else if a.val = 1 then 1 else -1
  map_one' := by simp [show (1 : ZMod 3).val = 1 from rfl]
  map_mul' x y := by
    have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hZ3 x with rfl | rfl | rfl <;> rcases hZ3 y with rfl | rfl | rfl <;>
      simp [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl,
        show ((2 : ZMod 3) * (2 : ZMod 3)).val = 1 from rfl]
  map_nonunit' a ha := by
    have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hZ3 a with rfl | rfl | rfl
    · simp
    · exact absurd isUnit_one ha
    · exact absurd (by decide : IsUnit (2 : ZMod 3)) ha

private lemma legendreChar3_apply_two : legendreChar3 2 = -1 := by
  dsimp [legendreChar3]
  simp [show (2 : ZMod 3).val = 2 from rfl]

private lemma legendreChar3_apply_seven : legendreChar3 7 = 1 := by
  dsimp [legendreChar3]
  simp [show (7 : ZMod 3).val = 1 from rfl]

/-- `legendreChar3` is a quadratic (real-valued) Dirichlet character modulo $3$. -/
theorem isQuadratic_legendreChar3 : legendreChar3.IsQuadratic := by
  intro a
  have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hZ3 a with rfl | rfl | rfl
  · left; dsimp [legendreChar3]
  · right; left; dsimp [legendreChar3]; simp [show (1 : ZMod 3).val = 1 from rfl]
  · right; right; exact legendreChar3_apply_two

/-- Schur's two length-$2$ functions $f_i \in \mathcal{M}'$ ($i = 1, 2$):
$f_i(p) = (p/3)$ for $p \nmid 3$ and $f_i(3) = (-1)^i$. -/
noncomputable def schurFun (i : ℕ) : ArithmeticFunction ℂ :=
  modifiedCharacter legendreChar3 (fun _ ↦ (-1 : ℂ) ^ i)

/-- Definitional expansion of `schurFun`. -/
theorem schurFun_def (i : ℕ) :
    schurFun i = modifiedCharacter legendreChar3 (fun _ ↦ (-1 : ℂ) ^ i) :=
  rfl

/-- `schurFun i` belongs to $\mathcal{M}'$ for every `i : ℕ`. -/
theorem isPmOneCompletelyMultiplicative_schurFun (i : ℕ) :
    IsPmOneCompletelyMultiplicative (schurFun i) := by
  refine isPmOneCompletelyMultiplicative_modifiedCharacter isQuadratic_legendreChar3 fun _ _ _ ↦ ?_
  rcases Nat.even_or_odd i with hev | hodd
  · exact Or.inl hev.neg_one_pow
  · exact Or.inr hodd.neg_one_pow

/-- `schurFun i` has no consecutive $+1$ run of length $3$. -/
theorem not_hasPlusOneRun_schurFun_three (i : ℕ) : ¬ HasPlusOneRun (schurFun i) 3 := by
  rintro ⟨n, hn⟩
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  have hmod : ∀ m : ℕ, 1 ≤ m → m % 3 = 2 → schurFun i m = -1 := by
    intro m hm hm2
    have hcop : m.Coprime 3 := Nat.coprime_of_dvd fun p hp hpm hp3 ↦ by
      have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
      subst hp_eq; omega
    rw [schurFun_def, modifiedCharacter_eq_of_coprime _ _ (Nat.ne_of_gt hm) hcop]
    have hm_cast : (m : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod m 3, hm2]; rfl
    rw [hm_cast]
    exact legendreChar3_apply_two
  have hmod_cases : (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2 ∨ (n + 3) % 3 = 2 := by omega
  rcases hmod_cases with hm | hm | hm
  · rw [hmod (n + 1) (by omega) hm] at h1; norm_num at h1
  · rw [hmod (n + 2) (by omega) hm] at h2; norm_num at h2
  · rw [hmod (n + 3) (by omega) hm] at h3; norm_num at h3

/-- `schurFun 1` is a length-$2$ function ($f_1(6) = f_1(7) = +1$). -/
theorem isLengthFunction_schurFun_one : IsLengthFunction (schurFun 1) 2 := by
  refine ⟨isPmOneCompletelyMultiplicative_schurFun 1, by norm_num, ?_,
    not_hasPlusOneRun_schurFun_three 1⟩
  refine ⟨5, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  interval_cases j
  · have hcm := (isPmOneCompletelyMultiplicative_schurFun 1).1
    rw [show 5 + 1 = 3 * 2 by norm_num, hcm.map_mul, schurFun_def,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 3),
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      Nat.cast_ofNat, legendreChar3_apply_two]
    norm_num
  · rw [show 5 + 2 = 7 by norm_num, schurFun_def,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      Nat.cast_ofNat, legendreChar3_apply_seven]

/-- `schurFun 2` is a length-$2$ function ($f_2(3) = f_2(4) = +1$). -/
theorem isLengthFunction_schurFun_two : IsLengthFunction (schurFun 2) 2 := by
  refine ⟨isPmOneCompletelyMultiplicative_schurFun 2, by norm_num, ?_,
    not_hasPlusOneRun_schurFun_three 2⟩
  refine ⟨2, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  interval_cases j
  · rw [show 2 + 1 = 3 by norm_num, schurFun_def,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 3)]
    norm_num
  · have hcm := (isPmOneCompletelyMultiplicative_schurFun 2).1
    rw [show 2 + 2 = 2 * 2 by norm_num, hcm.map_mul, schurFun_def,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
      Nat.cast_ofNat, legendreChar3_apply_two]
    norm_num

end SchurLengthTwo

/-! ### Section 2: Hudson's length-$3$ family (Theorem 1.1) -/

section HudsonLengthThree

/-- The Legendre symbol modulo an odd prime `q` as a `DirichletCharacter ℂ q`. -/
def legendreCharOddPrime (q : ℕ) [Fact q.Prime] (_hq2 : q ≠ 2) : DirichletCharacter ℂ q where
  toFun a := (jacobiSym (a.val : ℤ) q : ℂ)
  map_one' := by
    have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
    simp [ZMod.val_one'' hq1.ne']
  map_mul' a b := by
    have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
    have : NeZero q := ⟨hq0⟩
    have hmod_z : (((a.val * b.val) % q : ℕ) : ℤ) = ((a.val * b.val : ℕ) : ℤ) % (q : ℤ) := by
      omega
    rw [ZMod.val_mul, hmod_z, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left,
      Int.cast_mul]
  map_nonunit' a ha := by
    have hprime : q.Prime := Fact.out
    have : NeZero q := ⟨hprime.ne_zero⟩
    have hdvd : q ∣ a.val := by
      have hncop : ¬ Nat.Coprime a.val q := by
        intro hcop
        rw [← ZMod.natCast_zmod_val a] at ha
        exact ha ((ZMod.isUnit_iff_coprime a.val q).mpr hcop)
      exact hprime.dvd_iff_not_coprime.mpr fun h ↦ hncop h.symm
    have h0 : jacobiSym (a.val : ℤ) q = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hgcd
      have hq_dvd : q ∣ Int.gcd (a.val : ℤ) q := by
        rw [Int.gcd_natCast_natCast]
        exact Nat.dvd_gcd hdvd (dvd_refl q)
      rw [hgcd] at hq_dvd
      exact hprime.not_dvd_one hq_dvd
    rw [h0, Int.cast_zero]

/-- `legendreCharOddPrime q hq2` is quadratic (real-valued). -/
theorem isQuadratic_legendreCharOddPrime (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (legendreCharOddPrime q hq2).IsQuadratic := by
  intro a
  rcases jacobiSym.trichotomy (a.val : ℤ) q with h0 | h1 | hneg1
  · left; dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h0, Int.cast_zero]
  · right; left; dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h1, Int.cast_one]
  · right; right; dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hneg1, Int.cast_neg, Int.cast_one]

/-- Hudson's modified odd-prime Legendre character $f_{(q, i)}$ for $q \in \{5, 7, 11, 13, 53\}$
and $i \in \{1, 2\}$. -/
noncomputable def hudsonOddPrimeFun (q i : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    ArithmeticFunction ℂ :=
  modifiedCharacter (legendreCharOddPrime q hq2) (fun _ ↦ (-1 : ℂ) ^ i)

/-- The non-principal Dirichlet character modulo $4$ over $\mathbb{C}$. -/
def charFour : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [MulChar.map_nonunit ZMod.χ₄ ha]

/-- `charFour` is quadratic. -/
theorem isQuadratic_charFour : charFour.IsQuadratic := by
  intro a
  have hZ4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have h0 : ZMod.χ₄ 0 = 0 := by decide
  have h1 : ZMod.χ₄ 1 = 1 := by decide
  have h2 : ZMod.χ₄ 2 = 0 := by decide
  have h3 : ZMod.χ₄ 3 = -1 := by decide
  rcases hZ4 a with rfl | rfl | rfl | rfl
  · left; dsimp [charFour]; simp [h0]
  · right; left; dsimp [charFour]; simp [h1]
  · left; dsimp [charFour]; simp [h2]
  · right; right; dsimp [charFour]; simp [h3]

/-- Hudson's modified character $f_{(4, i)}$ modulo $4$ ($i \in \{1, 2\}$). -/
noncomputable def hudsonFourFun (i : ℕ) : ArithmeticFunction ℂ :=
  modifiedCharacter charFour (fun _ ↦ (-1 : ℂ) ^ i)

/-- Hudson's function $g$ ($g(p) = 1$ for $p \nmid 2$, $g(2) = -1$). -/
noncomputable def hudsonTwoFun : ArithmeticFunction ℂ :=
  modifiedCharacter (1 : DirichletCharacter ℂ 2) (fun _ ↦ -1)

/-- Helper: if for every residue `r < q`, some offset `j ∈ {0, 1, 2, 3}` has `((r + j) : ZMod q)`
coprime to `q` with `χ ((r + j) : ZMod q) = -1`, then `modifiedCharacter χ η` has no $+1$ run of
length $4$. -/
private theorem not_hasPlusOneRun_four_of_residue_witness {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    (hwit : ∀ r : ℕ, r < q → ∃ j : ℕ, j < 4 ∧ Nat.Coprime (r + j) q ∧
      χ ((r + j : ℕ) : ZMod q) = -1) :
    ¬ HasPlusOneRun (modifiedCharacter χ η) 4 := by
  rintro ⟨n, hn⟩
  obtain ⟨j, hj4, hcop, hval⟩ := hwit ((n + 1) % q) (Nat.mod_lt (n + 1) (NeZero.pos q))
  have hj_mem : j + 1 ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 := hn (j + 1) hj_mem
  have hm_eq : n + (j + 1) = (n + 1) + j := by omega
  have hmod_eq : n + (j + 1) ≡ (n + 1) % q + j [MOD q] := by
    rw [Nat.ModEq, hm_eq, Nat.add_mod (n + 1) j, Nat.add_mod ((n + 1) % q) j, Nat.mod_mod]
  have hcop_m : Nat.Coprime (n + (j + 1)) q := by
    rw [Nat.Coprime, hmod_eq.gcd_eq]
    exact hcop
  have hcast : ((n + (j + 1) : ℕ) : ZMod q) = (((n + 1) % q + j : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_eq
  rw [modifiedCharacter_eq_of_coprime χ η (by omega) hcop_m, hcast, hval] at h1
  norm_num at h1

private lemma jacobiSym_eq_neg_one_of_pow (q : ℕ) [Fact q.Prime] (hq_ne0 : (0 : ZMod q) ≠ -1)
    (hq_one : (1 : ZMod q) ≠ -1) (a : ℤ) (hpow : (a : ZMod q) ^ (q / 2) = -1) :
    jacobiSym a q = -1 := by
  have heq : ((jacobiSym a q : ℤ) : ZMod q) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, hpow]
  rcases jacobiSym.trichotomy a q with h0 | h1 | hneg1
  · rw [h0, Int.cast_zero] at heq; exact absurd heq hq_ne0
  · rw [h1, Int.cast_one] at heq; exact absurd heq hq_one
  · exact hneg1

private lemma legendreCharOddPrime_natCast_eq_neg_one (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (m : ℕ) (h0 : (0 : ZMod q) ≠ -1) (h1 : (1 : ZMod q) ≠ -1)
    (hpow : (m : ZMod q) ^ (q / 2) = -1) :
    @legendreCharOddPrime q ⟨hq⟩ hq2 (m : ZMod q) = -1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hjac : jacobiSym (((m : ZMod q).val : ℤ)) q = -1 := by
    refine @jacobiSym_eq_neg_one_of_pow q ⟨hq⟩ h0 h1 _ ?_
    simpa [ZMod.natCast_zmod_val] using hpow
  exact_mod_cast hjac

private lemma legendreCharOddPrime_natCast_eq_one (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (m : ℕ) (a : ZMod q) (hsq : a ^ 2 = (m : ZMod q)) (hcop : Nat.Coprime m q) :
    @legendreCharOddPrime q ⟨hq⟩ hq2 (m : ZMod q) = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hmod_a : (((a.val * a.val) % q : ℕ) : ℤ) = ((a.val * a.val : ℕ) : ℤ) % (q : ℤ) := by
    omega
  have hval_eq : ((m : ZMod q).val : ℤ) = (((a.val * a.val) % q : ℕ) : ℤ) := by
    have h1 : (m : ZMod q) = ((a.val * a.val : ℕ) : ZMod q) := by
      rw [← hsq, sq, Nat.cast_mul, ZMod.natCast_zmod_val]
    have h2 : (m : ZMod q).val = ((a.val * a.val : ℕ) : ZMod q).val := congrArg ZMod.val h1
    rw [h2, ZMod.val_natCast]
  have hjac : jacobiSym (((m : ZMod q).val : ℤ)) q = 1 := by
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
  exact_mod_cast hjac

/-- All ten odd-prime members `hudsonOddPrimeFun q i` ($q \in \{5, 7, 11, 13, 53\}$,
$i \in \{1, 2\}$) are length-$3$ functions. -/
theorem isLengthFunction_hudsonOddPrimeFun :
    (IsLengthFunction (@hudsonOddPrimeFun 5 1 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 7 1 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 7 2 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 11 1 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 11 2 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 13 1 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 13 2 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 53 1 ⟨by decide⟩ (by decide)) 3) ∧
    (IsLengthFunction (@hudsonOddPrimeFun 53 2 ⟨by decide⟩ (by decide)) 3) := by
  have hmem : ∀ (q i : ℕ) (hq : Fact q.Prime) (hq2 : q ≠ 2),
      IsPmOneCompletelyMultiplicative (@hudsonOddPrimeFun q i hq hq2) := by
    intro q i hq hq2
    have : NeZero q := ⟨hq.1.ne_zero⟩
    refine isPmOneCompletelyMultiplicative_modifiedCharacter
      (@isQuadratic_legendreCharOddPrime q hq hq2) fun _ _ _ ↦ ?_
    rcases Nat.even_or_odd i with hev | hodd
    · exact Or.inl hev.neg_one_pow
    · exact Or.inr hodd.neg_one_pow
  have hno4 : ∀ (q i : ℕ) (hq : Fact q.Prime) (hq2 : q ≠ 2),
      (0 : ZMod q) ≠ -1 → (1 : ZMod q) ≠ -1 →
      (∀ r : ℕ, r < q → ∃ j : ℕ, j < 4 ∧ Nat.Coprime (r + j) q ∧
        ((r + j : ℕ) : ZMod q) ^ (q / 2) = -1) →
      ¬ HasPlusOneRun (@hudsonOddPrimeFun q i hq hq2) 4 := by
    intro q i hq hq2 h0 h1 hwit
    have : NeZero q := ⟨hq.1.ne_zero⟩
    refine not_hasPlusOneRun_four_of_residue_witness _ _ fun r hr ↦ ?_
    obtain ⟨j, hj, hcop, hpow⟩ := hwit r hr
    exact ⟨j, hj, hcop, legendreCharOddPrime_natCast_eq_neg_one q hq.1 hq2 (r + j) h0 h1 hpow⟩
  have h5_1 : HasPlusOneRun (@hudsonOddPrimeFun 5 1 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨8, fun j hj ↦ ?_⟩
    have hcm := (hmem 5 1 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 8 + 1 = 3 * 3 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 3
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 8 + 2 = 2 * 5 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 5),
        legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)]
      norm_num
    · have h11 : ((11 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by decide
      rw [show 8 + 3 = 11 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide), h11,
        legendreCharOddPrime_natCast_eq_one 5 (by decide) (by decide) 1 (1 : ZMod 5)
          (by decide) (by decide)]
  have h5_2 : HasPlusOneRun (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨3, fun j hj ↦ ?_⟩
    have hcm := (hmem 5 2 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 3 + 1 = 2 * 2 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 3 + 2 = 5 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 5)]
      norm_num
    · rw [show 3 + 3 = 2 * 3 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 3
          (by decide) (by decide) (by decide)]
      norm_num
  have h7_1 : HasPlusOneRun (@hudsonOddPrimeFun 7 1 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨20, fun j hj ↦ ?_⟩
    have hcm := (hmem 7 1 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 20 + 1 = 3 * 7 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 7),
        legendreCharOddPrime_natCast_eq_neg_one 7 (by decide) (by decide) 3
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 20 + 2 = 2 * 11 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 7 (by decide) (by decide) 2 (3 : ZMod 7)
          (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 7 (by decide) (by decide) 11 (2 : ZMod 7)
          (by decide) (by decide)]
      norm_num
    · rw [show 20 + 3 = 23 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 7 (by decide) (by decide) 23 (3 : ZMod 7)
          (by decide) (by decide)]
  have h7_2 : HasPlusOneRun (@hudsonOddPrimeFun 7 2 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨6, fun j hj ↦ ?_⟩
    have hcm := (hmem 7 2 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 6 + 1 = 7 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 7)]
      norm_num
    · rw [show 6 + 2 = 2 * (2 * 2) by norm_num, hcm.map_mul, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 7 (by decide) (by decide) 2 (3 : ZMod 7)
          (by decide) (by decide)]
      norm_num
    · rw [show 6 + 3 = 3 * 3 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 7 (by decide) (by decide) 3
          (by decide) (by decide) (by decide)]
      norm_num
  have h11_run : ∀ i : ℕ, HasPlusOneRun (@hudsonOddPrimeFun 11 i ⟨by decide⟩ (by decide)) 3 := by
    intro i
    refine ⟨2, fun j hj ↦ ?_⟩
    have hcm := (hmem 11 i ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 2 + 1 = 3 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 11 (by decide) (by decide) 3 (5 : ZMod 11)
          (by decide) (by decide)]
    · rw [show 2 + 2 = 2 * 2 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 11 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 2 + 3 = 5 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 11 (by decide) (by decide) 5 (4 : ZMod 11)
          (by decide) (by decide)]
  have h13_1 : HasPlusOneRun (@hudsonOddPrimeFun 13 1 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨24, fun j hj ↦ ?_⟩
    have hcm := (hmem 13 1 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 24 + 1 = 5 * 5 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 13 (by decide) (by decide) 5
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 24 + 2 = 2 * 13 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 13),
        legendreCharOddPrime_natCast_eq_neg_one 13 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 24 + 3 = 3 * (3 * 3) by norm_num, hcm.map_mul, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 13 (by decide) (by decide) 3 (4 : ZMod 13)
          (by decide) (by decide)]
      norm_num
  have h13_2 : HasPlusOneRun (@hudsonOddPrimeFun 13 2 ⟨by decide⟩ (by decide)) 3 := by
    refine ⟨11, fun j hj ↦ ?_⟩
    have hcm := (hmem 13 2 ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 11 + 1 = 2 * (2 * 3) by norm_num, hcm.map_mul, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 13 (by decide) (by decide) 2
          (by decide) (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 13 (by decide) (by decide) 3 (4 : ZMod 13)
          (by decide) (by decide)]
      norm_num
    · rw [show 11 + 2 = 13 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 13)]
      norm_num
    · rw [show 11 + 3 = 2 * 7 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 13 (by decide) (by decide) 2
          (by decide) (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 13 (by decide) (by decide) 7
          (by decide) (by decide) (by decide)]
      norm_num
  have h53_run : ∀ i : ℕ, HasPlusOneRun (@hudsonOddPrimeFun 53 i ⟨by decide⟩ (by decide)) 3 := by
    intro i
    refine ⟨14, fun j hj ↦ ?_⟩
    have hcm := (hmem 53 i ⟨by decide⟩ (by decide)).1
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 14 + 1 = 3 * 5 by norm_num, hcm.map_mul, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 53 (by decide) (by decide) 3
          (by decide) (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 53 (by decide) (by decide) 5
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 14 + 2 = (2 * 2) * (2 * 2) by norm_num, hcm.map_mul, hcm.map_mul,
        hudsonOddPrimeFun, modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_neg_one 53 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)]
      norm_num
    · rw [show 14 + 3 = 17 by norm_num, hudsonOddPrimeFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide),
        legendreCharOddPrime_natCast_eq_one 53 (by decide) (by decide) 17 (21 : ZMod 53)
          (by decide) (by decide)]
  exact ⟨⟨hmem _ _ _ _, by norm_num, h5_1, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h5_2, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h7_1, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h7_2, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h11_run 1, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h11_run 2, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h13_1, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h13_2, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h53_run 1, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩,
    ⟨hmem _ _ _ _, by norm_num, h53_run 2, hno4 _ _ _ _ (by decide) (by decide) (by decide)⟩⟩

/-- `hudsonFourFun 1` ($f_{(4, 1)}$) is a length-$3$ function ($f_{(4, 1)}(4) = f_{(4, 1)}(5) =
f_{(4, 1)}(6) = +1$). -/
theorem isLengthFunction_hudsonFourFun_one : IsLengthFunction (hudsonFourFun 1) 3 := by
  have hmem : IsPmOneCompletelyMultiplicative (hudsonFourFun 1) :=
    isPmOneCompletelyMultiplicative_modifiedCharacter
      isQuadratic_charFour fun _ _ _ ↦ Or.inr (by norm_num)
  have hno4 : ¬ HasPlusOneRun (hudsonFourFun 1) 4 := by
    rintro ⟨n, hn⟩
    have h4 : ∃ j ∈ Finset.Icc 1 4, (n + j) % 4 = 3 ∨ (n + j) % 8 = 2 := by
      have : ((n + 1) % 4 = 3 ∨ (n + 1) % 8 = 2) ∨ ((n + 2) % 4 = 3 ∨ (n + 2) % 8 = 2) ∨
          ((n + 3) % 4 = 3 ∨ (n + 3) % 8 = 2) ∨ ((n + 4) % 4 = 3 ∨ (n + 4) % 8 = 2) := by
        omega
      rcases this with h | h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
    obtain ⟨j, hj, hmod⟩ := h4
    set m := n + j
    have hm_pos : 1 ≤ m := by have := (Finset.mem_Icc.mp hj).1; omega
    have hval := hn j hj
    change hudsonFourFun 1 m = 1 at hval
    rcases hmod with hm4 | hm8
    · have hcop : m.Coprime 4 := Nat.coprime_of_dvd fun p hp hpm hp4 ↦ by
        have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4))
        subst hp_eq; omega
      have hcast : (m : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
        rw [← ZMod.natCast_mod m 4, hm4]
      rw [hudsonFourFun, modifiedCharacter_eq_of_coprime _ _ (Nat.ne_of_gt hm_pos) hcop,
        hcast] at hval
      dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hval
      norm_num at hval
    · have hm_even : 2 ∣ m := by omega
      have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' hm_even).symm
      have hhalf_mod : (m / 2) % 4 = 1 := by omega
      have hcop : (m / 2).Coprime 4 := Nat.coprime_of_dvd fun p hp hpm hp4 ↦ by
        have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4))
        subst hp_eq; omega
      have hcast : ((m / 2 : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
        rw [← ZMod.natCast_mod (m / 2) 4, hhalf_mod]
      rw [hm_eq, hmem.1.map_mul, hudsonFourFun,
        modifiedCharacter_prime_of_dvd _ _ (by decide) (by decide),
        modifiedCharacter_eq_of_coprime _ _ (by omega) hcop, hcast] at hval
      dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hval
      norm_num at hval
  refine ⟨hmem, by norm_num, ?_, hno4⟩
  refine ⟨3, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  interval_cases j
  · rw [show 3 + 1 = 2 * 2 by norm_num, hmem.1.map_mul, hudsonFourFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (by decide)]
    norm_num
  · rw [show 3 + 2 = 5 by norm_num, hudsonFourFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
    dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; norm_num
  · rw [show 3 + 3 = 2 * 3 by norm_num, hmem.1.map_mul, hudsonFourFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (by decide),
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
    dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; norm_num

/-- `hudsonFourFun 2` ($f_{(4, 2)}$) is a length-$3$ function ($f_{(4, 2)}(8) = f_{(4, 2)}(9) =
f_{(4, 2)}(10) = +1$). -/
theorem isLengthFunction_hudsonFourFun_two : IsLengthFunction (hudsonFourFun 2) 3 := by
  have hmem : IsPmOneCompletelyMultiplicative (hudsonFourFun 2) :=
    isPmOneCompletelyMultiplicative_modifiedCharacter
      isQuadratic_charFour fun _ _ _ ↦ Or.inl (by norm_num)
  have hno4 : ¬ HasPlusOneRun (hudsonFourFun 2) 4 := by
    refine not_hasPlusOneRun_four_of_residue_witness charFour _ fun r hr ↦ ?_
    have h4 : ∃ j : ℕ, j < 4 ∧ Nat.Coprime (r + j) 4 ∧ ZMod.χ₄ ((r + j : ℕ) : ZMod 4) = -1 := by
      revert r; decide
    obtain ⟨j, hj, hcop, hχ⟩ := h4
    refine ⟨j, hj, hcop, ?_⟩
    dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact_mod_cast hχ
  refine ⟨hmem, by norm_num, ?_, hno4⟩
  refine ⟨7, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  interval_cases j
  · rw [show 7 + 1 = 2 * (2 * 2) by norm_num, hmem.1.map_mul, hmem.1.map_mul, hudsonFourFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (by decide)]
    norm_num
  · rw [show 7 + 2 = 3 * 3 by norm_num, hmem.1.map_mul, hudsonFourFun,
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
    dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; norm_num
  · rw [show 7 + 3 = 2 * 5 by norm_num, hmem.1.map_mul, hudsonFourFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (by decide),
      modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
    dsimp only [charFour, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; norm_num

/-- `hudsonTwoFun` ($g$) is a length-$3$ function ($g(3) = g(4) = g(5) = +1$). -/
theorem isLengthFunction_hudsonTwoFun : IsLengthFunction hudsonTwoFun 3 := by
  have hquad1 : (1 : DirichletCharacter ℂ 2).IsQuadratic := by
    intro a
    fin_cases a
    · left; change (1 : DirichletCharacter ℂ 2) 0 = 0; exact MulChar.map_nonunit _ not_isUnit_zero
    · right; left; exact map_one _
  have hmem : IsPmOneCompletelyMultiplicative hudsonTwoFun :=
    isPmOneCompletelyMultiplicative_modifiedCharacter hquad1 fun _ _ _ ↦ Or.inr rfl
  refine ⟨hmem, by norm_num, ?_, ?_⟩
  · refine ⟨2, fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · rw [show 2 + 1 = 3 by norm_num, hudsonTwoFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
      rw [MulChar.one_apply (by decide)]
    · rw [show 2 + 2 = 2 * 2 by norm_num, hmem.1.map_mul, hudsonTwoFun,
        modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 2)]
      norm_num
    · rw [show 2 + 3 = 5 by norm_num, hudsonTwoFun,
        modifiedCharacter_prime_of_not_dvd _ _ (by decide) (by decide)]
      rw [MulChar.one_apply (by decide)]
  · rintro ⟨n, hn⟩
    have h4 : ∃ j ∈ Finset.Icc 1 4, (n + j) % 4 = 2 := by
      have : (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 ∨ (n + 4) % 4 = 2 := by omega
      rcases this with h | h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
    obtain ⟨j, hj, hmod4⟩ := h4
    set m := n + j
    have hm_even : 2 ∣ m := by omega
    have hm_half_odd : ¬ 2 ∣ (m / 2) := by omega
    have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' hm_even).symm
    have hcop2 : (m / 2).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hm_half_odd).symm
    have hval := hn j hj
    change hudsonTwoFun m = 1 at hval
    rw [hm_eq, hmem.1.map_mul, hudsonTwoFun,
      modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 2),
      modifiedCharacter_eq_of_coprime _ _ (by omega) hcop2] at hval
    have hunit : IsUnit ((m / 2 : ℕ) : ZMod 2) := (ZMod.isUnit_iff_coprime (m / 2) 2).mpr hcop2
    rw [MulChar.one_apply hunit] at hval
    norm_num at hval

/-- The length-$3$ classification theorem of Klurman–Mangerel–Teräväinen
(*Forum Math. Pi* **13** (2025), Theorem 2.4; formerly Hudson's conjecture), stated as a
`Prop` hypothesis for `theorem_1_1` so that every theorem in this formalization depends solely on
standard Lean axioms. -/
def HudsonClassification : Prop :=
  ∀ (f : ArithmeticFunction ℂ),
    f.IsCompletelyMultiplicative →
    (∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1) →
    (∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1) →
    (¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) →
    (∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : ℂ)) ∨
    (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ p : ℂ)) ∨
    (∀ p : ℕ, p.Prime → f p = if p = 2 then (-1 : ℂ) else 1)

/-- **Theorem 1.1** (`main.tex` lines 129–149; Klurman–Mangerel–Teräväinen, *Forum Math. Pi* 13
(2025), Theorem 2.4, formerly Hudson's conjecture): assuming `HudsonClassification`, every
length-$3$ function in $\mathcal{M}'$ is one of the thirteen functions `hudsonOddPrimeFun q i`
($q \in \{5, 7, 11, 13, 53\}$, $i \in \{1, 2\}$), `hudsonFourFun i` ($i \in \{1, 2\}$), or
`hudsonTwoFun`. -/
theorem theorem_1_1 (hKMT : HudsonClassification)
    (f : ArithmeticFunction ℂ) (hf : IsLengthFunction f 3) :
    (∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ (hq : Fact q.Prime) (hq2 : q ≠ 2),
      ∃ i ∈ ({1, 2} : Finset ℕ), f = @hudsonOddPrimeFun q i hq hq2) ∨
    (∃ i ∈ ({1, 2} : Finset ℕ), f = hudsonFourFun i) ∨
    f = hudsonTwoFun := by
  obtain ⟨hf_mem, _, hrun3, hno4⟩ := hf
  rcases hKMT f hf_mem.1 hf_mem.2 hrun3 hno4 with
    ⟨q, hq_mem, ε, hε, hval⟩ | ⟨ε, hε, hval⟩ | hval
  · left
    have hq_facts : q.Prime ∧ q ≠ 2 := by fin_cases hq_mem <;> decide
    let hq : Fact q.Prime := ⟨hq_facts.1⟩
    have : NeZero q := ⟨hq_facts.1.ne_zero⟩
    obtain ⟨i, hi_mem, hpow_i⟩ : ∃ i ∈ ({1, 2} : Finset ℕ), (-1 : ℂ) ^ i = ε := by
      rcases hε with rfl | rfl
      · exact ⟨2, by decide, by norm_num⟩
      · exact ⟨1, by decide, by norm_num⟩
    refine ⟨q, hq_mem, hq, hq_facts.2, i, hi_mem, ?_⟩
    have hg_mem : IsPmOneCompletelyMultiplicative (@hudsonOddPrimeFun q i hq hq_facts.2) :=
      isPmOneCompletelyMultiplicative_modifiedCharacter
        (@isQuadratic_legendreCharOddPrime q hq hq_facts.2) fun _ _ _ ↦ by rw [hpow_i]; exact hε
    refine (hf_mem.ext_iff_prime hg_mem).mpr fun p hp ↦ ?_
    rw [hval p hp]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, hudsonOddPrimeFun, modifiedCharacter_prime_of_dvd _ _ hp (dvd_refl p),
        hpow_i]
    · have hndvd : ¬ p ∣ q := fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq_facts.1).mp hdvd)
      rw [ite_eq_right hpq, hudsonOddPrimeFun, modifiedCharacter_prime_of_not_dvd _ _ hp hndvd]
      dsimp only [legendreCharOddPrime, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have hjac : jacobiSym (((p : ZMod q).val : ℤ)) q = jacobiSym (p : ℤ) q := by
        have hmod_eq : (((p : ZMod q).val : ℕ) : ℤ) = (p : ℤ) % (q : ℤ) := by
          rw [ZMod.val_natCast]; omega
        rw [hmod_eq, ← jacobiSym.mod_left (p : ℤ) q]
      rw [hjac]
  · right; left
    obtain ⟨i, hi_mem, hpow_i⟩ : ∃ i ∈ ({1, 2} : Finset ℕ), (-1 : ℂ) ^ i = ε := by
      rcases hε with rfl | rfl
      · exact ⟨2, by decide, by norm_num⟩
      · exact ⟨1, by decide, by norm_num⟩
    refine ⟨i, hi_mem, ?_⟩
    have hg_mem : IsPmOneCompletelyMultiplicative (hudsonFourFun i) :=
      isPmOneCompletelyMultiplicative_modifiedCharacter
        isQuadratic_charFour fun _ _ _ ↦ by rw [hpow_i]; exact hε
    refine (hf_mem.ext_iff_prime hg_mem).mpr fun p hp ↦ ?_
    rw [hval p hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl, hudsonFourFun,
        modifiedCharacter_prime_of_dvd _ _ Nat.prime_two (by decide), hpow_i]
    · have hndvd4 : ¬ p ∣ 4 := fun hdvd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvd)))
      rw [ite_eq_right hp2, hudsonFourFun, modifiedCharacter_prime_of_not_dvd _ _ hp hndvd4]
      rfl
  · right; right
    refine (hf_mem.ext_iff_prime isLengthFunction_hudsonTwoFun.1).mpr fun p hp ↦ ?_
    rw [hval p hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl, hudsonTwoFun,
        modifiedCharacter_prime_of_dvd _ _ Nat.prime_two (dvd_refl 2)]
    · have hndvd2 : ¬ p ∣ 2 := fun hdvd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have hcop2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr hndvd2
      rw [ite_eq_right hp2, hudsonTwoFun, modifiedCharacter_prime_of_not_dvd _ _ hp hndvd2,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p 2).mpr hcop2)]

end HudsonLengthThree

/-! ### Section 3: Infinitely many length-$4$ functions -/

section LengthFourInfinitude

/-- The modified character `hudsonOddPrimeFun 5 2` ($\tilde{\chi}_5$ with $\tilde{\chi}_5(5) = +1$)
flipped at a single prime `q`: $f_q(p) = (p/5)$ for $p \nmid 5q$, $f_q(q) = -(q/5)$, and
$f_q(5) = +1$. -/
noncomputable def lengthFourFamilyFun (q : ℕ) : ArithmeticFunction ℂ :=
  (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)).pmul (primeFlip ({q} : Set ℕ))

/-- Definitional expansion of `lengthFourFamilyFun`. -/
theorem lengthFourFamilyFun_def (q : ℕ) :
    lengthFourFamilyFun q =
      (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)).pmul (primeFlip ({q} : Set ℕ)) :=
  rfl

private lemma mod5_sq_four : (2 : ZMod 5) ^ 2 = ((4 : ℕ) : ZMod 5) := by decide

private lemma mod5_sq_one : (1 : ZMod 5) ^ 2 = ((1 : ℕ) : ZMod 5) := by decide

/-- For every prime `q ≡ 2 [MOD 5]` with `4 < q`, `lengthFourFamilyFun q` is a length-$4$
function. -/
theorem isLengthFunction_lengthFourFamilyFun {q : ℕ} (hq : q.Prime) (hq5 : q ≡ 2 [MOD 5])
    (hq4 : 4 < q) : IsLengthFunction (lengthFourFamilyFun q) 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let base := @hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)
  have hbase_mem : IsPmOneCompletelyMultiplicative base :=
    isPmOneCompletelyMultiplicative_modifiedCharacter
      (isQuadratic_legendreCharOddPrime 5 (by decide)) fun _ _ _ ↦ Or.inl (by norm_num)
  have hmem : IsPmOneCompletelyMultiplicative (lengthFourFamilyFun q) :=
    hbase_mem.pmul (isPmOneCompletelyMultiplicative_primeFlip {q})
  have hcop5 : q.Coprime 5 := Nat.coprime_of_dvd fun p hp hpq hp5 ↦ by
    have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
    subst hp_eq
    change q % 5 = 2 % 5 at hq5
    omega
  have hbase_q : base q = -1 := by
    dsimp only [base, hudsonOddPrimeFun]
    rw [modifiedCharacter_eq_of_coprime _ _ hq.ne_zero hcop5]
    have hq_cast : (q : ZMod 5) = ((2 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff q 2 5).mpr hq5
    rw [hq_cast]
    exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
      (by decide) (by decide) (by decide)
  refine ⟨hmem, by norm_num, ?_, ?_⟩
  · -- Existence of a $+1$ run of length $4$ via Chinese Remainder Theorem on `{4, 5, 6, 7}`:
    -- `n' ≡ 3 [MOD 25]` and `n' + 4 ≡ q [MOD q^2]`.
    have hcop_25_q2 : Nat.Coprime 25 (q ^ 2) := by
      have hc : q.Coprime 25 := by
        rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
        exact hcop5.pow_right 2
      exact hc.symm.pow_right 2
    let target_q : ℕ := q - 4
    obtain ⟨n₀, hn25, hnq⟩ := Nat.chineseRemainder hcop_25_q2 3 target_q
    let n' := n₀ + 25 * q ^ 2
    have hn'25 : n' ≡ 3 [MOD 25] := by
      rw [Nat.ModEq] at hn25 ⊢
      simpa [n', Nat.add_mul_mod_self_left] using hn25
    have hn'q : n' + 4 ≡ q [MOD q ^ 2] := by
      have h_tq : target_q + 4 = q := by dsimp only [target_q]; omega
      rw [Nat.ModEq] at hnq ⊢
      rw [Nat.add_mod, show n' % (q ^ 2) = target_q % (q ^ 2) by
        simpa [n', Nat.add_mul_mod_self_left] using hnq, ← Nat.add_mod, h_tq]
    have hq_dvd_4 : q ∣ (n' + 4) := by
      have h1 : (n' + 4) % q ^ 2 = q := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by nlinarith : q < q ^ 2)] at hn'q
        exact hn'q
      have h2 : (n' + 4) % (q * q) % q = q % q := by rw [← sq, h1]
      rw [Nat.mod_mul_left_mod, Nat.mod_self] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    have hnot_q_123 : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ¬ q ∣ (n' + j) := by
      intro j hj hdvd
      have hsub : q ∣ (n' + 4) - (n' + j) := Nat.dvd_sub hq_dvd_4 hdvd
      revert hsub
      fin_cases hj <;> intro hsub <;> norm_num at hsub
      · exact absurd (Nat.le_of_dvd (by decide) hsub) (by omega)
      · exact absurd (Nat.le_of_dvd (by decide) hsub) (by omega)
      · omega
    refine ⟨n', fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j
    · -- `n' + 1 ≡ 4 [MOD 5]` and `q ∤ (n' + 1)`
      have hcop1 : (n' + 1).Coprime 5 := Nat.coprime_of_dvd fun p hp hpm hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq
        replace hpm : (n' + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hpm
        change n' % 25 = 3 % 25 at hn'25
        omega
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
        modifiedCharacter_eq_of_coprime _ _ (by omega) hcop1,
        primeFlip_eq_one_of_forall_not_dvd (by omega) fun p hpS _ ↦ by
          rw [Set.mem_singleton_iff] at hpS; subst hpS; exact hnot_q_123 1 (by decide),
        mul_one]
      have hcast1 : ((n' + 1 : ℕ) : ZMod 5) = ((4 : ℕ) : ZMod 5) := by
        rw [← ZMod.natCast_mod _ 5, show (n' + 1) % 5 = 4 by
          change n' % 25 = 3 % 25 at hn'25; omega]
      rw [hcast1]
      exact legendreCharOddPrime_natCast_eq_one 5 (by decide) (by decide) 4 (2 : ZMod 5)
        mod5_sq_four (by decide)
    · -- `n' + 2 = 5 * u` with `u ≡ 1 [MOD 5]` and `q ∤ (n' + 2)`
      have h5_dvd : 5 ∣ (n' + 2) := by
        apply Nat.dvd_of_mod_eq_zero; change n' % 25 = 3 % 25 at hn'25; omega
      set u := (n' + 2) / 5
      have hu_eq : n' + 2 = 5 * u := (Nat.mul_div_cancel' h5_dvd).symm
      have hu_mod5 : u % 5 = 1 := by change n' % 25 = 3 % 25 at hn'25; omega
      have hcop_u : u.Coprime 5 := Nat.coprime_of_dvd fun p hp hpm hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq; omega
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply,
        primeFlip_eq_one_of_forall_not_dvd (by omega) fun p hpS _ ↦ by
          rw [Set.mem_singleton_iff] at hpS; subst hpS; exact hnot_q_123 2 (by decide),
        mul_one, hu_eq, hbase_mem.1.map_mul]
      dsimp only [base, hudsonOddPrimeFun]
      rw [modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 5),
        modifiedCharacter_eq_of_coprime _ _ (by omega) hcop_u]
      have hcast_u : (u : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
        rw [← ZMod.natCast_mod u 5, hu_mod5]
      rw [hcast_u,
        legendreCharOddPrime_natCast_eq_one 5 (by decide) (by decide) 1 (1 : ZMod 5)
          mod5_sq_one (by decide)]
      norm_num
    · -- `n' + 3 ≡ 1 [MOD 5]` and `q ∤ (n' + 3)`
      have hcop3 : (n' + 3).Coprime 5 := Nat.coprime_of_dvd fun p hp hpm hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq
        replace hpm : (n' + 3) % 5 = 0 := Nat.mod_eq_zero_of_dvd hpm
        change n' % 25 = 3 % 25 at hn'25
        omega
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hudsonOddPrimeFun,
        modifiedCharacter_eq_of_coprime _ _ (by omega) hcop3,
        primeFlip_eq_one_of_forall_not_dvd (by omega) fun p hpS _ ↦ by
          rw [Set.mem_singleton_iff] at hpS; subst hpS; exact hnot_q_123 3 (by decide),
        mul_one]
      have hcast3 : ((n' + 3 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
        rw [← ZMod.natCast_mod _ 5, show (n' + 3) % 5 = 1 by
          change n' % 25 = 3 % 25 at hn'25; omega]
      rw [hcast3]
      exact legendreCharOddPrime_natCast_eq_one 5 (by decide) (by decide) 1 (1 : ZMod 5)
        mod5_sq_one (by decide)
    · -- `n' + 4 ≡ 2 [MOD 5]` (so `base (n' + 4) = -1`) and `v_q(n' + 4) = 1`
      have hcop4 : (n' + 4).Coprime 5 := Nat.coprime_of_dvd fun p hp hpm hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq
        replace hpm : (n' + 4) % 5 = 0 := Nat.mod_eq_zero_of_dvd hpm
        change n' % 25 = 3 % 25 at hn'25
        omega
      have hbase4 : base (n' + 4) = -1 := by
        dsimp only [base, hudsonOddPrimeFun]
        rw [modifiedCharacter_eq_of_coprime _ _ (by omega) hcop4]
        have hcast4 : ((n' + 4 : ℕ) : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
          rw [← ZMod.natCast_mod _ 5, show (n' + 4) % 5 = 2 by
            change n' % 25 = 3 % 25 at hn'25; omega]
        rw [hcast4]
        exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)
      have hnot_q2 : ¬ q ^ 2 ∣ (n' + 4) := by
        intro hq2_dvd
        have hmod0 : (n' + 4) % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hq2_dvd
        rw [Nat.ModEq, hmod0, Nat.mod_eq_of_lt (by nlinarith : q < q ^ 2)] at hn'q
        omega
      have hfac_q : (n' + 4).factorization q = 1 := by
        have hge1 : 1 ≤ (n' + 4).factorization q := hq.factorization_pos_of_dvd (by omega) hq_dvd_4
        have hlt2 : (n' + 4).factorization q < 2 := by
          by_contra hge
          push Not at hge
          exact hnot_q2 ((hq.pow_dvd_iff_le_factorization (by omega)).mpr hge)
        omega
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hbase4, ← Finset.coe_singleton q,
        primeFlip_eq_neg_one_pow_sum_factorization
          (by intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hq)
          (by omega),
        Finset.sum_singleton, hfac_q]
      norm_num
  · -- No $+1$ run of length $5$: among 5 consecutive integers, one is `≡ 2 [MOD 5]` and one is
    -- `≡ 3 [MOD 5]`; both have `base = -1`, so `q` would divide both, impossible for `4 < q`.
    rintro ⟨n, hn⟩
    have hex2 : ∃ j₂ ∈ Finset.Icc 1 5, (n + j₂) % 5 = 2 := by
      have : (n + 1) % 5 = 2 ∨ (n + 2) % 5 = 2 ∨ (n + 3) % 5 = 2 ∨ (n + 4) % 5 = 2 ∨
          (n + 5) % 5 = 2 := by omega
      rcases this with h | h | h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
      · exact ⟨5, by decide, h⟩
    have hex3 : ∃ j₃ ∈ Finset.Icc 1 5, (n + j₃) % 5 = 3 := by
      have : (n + 1) % 5 = 3 ∨ (n + 2) % 5 = 3 ∨ (n + 3) % 5 = 3 ∨ (n + 4) % 5 = 3 ∨
          (n + 5) % 5 = 3 := by omega
      rcases this with h | h | h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
      · exact ⟨5, by decide, h⟩
    obtain ⟨j₂, hj₂, hm₂⟩ := hex2
    obtain ⟨j₃, hj₃, hm₃⟩ := hex3
    have hq_dvd : ∀ m : ℕ, 1 ≤ m → (m % 5 = 2 ∨ m % 5 = 3) → lengthFourFamilyFun q m = 1 →
        q ∣ m := by
      intro m hm hm23 hval
      have hcopm5 : m.Coprime 5 := Nat.coprime_of_dvd fun p hp hpm hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq; omega
      have hbase_m : base m = -1 := by
        dsimp only [base, hudsonOddPrimeFun]
        rw [modifiedCharacter_eq_of_coprime _ _ (Nat.ne_of_gt hm) hcopm5]
        rcases hm23 with hm2 | hm3
        · have hcast : (m : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
            rw [← ZMod.natCast_mod m 5, hm2]
          rw [hcast]
          exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
            (by decide) (by decide) (by decide)
        · have hcast : (m : ZMod 5) = ((3 : ℕ) : ZMod 5) := by
            rw [← ZMod.natCast_mod m 5, hm3]
          rw [hcast]
          exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 3
            (by decide) (by decide) (by decide)
      by_contra hnot_q
      have hflip1 : primeFlip ({q} : Set ℕ) m = 1 :=
        primeFlip_eq_one_of_forall_not_dvd hm fun p hpS _ ↦ by
          rw [Set.mem_singleton_iff] at hpS; subst hpS; exact hnot_q
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hbase_m, hflip1] at hval
      norm_num at hval
    have hdvd₂ : q ∣ (n + j₂) := hq_dvd (n + j₂) (by omega) (Or.inl hm₂) (hn j₂ hj₂)
    have hdvd₃ : q ∣ (n + j₃) := hq_dvd (n + j₃) (by omega) (Or.inr hm₃) (hn j₃ hj₃)
    have hj₂_mem := Finset.mem_Icc.mp hj₂
    have hj₃_mem := Finset.mem_Icc.mp hj₃
    rcases lt_trichotomy j₂ j₃ with hlt | rfl | hgt
    · have hsub : q ∣ (n + j₃) - (n + j₂) := Nat.dvd_sub hdvd₃ hdvd₂
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
    · omega
    · have hsub : q ∣ (n + j₂) - (n + j₃) := Nat.dvd_sub hdvd₂ hdvd₃
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)

/-- There exist infinitely many primes `q ≡ 2 [MOD 5]` with `4 < q`, yielding infinitely many
distinct length-$4$ functions `lengthFourFamilyFun q`. -/
theorem infinite_lengthFourFamilyFun :
    {f : ArithmeticFunction ℂ | IsLengthFunction f 4}.Infinite := by
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod (by decide : IsUnit (2 : ZMod 5))
  have hsub : {q : ℕ | q.Prime ∧ q ≡ 2 [MOD 5] ∧ 4 < q}.Infinite := by
    refine (hinf.sdiff (Set.finite_le_nat 4)).mono ?_
    rintro q ⟨⟨hp, hm⟩, hnot_le⟩
    refine ⟨hp, ?_, Nat.lt_of_not_le hnot_le⟩
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    simpa using hm
  refine Set.Infinite.mono
    (s := lengthFourFamilyFun '' {q : ℕ | q.Prime ∧ q ≡ 2 [MOD 5] ∧ 4 < q}) ?_
    (hsub.image ?_)
  · rintro _ ⟨q, ⟨hq, hm, hgt⟩, rfl⟩
    exact isLengthFunction_lengthFourFamilyFun hq hm hgt
  · intro q₁ ⟨hq₁, _, _⟩ q₂ ⟨hq₂, _, _⟩ heq
    by_contra hne
    have hval1 : lengthFourFamilyFun q₁ q₁ = 1 := by
      have hcop : q₁.Coprime 5 := Nat.coprime_of_dvd fun p hp hpq hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq
        change q₁ % 5 = 2 % 5 at ‹q₁ ≡ 2 [MOD 5]›
        omega
      have hbase_q : (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)) q₁ = -1 := by
        dsimp only [hudsonOddPrimeFun]
        rw [modifiedCharacter_eq_of_coprime _ _ hq₁.ne_zero hcop]
        have hcast : (q₁ : ZMod 5) = ((2 : ℕ) : ZMod 5) :=
          (ZMod.natCast_eq_natCast_iff q₁ 2 5).mpr ‹q₁ ≡ 2 [MOD 5]›
        rw [hcast]
        exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hbase_q,
        primeFlip_prime _ hq₁]
      simp
    have hval2 : lengthFourFamilyFun q₂ q₁ = -1 := by
      have hcop : q₁.Coprime 5 := Nat.coprime_of_dvd fun p hp hpq hp5 ↦ by
        have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hp_eq
        change q₁ % 5 = 2 % 5 at ‹q₁ ≡ 2 [MOD 5]›
        omega
      have hbase_q : (@hudsonOddPrimeFun 5 2 ⟨by decide⟩ (by decide)) q₁ = -1 := by
        dsimp only [hudsonOddPrimeFun]
        rw [modifiedCharacter_eq_of_coprime _ _ hq₁.ne_zero hcop]
        have hcast : (q₁ : ZMod 5) = ((2 : ℕ) : ZMod 5) :=
          (ZMod.natCast_eq_natCast_iff q₁ 2 5).mpr ‹q₁ ≡ 2 [MOD 5]›
        rw [hcast]
        exact legendreCharOddPrime_natCast_eq_neg_one 5 (by decide) (by decide) 2
          (by decide) (by decide) (by decide)
      rw [lengthFourFamilyFun_def, ArithmeticFunction.pmul_apply, hbase_q,
        primeFlip_prime _ hq₁]
      simp [hne]
    rw [heq] at hval1
    rw [hval1] at hval2
    norm_num at hval2

end LengthFourInfinitude

end Papers.arxiv_2404_04981
