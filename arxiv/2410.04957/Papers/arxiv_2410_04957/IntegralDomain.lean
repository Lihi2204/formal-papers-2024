module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2410_04957.Defs

/-!
# Divisibility and Rank of Appearance of Lucas Sequences in Integral Domains

This module formalizes the integral-domain and commutative-ring divisibility theory of Lucas
sequences `LinearRecurrence.lucasU` from Section 2.1 of `arXiv:2410.04957`:

1. **Degeneracy characterization via characteristic roots**: over an integral domain `R` with
   `Q ≠ 0` and characteristic roots `a, b : AlgebraicClosure (FractionRing R)`, `lucasU P Q` is
   degenerate if and only if `a = ζ * b` for a root of unity `ζ ∈ (FractionRing R)(a)` with
   `ζ ≠ 1` when `ringChar R = 0`.
2. **Shifted index formula and divisibility sequence property**: over any commutative ring `R`,
   `lucasU P Q m =`
   `lucasU P Q (n + 1) * lucasU P Q (m - n) - Q * lucasU P Q n * lucasU P Q (m - n - 1)`
   for `n < m`, and `(lucasU P Q (m * n)) ≤ (lucasU P Q n)`.
3. **Strong divisibility sequence equivalence**: `(P) ⊔ (Q) = ⊤` holds if and only if
   `(lucasU P Q m) ⊔ (lucasU P Q n) = (lucasU P Q (Nat.gcd m n))` for all `m, n : ℕ`.
4. **Rank of appearance for ideals and prime ideals**: over any commutative ring `R`, when
   `lucasU P Q` is non-degenerate and `(P) ⊔ (Q) ⊔ a = ⊤`, either `(Q) ⊔ a = ⊤` or
   `lucasIdealRank P Q a = ⊤`; for prime ideals `p`, `(lucasU P Q (n + 1)) ⊔ (lucasU P Q n) ≰ p`
   and `(lucasU P Q n) ≤ p ↔ r ∣ n` whenever `lucasIdealRank P Q p = r`.

## Main declarations

* `Papers.«arxiv-2410.04957».isDegenerateLucas_iff_exists_rootOfUnity`,
  `Papers.«arxiv-2410.04957».isDegenerateLucas_iff_exists_charRoots_rootOfUnity`,
  `Papers.«arxiv-2410.04957».not_isDegenerateLucas_of_ne_of_forall_div_pow_ne_one`,
  `Papers.«arxiv-2410.04957».charRoots_ne_of_ringChar_ne_zero_of_not_isDegenerate`.
* `Papers.«arxiv-2410.04957».lucasU_sub_index`.
* `Papers.«arxiv-2410.04957».span_singleton_lucasU_mul_le`.
* `Papers.«arxiv-2410.04957».span_mul_sup_eq_span_sup`.
* `Papers.«arxiv-2410.04957».span_Q_sup_span_lucasU_eq_top`.
* `Papers.«arxiv-2410.04957».span_lucasU_succ_sup_eq_top`,
  `Papers.«arxiv-2410.04957».span_sup_eq_top_iff_forall_span_lucasU_sup`,
  `Papers.«arxiv-2410.04957».IsRegularLucas.span_lucasU_sup_eq_gcd`.
* `Papers.«arxiv-2410.04957».span_Q_sup_eq_top_or_lucasIdealRank_eq_top`.
* `Papers.«arxiv-2410.04957».not_span_succ_sup_span_le_of_isPrime`.
* `Papers.«arxiv-2410.04957».span_lucasU_le_iff_rank_dvd`,
  `Papers.«arxiv-2410.04957».span_lucasU_le_iff_toNat_rank_dvd`.
* Concrete witnesses on `ℤ`, `ℤ[X]`, and `(ZMod 2)[X]`.

## Source correspondence

* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaDegenerate}`):
  `Papers.«arxiv-2410.04957».isDegenerateLucas_iff_exists_rootOfUnity`.
* `arXiv:2410.04957`, Section 2.1 (`\label{PropUm+n}`):
  `Papers.«arxiv-2410.04957».lucasU_sub_index`.
* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaDivSeq}`):
  `Papers.«arxiv-2410.04957».span_singleton_lucasU_mul_le`.
* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaIdealsGen}`):
  `Papers.«arxiv-2410.04957».span_mul_sup_eq_span_sup`.
* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaQUn=R}`):
  `Papers.«arxiv-2410.04957».span_Q_sup_span_lucasU_eq_top`.
* `arXiv:2410.04957`, Section 2.1 (`\label{PropStrongDivSeq}`):
  `Papers.«arxiv-2410.04957».span_sup_eq_top_iff_forall_span_lucasU_sup`,
  `Papers.«arxiv-2410.04957».IsRegularLucas.span_lucasU_sup_eq_gcd`.
* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaRanknmidQ}`):
  `Papers.«arxiv-2410.04957».span_Q_sup_eq_top_or_lucasIdealRank_eq_top`.
* `arXiv:2410.04957`, Section 2.1 (`\label{LemmaUnUn+1ACCP}`):
  `Papers.«arxiv-2410.04957».not_span_succ_sup_span_le_of_isPrime`.
* `arXiv:2410.04957`, Section 2.1 (`\label{PropPdivUrhodivn}`):
  `Papers.«arxiv-2410.04957».span_lucasU_le_iff_rank_dvd`,
  `Papers.«arxiv-2410.04957».span_lucasU_le_iff_toNat_rank_dvd`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

/-! ### Degeneracy via characteristic roots -/

section Degeneracy

private theorem algebraMap_injective_algebraicClosure {R : Type*} [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
  have h1 : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have h2 : Function.Injective
      (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) :=
    RingHom.injective _
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R)),
    RingHom.coe_comp]
  exact h2.comp h1

private theorem natCast_eq_zero_iff_ringChar_dvd {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) :
    ((n : AlgebraicClosure (FractionRing R)) = 0) ↔ ringChar R ∣ n := by
  have hinj := algebraMap_injective_algebraicClosure (R := R)
  rw [← ringChar.spec, ← hinj.eq_iff, map_natCast, map_zero]

/-- Characterization of degenerate Lucas sequences over an integral domain `R` with `Q ≠ 0`:
`lucasU P Q` is degenerate if and only if for characteristic roots
`a, b : AlgebraicClosure (FractionRing R)` (`a + b = P`, `a * b = Q`), there exists a root of
unity `ζ ∈ (FractionRing R)(a)` such that `a = ζ * b` and `ζ ≠ 1` whenever `ringChar R = 0`. -/
theorem isDegenerateLucas_iff_exists_rootOfUnity {R : Type*} [CommRing R] [IsDomain R]
    {P Q : R} (hQ : Q ≠ 0) {a b : AlgebraicClosure (FractionRing R)}
    (hsum : a + b = algebraMap R (AlgebraicClosure (FractionRing R)) P)
    (hprod : a * b = algebraMap R (AlgebraicClosure (FractionRing R)) Q) :
    IsDegenerateLucas P Q ↔
      ∃ ζ ∈ IntermediateField.adjoin (FractionRing R)
          ({a} : Set (AlgebraicClosure (FractionRing R))),
        (∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1) ∧ a = ζ * b ∧ (ringChar R = 0 → ζ ≠ 1) := by
  let K := FractionRing R
  let Kbar := AlgebraicClosure K
  have hinj : Function.Injective (algebraMap R Kbar) := algebraMap_injective_algebraicClosure
  have hab0 : a * b ≠ 0 := by
    rw [hprod]
    intro h0
    exact hQ (hinj (by simpa using h0))
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  by_cases heq : a = b
  · constructor
    · rintro hdeg
      obtain ⟨n, hn1, hUn⟩ := (isDegenerateLucas_iff P Q).mp hdeg
      have halg : algebraMap R Kbar (lucasU P Q n) = 0 := by simp [hUn]
      rw [algebraMap_lucasU_eq_nsmul_pow_of_eq hsum hprod heq n] at halg
      have han0 : a ^ (n - 1) ≠ 0 := pow_ne_zero _ ha0
      have hn_cast : (n : Kbar) = 0 := (mul_eq_zero.mp halg).resolve_right han0
      have hdvd : ringChar R ∣ n := (natCast_eq_zero_iff_ringChar_dvd (R := R) n).mp hn_cast
      have hchar0 : ringChar R ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at hdvd
        omega
      refine ⟨1, one_mem _, ⟨1, le_rfl, one_pow 1⟩, ?_, fun h0 ↦ absurd h0 hchar0⟩
      rw [one_mul, heq]
    · rintro ⟨ζ, _, ⟨_, _, _⟩, hζab, hchar⟩
      have hζ1 : ζ = 1 := by
        have hmul : 1 * b = ζ * b := by simpa [heq] using hζab
        exact (mul_right_cancel₀ hb0 hmul).symm
      have hchar_ne : ringChar R ≠ 0 := by
        intro h0
        exact hchar h0 hζ1
      have hprime : (ringChar R).Prime :=
        (CharP.char_is_prime_or_zero R (ringChar R)).resolve_right hchar_ne
      have hp1 : 1 ≤ ringChar R := hprime.one_lt.le
      have hp_cast : ((ringChar R : ℕ) : Kbar) = 0 :=
        (natCast_eq_zero_iff_ringChar_dvd (R := R) (ringChar R)).mpr dvd_rfl
      have hU_alg : algebraMap R Kbar (lucasU P Q (ringChar R)) = 0 := by
        rw [algebraMap_lucasU_eq_nsmul_pow_of_eq hsum hprod heq (ringChar R), hp_cast, zero_mul]
      have hU : lucasU P Q (ringChar R) = 0 := hinj (by simpa using hU_alg)
      exact isDegenerateLucas_of_eq_zero hp1 hU
  · constructor
    · intro hdeg
      obtain ⟨n, hn1, hUn⟩ := (isDegenerateLucas_iff P Q).mp hdeg
      have halg : algebraMap R Kbar (lucasU P Q n) = 0 := by simp [hUn]
      rw [algebraMap_lucasU_eq_div_of_ne hsum hprod heq n] at halg
      have hsub : a - b ≠ 0 := sub_ne_zero.mpr heq
      have hpow_sub : a ^ n - b ^ n = 0 := (div_eq_zero_iff.mp halg).resolve_right hsub
      have hpow_eq : a ^ n = b ^ n := sub_eq_zero.mp hpow_sub
      have ha_mem : a ∈ IntermediateField.adjoin K ({a} : Set Kbar) :=
        IntermediateField.subset_adjoin K ({a} : Set Kbar) (Set.mem_singleton a)
      have hP_mem : algebraMap R Kbar P ∈ IntermediateField.adjoin K ({a} : Set Kbar) := by
        rw [IsScalarTower.algebraMap_eq R K Kbar]
        exact IntermediateField.algebraMap_mem _ (algebraMap R K P)
      have hb_mem : b ∈ IntermediateField.adjoin K ({a} : Set Kbar) := by
        have hb_eq : b = algebraMap R Kbar P - a := eq_sub_of_add_eq' hsum
        rw [hb_eq]
        exact sub_mem hP_mem ha_mem
      refine ⟨a / b, div_mem ha_mem hb_mem, ⟨n, hn1, ?_⟩, ?_, fun _ h1 ↦ ?_⟩
      · rw [div_pow, hpow_eq, div_self (pow_ne_zero n hb0)]
      · rw [div_mul_cancel₀ _ hb0]
      · exact heq (div_eq_one_iff_eq hb0 |>.mp h1)
    · rintro ⟨ζ, _, ⟨k, hk1, hζk⟩, hζab, _⟩
      have hpow_eq : a ^ k = b ^ k := by
        calc
          a ^ k = (ζ * b) ^ k := by rw [hζab]
          _ = ζ ^ k * b ^ k := mul_pow ζ b k
          _ = 1 * b ^ k := by rw [hζk]
          _ = b ^ k := one_mul _
      have hU_alg : algebraMap R Kbar (lucasU P Q k) = 0 := by
        rw [algebraMap_lucasU_eq_div_of_ne hsum hprod heq k, hpow_eq, sub_self, zero_div]
      have hU : lucasU P Q k = 0 := hinj (by simpa using hU_alg)
      exact isDegenerateLucas_of_eq_zero hk1 hU

/-- Existence-bundled characterization of degenerate Lucas sequences over an integral domain `R`
with `Q ≠ 0`: `lucasU P Q` is degenerate if and only if there exist characteristic roots
`a, b : AlgebraicClosure (FractionRing R)` (`a + b = P`, `a * b = Q`) and a root of unity
`ζ ∈ (FractionRing R)(a)` such that `a = ζ * b` and `ζ ≠ 1` whenever `ringChar R = 0`. -/
theorem isDegenerateLucas_iff_exists_charRoots_rootOfUnity {R : Type*} [CommRing R] [IsDomain R]
    {P Q : R} (hQ : Q ≠ 0) :
    IsDegenerateLucas P Q ↔
      ∃ a b : AlgebraicClosure (FractionRing R),
        a + b = algebraMap R (AlgebraicClosure (FractionRing R)) P ∧
        a * b = algebraMap R (AlgebraicClosure (FractionRing R)) Q ∧
        ∃ ζ ∈ IntermediateField.adjoin (FractionRing R)
            ({a} : Set (AlgebraicClosure (FractionRing R))),
          (∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1) ∧ a = ζ * b ∧ (ringChar R = 0 → ζ ≠ 1) := by
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas P Q
  refine ⟨fun hdeg ↦ ⟨a, b, hsum, hprod,
      (isDegenerateLucas_iff_exists_rootOfUnity hQ hsum hprod).mp hdeg⟩, ?_⟩
  rintro ⟨a', b', hsum', hprod', hζ⟩
  exact (isDegenerateLucas_iff_exists_rootOfUnity hQ hsum' hprod').mpr hζ

/-- Convenience criterion for non-degeneracy: if `a, b : AlgebraicClosure (FractionRing R)` are
distinct characteristic roots of `(P, Q)` such that `(a / b) ^ k ≠ 1` for every `k ≥ 1`, then
`lucasU P Q` is non-degenerate (without needing `Q ≠ 0` or checking characteristic `0`). -/
theorem not_isDegenerateLucas_of_ne_of_forall_div_pow_ne_one
    {R : Type*} [CommRing R] [IsDomain R] {P Q : R}
    {a b : AlgebraicClosure (FractionRing R)}
    (hsum : a + b = algebraMap R (AlgebraicClosure (FractionRing R)) P)
    (hprod : a * b = algebraMap R (AlgebraicClosure (FractionRing R)) Q)
    (hne : a ≠ b) (hpow : ∀ k : ℕ, 1 ≤ k → (a / b) ^ k ≠ 1) :
    ¬ IsDegenerateLucas P Q := by
  intro hdeg
  obtain ⟨k, hk1, hUk⟩ := (isDegenerateLucas_iff P Q).mp hdeg
  have halg : algebraMap R (AlgebraicClosure (FractionRing R)) (lucasU P Q k) = 0 := by
    simp [hUk]
  rw [algebraMap_lucasU_eq_div_of_ne hsum hprod hne k] at halg
  have hpow_eq : a ^ k = b ^ k :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp halg).resolve_right (sub_ne_zero.mpr hne))
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by omega : k ≠ 0)] at hpow_eq
    exact hne ((eq_zero_of_pow_eq_zero hpow_eq).trans hb.symm)
  have hdiv : (a / b) ^ k = 1 := by
    rw [div_pow, hpow_eq, div_self (pow_ne_zero k hb0)]
  exact hpow k hk1 hdiv

/-- In positive characteristic (`ringChar R ≠ 0`), non-degeneracy forces any characteristic roots
`a, b : AlgebraicClosure (FractionRing R)` of `(P, Q)` to be distinct. -/
theorem charRoots_ne_of_ringChar_ne_zero_of_not_isDegenerate
    {R : Type*} [CommRing R] [IsDomain R] {P Q : R}
    (hchar : ringChar R ≠ 0) (hnd : ¬ IsDegenerateLucas P Q)
    {a b : AlgebraicClosure (FractionRing R)}
    (hsum : a + b = algebraMap R (AlgebraicClosure (FractionRing R)) P)
    (hprod : a * b = algebraMap R (AlgebraicClosure (FractionRing R)) Q) :
    a ≠ b := by
  intro heq
  have hprime : (ringChar R).Prime :=
    (CharP.char_is_prime_or_zero R (ringChar R)).resolve_right hchar
  have hp1 : 1 ≤ ringChar R := hprime.one_lt.le
  have hp_cast : ((ringChar R : ℕ) : AlgebraicClosure (FractionRing R)) = 0 :=
    (natCast_eq_zero_iff_ringChar_dvd (R := R) (ringChar R)).mpr dvd_rfl
  have hU_alg : algebraMap R (AlgebraicClosure (FractionRing R))
      (lucasU P Q (ringChar R)) = 0 := by
    rw [algebraMap_lucasU_eq_nsmul_pow_of_eq hsum hprod heq (ringChar R), hp_cast, zero_mul]
  have hU : lucasU P Q (ringChar R) = 0 :=
    algebraMap_injective_algebraicClosure (R := R) (by simpa using hU_alg)
  exact hnd (isDegenerateLucas_of_eq_zero hp1 hU)

end Degeneracy

/-! ### Divisibility properties over commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

private theorem span_sub_mul_sup_eq (a b c : R) :
    Ideal.span ({a - b * c} : Set R) ⊔ Ideal.span ({c} : Set R) =
      Ideal.span ({a} : Set R) ⊔ Ideal.span ({c} : Set R) := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_left _ b (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : (a - b * c) + b * c ∈
        Ideal.span ({a - b * c} : Set R) ⊔ Ideal.span ({c} : Set R) :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mul_mem_left _ b (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rwa [show (a - b * c) + b * c = a by ring] at hmem

private theorem span_mul_sub_sup_eq (a b c : R) :
    Ideal.span ({a * c - b} : Set R) ⊔ Ideal.span ({c} : Set R) =
      Ideal.span ({b} : Set R) ⊔ Ideal.span ({c} : Set R) := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_left _ a (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : a * c - (a * c - b) ∈
        Ideal.span ({a * c - b} : Set R) ⊔ Ideal.span ({c} : Set R) :=
      Ideal.sub_mem _
        (Ideal.mul_mem_left _ a (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    rwa [show a * c - (a * c - b) = b by ring] at hmem

/-- Shifted index identity for `lucasU` over any commutative ring `R`: for all `n < m`,
`lucasU P Q m =`
`lucasU P Q (n + 1) * lucasU P Q (m - n) - Q * lucasU P Q n * lucasU P Q (m - n - 1)`. -/
theorem lucasU_sub_index (P Q : R) {m n : ℕ} (hnm : n < m) :
    lucasU P Q m =
      lucasU P Q (n + 1) * lucasU P Q (m - n) - Q * lucasU P Q n * lucasU P Q (m - n - 1) := by
  have hm : m = n + (m - n - 1) + 1 := by omega
  have hmn : m - n - 1 + 1 = m - n := by omega
  conv_lhs => rw [hm]
  rw [lucasU_add_one P Q n (m - n - 1), hmn]

/-- `lucasU` is a divisibility sequence in ideal form: `(lucasU P Q (m * n)) ≤ (lucasU P Q n)`. -/
theorem span_singleton_lucasU_mul_le (P Q : R) (m n : ℕ) :
    Ideal.span ({lucasU P Q (m * n)} : Set R) ≤ Ideal.span ({lucasU P Q n} : Set R) := by
  rw [Ideal.span_singleton_le_span_singleton, mul_comm]
  exact lucasU_dvd_lucasU_mul P Q n m

/-- If `(y) ⊔ (z) = ⊤` in a commutative ring `R`, then `(x * y) ⊔ (z) = (x) ⊔ (z)`. -/
theorem span_mul_sup_eq_span_sup {x y z : R}
    (hyz : Ideal.span ({y} : Set R) ⊔ Ideal.span ({z} : Set R) = ⊤) :
    Ideal.span ({x * y} : Set R) ⊔ Ideal.span ({z} : Set R) =
      Ideal.span ({x} : Set R) ⊔ Ideal.span ({z} : Set R) := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · exact le_trans (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right x y)) le_sup_left
  · obtain ⟨u, v, huv⟩ := (Ideal.sup_eq_top_iff_isCoprime y z).mp hyz
    rw [Ideal.span_singleton_le_iff_mem]
    have hx : x = u * (x * y) + (x * v) * z := by
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (u * y + v * z) := by rw [huv]
        _ = u * (x * y) + (x * v) * z := by ring
    have hmem : u * (x * y) + (x * v) * z ∈
        Ideal.span ({x * y} : Set R) ⊔ Ideal.span ({z} : Set R) :=
      Ideal.add_mem _
        (Ideal.mul_mem_left _ u (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
        (Ideal.mul_mem_left _ (x * v) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rwa [← hx] at hmem

/-- If `(P) ⊔ (Q) = ⊤`, then `(Q) ⊔ (lucasU P Q n) = ⊤` for all `n ≥ 1`. -/
theorem span_Q_sup_span_lucasU_eq_top {P Q : R}
    (hPQ : Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    Ideal.span ({Q} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) = ⊤ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ m =>
      rw [lucasU_add_two, sup_comm, mul_comm Q (lucasU P Q m),
        span_sub_mul_sup_eq (P * lucasU P Q (m + 1)) (lucasU P Q m) Q,
        span_mul_sup_eq_span_sup (by rwa [sup_comm] at ih), hPQ]

/-- If `(P) ⊔ (Q) = ⊤`, then consecutive terms `lucasU P Q (n + 1)` and `lucasU P Q n` generate
the unit ideal for every `n : ℕ`. -/
theorem span_lucasU_succ_sup_eq_top {P Q : R}
    (hPQ : Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤) (n : ℕ) :
    Ideal.span ({lucasU P Q (n + 1)} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) = ⊤ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [lucasU_add_two,
      span_mul_sub_sup_eq P (Q * lucasU P Q k) (lucasU P Q (k + 1)),
      mul_comm Q (lucasU P Q k),
      span_mul_sup_eq_span_sup (span_Q_sup_span_lucasU_eq_top hPQ (by omega : 1 ≤ k + 1)),
      sup_comm, ih]

private theorem span_lucasU_sup_eq_gcd_of_sup_eq_top {P Q : R}
    (hPQ : Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤) (m n : ℕ) :
    Ideal.span ({lucasU P Q m} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) =
      Ideal.span ({lucasU P Q (Nat.gcd m n)} : Set R) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n hm ih =>
    have hrem : Ideal.span ({lucasU P Q (n % m)} : Set R) ⊔
        Ideal.span ({lucasU P Q m} : Set R) =
        Ideal.span ({lucasU P Q (Nat.gcd m n)} : Set R) := by
      rwa [Nat.gcd_rec m n]
    rw [← hrem, sup_comm (Ideal.span {lucasU P Q (n % m)})]
    set q := n / m with hq_def
    set r := n % m with hr_def
    have hdiv : m * q + r = n := by
      simpa only [← hq_def, ← hr_def] using Nat.div_add_mod n m
    cases hq : q with
    | zero =>
      have hnm : n = r := by
        rw [hq, mul_zero, zero_add] at hdiv
        exact hdiv.symm
      rw [hnm]
    | succ q' =>
      have hnq_pos : 1 ≤ m * (q' + 1) := Nat.mul_pos hm (Nat.succ_pos q')
      have hn_eq : n = r + (m * (q' + 1) - 1) + 1 := by
        rw [hq] at hdiv
        omega
      have hUn : lucasU P Q n =
          lucasU P Q (r + 1) * lucasU P Q (m * (q' + 1)) -
            Q * lucasU P Q r * lucasU P Q (m * (q' + 1) - 1) := by
        conv_lhs => rw [hn_eq]
        rw [lucasU_add_one P Q r (m * (q' + 1) - 1)]
        have hsucc : m * (q' + 1) - 1 + 1 = m * (q' + 1) := by omega
        rw [hsucc]
      have hdvd_Um : Ideal.span ({lucasU P Q (m * (q' + 1))} : Set R) ≤
          Ideal.span ({lucasU P Q m} : Set R) := by
        rw [mul_comm]
        exact span_singleton_lucasU_mul_le P Q (q' + 1) m
      have hconsec : Ideal.span ({lucasU P Q (m * (q' + 1))} : Set R) ⊔
          Ideal.span ({lucasU P Q (m * (q' + 1) - 1)} : Set R) = ⊤ := by
        have hsucc : m * (q' + 1) = (m * (q' + 1) - 1) + 1 := by omega
        conv_lhs =>
          lhs
          rw [hsucc]
        exact span_lucasU_succ_sup_eq_top hPQ (m * (q' + 1) - 1)
      have hcop_Um : Ideal.span ({lucasU P Q (m * (q' + 1) - 1)} : Set R) ⊔
          Ideal.span ({lucasU P Q m} : Set R) = ⊤ := by
        rw [← top_le_iff, ← hconsec, sup_comm]
        exact sup_le le_sup_left (le_trans hdvd_Um le_sup_right)
      have hcop_Q : Ideal.span ({Q} : Set R) ⊔ Ideal.span ({lucasU P Q m} : Set R) = ⊤ :=
        span_Q_sup_span_lucasU_eq_top hPQ hm
      have hstep1 : Ideal.span ({lucasU P Q m} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) =
          Ideal.span ({lucasU P Q m} : Set R) ⊔
            Ideal.span ({Q * lucasU P Q r * lucasU P Q (m * (q' + 1) - 1)} : Set R) := by
        rw [sup_comm, sup_comm (Ideal.span {lucasU P Q m})]
        refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
        · rw [Ideal.span_singleton_le_iff_mem, hUn]
          have hmem_m : lucasU P Q (r + 1) * lucasU P Q (m * (q' + 1)) ∈
              Ideal.span ({lucasU P Q m} : Set R) :=
            Ideal.mul_mem_left _ _ (hdvd_Um (Ideal.subset_span rfl))
          exact Ideal.sub_mem _ (Ideal.mem_sup_right hmem_m)
            (Ideal.mem_sup_left (Ideal.subset_span rfl))
        · rw [Ideal.span_singleton_le_iff_mem]
          have hprod_eq : Q * lucasU P Q r * lucasU P Q (m * (q' + 1) - 1) =
              lucasU P Q (r + 1) * lucasU P Q (m * (q' + 1)) - lucasU P Q n := by
            rw [hUn]
            ring
          rw [hprod_eq]
          have hmem_m : lucasU P Q (r + 1) * lucasU P Q (m * (q' + 1)) ∈
              Ideal.span ({lucasU P Q m} : Set R) :=
            Ideal.mul_mem_left _ _ (hdvd_Um (Ideal.subset_span rfl))
          exact Ideal.sub_mem _ (Ideal.mem_sup_right hmem_m)
            (Ideal.mem_sup_left (Ideal.subset_span rfl))
      rw [hstep1, sup_comm, span_mul_sup_eq_span_sup hcop_Um,
        mul_comm Q (lucasU P Q r), span_mul_sup_eq_span_sup hcop_Q, sup_comm]

/-- Strong divisibility sequence characterization over any commutative ring `R`:
`(P) ⊔ (Q) = ⊤` if and only if `(lucasU P Q m) ⊔ (lucasU P Q n) = (lucasU P Q (Nat.gcd m n))`
for all `m, n : ℕ`. -/
theorem span_sup_eq_top_iff_forall_span_lucasU_sup (P Q : R) :
    Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤ ↔
      ∀ m n : ℕ,
        Ideal.span ({lucasU P Q m} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) =
          Ideal.span ({lucasU P Q (Nat.gcd m n)} : Set R) := by
  refine ⟨fun hPQ ↦ span_lucasU_sup_eq_gcd_of_sup_eq_top hPQ, fun h ↦ ?_⟩
  have h23 := h 2 3
  have hU2 : lucasU P Q 2 = P := by simp [lucasU_add_two]
  have hU3 : lucasU P Q 3 = P ^ 2 - Q := by
    rw [lucasU_add_two, hU2, lucasU_one]
    ring
  have hgcd : Nat.gcd 2 3 = 1 := by decide
  rw [hgcd, lucasU_one, Ideal.span_singleton_one, hU2, hU3] at h23
  have hswap : Ideal.span ({P ^ 2 - Q} : Set R) ⊔ Ideal.span ({P} : Set R) =
      Ideal.span ({Q} : Set R) ⊔ Ideal.span ({P} : Set R) := by
    rw [show P ^ 2 - Q = P * P - Q by ring, span_mul_sub_sup_eq]
  rw [sup_comm, ← hswap, sup_comm, h23]

/-- A regular Lucas sequence is a strong divisibility sequence in ideal form:
`(lucasU P Q m) ⊔ (lucasU P Q n) = (lucasU P Q (Nat.gcd m n))` for all `m, n : ℕ`. -/
theorem IsRegularLucas.span_lucasU_sup_eq_gcd {P Q : R} (h : IsRegularLucas P Q) (m n : ℕ) :
    Ideal.span ({lucasU P Q m} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) =
      Ideal.span ({lucasU P Q (Nat.gcd m n)} : Set R) :=
  (span_sup_eq_top_iff_forall_span_lucasU_sup P Q).mp h.span_sup_eq_top m n

private theorem lucasU_sub_pow_mem_of_Q_mem {P Q : R} {m : Ideal R} (hQ : Q ∈ m) :
    ∀ k : ℕ, lucasU P Q (k + 1) - P ^ k ∈ m := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [lucasU_add_two]
  | more j ih0 ih1 =>
    have hid : lucasU P Q (j + 3) - P ^ (j + 2) =
        P * (lucasU P Q (j + 2) - P ^ (j + 1)) - Q * lucasU P Q (j + 1) := by
      rw [lucasU_add_two]
      ring
    rw [hid]
    exact m.sub_mem (m.mul_mem_left P ih1) (m.mul_mem_right _ hQ)

/-! ### Rank of appearance for ideals and prime ideals -/

/-- If `lucasU P Q` is non-degenerate, `a < ⊤` is a proper ideal of a commutative ring `R`, and
`((P) ⊔ (Q)) ⊔ a = ⊤`, then either `(Q) ⊔ a = ⊤` or `lucasIdealRank P Q a = ⊤`. -/
theorem span_Q_sup_eq_top_or_lucasIdealRank_eq_top {P Q : R}
    (hnd : ¬ IsDegenerateLucas P Q) {a : Ideal R} (ha : a < ⊤)
    (hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔ a = ⊤) :
    Ideal.span ({Q} : Set R) ⊔ a = ⊤ ∨ lucasIdealRank P Q a = ⊤ := by
  by_cases ha0 : a = ⊥
  · exact Or.inr (ha0 ▸ lucasIdealRank_bot_of_not_isDegenerate hnd)
  · by_cases hQa : Ideal.span ({Q} : Set R) ⊔ a = ⊤
    · exact Or.inl hQa
    · right
      obtain ⟨m, hm_max, hQa_le⟩ := Ideal.exists_le_maximal (Ideal.span ({Q} : Set R) ⊔ a) hQa
      have hm_prime : m.IsPrime := hm_max.isPrime
      have ha_le : a ≤ m := le_sup_right.trans hQa_le
      have hQ_mem : Q ∈ m := (Ideal.span_singleton_le_iff_mem m).mp (le_sup_left.trans hQa_le)
      have hP_not_mem : P ∉ m := by
        intro hPm
        have hP_le : Ideal.span ({P} : Set R) ≤ m :=
          (Ideal.span_singleton_le_iff_mem m).mpr hPm
        have hQ_le : Ideal.span ({Q} : Set R) ≤ m :=
          (Ideal.span_singleton_le_iff_mem m).mpr hQ_mem
        have htop_le : ⊤ ≤ m := by
          rw [← hD]
          exact sup_le (sup_le hP_le hQ_le) ha_le
        exact hm_max.ne_top (top_le_iff.mp htop_le)
      rw [lucasIdealRank_eq_top_iff_not_mem]
      intro k hk hUk_mem_a
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · rw [lucasU_one] at hUk_mem_a
        exact ha.ne (Ideal.eq_top_of_isUnit_mem a hUk_mem_a isUnit_one)
      · have hUk_mem_m : lucasU P Q k ∈ m := ha_le hUk_mem_a
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hdiff := lucasU_sub_pow_mem_of_Q_mem (P := P) hQ_mem (j + 1)
        have hpow_mem : P ^ (j + 1) ∈ m := by
          have hpow_eq : P ^ (j + 1) =
              lucasU P Q (j + 2) - (lucasU P Q (j + 2) - P ^ (j + 1)) := by ring
          rw [hpow_eq]
          exact m.sub_mem hUk_mem_m hdiff
        exact hP_not_mem (hm_prime.mem_of_pow_mem (j + 1) hpow_mem)

/-- For a non-degenerate Lucas sequence `lucasU P Q` and a prime ideal `p` satisfying
`((P) ⊔ (Q)) ⊔ p = ⊤`, no two consecutive terms `lucasU P Q (n + 1)` and `lucasU P Q n` can both
belong to `p`. -/
theorem not_span_succ_sup_span_le_of_isPrime {P Q : R}
    (hnd : ¬ IsDegenerateLucas P Q) {p : Ideal R} (hp : p.IsPrime)
    (hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔ p = ⊤) (n : ℕ) :
    ¬ (Ideal.span ({lucasU P Q (n + 1)} : Set R) ⊔ Ideal.span ({lucasU P Q n} : Set R) ≤ p) := by
  cases hrank : lucasIdealRank P Q p with
  | top =>
    intro hle
    have hle1 : Ideal.span ({lucasU P Q (n + 1)} : Set R) ≤ p := le_sup_left.trans hle
    exact (lucasIdealRank_eq_top_iff P Q p).mp hrank (n + 1) (Nat.succ_pos n) hle1
  | coe r =>
    have hQ_sup : Ideal.span ({Q} : Set R) ⊔ p = ⊤ := by
      rcases span_Q_sup_eq_top_or_lucasIdealRank_eq_top hnd hp.ne_top.lt_top hD with h | h
      · exact h
      · rw [hrank] at h
        exact absurd h (ENat.natCast_ne_top r)
    have hQ_not_mem : Q ∉ p := by
      intro hQp
      have htop_le : ⊤ ≤ p := by
        rw [← hQ_sup]
        exact sup_le ((Ideal.span_singleton_le_iff_mem p).mpr hQp) le_rfl
      exact hp.ne_top (top_le_iff.mp htop_le)
    induction n with
    | zero =>
      intro hle
      have h1 : (1 : R) ∈ p := by
        simpa [lucasU_one] using (Ideal.span_singleton_le_iff_mem p).mp (le_sup_left.trans hle)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
    | succ k ih =>
      intro hle
      have hUk2 : lucasU P Q (k + 2) ∈ p :=
        (Ideal.span_singleton_le_iff_mem p).mp (le_sup_left.trans hle)
      have hUk1 : lucasU P Q (k + 1) ∈ p :=
        (Ideal.span_singleton_le_iff_mem p).mp (le_sup_right.trans hle)
      have hQUk : Q * lucasU P Q k ∈ p := by
        have hid : Q * lucasU P Q k = P * lucasU P Q (k + 1) - lucasU P Q (k + 2) := by
          rw [lucasU_add_two]
          ring
        rw [hid]
        exact p.sub_mem (p.mul_mem_left P hUk1) hUk2
      have hUk : lucasU P Q k ∈ p := (hp.mem_or_mem hQUk).resolve_left hQ_not_mem
      exact ih (sup_le ((Ideal.span_singleton_le_iff_mem p).mpr hUk1)
        ((Ideal.span_singleton_le_iff_mem p).mpr hUk))

/-- Characterization of prime ideal divisibility by rank of appearance: if `lucasU P Q` is
non-degenerate, `p` is a prime ideal with `((P) ⊔ (Q)) ⊔ p = ⊤`, and `lucasIdealRank P Q p = r`,
then `(lucasU P Q n) ≤ p` if and only if `r ∣ n`. -/
theorem span_lucasU_le_iff_rank_dvd {P Q : R} (hnd : ¬ IsDegenerateLucas P Q)
    {p : Ideal R} (hp : p.IsPrime)
    (hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔ p = ⊤)
    {r : ℕ} (hr : lucasIdealRank P Q p = r) (n : ℕ) :
    Ideal.span ({lucasU P Q n} : Set R) ≤ p ↔ r ∣ n := by
  obtain ⟨hr1, hUr_le, hmin⟩ := lucasIdealRank_spec hr
  constructor
  · intro hn_le
    by_cases hn0 : n = 0
    · subst hn0
      exact dvd_zero r
    · have hr_le_n : r ≤ n := by
        by_contra hlt
        exact hmin n (Nat.pos_of_ne_zero hn0) (Nat.lt_of_not_ge hlt) hn_le
      set q := n / r with hq_def
      set rem := n % r with hrem_def
      have hq1 : 1 ≤ q := Nat.div_pos hr_le_n hr1
      have hqr1 : 1 ≤ q * r := Nat.mul_pos hq1 hr1
      have hrem_lt : rem < r := Nat.mod_lt n hr1
      have hn_eq : n = rem + (q * r - 1) + 1 := by
        have hdiv : q * r + rem = n := by
          rw [mul_comm]
          simpa only [← hq_def, ← hrem_def] using Nat.div_add_mod n r
        omega
      have hUn_eq : lucasU P Q n =
          lucasU P Q (rem + 1) * lucasU P Q (q * r) -
            Q * lucasU P Q rem * lucasU P Q (q * r - 1) := by
        conv_lhs => rw [hn_eq]
        rw [lucasU_add_one P Q rem (q * r - 1)]
        have hsucc : q * r - 1 + 1 = q * r := by omega
        rw [hsucc]
      have hUqr_le : Ideal.span ({lucasU P Q (q * r)} : Set R) ≤ p :=
        (span_singleton_lucasU_mul_le P Q q r).trans hUr_le
      have hprod_mem : Q * lucasU P Q rem * lucasU P Q (q * r - 1) ∈ p := by
        have hdiff : Q * lucasU P Q rem * lucasU P Q (q * r - 1) =
            lucasU P Q (rem + 1) * lucasU P Q (q * r) - lucasU P Q n := by
          rw [hUn_eq]
          ring
        rw [hdiff]
        exact p.sub_mem
          (p.mul_mem_left _ ((Ideal.span_singleton_le_iff_mem p).mp hUqr_le))
          ((Ideal.span_singleton_le_iff_mem p).mp hn_le)
      have hQ_sup : Ideal.span ({Q} : Set R) ⊔ p = ⊤ := by
        rcases span_Q_sup_eq_top_or_lucasIdealRank_eq_top hnd hp.ne_top.lt_top hD with h | h
        · exact h
        · rw [hr] at h
          exact absurd h (ENat.natCast_ne_top r)
      have hQ_not_mem : Q ∉ p := by
        intro hQp
        have htop_le : ⊤ ≤ p := by
          rw [← hQ_sup]
          exact sup_le ((Ideal.span_singleton_le_iff_mem p).mpr hQp) le_rfl
        exact hp.ne_top (top_le_iff.mp htop_le)
      have hprev_not_mem : lucasU P Q (q * r - 1) ∉ p := by
        intro hmem
        have hconsec := not_span_succ_sup_span_le_of_isPrime hnd hp hD (q * r - 1)
        have hsucc : q * r - 1 + 1 = q * r := by omega
        apply hconsec
        rw [hsucc]
        exact sup_le hUqr_le ((Ideal.span_singleton_le_iff_mem p).mpr hmem)
      have hQUrem_mem : Q * lucasU P Q rem ∈ p :=
        (hp.mem_or_mem hprod_mem).resolve_right hprev_not_mem
      have hUrem_mem : lucasU P Q rem ∈ p :=
        (hp.mem_or_mem hQUrem_mem).resolve_left hQ_not_mem
      have hrem0 : rem = 0 := by
        by_contra hrem_ne
        exact hmin rem (Nat.pos_of_ne_zero hrem_ne) hrem_lt
          ((Ideal.span_singleton_le_iff_mem p).mpr hUrem_mem)
      exact Nat.dvd_of_mod_eq_zero hrem0
  · rintro ⟨k, rfl⟩
    rw [mul_comm] at *
    exact (span_singleton_lucasU_mul_le P Q k r).trans hUr_le

/-- Finite-rank `.toNat` wrapper for `span_lucasU_le_iff_rank_dvd`. -/
theorem span_lucasU_le_iff_toNat_rank_dvd {P Q : R} (hnd : ¬ IsDegenerateLucas P Q)
    {p : Ideal R} (hp : p.IsPrime)
    (hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔ p = ⊤)
    (hr : lucasIdealRank P Q p < ⊤) (n : ℕ) :
    Ideal.span ({lucasU P Q n} : Set R) ≤ p ↔ (lucasIdealRank P Q p).toNat ∣ n :=
  span_lucasU_le_iff_rank_dvd hnd hp hD (ENat.natCast_toNat hr.ne).symm n

end CommRing

/-! ### Concrete witnesses on `ℤ`, `ℤ[X]`, and `(ZMod 2)[X]` -/

section Examples

open Polynomial

/-- Concrete rank-divisibility witness on Fibonacci `(1, -1)` over `ℤ`: `2 ∣ Nat.fib n ↔ 3 ∣ n`. -/
theorem two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  have hp : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨by rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]; norm_num, ?_⟩
    intro x y hxy
    simp only [Ideal.mem_span_singleton] at hxy ⊢
    rcases hxy with ⟨k, hk⟩
    by_contra! hnot
    obtain ⟨hx, hy⟩ := hnot
    have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    have hmod := congrArg (· % 2) hk
    rw [Int.mul_emod, hx1, hy1] at hmod
    omega
  have hD : (Ideal.span ({(1 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(-1 : ℤ)} : Set ℤ)) ⊔
      Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊤ := by
    simp
  have hiff := span_lucasU_le_iff_rank_dvd isRegularLucas_one_neg_one_int.not_isDegenerate
    hp hD lucasIdealRank_one_neg_one_int_span_two n
  rw [Ideal.span_singleton_le_span_singleton, lucasU_one_neg_one_eq_fib] at hiff
  norm_cast at hiff

/-- Non-degeneracy witness via `not_isDegenerateLucas_of_ne_of_forall_div_pow_ne_one`: the Lucas
sequence `(2, 3)` over `ℤ` is non-degenerate because `a / b` has `a / b + b / a = -2 / 3 ∉ ℤ` and
cannot be a root of unity. -/
theorem not_isDegenerateLucas_two_three_int : ¬ IsDegenerateLucas (2 : ℤ) 3 := by
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas (2 : ℤ) 3
  have hinj : Function.Injective (algebraMap ℤ (AlgebraicClosure (FractionRing ℤ))) :=
    algebraMap_injective_algebraicClosure
  have hdiff_sq : (a - b) ^ 2 = -8 := by
    calc
      (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
      _ = (algebraMap ℤ _ 2) ^ 2 - 4 * algebraMap ℤ _ 3 := by rw [hsum, hprod]
      _ = -8 := by norm_num
  have hne : a ≠ b := by
    intro heq
    rw [heq, sub_self, zero_pow two_ne_zero] at hdiff_sq
    simp at hdiff_sq
  refine not_isDegenerateLucas_of_ne_of_forall_div_pow_ne_one hsum hprod hne (fun k hk hpow ↦ ?_)
  have hab0 : a * b ≠ 0 := by
    rw [hprod]
    simp
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  have hζ_int : IsIntegral ℤ (a / b) := by
    refine ⟨X ^ k - 1, monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hpow]
  have hζ_inv : (a / b)⁻¹ = (a / b) ^ (k - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hk, hpow]
  have hinv_int : IsIntegral ℤ (b / a) := by
    rw [← inv_div a b, hζ_inv]
    exact hζ_int.pow (k - 1)
  have hsum_int : IsIntegral ℤ (a / b + b / a) := hζ_int.add hinv_int
  have h3x : (3 : AlgebraicClosure (FractionRing ℤ)) * (a / b + b / a) = -2 := by
    have hsum2 : a + b = 2 := by simpa using hsum
    have hprod3 : a * b = 3 := by simpa using hprod
    rw [div_add_div _ _ hb0 ha0, ← hprod3, mul_comm b a, mul_div_cancel₀ _ hab0]
    calc
      a * a + b * b = (a + b) ^ 2 - 2 * (a * b) := by ring
      _ = 2 ^ 2 - 2 * 3 := by rw [hsum2, hprod3]
      _ = -2 := by norm_num
  obtain ⟨p, hp_monic, hp_eval⟩ := hsum_int
  let d := p.natDegree
  have hsum_kbar :
      algebraMap ℤ (AlgebraicClosure (FractionRing ℤ))
        (∑ i ∈ Finset.range (d + 1), p.coeff i * (-2 : ℤ) ^ i * 3 ^ (d - i)) =
      algebraMap ℤ (AlgebraicClosure (FractionRing ℤ)) 0 := by
    rw [map_zero, map_sum]
    calc
      ∑ i ∈ Finset.range (d + 1),
          algebraMap ℤ (AlgebraicClosure (FractionRing ℤ))
            (p.coeff i * (-2 : ℤ) ^ i * 3 ^ (d - i))
        = ∑ i ∈ Finset.range (d + 1),
            algebraMap ℤ _ (p.coeff i) *
              ((3 : AlgebraicClosure (FractionRing ℤ)) * (a / b + b / a)) ^ i *
              (3 : AlgebraicClosure (FractionRing ℤ)) ^ (d - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [h3x]
      _ = (3 : AlgebraicClosure (FractionRing ℤ)) ^ d *
            ∑ i ∈ Finset.range (d + 1),
              algebraMap ℤ _ (p.coeff i) * (a / b + b / a) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [mul_pow]
          have hpow3 : (3 : AlgebraicClosure (FractionRing ℤ)) ^ d =
              (3 : AlgebraicClosure (FractionRing ℤ)) ^ i *
                (3 : AlgebraicClosure (FractionRing ℤ)) ^ (d - i) := by
            rw [← pow_add, Nat.add_sub_of_le hid]
          rw [hpow3]
          ring
      _ = (3 : AlgebraicClosure (FractionRing ℤ)) ^ d *
            eval₂ (algebraMap ℤ _) (a / b + b / a) p := by
          rw [eval₂_eq_sum_range]
      _ = 0 := by rw [hp_eval, mul_zero]
  have hsum_z : ∑ i ∈ Finset.range (d + 1), p.coeff i * (-2 : ℤ) ^ i * 3 ^ (d - i) = 0 :=
    hinj hsum_kbar
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    show p.coeff d = 1 from hp_monic.leadingCoeff, one_mul] at hsum_z
  have hdvd_sum : (3 : ℤ) ∣ ∑ i ∈ Finset.range d,
      p.coeff i * (-2 : ℤ) ^ i * 3 ^ (d - i) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hid : d - i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 hid) _
  have hdvd_pow : (3 : ℤ) ∣ (-2 : ℤ) ^ d := by
    have hneg : (-2 : ℤ) ^ d = - ∑ i ∈ Finset.range d,
        p.coeff i * (-2 : ℤ) ^ i * 3 ^ (d - i) := eq_neg_of_add_eq_zero_right hsum_z
    rw [hneg]
    exact hdvd_sum.neg_right
  have hz : (((-2 : ℤ) ^ d : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd_pow
  have h1 : (((-2 : ℤ) ^ d : ℤ) : ZMod 3) = 1 := by
    push_cast
    have hneg2 : (-2 : ZMod 3) = 1 := by decide
    rw [hneg2, one_pow]
  rw [h1] at hz
  exact absurd hz one_ne_zero

/-- Infinite-rank witness via `span_Q_sup_eq_top_or_lucasIdealRank_eq_top`: for `(P, Q) = (2, 3)`
over `ℤ`, `lucasIdealRank 2 3 (Ideal.span {(3 : ℤ)}) = ⊤`. -/
theorem lucasIdealRank_two_three_int_span_three :
    lucasIdealRank (2 : ℤ) 3 (Ideal.span ({(3 : ℤ)} : Set ℤ)) = ⊤ := by
  have ha : Ideal.span ({(3 : ℤ)} : Set ℤ) < ⊤ := by
    rw [lt_top_iff_ne_top, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    norm_num
  have hD : (Ideal.span ({(2 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(3 : ℤ)} : Set ℤ)) ⊔
      Ideal.span ({(3 : ℤ)} : Set ℤ) = ⊤ := by
    have hcop : Ideal.span ({(2 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(3 : ℤ)} : Set ℤ) = ⊤ :=
      (Ideal.sup_eq_top_iff_isCoprime (2 : ℤ) 3).mpr ⟨-1, 1, by norm_num⟩
    rw [hcop, top_sup_eq]
  rcases span_Q_sup_eq_top_or_lucasIdealRank_eq_top
      not_isDegenerateLucas_two_three_int ha hD with htop | hrank
  · rw [sup_idem, Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    norm_num at htop
  · exact hrank

/-- Regularity witness on `ℤ[X]`: `(X, -1)` defines a regular Lucas sequence. -/
theorem isRegularLucas_X_neg_one_int : IsRegularLucas (X : ℤ[X]) (-1) := by
  rw [isRegularLucas_iff_isCoprime, not_isDegenerateLucas_iff]
  refine ⟨fun n hn hUn ↦ ?_, isCoprime_one_right.neg_right⟩
  have hev := congrArg (eval (1 : ℤ)) hUn
  have hmap : eval (1 : ℤ) (lucasU (X : ℤ[X]) (-1) n) = lucasU (1 : ℤ) (-1) n := by
    have hm := map_lucasU (evalRingHom (1 : ℤ)) X (-1) n
    simpa only [coe_evalRingHom, eval_X, map_neg, map_one] using hm
  rw [hmap, lucasU_one_neg_one_eq_fib] at hev
  simp only [eval_zero, Nat.cast_eq_zero] at hev
  exact (Nat.fib_pos.mpr hn).ne' hev

/-- Polynomial rank-divisibility witness on `ℤ[X]`: `X ∣ lucasU X (-1) n ↔ 2 ∣ n`. -/
theorem X_dvd_lucasU_X_neg_one_iff (n : ℕ) :
    X ∣ lucasU (X : ℤ[X]) (-1) n ↔ 2 ∣ n := by
  have hp : (Ideal.span ({(X : ℤ[X])} : Set ℤ[X])).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr irreducible_X.prime
  have hD : (Ideal.span ({(X : ℤ[X])} : Set ℤ[X]) ⊔
      Ideal.span ({(-1 : ℤ[X])} : Set ℤ[X])) ⊔
      Ideal.span ({(X : ℤ[X])} : Set ℤ[X]) = ⊤ := by
    rw [isRegularLucas_X_neg_one_int.span_sup_eq_top, top_sup_eq]
  have hrank : lucasIdealRank (X : ℤ[X]) (-1)
      (Ideal.span ({(X : ℤ[X])} : Set ℤ[X])) = 2 := by
    refine (lucasIdealRank_span_singleton_eq_natCast_iff _ _ _ 2).mpr ⟨by omega, ?_, ?_⟩
    · have h2 : lucasU (X : ℤ[X]) (-1) 2 = X := by
        simp [lucasU_add_two]
      rw [h2]
    · intro k hk1 hk2 hdvd
      have hk : k = 1 := by omega
      subst hk
      rw [lucasU_one] at hdvd
      exact irreducible_X.not_isUnit (isUnit_of_dvd_one hdvd)
  have hiff := span_lucasU_le_iff_rank_dvd isRegularLucas_X_neg_one_int.not_isDegenerate
    hp hD hrank n
  rwa [Ideal.span_singleton_le_span_singleton] at hiff

/-- Positive-characteristic repeated-root degeneracy witness: in `(ZMod 2)[X]`, the sequence
`(0, 1)` has `lucasU 0 1 2 = 0`, matching `a = b = 1` and `ζ = 1`. -/
theorem isDegenerateLucas_zero_one_zmod_two :
    IsDegenerateLucas (0 : (ZMod 2)[X]) 1 := by
  refine isDegenerateLucas_of_eq_zero (by omega : 1 ≤ 2) ?_
  simp [lucasU_add_two]

/-- Consecutive-term coprimality witness on Fibonacci over `ℤ`: `2` cannot divide both
`Nat.fib (n + 1)` and `Nat.fib n`. -/
theorem not_two_dvd_fib_succ_and_fib (n : ℕ) : ¬ (2 ∣ Nat.fib (n + 1) ∧ 2 ∣ Nat.fib n) := by
  intro ⟨h1, h0⟩
  have hp : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨by rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]; norm_num, ?_⟩
    intro x y hxy
    simp only [Ideal.mem_span_singleton] at hxy ⊢
    rcases hxy with ⟨k, hk⟩
    by_contra! hnot
    obtain ⟨hx, hy⟩ := hnot
    have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    have hmod := congrArg (· % 2) hk
    rw [Int.mul_emod, hx1, hy1] at hmod
    omega
  have hD : (Ideal.span ({(1 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(-1 : ℤ)} : Set ℤ)) ⊔
      Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊤ := by
    simp
  apply not_span_succ_sup_span_le_of_isPrime isRegularLucas_one_neg_one_int.not_isDegenerate
    hp hD n
  refine sup_le ?_ ?_ <;> rw [Ideal.span_singleton_le_span_singleton, lucasU_one_neg_one_eq_fib]
  · exact Int.natCast_dvd_natCast.mpr h1
  · exact Int.natCast_dvd_natCast.mpr h0

end Examples

end Papers.arxiv_2410_04957
