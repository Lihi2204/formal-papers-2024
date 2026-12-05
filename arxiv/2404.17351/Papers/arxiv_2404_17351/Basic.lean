module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.PolynomialIndex
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Radical.Basic

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Power-Compositional Towers, Uchida's Maximal Ideals, and Integer Polynomial Division

This module formalizes the foundational definitions, field-tower construction, maximal-ideal
results, and exact integer polynomial division machinery of Sumandeep Kaur, Surender Kumar, and
László Remete, *On the index of power compositional polynomials* (`arXiv:2404.17351`, DOI
`10.1016/j.ffa.2025.102642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.monic_comp_X_pow`, `natDegree_comp_X_pow`, `eval_zero_comp_X_pow`,
  `irreducible_of_comp_X_pow`, `irreducible_map_rat_of_comp_X_pow`,
  `irreducible_comp_X_pow_of_dvd`, `irreducible_map_rat_comp_X_pow_of_dvd`: basic monicity,
  degree, constant-term, and downward irreducibility properties of `f.comp (X ^ k)`.
* `Papers.arxiv_2404_17351.powerCompTowerHom`, `powerCompTowerHom_root`,
  `finrank_powerCompTower`: the `ℚ`-algebra tower embedding `ℚ(α) ↪ ℚ(β)` sending
  `α ↦ β ^ (k / t)` (`β ^ (k / q) = α` for `q ∣ k`) and its relative degree `k / t`.
* `Papers.arxiv_2404_17351.dedekind_criterion`, `discr_minpoly_eq_index_sq_mul_field_discr`,
  `discr_eq_intIndex_sq_mul_adjoinRoot_discr`: Dedekind's coprimality criterion and the
  discriminant-index identity.
* `Papers.arxiv_2404_17351.dvd_radical_iff_dvd_of_prime`,
  `prime_dvd_of_radical_dvd_radical`: prime-divisor interface for
  `UniqueFactorizationMonoid.radical` over `ℤ`.
* `Papers.arxiv_2404_17351.uchida_isMaximal_int_poly_iff`, `uchida_isMonogenic_iff`,
  `uchida_adjoin_eq_top_iff`, `dvd_intIndex_iff_exists_mem_prime_monic_sq`,
  `span_prime_monic_sq_eq_inf`, `mem_span_prime_monic_sq_iff_mem_sq`: Uchida's maximal-ideal
  characterizations and the prime-ideal intersection proof of
  `⟨p, g⟩ ^ 2 = ⟨p ^ 2, g⟩ ⊓ ⟨p, g ^ 2⟩`.
* `Papers.arxiv_2404_17351.intDiv`, `intDiv_def`, `coeff_intDiv`, `intDiv_zero`,
  `C_mul_intDiv_of_dvd`, `intDiv_eq_of_C_mul_eq`, `intDiv_add_C_mul`,
  `map_zmod_intDiv_add_C_mul`, `isCoprime_map_zmod_intDiv_add_mul`, `dvd_comp_X_pow_sub_pow`:
  exact integer polynomial division `\frac{1}{p} P` and Frobenius congruences modulo `p`.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 1:
  - Dedekind Criterion (lines 298–309): `dedekind_criterion`;
  - Field-tower diagram and `β ^ (k / q) = α` (lines 323–335):
    `powerCompTowerHom`, `powerCompTowerHom_root`, `finrank_powerCompTower`;
  - Equation (1.1) (lines 338–340): `discr_minpoly_eq_index_sq_mul_field_discr`,
    `discr_eq_intIndex_sq_mul_adjoinRoot_discr`;
  - Downward irreducibility & radical of an integer (line 346):
    `irreducible_map_rat_of_comp_X_pow`, `irreducible_map_rat_comp_X_pow_of_dvd`,
    `dvd_radical_iff_dvd_of_prime`, `prime_dvd_of_radical_dvd_radical`.
* `main.tex` (`arXiv:2404.17351`), Section 2:
  - Lemma 2.A (lines 449–450): `uchida_isMaximal_int_poly_iff`;
  - Theorem 2.B (lines 454–458): `uchida_isMonogenic_iff`, `uchida_adjoin_eq_top_iff`,
    `dvd_intIndex_iff_exists_mem_prime_monic_sq`;
  - Lemma 2.1 (lines 459–470): `span_prime_monic_sq_eq_inf`;
  - Corollary 2.2 (lines 476–479): `mem_span_prime_monic_sq_iff_mem_sq`.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

/-! ### 1. Basic properties of power-compositional polynomials and the field tower -/

section PowerCompTower

/-- Composing a monic polynomial with `X ^ l` (`0 < l`) preserves monicity. -/
theorem monic_comp_X_pow {R : Type*} [Semiring R] {f : R[X]} (hf : f.Monic) {l : ℕ}
    (hl : 0 < l) : (f.comp (X ^ l)).Monic := by
  cases subsingleton_or_nontrivial R with
  | inl hsub =>
    have : Subsingleton R := hsub
    exact Subsingleton.elim _ _
  | inr hnontriv =>
    have : Nontrivial R := hnontriv
    exact (((isMonicOfDegree_iff f f.natDegree).mpr ⟨le_rfl, hf.leadingCoeff⟩).comp hl.ne'
      (isMonicOfDegree_X_pow R l)).monic

/-- Over a semiring without zero divisors, `natDegree (f.comp (X ^ l)) = f.natDegree * l`. -/
theorem natDegree_comp_X_pow {R : Type*} [Semiring R] [NoZeroDivisors R] (f : R[X]) (l : ℕ) :
    (f.comp (X ^ l)).natDegree = f.natDegree * l := by
  cases subsingleton_or_nontrivial R with
  | inl hsub =>
    have : Subsingleton R := hsub
    rw [Subsingleton.elim (f.comp (X ^ l)) 0, Subsingleton.elim f 0]
    simp
  | inr hnontriv =>
    have : Nontrivial R := hnontriv
    rw [natDegree_comp, natDegree_X_pow]

/-- Evaluating `f.comp (X ^ l)` at `0` for `0 < l` recovers `f.eval 0`. -/
theorem eval_zero_comp_X_pow {R : Type*} [CommSemiring R] (f : R[X]) {l : ℕ} (hl : 0 < l) :
    (f.comp (X ^ l)).eval 0 = f.eval 0 := by
  rw [eval_comp, eval_pow, eval_X, zero_pow hl.ne']

/-- Over a field `K`, if `f.comp (X ^ l)` is irreducible, then `f` is irreducible. -/
theorem irreducible_of_comp_X_pow {K : Type*} [Field K] {f : K[X]} {l : ℕ}
    (h : Irreducible (f.comp (X ^ l))) : Irreducible f :=
  (irreducible_comp_iff.mp h).1

/-- If `(f.comp (X ^ l)).map (algebraMap ℤ ℚ)` is irreducible over `ℚ`, then
`f.map (algebraMap ℤ ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_comp_X_pow {f : ℤ[X]} {l : ℕ}
    (h : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at h
  exact irreducible_of_comp_X_pow h

/-- Over a field `K`, if `f.comp (X ^ l)` is irreducible and `t ∣ l`, then `f.comp (X ^ t)` is
irreducible. -/
theorem irreducible_comp_X_pow_of_dvd {K : Type*} [Field K] {f : K[X]} {l t : ℕ}
    (ht : t ∣ l) (h : Irreducible (f.comp (X ^ l))) : Irreducible (f.comp (X ^ t)) := by
  obtain ⟨m, rfl⟩ := ht
  rw [mul_comm, pow_mul, ← X_pow_comp, ← comp_assoc] at h
  exact irreducible_of_comp_X_pow h

/-- If `(f.comp (X ^ l)).map (algebraMap ℤ ℚ)` is irreducible over `ℚ` and `t ∣ l`, then
`(f.comp (X ^ t)).map (algebraMap ℤ ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_comp_X_pow_of_dvd {f : ℤ[X]} {l t : ℕ} (ht : t ∣ l)
    (h : Irreducible ((f.comp (X ^ l)).map (algebraMap ℤ ℚ))) :
    Irreducible ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)) := by
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at h ⊢
  exact irreducible_comp_X_pow_of_dvd ht h

private lemma powerCompTowerHom_aux (f : ℤ[X]) {t k : ℕ} (htk : t ∣ k) :
    eval₂ (↑(Algebra.ofId ℚ (AdjoinRoot ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)))))
      ((AdjoinRoot.root ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) ^ (k / t))
      ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)) = 0 := by
  have hmul : t * (k / t) = k := Nat.mul_div_cancel' htk
  let β := AdjoinRoot.root ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))
  have hroot : β ^ (k / t) = aeval β (X ^ (k / t) : ℚ[X]) := by simp
  have hpoly : ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)).comp (X ^ (k / t)) =
      (f.comp (X ^ k)).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, comp_assoc, X_pow_comp,
      ← pow_mul, mul_comm, hmul, ← Polynomial.map_X (algebraMap ℤ ℚ), ← Polynomial.map_pow,
      ← Polynomial.map_comp]
  rw [Algebra.toRingHom_ofId, ← aeval_def, hroot, ← aeval_comp, hpoly, aeval_def,
    ← AdjoinRoot.eval₂_root ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))]
  congr 1

/-- The `ℚ`-algebra tower homomorphism `ℚ[X]/(f(X ^ t)) →ₐ[ℚ] ℚ[X]/(f(X ^ k))` for `t ∣ k`,
sending the canonical root `α` of `f(X ^ t)` to `β ^ (k / t)`, where `β` is the canonical root of
`f(X ^ k)`. -/
noncomputable def powerCompTowerHom (f : ℤ[X]) {t k : ℕ} (htk : t ∣ k) :
    AdjoinRoot ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)) →ₐ[ℚ]
      AdjoinRoot ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)) :=
  AdjoinRoot.liftAlgHom ((f.comp (X ^ t)).map (algebraMap ℤ ℚ))
    (Algebra.ofId ℚ (AdjoinRoot ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))))
    ((AdjoinRoot.root ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) ^ (k / t))
    (powerCompTowerHom_aux f htk)

/-- In the field tower `ℚ → ℚ(α) → ℚ(β)` attached to `f(X ^ t)` and `f(X ^ k)` (`t ∣ k`), the
embedding maps `α` to `β ^ (k / t)` (that is, `β ^ (k / q) = α` for any divisor `q ∣ k`). -/
theorem powerCompTowerHom_root (f : ℤ[X]) {t k : ℕ} (htk : t ∣ k) :
    powerCompTowerHom f htk (AdjoinRoot.root ((f.comp (X ^ t)).map (algebraMap ℤ ℚ))) =
      (AdjoinRoot.root ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) ^ (k / t) := by
  rw [powerCompTowerHom]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- For monic `f : ℤ[X]`, `0 < t`, `0 < k`, `t ∣ k`, and `f(X ^ k)` irreducible over `ℚ`, the
extension `ℚ(β) / ℚ(α)` induced by `powerCompTowerHom f htk` has relative degree `k / t`. -/
theorem finrank_powerCompTower {f : ℤ[X]} (hf : f.Monic) {t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (htk : t ∣ k)
    [Fact (Irreducible ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)))]
    [Fact (Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)))] :
    @Module.finrank
      (AdjoinRoot ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)))
      (AdjoinRoot ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)))
      _ _ (powerCompTowerHom f htk).toRingHom.toModule = k / t := by
  have hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)) := Fact.out
  have hirr_t : Irreducible ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)) := Fact.out
  have hirr_f : Irreducible (f.map (algebraMap ℤ ℚ)) := irreducible_map_rat_of_comp_X_pow hirr
  let K := AdjoinRoot ((f.comp (X ^ t)).map (algebraMap ℤ ℚ))
  let L := AdjoinRoot ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))
  let _ : Algebra K L := (powerCompTowerHom f htk).toRingHom.toAlgebra
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hrankK : Module.finrank ℚ K = f.natDegree * t := by
    rw [(AdjoinRoot.powerBasis hirr_t.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      (monic_comp_X_pow hf ht).natDegree_map, natDegree_comp_X_pow]
  have hrankL : Module.finrank ℚ L = f.natDegree * k := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      (monic_comp_X_pow hf hk).natDegree_map, natDegree_comp_X_pow]
  have hfd_pos : 0 < f.natDegree := by
    rw [← hf.natDegree_map (algebraMap ℤ ℚ)]
    exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr_f)
  have hmul : (f.natDegree * t) * Module.finrank K L = (f.natDegree * t) * (k / t) :=
    calc
      (f.natDegree * t) * Module.finrank K L
          = Module.finrank ℚ K * Module.finrank K L := by rw [hrankK]
      _ = f.natDegree * k := by rw [htower, hrankL]
      _ = (f.natDegree * t) * (k / t) := by rw [mul_assoc, Nat.mul_div_cancel' htk]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hfd_pos ht) hmul

end PowerCompTower

/-! ### 2. Dedekind's criterion, discriminant-index formula, and integer radical -/

section SectionOneFoundations

/-- **Dedekind's criterion.** Given a monic, rationally irreducible integer polynomial `f`, a
prime `p`, and a factorization `f mod p = ∏ i, φ i ^ e i` into distinct monic irreducibles `φ i`
over `ZMod p` with positive exponents `e i`, lifts `Φ i : ℤ[X]`, and `M : ℤ[X]` satisfying
`p * M = f - ∏ i, Φ i ^ e i`, `p` does not divide `intIndex hf hirr` if and only if for every `i`,
either `e i = 1` or `φ i` is coprime to `M mod p`. -/
theorem dedekind_criterion {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {M : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic) (hinj : Function.Injective φ)
    (he : ∀ i, 0 < e i) (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hM : C (p : ℤ) * M = f - ∏ i, Φ i ^ e i) :
    ¬ p ∣ intIndex hf hirr ↔
      ∀ i, e i = 1 ∨ IsCoprime (φ i) (M.map (Int.castRingHom (ZMod p))) :=
  (not_dvd_intIndex_iff_dedekind hf hirr hφ hφm hinj he hΦ hM).trans
    (forall_congr' fun i ↦ or_congr_right (hφ i).coprime_iff_not_dvd.symm)

/-- For an integral primitive element `θ` of a number field `K` with `minpoly ℤ θ.1 = f`,
`f.discr = (θ.index : ℤ) ^ 2 * NumberField.discr K`. -/
theorem discr_minpoly_eq_index_sq_mul_field_discr {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {f : ℤ[X]}
    (hmin : minpoly ℤ θ.1 = f) :
    f.discr = (θ.index : ℤ) ^ 2 * NumberField.discr K := by
  rw [← hmin]
  exact θ.discr_minpoly_eq_index_sq_mul_discr

/-- Discriminant-index relation for a monic, rationally irreducible integer polynomial `f` in
terms of its `AdjoinRoot` number field. -/
theorem discr_eq_intIndex_sq_mul_adjoinRoot_discr {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) :
    f.discr = (intIndex hf hirr : ℤ) ^ 2 *
      @NumberField.discr (AdjoinRoot (f.map (algebraMap ℤ ℚ)))
        (@AdjoinRoot.instField _ _ _ ⟨hirr⟩)
        (by have : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hirr⟩; exact inferInstance) :=
  discr_eq_intIndex_sq_mul_discr hf hirr

/-- A prime `p` divides `UniqueFactorizationMonoid.radical z` for `z ≠ 0` in `ℤ` if and only if
`(p : ℤ) ∣ z`. -/
theorem dvd_radical_iff_dvd_of_prime {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    (p : ℤ) ∣ UniqueFactorizationMonoid.radical z ↔ (p : ℤ) ∣ z :=
  UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible hz

/-- If `k > 0`, `A ≠ 0`, `rad(k) ∣ rad(A)` in `ℤ`, and `p` is a prime dividing `k`, then
`(p : ℤ) ∣ A`. -/
theorem prime_dvd_of_radical_dvd_radical {k : ℕ} (hk : 0 < k) {A : ℤ} (hA : A ≠ 0)
    (hrad : UniqueFactorizationMonoid.radical (k : ℤ) ∣ UniqueFactorizationMonoid.radical A)
    {p : ℕ} (hp : p.Prime) (hpk : p ∣ k) : (p : ℤ) ∣ A := by
  have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk.ne'
  have hpk' : (p : ℤ) ∣ UniqueFactorizationMonoid.radical (k : ℤ) :=
    (dvd_radical_iff_dvd_of_prime hp hk0).mpr (Int.natCast_dvd_natCast.mpr hpk)
  exact (dvd_radical_iff_dvd_of_prime hp hA).mp (hpk'.trans hrad)

end SectionOneFoundations

/-! ### 3. Uchida's maximal ideals and the intersection decomposition of `⟨p, g⟩ ^ 2` -/

section UchidaPreliminaries

/-- An ideal `M` of `ℤ[X]` containing a monic polynomial `f` is maximal if and only if
`M = Ideal.span {(p : ℤ[X]), g}` for some prime `p : ℕ` and monic polynomial `g : ℤ[X]` whose
reduction modulo `p` is irreducible in `(ZMod p)[X]`. -/
theorem uchida_isMaximal_int_poly_iff {M : Ideal ℤ[X]} {f : ℤ[X]} (hf : f.Monic)
    (hfM : f ∈ M) :
    M.IsMaximal ↔
      ∃ (p : ℕ) (g : ℤ[X]),
        p.Prime ∧ g.Monic ∧ Irreducible (g.map (Int.castRingHom (ZMod p))) ∧
          M = Ideal.span {(p : ℤ[X]), g} :=
  Ideal.isMaximal_int_poly_iff_of_monic_mem hf hfM

/-- A monic, rationally irreducible integer polynomial `f` is monogenic if and only if
`f ∉ M ^ 2` for every maximal ideal `M` of `ℤ[X]`. -/
theorem uchida_isMonogenic_iff {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) :
    IsMonogenic f ↔ ∀ M : Ideal ℤ[X], M.IsMaximal → f ∉ M ^ 2 :=
  isMonogenic_iff_forall_isMaximal_notMem_sq hf hirr

/-- For an integral primitive element `θ` of a number field `K` with `minpoly ℤ θ.1 = f`,
`ℤ[θ] = 𝓞 K` if and only if `f ∉ M ^ 2` for every maximal ideal `M` of `ℤ[X]`. -/
theorem uchida_adjoin_eq_top_iff {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {f : ℤ[X]}
    (hmin : minpoly ℤ θ.1 = f) :
    Algebra.adjoin ℤ {θ.1} = ⊤ ↔ ∀ M : Ideal ℤ[X], M.IsMaximal → f ∉ M ^ 2 := by
  rw [← θ.adjoin_def, ← θ.index_eq_one_iff,
    PaperLib.NumberField.IntegralPrimitiveElement.index_eq_one_iff_forall_isMaximal_notMem_sq θ,
    hmin]

/-- For a monic, rationally irreducible polynomial `f : ℤ[X]` and a prime `p`, `p ∣ intIndex f`
if and only if `f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2` for some monic `g : ℤ[X]` irreducible modulo
`p`. -/
theorem dvd_intIndex_iff_exists_mem_prime_monic_sq {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) {p : ℕ} (hp : p.Prime) :
    p ∣ intIndex hf hirr ↔
      ∃ g : ℤ[X], g.Monic ∧ Irreducible (g.map (Int.castRingHom (ZMod p))) ∧
        f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 :=
  dvd_intIndex_iff_exists_mem_span_sq hf hirr hp

private lemma irreducible_int_of_monic_of_irreducible_zmod {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.Monic) (hirr : Irreducible (g.map (Int.castRingHom (ZMod p)))) : Irreducible g := by
  have : Fact p.Prime := ⟨hp⟩
  let π : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨fun hu ↦ ?_, fun {u v} huv ↦ ?_⟩
  · have hdeg0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hdeg_pos : 0 < (g.map π).natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (show Irreducible (g.map π)
        from hirr))
    have hle : (g.map π).natDegree ≤ g.natDegree := natDegree_map_le
    omega
  · have hlc_mul : u.leadingCoeff * v.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← huv, hg.leadingCoeff]
    have hu_unit : IsUnit u.leadingCoeff := IsUnit.of_mul_eq_one _ hlc_mul
    have hv_unit : IsUnit v.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlc_mul
    have hdeg_u : (u.map π).natDegree = u.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero π (hu_unit.map π).ne_zero
    have hdeg_v : (v.map π).natDegree = v.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero π (hv_unit.map π).ne_zero
    have hmap_mul : g.map π = u.map π * v.map π := by rw [huv, Polynomial.map_mul]
    rcases hirr.isUnit_or_isUnit hmap_mul with hu_bar | hv_bar
    · left
      have h0 : u.natDegree = 0 := hdeg_u ▸ natDegree_eq_zero_of_isUnit hu_bar
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, h0] using hu_unit)
    · right
      have h0 : v.natDegree = 0 := hdeg_v ▸ natDegree_eq_zero_of_isUnit hv_bar
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, h0] using hv_unit)

/-- For a prime `p` and a monic polynomial `g : ℤ[X]` irreducible modulo `p`,
`Ideal.span {(p : ℤ[X]), g} ^ 2 = Ideal.span {(p : ℤ[X]) ^ 2, g} ⊓ Ideal.span {(p : ℤ[X]), g ^ 2}`,
proved via primality of `⟨g⟩` in `ℤ[X]`. -/
theorem span_prime_monic_sq_eq_inf {p : ℕ} (hp : p.Prime) {g : ℤ[X]} (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod p)))) :
    Ideal.span {(p : ℤ[X]), g} ^ 2 =
      Ideal.span {(p : ℤ[X]) ^ 2, g} ⊓ Ideal.span {(p : ℤ[X]), g ^ 2} := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ ?_
  · rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hy
    refine Submodule.mem_inf.mpr ⟨Ideal.mem_span_pair.mpr ⟨a * c, ?_, ?_⟩,
        Ideal.mem_span_pair.mpr ⟨?_, b * d, ?_⟩⟩
    · exact a * d * (p : ℤ[X]) + b * c * (p : ℤ[X]) + b * d * g
    · ring
    · exact a * c * (p : ℤ[X]) + a * d * g + b * c * g
    · ring
  · intro f hf_mem
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf_mem
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf1
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hf2
    have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_int_of_monic_of_irreducible_zmod hp hg hirr)
    have hg_dvd_prod : g ∣ (p : ℤ[X]) * (c - a * (p : ℤ[X])) :=
      ⟨b - d * g, by linear_combination hcd - hab⟩
    have hg_not_dvd_p : ¬ g ∣ (p : ℤ[X]) := by
      intro hdvd
      have hp0 : (p : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hle : g.natDegree ≤ (p : ℤ[X]).natDegree := natDegree_le_of_dvd hdvd hp0
      have hdeg_pos : 0 < (g.map (Int.castRingHom (ZMod p))).natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
      have hle_map : (g.map (Int.castRingHom (ZMod p))).natDegree ≤ g.natDegree := natDegree_map_le
      rw [← C_eq_natCast, natDegree_C] at hle
      omega
    obtain ⟨q, hq⟩ := (hg_prime.dvd_or_dvd hg_dvd_prod).resolve_left hg_not_dvd_p
    have hc_eq : c = a * (p : ℤ[X]) + g * q := by linear_combination hq
    have hf_eq : f = a * (p : ℤ[X]) ^ 2 + q * ((p : ℤ[X]) * g) + d * g ^ 2 := by
      rw [← hcd, hc_eq]
      ring
    rw [hf_eq, pow_two]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [← pow_two]
      exact Ideal.mul_mem_left _ a (Ideal.pow_mem_pow
        (Ideal.subset_span (Set.mem_insert _ _)) 2)
    · exact Ideal.mul_mem_left _ q (Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [← pow_two]
      exact Ideal.mul_mem_left _ d (Ideal.pow_mem_pow
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 2)

/-- Given `f : ℤ[X]`, a monic polynomial `g : ℤ[X]`, and a prime `p` with `g` irreducible modulo
`p`, if `f ∈ Ideal.span {(p : ℤ[X]), g ^ 2}`, then
`f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔ f ∈ Ideal.span {(p : ℤ[X]) ^ 2, g}`. -/
theorem mem_span_prime_monic_sq_iff_mem_sq {f g : ℤ[X]} (hg : g.Monic)
    {p : ℕ} (hp : p.Prime) (hirr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hfg : f ∈ Ideal.span {(p : ℤ[X]), g ^ 2}) :
    f ∈ Ideal.span {(p : ℤ[X]), g} ^ 2 ↔ f ∈ Ideal.span {(p : ℤ[X]) ^ 2, g} := by
  rw [span_prime_monic_sq_eq_inf hp hg hirr, Submodule.mem_inf, and_iff_left hfg]

end UchidaPreliminaries

/-! ### 4. Exact integer polynomial division by `p` and Frobenius congruence -/

section IntDiv

/-- Exact coefficientwise integer division of `P : ℤ[X]` by `p : ℕ`, representing `\frac{1}{p} P`
whenever `(p : ℤ[X]) ∣ P`. -/
noncomputable def intDiv (p : ℕ) (P : ℤ[X]) : ℤ[X] :=
  P.sum fun i c ↦ monomial i (c / (p : ℤ))

/-- Definitional unfolding of `intDiv`. -/
theorem intDiv_def (p : ℕ) (P : ℤ[X]) :
    intDiv p P = P.sum fun i c ↦ monomial i (c / (p : ℤ)) := by
  rw [intDiv]

/-- Each coefficient of `intDiv p P` equals `P.coeff i / (p : ℤ)`. -/
@[simp]
theorem coeff_intDiv (p : ℕ) (P : ℤ[X]) (i : ℕ) :
    (intDiv p P).coeff i = P.coeff i / (p : ℤ) := by
  rw [intDiv_def, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hnot
      exact absurd hi hnot
  · rw [Finset.sum_eq_zero]
    · have hcoeff0 : P.coeff i = 0 := notMem_support_iff.mp hi
      rw [hcoeff0, Int.zero_ediv]
    · intro j hj
      have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
      simp [hji]

/-- Exact integer division of `0` by `p` is `0`. -/
@[simp]
theorem intDiv_zero (p : ℕ) : intDiv p 0 = 0 := by
  ext i
  simp

/-- If `(p : ℤ[X]) ∣ P`, then `C (p : ℤ) * intDiv p P = P`. -/
theorem C_mul_intDiv_of_dvd {p : ℕ} {P : ℤ[X]} (hdvd : (p : ℤ[X]) ∣ P) :
    C (p : ℤ) * intDiv p P = P := by
  ext i
  rw [coeff_C_mul, coeff_intDiv]
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff] at hdvd
  exact Int.mul_ediv_cancel' (hdvd i)

/-- If `p ≠ 0` and `C (p : ℤ) * H = P`, then `intDiv p P = H`. -/
theorem intDiv_eq_of_C_mul_eq {p : ℕ} (hp : p ≠ 0) {P H : ℤ[X]} (hH : C (p : ℤ) * H = P) :
    intDiv p P = H := by
  ext i
  rw [coeff_intDiv, ← hH, coeff_C_mul]
  exact Int.mul_ediv_cancel_left (H.coeff i) (Int.natCast_ne_zero.mpr hp)

/-- Adding `C (p : ℤ) * Q` to a multiple `A` of `p` shifts `intDiv p A` by `Q`. -/
theorem intDiv_add_C_mul {p : ℕ} (hp : p ≠ 0) {A : ℤ[X]} (hA : (p : ℤ[X]) ∣ A) (Q : ℤ[X]) :
    intDiv p (A + C (p : ℤ) * Q) = intDiv p A + Q := by
  refine intDiv_eq_of_C_mul_eq hp ?_
  rw [mul_add, C_mul_intDiv_of_dvd hA]

/-- Modulo `p`, exact division of `B = A + C (p : ℤ) * Q` by `p` adds `Q mod p` to
`intDiv p A mod p`. -/
theorem map_zmod_intDiv_add_C_mul {p : ℕ} (hp : p ≠ 0) {A B : ℤ[X]}
    (hA : (p : ℤ[X]) ∣ A) (Q : ℤ[X]) (hB : B = A + C (p : ℤ) * Q) :
    (intDiv p B).map (Int.castRingHom (ZMod p)) =
      (intDiv p A).map (Int.castRingHom (ZMod p)) + Q.map (Int.castRingHom (ZMod p)) := by
  rw [hB, intDiv_add_C_mul hp hA Q, Polynomial.map_add]

/-- Adding a multiple `C (p : ℤ) * (f * R)` to a multiple `A` of `p` preserves coprimality with
`f` modulo `p` after dividing by `p`. -/
theorem isCoprime_map_zmod_intDiv_add_mul {p : ℕ} (hp : p ≠ 0) {A B f R : ℤ[X]}
    (hA : (p : ℤ[X]) ∣ A) (hB : B = A + C (p : ℤ) * (f * R)) :
    IsCoprime ((intDiv p B).map (Int.castRingHom (ZMod p)))
        (f.map (Int.castRingHom (ZMod p))) ↔
      IsCoprime ((intDiv p A).map (Int.castRingHom (ZMod p)))
        (f.map (Int.castRingHom (ZMod p))) := by
  rw [map_zmod_intDiv_add_C_mul hp hA (f * R) hB, Polynomial.map_mul]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b + a * R.map (Int.castRingHom (ZMod p)), by linear_combination hab⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b - a * R.map (Int.castRingHom (ZMod p)), by linear_combination hab⟩

/-- Modulo a prime `p`, `(u.comp (X ^ p)).map π = (u.map π) ^ p`. -/
theorem map_zmod_comp_X_pow_prime {p : ℕ} [Fact p.Prime] (u : ℤ[X]) :
    (u.comp (X ^ p)).map (Int.castRingHom (ZMod p)) =
      (u.map (Int.castRingHom (ZMod p))) ^ p := by
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, ← Polynomial.expand_eq_comp_X_pow]
  have hfro : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x
    exact ZMod.pow_card x
  have hfe := Polynomial.map_frobenius_expand p (u.map (Int.castRingHom (ZMod p)))
  rwa [hfro, Polynomial.map_id] at hfe

/-- Modulo a prime `p`, `(f.comp (X ^ (p ^ u))).map π = (f.map π) ^ (p ^ u)`. -/
theorem map_zmod_comp_X_pow_prime_pow {p : ℕ} (hp : p.Prime) (u : ℕ) (f : ℤ[X]) :
    (f.comp (X ^ (p ^ u))).map (Int.castRingHom (ZMod p)) =
      (f.map (Int.castRingHom (ZMod p))) ^ (p ^ u) := by
  have : Fact p.Prime := ⟨hp⟩
  induction u with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ', pow_mul, ← X_pow_comp, ← comp_assoc, map_zmod_comp_X_pow_prime, ihk,
      ← pow_mul, mul_comm]

/-- For any prime `p` and `f : ℤ[X]`, `(p : ℤ[X])` divides `f.comp (X ^ p) - f ^ p`. -/
theorem dvd_comp_X_pow_sub_pow {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    (p : ℤ[X]) ∣ f.comp (X ^ p) - f ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← map_intCastRingHom_zmod_eq_zero_iff, Polynomial.map_sub, map_zmod_comp_X_pow_prime,
    Polynomial.map_pow, sub_self]

end IntDiv

end Papers.arxiv_2404_17351

end
