module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2401_02751.ExtendedRees

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Krull Dimension Upper Bound for the Extended Rees Algebra

This module proves Valla's upper bound
`ringKrullDim (extendedReesSubalgebra I) ≤ ringKrullDim R + 1`
for any ideal `I` of a Noetherian commutative ring `R`, following Bruns–Herzog Theorem 4.5.6:
minimal primes of `R[I t, t⁻¹]` avoid the non-zero-divisor `t⁻¹` and contract to primes of `R`,
reducing to the integral-domain case, where induction on a finite generating set of `I` exhibits
`R[(J + (a)) t, t⁻¹]` as a quotient of `(R[J t, t⁻¹])[X]` modulo the nonzero relation `t⁻¹ X - a`.

## Main declarations

* `Papers.«arxiv-2401.02751».ringKrullDim_eq_of_surjective_of_nilpotent_ker`: invariance of
  Krull dimension modulo a nilpotent ideal.
* `Papers.«arxiv-2401.02751».ringKrullDim_extendedReesSubalgebra_le`:
  `ringKrullDim (extendedReesSubalgebra I) ≤ ringKrullDim R + 1`.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{amao}`, line 596), citing Bruns–Herzog Theorem 4.5.6.
-/

public section

open scoped Polynomial nonZeroDivisors

namespace Papers.arxiv_2401_02751

section ExtendedReesDim

/-- Surjective ring homomorphisms with nilpotent kernel preserve Krull dimension. -/
theorem ringKrullDim_eq_of_surjective_of_nilpotent_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    ringKrullDim S = ringKrullDim R := by
  have hker_le : ∀ (p : PrimeSpectrum R), RingHom.ker f ≤ p.asIdeal := fun p x hx ↦ by
    obtain ⟨k, hk⟩ := hnil x hx
    exact p.isPrime.mem_of_pow_mem k (hk ▸ p.asIdeal.zero_mem)
  have hmap_prime : ∀ (p : PrimeSpectrum R), (p.asIdeal.map f).IsPrime := fun p ↦ by
    refine ⟨fun htop ↦ p.isPrime.ne_top ?_, fun {y₁ y₂} hy ↦ ?_⟩
    · have h1 : (1 : S) ∈ p.asIdeal.map f := htop ▸ Submodule.mem_top
      obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h1
      have hker : 1 - x ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, map_one, hx1, sub_self]
      have h1p : (1 : R) ∈ p.asIdeal := by simpa using p.asIdeal.add_mem hx (hker_le p hker)
      exact Ideal.eq_top_of_isUnit_mem p.asIdeal h1p isUnit_one
    · obtain ⟨x₁, rfl⟩ := hf y₁
      obtain ⟨x₂, rfl⟩ := hf y₂
      rw [← map_mul] at hy
      obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
      have hker : x₁ * x₂ - z ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, hzx, sub_self]
      have hprod : x₁ * x₂ ∈ p.asIdeal := by simpa using p.asIdeal.add_mem hz (hker_le p hker)
      rcases p.isPrime.mem_or_mem hprod with h1 | h2
      · exact Or.inl (Ideal.mem_map_of_mem f h1)
      · exact Or.inr (Ideal.mem_map_of_mem f h2)
  let e : PrimeSpectrum S ≃o PrimeSpectrum R :=
    { toFun := PrimeSpectrum.comap f
      invFun := fun p ↦ ⟨p.asIdeal.map f, hmap_prime p⟩
      left_inv := fun q ↦ by
        ext y
        obtain ⟨x, rfl⟩ := hf y
        rw [Ideal.mem_map_iff_of_surjective f hf]
        exact ⟨fun ⟨x₁, hx₁, hx₁_eq⟩ ↦ hx₁_eq ▸ hx₁, fun hx ↦ ⟨x, hx, rfl⟩⟩
      right_inv := fun p ↦ by
        ext x
        simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
          Ideal.mem_map_iff_of_surjective f hf]
        refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
        rintro ⟨y, hy, hxy⟩
        have hker : x - y ∈ RingHom.ker f := by
          rw [RingHom.mem_ker, map_sub, hxy, sub_self]
        obtain ⟨k, hk⟩ := hnil (x - y) hker
        have hsub : x - y ∈ p.asIdeal :=
          p.isPrime.mem_of_pow_mem k (hk ▸ p.asIdeal.zero_mem)
        simpa using p.asIdeal.add_mem hy hsub
      map_rel_iff' := fun {p q} ↦ by
        simp only [Equiv.coe_fn_mk, ← PrimeSpectrum.asIdeal_le_asIdeal, PrimeSpectrum.comap_asIdeal]
        refine ⟨fun h y hy ↦ ?_, fun h ↦ Ideal.comap_mono h⟩
        obtain ⟨x, rfl⟩ := hf y
        exact h hy }
  exact Order.krullDim_eq_of_orderIso e

/-- The Laurent polynomial ring over a field has Krull dimension at most `1`. -/
theorem ringKrullDim_laurentPolynomial_field_le_one (F : Type*) [Field F] :
    ringKrullDim (LaurentPolynomial F) ≤ 1 := by
  have hloc : IsLocalization (Submonoid.powers (Polynomial.X : F[X])) (LaurentPolynomial F) :=
    inferInstance
  have hle : ringKrullDim (LaurentPolynomial F) ≤ ringKrullDim F[X] :=
    Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap F[X] (LaurentPolynomial F)))
      (fun p q hpq ↦ by
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
        refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
        have hmap := congrArg (Ideal.map (algebraMap F[X] (LaurentPolynomial F))) heq
        change (p.asIdeal.under F[X]).map _ = (q.asIdeal.under F[X]).map _ at hmap
        rwa [IsLocalization.map_under (Submonoid.powers (Polynomial.X : F[X]))
          (LaurentPolynomial F) p.asIdeal,
          IsLocalization.map_under (Submonoid.powers (Polynomial.X : F[X]))
          (LaurentPolynomial F) q.asIdeal] at hmap)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hle
  exact hle

private lemma coe_algebraMap_extendedRees {R : Type*} [CommRing R] (I : Ideal R) (r : R) :
    ((algebraMap R (extendedReesSubalgebra I) r : extendedReesSubalgebra I) :
      LaurentPolynomial R) = LaurentPolynomial.C r := by
  rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
    Algebra.smul_def, mul_one]
  rfl

private lemma laurent_coeff_monomial {R : Type*} [Semiring R] (r : R) (m k : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff k = if m = k then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_sum_support {R : Type*} [Semiring R] (f : LaurentPolynomial R) :
    ∑ m ∈ f.coeff.support, LaurentPolynomial.C (f.coeff m) * LaurentPolynomial.T m = f := by
  ext k
  rw [laurent_coeff_sum]
  simp_rw [laurent_coeff_monomial]
  by_cases hk : k ∈ f.coeff.support
  · rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · intro m _ hmk; exact ite_eq_right hmk
    · intro hnot; exact absurd hk hnot
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := fun h ↦ hk (h ▸ hm)
    exact ite_eq_right hmk

private lemma poly_coeff_sum {ι R : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma ideal_pow_mono {R : Type*} [CommSemiring R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (ih hx) (h hy)

private noncomputable def polynomialEquivExtendedReesBot (R : Type*) [CommRing R] :
    R[X] ≃+* extendedReesSubalgebra (⊥ : Ideal R) := by
  classical
  let φ : R[X] →+* extendedReesSubalgebra (⊥ : Ideal R) :=
    Polynomial.eval₂RingHom (algebraMap R (extendedReesSubalgebra (⊥ : Ideal R)))
      (extendedReesInvT (⊥ : Ideal R))
  have hφ_coeff : ∀ (p : R[X]) (m : ℤ),
      ((φ p : extendedReesSubalgebra (⊥ : Ideal R)) : LaurentPolynomial R).coeff m =
        if m ≤ 0 then p.coeff (-m).toNat else 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro m
      rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp m, hq m]
      split_ifs <;> simp
    | monomial k r =>
      intro m
      have hmon : φ (Polynomial.monomial k r) =
          algebraMap R (extendedReesSubalgebra (⊥ : Ideal R)) r *
            (extendedReesInvT (⊥ : Ideal R)) ^ k := by
        simp [φ, Polynomial.eval₂_monomial]
      rw [hmon, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_algebraMap_extendedRees,
        coe_extendedReesInvT, LaurentPolynomial.T_pow, mul_neg_one, laurent_coeff_monomial]
      rcases le_or_gt m 0 with hm | hm
      · rw [ite_eq_left hm, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hkm : -(k : ℤ) = m
        · rw [ite_eq_left hkm, ite_eq_left (by omega)]
        · rw [ite_eq_right hkm, ite_eq_right (by omega)]
      · rw [ite_eq_right (not_le.mpr hm), ite_eq_right (by omega)]
  refine RingEquiv.ofBijective φ ⟨fun p q hpq ↦ ?_, fun e ↦ ?_⟩
  · ext k
    have hc := congrArg (fun x : extendedReesSubalgebra (⊥ : Ideal R) ↦
      (x : LaurentPolynomial R).coeff (-(k : ℤ))) hpq
    simpa [hφ_coeff, show -(k : ℤ) ≤ 0 by omega] using hc
  · refine ⟨∑ m ∈ e.1.coeff.support,
      if m ≤ 0 then Polynomial.monomial (-m).toNat (e.1.coeff m) else 0, ?_⟩
    apply Subtype.ext
    ext k
    rw [hφ_coeff, poly_coeff_sum]
    rcases le_or_gt k 0 with hk | hk
    · rw [ite_eq_left hk]
      by_cases hks : k ∈ e.1.coeff.support
      · rw [Finset.sum_eq_single k]
        · rw [ite_eq_left hk, Polynomial.coeff_monomial_same]
        · intro m _ hmk
          split_ifs with hm
          · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
          · exact Polynomial.coeff_zero _
        · intro hnot; exact absurd hks hnot
      · rw [Finsupp.notMem_support_iff.mp hks]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        split_ifs with hml
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
          intro heq
          exact hks ((by omega : m = k) ▸ hm)
        · exact Polynomial.coeff_zero _
    · rw [ite_eq_right (not_le.mpr hk)]
      lift k to ℕ using (by omega : 0 ≤ k)
      have hk0 : k ≠ 0 := by omega
      have hmem : e.1.coeff (k : ℤ) ∈ (⊥ : Ideal R) ^ k :=
        (mem_extendedReesSubalgebra_iff.mp e.2) k
      rw [Ideal.bot_pow hk0] at hmem
      exact (Ideal.mem_bot.mp hmem).symm

private lemma ringKrullDim_extendedRees_domain_le {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] (d : ℕ) (hd : ringKrullDim D ≤ (d : WithBot ℕ∞)) (I : Ideal D) :
    ringKrullDim (extendedReesSubalgebra I) ≤ (d : WithBot ℕ∞) + 1 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hs_eq : Ideal.span (s : Set D) = I := hs
  rw [← hs_eq]
  clear hs hs_eq
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty,
      ← ringKrullDim_eq_of_ringEquiv (polynomialEquivExtendedReesBot D),
      Polynomial.ringKrullDim_of_isNoetherianRing]
    exact add_le_add_left hd 1
  | @insert a s ha_not ih =>
    rw [Finset.coe_insert, Ideal.span_insert]
    set J : Ideal D := Ideal.span (s : Set D)
    by_cases ha0 : a = 0
    · subst ha0
      rw [Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
      exact ih
    · let E_J := extendedReesSubalgebra J
      let E_I := extendedReesSubalgebra (Ideal.span {a} ⊔ J)
      have : IsNoetherianRing E_J := isNoetherianRing_extendedReesSubalgebra J
      let ι : E_J →+* E_I :=
        { toFun x := ⟨x.1, (mem_extendedReesSubalgebra_iff).mpr fun n ↦
            ideal_pow_mono le_sup_right n ((mem_extendedReesSubalgebra_iff.mp x.2) n)⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          map_zero' := rfl
          map_add' _ _ := rfl }
      let aT : E_I := ⟨LaurentPolynomial.C a * LaurentPolynomial.T 1,
        (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
          rw [laurent_coeff_monomial]
          split_ifs with hn
          · have hn1 : n = 1 := by omega
            subst hn1
            rw [pow_one]
            exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
          · exact ((Ideal.span {a} ⊔ J) ^ n).zero_mem⟩
      let Ψ : Polynomial E_J →+* E_I := Polynomial.eval₂RingHom ι aT
      have hpos : ∀ (n : ℕ) {c : D}, c ∈ (Ideal.span {a} ⊔ J) ^ n →
          ∃ p : Polynomial E_J,
            ((Ψ p : E_I) : LaurentPolynomial D) =
              LaurentPolynomial.C c * LaurentPolynomial.T (n : ℤ) := by
        intro n
        induction n with
        | zero =>
          intro c _
          refine ⟨Polynomial.C (algebraMap D E_J c), ?_⟩
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change ((algebraMap D E_J c : E_J) : LaurentPolynomial D) =
            LaurentPolynomial.C c * LaurentPolynomial.T 0
          rw [LaurentPolynomial.T_zero, mul_one]
          exact coe_algebraMap_extendedRees J c
        | succ n ihn =>
          intro c hc
          have hc' : c ∈ (Ideal.span {a} ⊔ J) * (Ideal.span {a} ⊔ J) ^ n := by
            rwa [← pow_succ']
          refine Submodule.mul_induction_on'
            (fun x hx y hy ↦ ?_) (fun x _ y _ ⟨px, hpx⟩ ⟨py, hpy⟩ ↦ ?_) hc'
          · obtain ⟨u, hu, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
            obtain ⟨q, hq⟩ := ihn hy
            let jT : E_J := ⟨LaurentPolynomial.C j * LaurentPolynomial.T 1,
              (mem_extendedReesSubalgebra_iff).mpr fun m ↦ by
                rw [laurent_coeff_monomial]
                split_ifs with hm
                · have hm1 : m = 1 := by omega
                  subst hm1; rwa [pow_one]
                · exact (J ^ m).zero_mem⟩
            refine ⟨(Polynomial.C (algebraMap D E_J r) * Polynomial.X + Polynomial.C jT) * q, ?_⟩
            rw [map_mul, Subalgebra.coe_mul, hq, map_add, map_mul, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C, Subalgebra.coe_add,
              Subalgebra.coe_mul]
            have hr_coe : ((ι (algebraMap D E_J r) : E_I) : LaurentPolynomial D) =
                LaurentPolynomial.C r := coe_algebraMap_extendedRees J r
            rw [hr_coe]
            change (LaurentPolynomial.C r * (LaurentPolynomial.C a * LaurentPolynomial.T 1) +
                LaurentPolynomial.C j * LaurentPolynomial.T 1) *
              (LaurentPolynomial.C y * LaurentPolynomial.T (n : ℤ)) =
              LaurentPolynomial.C ((a * r + j) * y) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ)
            have hT : LaurentPolynomial.T (R := D) 1 * LaurentPolynomial.T (n : ℤ) =
                LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) := by
              rw [← LaurentPolynomial.T_add]; congr 1; omega
            calc (LaurentPolynomial.C r * (LaurentPolynomial.C a * LaurentPolynomial.T 1) +
                  LaurentPolynomial.C j * LaurentPolynomial.T 1) *
                  (LaurentPolynomial.C y * LaurentPolynomial.T (n : ℤ))
                = (LaurentPolynomial.C (r * a + j) * LaurentPolynomial.T 1) *
                    (LaurentPolynomial.C y * LaurentPolynomial.T (n : ℤ)) := by
                  rw [map_add, map_mul]; ring
              _ = (LaurentPolynomial.C (r * a + j) * LaurentPolynomial.C y) *
                    (LaurentPolynomial.T 1 * LaurentPolynomial.T (n : ℤ)) := by ring
              _ = LaurentPolynomial.C ((a * r + j) * y) *
                    LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) := by
                  rw [← map_mul, hT, mul_comm r a]
          · refine ⟨px + py, ?_⟩
            rw [map_add, Subalgebra.coe_add, hpx, hpy, map_add, add_mul]
      have hΨ_surj : Function.Surjective Ψ := by
        intro e
        have he_mon : ∀ m : ℤ,
            LaurentPolynomial.C (e.1.coeff m) * LaurentPolynomial.T m ∈ E_I := fun m ↦
          (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
            rw [laurent_coeff_monomial]
            split_ifs with hmn
            · subst hmn; exact (mem_extendedReesSubalgebra_iff.mp e.2) n
            · exact ((Ideal.span {a} ⊔ J) ^ n).zero_mem
        have he_sum : e = ∑ m ∈ e.1.coeff.support,
            (⟨LaurentPolynomial.C (e.1.coeff m) * LaurentPolynomial.T m, he_mon m⟩ : E_I) := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          exact (laurent_sum_support e.1).symm
        suffices he_mem : e ∈ RingHom.range Ψ from he_mem
        rw [he_sum]
        refine (RingHom.range Ψ).sum_mem fun m _ ↦ ?_
        rcases lt_or_ge m 0 with hm | hm
        · refine ⟨Polynomial.C ⟨LaurentPolynomial.C (e.1.coeff m) * LaurentPolynomial.T m,
            (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
              rw [laurent_coeff_monomial, ite_eq_right (by omega)]
              exact (J ^ n).zero_mem⟩, ?_⟩
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        · lift m to ℕ using hm
          obtain ⟨p, hp⟩ := hpos m ((mem_extendedReesSubalgebra_iff.mp e.2) m)
          exact ⟨p, Subtype.ext hp⟩
      let rel : Polynomial E_J :=
        Polynomial.C (extendedReesInvT J) * Polynomial.X - Polynomial.C (algebraMap D E_J a)
      have hrel_ne : rel ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial E_J ↦ p.coeff 1) h0
        simp only [rel, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero, Polynomial.coeff_zero] at hc
        have hc' := congrArg (fun x : E_J ↦ (x : LaurentPolynomial D).coeff (-1)) hc
        simp [coe_extendedReesInvT, LaurentPolynomial.T_apply] at hc'
      have hrel_ker : Ψ rel = 0 := by
        simp only [Ψ, rel, map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X]
        apply Subtype.ext
        rw [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero]
        have hu_coe : ((ι (extendedReesInvT J) : E_I) : LaurentPolynomial D) =
            LaurentPolynomial.T (-1) := coe_extendedReesInvT J
        have ha_coe : ((ι (algebraMap D E_J a) : E_I) : LaurentPolynomial D) =
            LaurentPolynomial.C a := coe_algebraMap_extendedRees J a
        rw [hu_coe, ha_coe]
        change LaurentPolynomial.T (-1) * (LaurentPolynomial.C a * LaurentPolynomial.T 1) -
            LaurentPolynomial.C a = 0
        calc LaurentPolynomial.T (-1) * (LaurentPolynomial.C a * LaurentPolynomial.T 1) -
              LaurentPolynomial.C a
            = LaurentPolynomial.C a * (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) -
                LaurentPolynomial.C a := by ring
          _ = 0 := by
              rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
                sub_self]
      have hdim_succ : ringKrullDim E_I + 1 ≤ ringKrullDim (Polynomial E_J) :=
        ringKrullDim_succ_le_of_surjective Ψ hΨ_surj (mem_nonZeroDivisors_of_ne_zero hrel_ne)
          hrel_ker
      rw [Polynomial.ringKrullDim_of_isNoetherianRing] at hdim_succ
      have htot : ringKrullDim E_I + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞) + 1 :=
        hdim_succ.trans (add_le_add_left (by simpa [Nat.cast_add] using ih) 1)
      cases hEI : ringKrullDim E_I with
      | bot => simp
      | coe x =>
        rw [hEI] at htot
        cases x with
        | top =>
          exfalso
          have htop_le : (⊤ : ℕ∞) + 1 ≤ ((d + 1 : ℕ) : ℕ∞) + 1 :=
            WithBot.coe_le_coe.mp htot
          rw [top_add, top_le_iff] at htop_le
          simp [Nat.cast_add] at htop_le
        | coe k =>
          norm_cast at htot ⊢
          omega

/-- Upper bound `dim R[I t, t⁻¹] ≤ dim R + 1` for any ideal `I` of a Noetherian ring `R`. -/
theorem ringKrullDim_extendedReesSubalgebra_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    ringKrullDim (extendedReesSubalgebra I) ≤ ringKrullDim R + 1 := by
  classical
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (extendedReesSubalgebra I) :=
      ⟨fun a b ↦ Subtype.ext (LaurentPolynomial.ext fun n ↦ Subsingleton.elim _ _)⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
    simp
  · cases hR_dim : ringKrullDim R with
    | bot =>
      exfalso
      exact absurd hR_dim Order.bot_lt_krullDim.ne'
    | coe x =>
      cases x with
      | top =>
        exact le_top
      | coe d =>
        cases subsingleton_or_nontrivial (extendedReesSubalgebra I)
        · rw [ringKrullDim_eq_bot_of_subsingleton]; simp
        · rw [ringKrullDim, Order.krullDim_eq_iSup_length, ← WithBot.coe_one,
            ← WithBot.coe_add, WithBot.coe_le_coe, iSup_le_iff]
          intro l
          obtain ⟨P₀, hP₀_min, hP₀_le⟩ :=
            Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
          have hP₀_prime : P₀.IsPrime := hP₀_min.1.1
          have hu_not_P₀ : extendedReesInvT I ∉ P₀ := fun hu ↦
            Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP₀_min)
              hu (extendedReesInvT_mem_nonZeroDivisors I)
          let p₀ : Ideal R := P₀.comap (algebraMap R (extendedReesSubalgebra I))
          have hp₀_prime : p₀.IsPrime := hP₀_prime.comap _
          let R_bar := R ⧸ p₀
          have : IsNoetherianRing R_bar :=
            isNoetherianRing_of_surjective R R_bar (Ideal.Quotient.mk p₀)
              Ideal.Quotient.mk_surjective
          let I_bar : Ideal R_bar := I.map (Ideal.Quotient.mk p₀)
          let E_bar := extendedReesSubalgebra I_bar
          let ψ_laur : LaurentPolynomial R →+* LaurentPolynomial R_bar :=
            AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p₀)
          have hψ_coeff : ∀ (f : LaurentPolynomial R) (m : ℤ),
              (ψ_laur f).coeff m = Ideal.Quotient.mk p₀ (f.coeff m) := by
            intro f
            induction f using LaurentPolynomial.induction_on' with
            | add p q hp hq =>
              intro m
              rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
                Finsupp.add_apply, Finsupp.add_apply, map_add, hp m, hq m]
            | C_mul_T k r =>
              intro m
              rw [← LaurentPolynomial.single_eq_C_mul_T]
              change (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p₀)
                  (AddMonoidAlgebra.single k r)).coeff m =
                Ideal.Quotient.mk p₀ ((AddMonoidAlgebra.single k r).coeff m)
              rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.coeff_single,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
              split_ifs <;> simp
          let ψ : extendedReesSubalgebra I →+* E_bar :=
            { toFun f := ⟨ψ_laur f.1, (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
                rw [hψ_coeff, ← Ideal.map_pow]
                exact Ideal.mem_map_of_mem _ ((mem_extendedReesSubalgebra_iff.mp f.2) n)⟩
              map_one' := Subtype.ext (map_one ψ_laur)
              map_mul' f g := Subtype.ext (map_mul ψ_laur f.1 g.1)
              map_zero' := Subtype.ext (map_zero ψ_laur)
              map_add' f g := Subtype.ext (map_add ψ_laur f.1 g.1) }
          have hψ_surj : Function.Surjective ψ := by
            intro g
            have hlift : ∀ m : ℤ, ∃ f_m : extendedReesSubalgebra I,
                ψ f_m = ⟨LaurentPolynomial.C (g.1.coeff m) * LaurentPolynomial.T m,
                  (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
                    rw [laurent_coeff_monomial]
                    split_ifs with hmn
                    · subst hmn; exact (mem_extendedReesSubalgebra_iff.mp g.2) n
                    · exact (I_bar ^ n).zero_mem⟩ := by
              intro m
              rcases lt_or_ge m 0 with hm | hm
              · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g.1.coeff m)
                refine ⟨⟨LaurentPolynomial.C r * LaurentPolynomial.T m,
                  (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
                    rw [laurent_coeff_monomial, ite_eq_right (by omega)]
                    exact (I ^ n).zero_mem⟩, ?_⟩
                apply Subtype.ext
                ext k
                change (ψ_laur (LaurentPolynomial.C r * LaurentPolynomial.T m)).coeff k =
                  (LaurentPolynomial.C (g.1.coeff m) * LaurentPolynomial.T m).coeff k
                rw [hψ_coeff, laurent_coeff_monomial, laurent_coeff_monomial]
                split_ifs with hmk
                · exact hr
                · exact map_zero _
              · lift m to ℕ using hm
                have hmem_bar : g.1.coeff (m : ℤ) ∈ (I ^ m).map (Ideal.Quotient.mk p₀) := by
                  rw [Ideal.map_pow]
                  exact (mem_extendedReesSubalgebra_iff.mp g.2) m
                obtain ⟨r, hrI, hr⟩ :=
                  (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem_bar
                refine ⟨⟨LaurentPolynomial.C r * LaurentPolynomial.T (m : ℤ),
                  (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
                    rw [laurent_coeff_monomial]
                    split_ifs with hmn
                    · have hmn' : n = m := by omega
                      subst hmn'; exact hrI
                    · exact (I ^ n).zero_mem⟩, ?_⟩
                apply Subtype.ext
                ext k
                change (ψ_laur (LaurentPolynomial.C r * LaurentPolynomial.T (m : ℤ))).coeff k =
                  (LaurentPolynomial.C (g.1.coeff (m : ℤ)) * LaurentPolynomial.T (m : ℤ)).coeff k
                rw [hψ_coeff, laurent_coeff_monomial, laurent_coeff_monomial]
                split_ifs with hmk
                · exact hr
                · exact map_zero _
            choose f_fn hf_fn using hlift
            refine ⟨∑ m ∈ g.1.coeff.support, f_fn m, ?_⟩
            rw [map_sum]
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            calc ∑ m ∈ g.1.coeff.support, ((ψ (f_fn m) : E_bar) : LaurentPolynomial R_bar)
                = ∑ m ∈ g.1.coeff.support,
                    LaurentPolynomial.C (g.1.coeff m) * LaurentPolynomial.T m :=
                  Finset.sum_congr rfl fun m _ ↦ congrArg Subtype.val (hf_fn m)
              _ = g.1 := laurent_sum_support g.1
          have hker_le : RingHom.ker ψ ≤ P₀ := by
            intro f hf
            have hcoeff_p₀ : ∀ m : ℤ, f.1.coeff m ∈ p₀ := fun m ↦ by
              have hm0 : ((ψ f : E_bar) : LaurentPolynomial R_bar).coeff m = 0 := by
                rw [RingHom.mem_ker.mp hf]; rfl
              rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψ_coeff]
              exact hm0
            let K : ℕ := f.1.coeff.support.sup Int.toNat
            have hfuK : f * (extendedReesInvT I) ^ K =
                ∑ m ∈ f.1.coeff.support,
                  algebraMap R (extendedReesSubalgebra I) (f.1.coeff m) *
                    (extendedReesInvT I) ^ (K - m).toNat := by
              apply Subtype.ext
              rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_extendedReesInvT,
                AddSubmonoidClass.coe_finsetSum, LaurentPolynomial.T_pow]
              conv_lhs => rw [← laurent_sum_support f.1, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_algebraMap_extendedRees,
                coe_extendedReesInvT, LaurentPolynomial.T_pow, mul_assoc, ← LaurentPolynomial.T_add]
              congr 2
              have hmK : m ≤ (K : ℤ) := by
                rcases le_or_gt m 0 with hm0 | hm0
                · omega
                · have hle : m.toNat ≤ K := Finset.le_sup (f := Int.toNat) hm
                  omega
              omega
            have hprod_mem : f * (extendedReesInvT I) ^ K ∈ P₀ := by
              rw [hfuK]
              refine P₀.sum_mem fun m _ ↦ P₀.mul_mem_right _ (hcoeff_p₀ m)
            exact (hP₀_prime.mul_mem_iff_mem_or_mem.mp hprod_mem).resolve_right
              (fun huK ↦ hu_not_P₀ (hP₀_prime.mem_of_pow_mem K huK))
          have hmap_prime : ∀ i : Fin (l.length + 1), ((l i).asIdeal.map ψ).IsPrime := fun i ↦ by
            have hle_i : RingHom.ker ψ ≤ (l i).asIdeal :=
              hker_le.trans (hP₀_le.trans ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
                (l.monotone (Fin.zero_le i))))
            exact Ideal.map_isPrime_of_surjective hψ_surj hle_i
          let l_bar : LTSeries (PrimeSpectrum E_bar) :=
            { length := l.length
              toFun i := ⟨(l i).asIdeal.map ψ, hmap_prime i⟩
              step i := by
                have hlt : (l (Fin.castSucc i)).asIdeal < (l i.succ).asIdeal := l.step i
                change (⟨(l (Fin.castSucc i)).asIdeal.map ψ, _⟩ : PrimeSpectrum E_bar) <
                  ⟨(l i.succ).asIdeal.map ψ, _⟩
                rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
                refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
                have hle_1 : RingHom.ker ψ ≤ (l (Fin.castSucc i)).asIdeal :=
                  hker_le.trans (hP₀_le.trans ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
                    (l.monotone (Fin.zero_le _))))
                have hle_2 : RingHom.ker ψ ≤ (l i.succ).asIdeal := hle_1.trans hlt.le
                have hcomap := congrArg (Ideal.comap ψ) heq
                rwa [Ideal.comap_map_of_surjective ψ hψ_surj,
                  Ideal.comap_map_of_surjective ψ hψ_surj, ← RingHom.ker_eq_comap_bot ψ,
                  sup_eq_left.mpr hle_1, sup_eq_left.mpr hle_2] at hcomap }
          have hlen_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim E_bar := by
            have : Nonempty (PrimeSpectrum E_bar) := ⟨l_bar.head⟩
            rw [ringKrullDim, Order.krullDim_eq_iSup_length]
            exact WithBot.coe_le_coe.mpr
              (le_iSup (fun p : LTSeries (PrimeSpectrum E_bar) ↦ (p.length : ℕ∞)) l_bar)
          have hdim_R_bar : ringKrullDim R_bar ≤ (d : WithBot ℕ∞) := by
            calc ringKrullDim R_bar ≤ ringKrullDim R :=
                  ringKrullDim_le_of_surjective (Ideal.Quotient.mk p₀) Ideal.Quotient.mk_surjective
              _ = (d : WithBot ℕ∞) := hR_dim
          exact WithBot.coe_le_coe.mp
            (hlen_le.trans (ringKrullDim_extendedRees_domain_le d hdim_R_bar I_bar))

end ExtendedReesDim

end Papers.arxiv_2401_02751
