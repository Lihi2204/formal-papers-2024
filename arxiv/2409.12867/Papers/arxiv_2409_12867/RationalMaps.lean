module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Papers.arxiv_2409_12867.AnalyticAndAlgebraicMaps
import PaperLib.RingTheory.UniqueFactorizationDomain.Nagata
import PaperLib.RingTheory.UniqueFactorizationDomain.Retract
import TauCeti.Algebra.MonoidAlgebra.Units
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Rational Maps and Laurent UFD Structure (`arXiv:2409.12867v1`)

This module formalizes §3.2, Proposition 1.6, and Exercise 5.3 of Vahagn Aslanyan,
*Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867v1`), together
with the repaired univariate formulation and counterexample documented in
`README.md#formalization-notes`. All results use only standard Lean axioms.

## Main results
- `laurent_uniqueFactorizationMonoid`, `laurent_isUnit_iff`, `isRelPrime_mvPolyToLaurent`,
  `laurentStar`, `prop_1_6_part1_conj_num`, `prop_1_6_part1_conj_den`, `prop_1_6_part2_laurent`,
  `prop_1_6_part2`, `prop_1_6_univariate`, `prop_1_6_univariate_unrepaired_counterexample`:
  Laurent polynomial UFD/unit structure and Proposition 1.6.
- `exercise_5_3`: non-surjective circle-preserving rational map.
-/

public section

namespace Papers.arxiv_2409_12867

open PaperLib

/-! ### Section 3: Laurent Polynomial UFD, Proposition 1.6, and Erratum 4 -/

/-- `ℂ[z₁^{±1}, …, zₙ^{±1}]` (`AddMonoidAlgebra ℂ (Fin n → ℤ)`) is a unique factorization
monoid (`tori.tex:520`). -/
theorem laurent_uniqueFactorizationMonoid (n : ℕ) :
    UniqueFactorizationMonoid (AddMonoidAlgebra ℂ (Fin n → ℤ)) := by
  have hufm : UniqueFactorizationMonoid (AddMonoidAlgebra ℂ (Fin n →₀ ℤ)) :=
    (AddMonoidAlgebra.uniqueFactorizationMonoid_finsupp_int_iff (R := ℂ) (ι := Fin n)).2
      inferInstance
  let e : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n →₀ ℤ) :=
    AddMonoidAlgebra.domCongr ℂ ℂ Finsupp.addEquivFunOnFinite.symm
  exact e.symm.toMulEquiv.uniqueFactorizationMonoid hufm

/-- Units of `AddMonoidAlgebra ℂ (Fin n → ℤ)` are precisely nonzero scalar multiples of Laurent
monomials (`tori.tex:524`). -/
theorem laurent_isUnit_iff {n : ℕ} {f : AddMonoidAlgebra ℂ (Fin n → ℤ)} :
    IsUnit f ↔ ∃ (β : ℂˣ) (t : Fin n → ℤ), f = AddMonoidAlgebra.single t (β : ℂ) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(AddMonoidAlgebra.unitsEquiv u).1, (AddMonoidAlgebra.unitsEquiv u).2.toAdd, ?_⟩
    exact AddMonoidAlgebra.val_eq_single_unitsEquiv u
  · rintro ⟨β, t, rfl⟩
    let u := AddMonoidAlgebra.unitsSingle (R := ℂ) (M := Fin n → ℤ)
      (β, Multiplicative.ofAdd (AddUnits.mk t (-t) (add_neg_cancel t) (neg_add_cancel t)))
    refine ⟨u, ?_⟩
    simp [u]

private lemma mvPolyToLaurent_monomial {n : ℕ} (e : Fin n →₀ ℕ) (c : ℂ) :
    MultiplicativeTorus.mvPolyToLaurent (Fin n) (MvPolynomial.monomial e c) =
      AddMonoidAlgebra.single (fun i ↦ (e i : ℤ)) c := by
  induction e using Finsupp.induction with
  | zero =>
    have h0 : (fun i : Fin n ↦ ((0 : Fin n →₀ ℕ) i : ℤ)) = 0 := by ext i; simp
    rw [h0, MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  | single_add k m f hkf hm0 ih =>
    have hexp : (fun i : Fin n ↦ ((Finsupp.single k m + f) i : ℤ)) =
        m • (Pi.single k (1 : ℤ) : Fin n → ℤ) + fun i ↦ (f i : ℤ) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    have hpow :
        (AddMonoidAlgebra.single (Pi.single k (1 : ℤ) : Fin n → ℤ) (1 : ℂ)) ^ m =
          AddMonoidAlgebra.single (m • (Pi.single k (1 : ℤ) : Fin n → ℤ)) (1 : ℂ) := by
      rw [AddMonoidAlgebra.single_pow, one_pow]
    have hmon : MvPolynomial.monomial (Finsupp.single k m + f) c =
        MvPolynomial.X k ^ m * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_pow, ih, MultiplicativeTorus.mvPolyToLaurent_X, hpow,
      AddMonoidAlgebra.single_mul_single, one_mul, hexp]

private lemma mvPolyToLaurent_coeff_natExp {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (e : Fin n →₀ ℕ) :
    (MultiplicativeTorus.mvPolyToLaurent (Fin n) p).coeff (fun i ↦ (e i : ℤ)) = p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
    by_cases hde : d = e
    · subst hde; simp
    · have hne : (fun i ↦ (d i : ℤ)) ≠ (fun i ↦ (e i : ℤ)) := fun heq ↦
        hde (Finsupp.ext fun i ↦ Nat.cast_injective (congrFun heq i))
      simp [hde, Finsupp.single_eq_of_ne (Ne.symm hne)]
  | add p q hp hq =>
    simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq]

private lemma mvPolyToLaurent_injective (n : ℕ) :
    Function.Injective (MultiplicativeTorus.mvPolyToLaurent (Fin n)) := by
  intro p q hpq
  ext e
  rw [← mvPolyToLaurent_coeff_natExp p e, ← mvPolyToLaurent_coeff_natExp q e, hpq]

private lemma exists_shift_mvPoly_of_laurent {n : ℕ} (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    ∃ (k : ℕ) (num : MvPolynomial (Fin n) ℂ),
      f * AddMonoidAlgebra.single (fun _ ↦ (k : ℤ)) (1 : ℂ) =
        MultiplicativeTorus.mvPolyToLaurent (Fin n) num := by
  let k : ℕ := f.coeff.support.sup fun t ↦ Finset.univ.sup fun i : Fin n ↦ (-t i).toNat
  have hk : ∀ t ∈ f.coeff.support, ∀ i : Fin n, 0 ≤ t i + (k : ℤ) := fun t ht i ↦ by
    have hle : (-t i).toNat ≤ k :=
      le_trans (Finset.le_sup (f := fun i : Fin n ↦ (-t i).toNat) (Finset.mem_univ i))
        (Finset.le_sup (f := fun t ↦ Finset.univ.sup fun i : Fin n ↦ (-t i).toNat) ht)
    omega
  let num : MvPolynomial (Fin n) ℂ := ∑ t ∈ f.coeff.support,
    MvPolynomial.monomial
      (Finsupp.onFinset Finset.univ (fun i ↦ (t i + (k : ℤ)).toNat) (fun _ _ ↦ Finset.mem_univ _))
      (f.coeff t)
  refine ⟨k, num, ?_⟩
  have hf_sum : f = ∑ t ∈ f.coeff.support, AddMonoidAlgebra.single t (f.coeff t) :=
    f.sum_coeff_single.symm
  conv_lhs => rw [hf_sum, Finset.sum_mul]
  simp only [num, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1; ext i
  have hnn := hk t ht i
  change t i + (k : ℤ) = ↑((t i + (k : ℤ)).toNat)
  omega

private lemma isRelPrime_map_of_isLocalization {R N : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing N] [Algebra R N] (S : Submonoid R)
    (hS0 : S ≤ nonZeroDivisors R) [IsLocalization S N] {p q : R} (hpq : IsRelPrime p q) :
    IsRelPrime (algebraMap R N p) (algebraMap R N q) := by
  intro d hdp hdq
  obtain ⟨⟨d₁, u₀⟩, hd⟩ := IsLocalization.surj S d
  have hd_assoc : Associated d (algebraMap R N d₁) :=
    ⟨((IsLocalization.map_units N u₀).unit : Nˣ), hd⟩
  suffices hunit : IsUnit (algebraMap R N d₁) from hd_assoc.isUnit_iff.2 hunit
  have hd₁_dvd_p : algebraMap R N d₁ ∣ algebraMap R N p := hd_assoc.symm.dvd.trans hdp
  have hd₁_dvd_q : algebraMap R N d₁ ∣ algebraMap R N q := hd_assoc.symm.dvd.trans hdq
  obtain ⟨a, ha⟩ := hd₁_dvd_p
  obtain ⟨b, hb⟩ := hd₁_dvd_q
  obtain ⟨⟨a₁, u₁⟩, ha₁⟩ := IsLocalization.surj S a
  obtain ⟨⟨b₁, u₂⟩, hb₁⟩ := IsLocalization.surj S b
  dsimp only at ha₁ hb₁
  have hp_eq : (u₁ : R) * p = d₁ * a₁ := by
    apply IsLocalization.injective N hS0
    calc algebraMap R N ((u₁ : R) * p) = algebraMap R N p * algebraMap R N u₁ := by
          rw [map_mul, mul_comm]
      _ = algebraMap R N d₁ * (a * algebraMap R N u₁) := by rw [ha]; ring
      _ = algebraMap R N (d₁ * a₁) := by rw [ha₁, ← map_mul]
  have hq_eq : (u₂ : R) * q = d₁ * b₁ := by
    apply IsLocalization.injective N hS0
    calc algebraMap R N ((u₂ : R) * q) = algebraMap R N q * algebraMap R N u₂ := by
          rw [map_mul, mul_comm]
      _ = algebraMap R N d₁ * (b * algebraMap R N u₂) := by rw [hb]; ring
      _ = algebraMap R N (d₁ * b₁) := by rw [hb₁, ← map_mul]
  by_cases hd₁0 : d₁ = 0
  · subst hd₁0
    have hp0 : (u₁ : R) * p = 0 := by simpa using hp_eq
    have hpz : p = 0 := (mul_eq_zero.1 hp0).resolve_left (nonZeroDivisors.ne_zero (hS0 u₁.2))
    subst hpz
    exact isUnit_of_dvd_unit ⟨b, hb⟩ ((isRelPrime_zero_left.1 hpq).map (algebraMap R N))
  · have hfac : Associated (UniqueFactorizationMonoid.factors d₁).prod d₁ :=
      UniqueFactorizationMonoid.factors_prod hd₁0
    rw [← (hfac.map (algebraMap R N)).isUnit_iff, map_multiset_prod]
    refine Multiset.prod_induction (fun x ↦ IsUnit x) _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hrirr : Irreducible r := UniqueFactorizationMonoid.irreducible_of_factor r hr
    have hrprime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hrirr
    have hrdvd : r ∣ d₁ := (Multiset.dvd_prod hr).trans hfac.dvd
    have hrp : r ∣ (u₁ : R) * p := hrdvd.trans ⟨a₁, hp_eq⟩
    have hrq : r ∣ (u₂ : R) * q := hrdvd.trans ⟨b₁, hq_eq⟩
    have hnot : ¬ (r ∣ p ∧ r ∣ q) := fun ⟨h1, h2⟩ ↦ hrirr.not_isUnit (hpq h1 h2)
    rcases hrprime.dvd_or_dvd hrp with hru₁ | hrp'
    · exact isUnit_of_dvd_unit (map_dvd (algebraMap R N) hru₁) (IsLocalization.map_units N u₁)
    · rcases hrprime.dvd_or_dvd hrq with hru₂ | hrq'
      · exact isUnit_of_dvd_unit (map_dvd (algebraMap R N) hru₂) (IsLocalization.map_units N u₂)
      · exact absurd ⟨hrp', hrq'⟩ hnot

/-- Coprimality in `ℂ[z₁, …, zₙ]` descends to coprimality in `ℂ[z₁^{±1}, …, zₙ^{±1}]`. -/
theorem isRelPrime_mvPolyToLaurent {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} (hpq : IsRelPrime p q) :
    IsRelPrime (MultiplicativeTorus.mvPolyToLaurent (Fin n) p)
      (MultiplicativeTorus.mvPolyToLaurent (Fin n) q) := by
  let := (MultiplicativeTorus.mvPolyToLaurent (Fin n)).toRingHom.toAlgebra
  let s₀ : MvPolynomial (Fin n) ℂ := ∏ i : Fin n, MvPolynomial.X i
  have hs₀_ne : s₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ MvPolynomial.X_ne_zero i
  have hs₀_mem : Submonoid.powers s₀ ≤ nonZeroDivisors (MvPolynomial (Fin n) ℂ) := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hs₀_ne)
  have hs₀_laurent : MultiplicativeTorus.mvPolyToLaurent (Fin n) s₀ =
      AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) (1 : ℂ) := by
    simp only [s₀, map_prod, MultiplicativeTorus.mvPolyToLaurent_X]
    have hprod : ∀ s : Finset (Fin n),
        ∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) =
          AddMonoidAlgebra.single (∑ i ∈ s, Pi.single i (1 : ℤ)) (1 : ℂ) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, ih, AddMonoidAlgebra.single_mul_single, one_mul,
          Finset.sum_insert hi]
    rw [hprod Finset.univ]
    congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hloc : IsLocalization (Submonoid.powers s₀) (AddMonoidAlgebra ℂ (Fin n → ℤ)) := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨x, k, rfl⟩
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        hs₀_laurent]
      exact (laurent_isUnit_iff.2 ⟨1, fun _ ↦ 1, rfl⟩).pow k
    · intro f
      obtain ⟨k, num, hnum⟩ := exists_shift_mvPoly_of_laurent f
      refine ⟨⟨num, ⟨s₀ ^ k, k, rfl⟩⟩, ?_⟩
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        hs₀_laurent]
      have hs₀_pow : (AddMonoidAlgebra.single (fun _ : Fin n ↦ (1 : ℤ)) (1 : ℂ)) ^ k =
          AddMonoidAlgebra.single (fun _ : Fin n ↦ (k : ℤ)) (1 : ℂ) := by
        rw [AddMonoidAlgebra.single_pow, one_pow]
        congr 1; ext i; simp
      rw [hs₀_pow, hnum]
    · intro x y hxy
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hxy
      exact ⟨1, by simp [mvPolyToLaurent_injective n hxy]⟩
  exact isRelPrime_map_of_isLocalization (Submonoid.powers s₀) hs₀_mem hpq

/-- Coefficientwise complex conjugation composed with exponent inversion `t ↦ -t` on
`AddMonoidAlgebra ℂ (Fin n → ℤ)` (`tori.tex:518`). -/
noncomputable def laurentStar {n : ℕ} :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →+* AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  AddMonoidAlgebra.liftNCRingHom
    ((AddMonoidAlgebra.singleZeroRingHom : ℂ →+* AddMonoidAlgebra ℂ (Fin n → ℤ)).comp
      (starRingEnd ℂ))
    { toFun := fun x ↦ AddMonoidAlgebra.single (-x.toAdd) (1 : ℂ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; abel }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem laurentStar_single {n : ℕ} (t : Fin n → ℤ) (c : ℂ) :
    laurentStar (AddMonoidAlgebra.single t c) = AddMonoidAlgebra.single (-t) (starRingEnd ℂ c) := by
  rw [laurentStar, AddMonoidAlgebra.liftNCRingHom_single]
  simp [AddMonoidAlgebra.single_mul_single]

@[simp]
theorem laurentStar_laurentStar {n : ℕ} (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentStar (laurentStar f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single t c => simp

private lemma laurentEvalAlgHom_laurentStar_mvPolyToLaurent {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ nonzeroTorus n) (p : MvPolynomial (Fin n) ℂ) :
    MultiplicativeTorus.laurentEvalAlgHom (fun i ↦ (mem_nonzeroTorus_iff.1 hz) i)
        (laurentStar (MultiplicativeTorus.mvPolyToLaurent (Fin n) p)) =
      MvPolynomial.eval (invTuple z) (conjMvPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one,
      laurentStar_single, neg_zero, MultiplicativeTorus.laurentEvalAlgHom_single,
      MultiplicativeTorus.laurentEval_zero, mul_one, conjMvPoly_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, conjMvPoly_def (p + q), map_add, MvPolynomial.eval_add,
      ← conjMvPoly_def p, ← conjMvPoly_def q]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MultiplicativeTorus.mvPolyToLaurent_X,
      laurentStar_single, map_one, MultiplicativeTorus.laurentEvalAlgHom_single, one_mul,
      conjMvPoly_def (p * MvPolynomial.X i), map_mul, MvPolynomial.map_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, invTuple_apply, ← conjMvPoly_def p]
    congr 1
    simp [MultiplicativeTorus.laurentEval_def, Pi.single_apply]

/-- Proposition 1.6, Part 1 (`tori.tex:278`): `p̄(z) / p(z⁻¹)` maps `𝕊₁^n` (off its pole locus)
to `𝕊₁`. -/
theorem prop_1_6_part1_conj_num {n : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    ∀ z ∈ unitTorus n, MvPolynomial.eval (invTuple z) p ≠ 0 →
      MvPolynomial.eval z (conjMvPoly p) / MvPolynomial.eval (invTuple z) p ∈ unitCircle := by
  intro z hz hden
  rw [mem_unitTorus_iff] at hz
  have hinv_conj : invTuple z = conjTuple z := by
    ext i; rw [invTuple_apply, conjTuple_apply]
    exact (star_eq_inv_of_mem_unitCircle (hz i)).symm
  rw [hinv_conj] at hden ⊢
  rw [eval_conjMvPoly, mem_unitCircle_iff, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 hden)]

/-- Proposition 1.6, Part 1 (`tori.tex:506`): `p(z) / p̄(z⁻¹)` maps `𝕊₁^n` (off its pole locus)
to `𝕊₁`. -/
theorem prop_1_6_part1_conj_den {n : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    ∀ z ∈ unitTorus n, MvPolynomial.eval (invTuple z) (conjMvPoly p) ≠ 0 →
      MvPolynomial.eval z p / MvPolynomial.eval (invTuple z) (conjMvPoly p) ∈ unitCircle := by
  intro z hz hden
  rw [mem_unitTorus_iff] at hz
  have hinv_conj : invTuple z = conjTuple z := by
    ext i; rw [invTuple_apply, conjTuple_apply]
    exact (star_eq_inv_of_mem_unitCircle (hz i)).symm
  rw [hinv_conj, eval_conjMvPoly, conjTuple_conjTuple] at hden ⊢
  rw [mem_unitCircle_iff, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (star_ne_zero.1 hden))]

/-- Laurent-polynomial form of Proposition 1.6, Part 2 (`tori.tex:518-525`): if `p / q` maps
`𝕊₁^n` (away from zeros of `q`) to `𝕊₁` with `p, q` coprime and `q ≠ 0`, then `p ≠ 0` and
`q = β * z^t * p̄(z⁻¹)` in `AddMonoidAlgebra ℂ (Fin n → ℤ)` with `‖β‖ = 1`. -/
theorem prop_1_6_part2_laurent {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0)
    (hpq : IsRelPrime p q)
    (hr : ∀ z ∈ unitTorus n, MvPolynomial.eval z q ≠ 0 →
      MvPolynomial.eval z p / MvPolynomial.eval z q ∈ unitCircle) :
    p ≠ 0 ∧ ∃ (β : ℂˣ) (t : Fin n → ℤ), (β : ℂ) ∈ unitCircle ∧
      MultiplicativeTorus.mvPolyToLaurent (Fin n) q =
        AddMonoidAlgebra.single t (β : ℂ) *
          laurentStar (MultiplicativeTorus.mvPolyToLaurent (Fin n) p) := by
  have hz₀ : ∃ z₀ ∈ unitTorus n, MvPolynomial.eval z₀ q ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hq (eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) q fun z hz ↦
      hnone z (mem_unitTorus_iff.2 fun i ↦ hz i (Set.mem_univ i)))
  obtain ⟨z₀, hz₀T, hqz₀⟩ := hz₀
  have hpz₀ : MvPolynomial.eval z₀ p ≠ 0 := by
    have hr0 := hr z₀ hz₀T hqz₀
    intro hp0
    rw [hp0, zero_div, mem_unitCircle_iff, norm_zero] at hr0
    norm_num at hr0
  have hp0 : p ≠ 0 := fun h ↦ hpz₀ (by simp [h])
  refine ⟨hp0, ?_⟩
  have hopen_q : IsOpen {z : Fin n → ℂ | MvPolynomial.eval z q ≠ 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval q) continuous_const).isOpen_compl
  let U0 : Set (Fin n → ℂ) := {z | MvPolynomial.eval z q ≠ 0} ∩ nonzeroTorus n
  have hU0_open : IsOpen U0 := hopen_q.inter (isOpen_nonzeroTorus n)
  obtain ⟨δ, hδpos, hδball⟩ :=
    Metric.isOpen_iff.1 hU0_open z₀ ⟨hqz₀, unitTorus_subset_nonzeroTorus n hz₀T⟩
  let B := Metric.ball z₀ δ
  have hB_nz : ∀ z ∈ B, z ∈ nonzeroTorus n := fun z hz ↦ (hδball hz).2
  let h : (Fin n → ℂ) → ℂ := fun z ↦
    MvPolynomial.eval z p * MvPolynomial.eval (invTuple z) (conjMvPoly p) -
      MvPolynomial.eval z q * MvPolynomial.eval (invTuple z) (conjMvPoly q)
  have h_an : AnalyticOnNhd ℂ h B := by
    have han_eval : ∀ r : MvPolynomial (Fin n) ℂ,
        AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval z r) Set.univ := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simpa using analyticOnNhd_const
      | add a b ha hb =>
        have heq : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (a + b)) =
            (fun z ↦ MvPolynomial.eval z a) + (fun z ↦ MvPolynomial.eval z b) :=
          funext fun z ↦ map_add _ _ _
        rw [heq]
        exact ha.add hb
      | mul_X a i ha =>
        have hproj : AnalyticOnNhd ℂ (fun z : Fin n → ℂ ↦ z i) Set.univ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticOnNhd Set.univ
        have heq : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (a * MvPolynomial.X i)) =
            fun z ↦ MvPolynomial.eval z a * z i :=
          funext fun z ↦ by simp only [map_mul, MvPolynomial.eval_X]
        rw [heq]
        exact ha.mul hproj
    have h1 := (han_eval p).mono (Set.subset_univ B)
    have h2 := ((han_eval (conjMvPoly p)).mono (Set.subset_univ _)).comp
      ((analyticOnNhd_invTuple n).mono fun z hz ↦ hB_nz z hz) (fun _ _ ↦ Set.mem_univ _)
    have h3 := (han_eval q).mono (Set.subset_univ B)
    have h4 := ((han_eval (conjMvPoly q)).mono (Set.subset_univ _)).comp
      ((analyticOnNhd_invTuple n).mono fun z hz ↦ hB_nz z hz) (fun _ _ ↦ Set.mem_univ _)
    exact (h1.mul h2).sub (h3.mul h4)
  have h_zero_T : ∀ z ∈ B ∩ unitTorus n, h z = 0 := by
    intro z ⟨hzB, hzT⟩
    have hqz : MvPolynomial.eval z q ≠ 0 := (hδball hzB).1
    have hmul1 : (MvPolynomial.eval z p / MvPolynomial.eval z q) *
        starRingEnd ℂ (MvPolynomial.eval z p / MvPolynomial.eval z q) = 1 :=
      mem_unitCircle_iff_mul_star_eq_one.1 (hr z hzT hqz)
    have hinv_conj : invTuple z = conjTuple z := by
      ext i; rw [invTuple_apply, conjTuple_apply]
      exact (star_eq_inv_of_mem_unitCircle ((mem_unitTorus_iff.1 hzT) i)).symm
    have hev_p : MvPolynomial.eval (invTuple z) (conjMvPoly p) =
        starRingEnd ℂ (MvPolynomial.eval z p) := by
      rw [hinv_conj, eval_conjMvPoly, conjTuple_conjTuple]
    have hev_q : MvPolynomial.eval (invTuple z) (conjMvPoly q) =
        starRingEnd ℂ (MvPolynomial.eval z q) := by
      rw [hinv_conj, eval_conjMvPoly, conjTuple_conjTuple]
    dsimp [h]
    rw [hev_p, hev_q]
    rw [map_div₀] at hmul1
    have hq_star : starRingEnd ℂ (MvPolynomial.eval z q) ≠ 0 := star_ne_zero.2 hqz
    have hmul_eq : MvPolynomial.eval z p * starRingEnd ℂ (MvPolynomial.eval z p) =
        MvPolynomial.eval z q * starRingEnd ℂ (MvPolynomial.eval z q) := by
      calc MvPolynomial.eval z p * starRingEnd ℂ (MvPolynomial.eval z p)
          = ((MvPolynomial.eval z p / MvPolynomial.eval z q) *
              (starRingEnd ℂ (MvPolynomial.eval z p) / starRingEnd ℂ (MvPolynomial.eval z q))) *
              (MvPolynomial.eval z q * starRingEnd ℂ (MvPolynomial.eval z q)) := by
            field_simp [hqz, hq_star]
        _ = 1 * (MvPolynomial.eval z q * starRingEnd ℂ (MvPolynomial.eval z q)) := by rw [hmul1]
        _ = _ := one_mul _
    rw [hmul_eq, sub_self]
  have hB_zero : ∀ z ∈ B, h z = 0 :=
    analyticOnNhd_eqOn_zero_of_unitTorus Metric.isOpen_ball (convex_ball z₀ δ).isPreconnected
      ⟨z₀, Metric.mem_ball_self hδpos, hz₀T⟩ h_an h_zero_T
  let Lp := MultiplicativeTorus.mvPolyToLaurent (Fin n) p
  let Lq := MultiplicativeTorus.mvPolyToLaurent (Fin n) q
  let Δ : AddMonoidAlgebra ℂ (Fin n → ℤ) := Lp * laurentStar Lp - Lq * laurentStar Lq
  have hΔ_eval : ∀ z ∈ B, ∀ hz : z ∈ nonzeroTorus n,
      MultiplicativeTorus.laurentEvalAlgHom (fun i ↦ (mem_nonzeroTorus_iff.1 hz) i) Δ = 0 := by
    intro z hzB hz
    dsimp only [Δ, Lp, Lq, h]
    rw [map_sub, map_mul, map_mul, MultiplicativeTorus.laurentEvalAlgHom_mvPolyToLaurent,
      laurentEvalAlgHom_laurentStar_mvPolyToLaurent hz,
      MultiplicativeTorus.laurentEvalAlgHom_mvPolyToLaurent,
      laurentEvalAlgHom_laurentStar_mvPolyToLaurent hz]
    exact hB_zero z hzB
  have hΔ0 : Δ = 0 := by
    obtain ⟨k, D_poly, hD_map⟩ := exists_shift_mvPoly_of_laurent Δ
    have hD_zero_B : ∀ z ∈ B, MvPolynomial.eval z D_poly = 0 := by
      intro z hzB
      have hz := hB_nz z hzB
      rw [← MultiplicativeTorus.laurentEvalAlgHom_mvPolyToLaurent
        (fun i ↦ (mem_nonzeroTorus_iff.1 hz) i), ← hD_map, map_mul, hΔ_eval z hzB hz, zero_mul]
    have hD0 : D_poly = 0 := by
      let S_ball : Fin n → Set ℂ := fun i ↦ Metric.ball (z₀ i) δ
      have hS_inf : ∀ i : Fin n, (S_ball i).Infinite := fun i ↦ by
        let seq : ℕ → ℂ := fun m ↦ z₀ i + ((δ / ((m : ℝ) + 2) : ℝ) : ℂ)
        have hinj : Function.Injective seq := fun m₁ m₂ heq ↦ by
          have h1 : δ / ((m₁ : ℝ) + 2) = δ / ((m₂ : ℝ) + 2) :=
            Complex.ofReal_injective (add_left_cancel heq)
          have h2 : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := by
            have hc := (div_eq_div_iff (by positivity : (m₁ : ℝ) + 2 ≠ 0)
              (by positivity : (m₂ : ℝ) + 2 ≠ 0)).1 h1
            nlinarith [hδpos]
          exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
        refine (Set.infinite_range_of_injective hinj).mono ?_
        rintro _ ⟨m, rfl⟩
        dsimp only [S_ball, seq]
        rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hδpos (by positivity))]
        have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
        exact div_lt_self hδpos (by linarith)
      refine eval_eq_zero_of_pi_infinite hS_inf D_poly fun z hz ↦ hD_zero_B z ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
      intro i
      exact hz i (Set.mem_univ i)
    have hmul0 : AddMonoidAlgebra.single (fun _ : Fin n ↦ (k : ℤ)) (1 : ℂ) * Δ = 0 := by
      rw [mul_comm, hD_map, hD0, map_zero]
    have hu : IsUnit (AddMonoidAlgebra.single (fun _ ↦ (k : ℤ)) (1 : ℂ) :
        AddMonoidAlgebra ℂ (Fin n → ℤ)) := laurent_isUnit_iff.2 ⟨1, fun _ ↦ k, rfl⟩
    exact hu.mul_right_eq_zero.1 hmul0
  have hL_eq : Lp * laurentStar Lp = Lq * laurentStar Lq := sub_eq_zero.1 hΔ0
  have _ : UniqueFactorizationMonoid (AddMonoidAlgebra ℂ (Fin n → ℤ)) :=
    laurent_uniqueFactorizationMonoid n
  have hrel : IsRelPrime Lp Lq := isRelPrime_mvPolyToLaurent hpq
  have hdvd : Lp ∣ laurentStar Lq :=
    hrel.dvd_of_dvd_mul_left ⟨laurentStar Lp, by rw [← hL_eq, mul_comm]⟩
  obtain ⟨f, hf⟩ := hdvd
  have hLp_ne : Lp ≠ 0 := fun h ↦ hp0 (mvPolyToLaurent_injective n (by simp [Lp, h]))
  have hLq_ne : Lq ≠ 0 := fun h ↦ hq (mvPolyToLaurent_injective n (by simp [Lq, h]))
  have hstar_Lp : laurentStar Lp = Lq * f := by
    apply mul_left_cancel₀ hLp_ne
    calc Lp * laurentStar Lp = Lq * (Lp * f) := by rw [hL_eq, hf]
      _ = Lp * (Lq * f) := by rw [← mul_assoc, mul_comm Lq Lp, mul_assoc]
  have hLq_eq : Lq = (laurentStar f * f) * Lq := by
    calc Lq = laurentStar (laurentStar Lq) := (laurentStar_laurentStar Lq).symm
      _ = laurentStar Lp * laurentStar f := by rw [hf, map_mul]
      _ = (laurentStar f * f) * Lq := by rw [hstar_Lp]; ring
  have hmul1 : laurentStar f * f = 1 := by
    apply mul_right_cancel₀ hLq_ne
    rw [one_mul]
    exact hLq_eq.symm
  have hfu_inv : IsUnit (laurentStar f) :=
    ⟨⟨laurentStar f, f, hmul1, by rw [mul_comm]; exact hmul1⟩, rfl⟩
  obtain ⟨β, t, hstar_f_eq⟩ := laurent_isUnit_iff.1 hfu_inv
  have hLq_form : Lq = AddMonoidAlgebra.single t (β : ℂ) * laurentStar Lp := by
    calc Lq = laurentStar (laurentStar Lq) := (laurentStar_laurentStar Lq).symm
      _ = laurentStar f * laurentStar Lp := by rw [hf, map_mul, mul_comm]
      _ = AddMonoidAlgebra.single t (β : ℂ) * laurentStar Lp := by rw [hstar_f_eq]
  refine ⟨β, t, ?_, hLq_form⟩
  have hz₀nz := unitTorus_subset_nonzeroTorus n hz₀T
  have hev_eq := congrArg (MultiplicativeTorus.laurentEvalAlgHom
    (fun i ↦ (mem_nonzeroTorus_iff.1 hz₀nz) i)) hLq_form
  simp only [Lq, Lp, map_mul, MultiplicativeTorus.laurentEvalAlgHom_mvPolyToLaurent,
    MultiplicativeTorus.laurentEvalAlgHom_single,
    laurentEvalAlgHom_laurentStar_mvPolyToLaurent hz₀nz] at hev_eq
  have hinv_conj : invTuple z₀ = conjTuple z₀ := by
    ext i; rw [invTuple_apply, conjTuple_apply]
    exact (star_eq_inv_of_mem_unitCircle ((mem_unitTorus_iff.1 hz₀T) i)).symm
  rw [hinv_conj, eval_conjMvPoly, conjTuple_conjTuple] at hev_eq
  have hnorm_eq := congrArg norm hev_eq
  rw [norm_mul, norm_mul, MultiplicativeTorus.norm_laurentEval_eq_one
    (fun i ↦ mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hz₀T) i)), mul_one,
    Complex.norm_conj] at hnorm_eq
  have hnorm_pq : ‖MvPolynomial.eval z₀ p‖ = ‖MvPolynomial.eval z₀ q‖ := by
    have hr0 := mem_unitCircle_iff.1 (hr z₀ hz₀T hqz₀)
    rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hqz₀)] at hr0
  rw [hnorm_pq] at hnorm_eq
  rw [mem_unitCircle_iff]
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hqz₀) (by linarith [hnorm_eq])

/-- Proposition 1.6, Part 2 (`tori.tex:278-279, 505-507`): every rational function `p / q`
mapping `𝕊₁^n` (away from zeros of `q`) to `𝕊₁` is of the form `β z^t (p(z) / p̄(z⁻¹))` with
`β ∈ 𝕊₁` and `t ∈ ℤ^n`. -/
theorem prop_1_6_part2 {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0)
    (hpq : IsRelPrime p q)
    (hr : ∀ z ∈ unitTorus n, MvPolynomial.eval z q ≠ 0 →
      MvPolynomial.eval z p / MvPolynomial.eval z q ∈ unitCircle) :
    p ≠ 0 ∧ ∃ (β : ℂ) (t : Fin n → ℤ), β ∈ unitCircle ∧
      ∀ z ∈ nonzeroTorus n, MvPolynomial.eval z q ≠ 0 →
        MvPolynomial.eval (invTuple z) (conjMvPoly p) ≠ 0 →
        MvPolynomial.eval z p / MvPolynomial.eval z q =
          β * monomialTuple z t *
            (MvPolynomial.eval z p / MvPolynomial.eval (invTuple z) (conjMvPoly p)) := by
  obtain ⟨hp0, β₀, t₀, hβ₀T, hLq⟩ := prop_1_6_part2_laurent hq hpq hr
  refine ⟨hp0, (β₀ : ℂ)⁻¹, -t₀, inv_mem_unitCircle hβ₀T, fun z hz hqz hden ↦ ?_⟩
  have hev := congrArg
    (MultiplicativeTorus.laurentEvalAlgHom (fun i ↦ (mem_nonzeroTorus_iff.1 hz) i)) hLq
  simp only [map_mul, MultiplicativeTorus.laurentEvalAlgHom_mvPolyToLaurent,
    MultiplicativeTorus.laurentEvalAlgHom_single,
    laurentEvalAlgHom_laurentStar_mvPolyToLaurent hz] at hev
  rw [hev, monomialTuple_def, MultiplicativeTorus.laurentEval_neg]
  have hmon_ne : MultiplicativeTorus.laurentEval z t₀ ≠ 0 :=
    MultiplicativeTorus.laurentEval_ne_zero (fun i ↦ (mem_nonzeroTorus_iff.1 hz) i) t₀
  field_simp [β₀.ne_zero, hmon_ne, hden]

/-- Repaired univariate Proposition 1.6 (`tori.tex:280-281, 508-509`): any univariate rational
function `p / q` mapping `𝕊₁` to `𝕊₁` is of the form `β z^t ∏ (z - α_k)/(1 - ᾱ_k z)`. -/
theorem prop_1_6_univariate {p q : Polynomial ℂ} (hq : q ≠ 0) (hpq : IsRelPrime p q)
    (hr : ∀ z ∈ unitCircle, q.eval z ≠ 0 → p.eval z / q.eval z ∈ unitCircle) :
    ∃ (β : ℂ) (t : ℤ) (α : Fin p.natDegree → ℂ), β ∈ unitCircle ∧
      ∀ z : ℂ, z ≠ 0 → q.eval z ≠ 0 → (∀ k, 1 - starRingEnd ℂ (α k) * z ≠ 0) →
        p.eval z / q.eval z =
          β * z ^ t * ∏ k : Fin p.natDegree, (z - α k) / (1 - starRingEnd ℂ (α k) * z) := by
  let φ : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    AlgEquiv.ofAlgHom (Polynomial.aeval (MvPolynomial.X 0))
      (MvPolynomial.aeval fun _ ↦ Polynomial.X)
      (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)
      (Polynomial.algHom_ext (by simp))
  have heval_φ : ∀ (r : Polynomial ℂ) (w : Fin 1 → ℂ),
      MvPolynomial.eval w (φ r) = r.eval (w 0) := by
    intro r w
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial k a => simp [φ, Polynomial.aeval_monomial]
  have hQ0 : φ q ≠ 0 := fun h ↦ hq (φ.injective (by simp [h]))
  have hPQ : IsRelPrime (φ p) (φ q) := fun d hdp hdq ↦ by
    have hdp' : φ.symm d ∣ p := by simpa using map_dvd φ.symm.toRingHom hdp
    have hdq' : φ.symm d ∣ q := by simpa using map_dvd φ.symm.toRingHom hdq
    simpa using (hpq hdp' hdq').map φ.toRingHom
  have hrMv : ∀ w ∈ unitTorus 1, MvPolynomial.eval w (φ q) ≠ 0 →
      MvPolynomial.eval w (φ p) / MvPolynomial.eval w (φ q) ∈ unitCircle := by
    intro w hw hqw
    have hqw0 : q.eval (w 0) ≠ 0 := by rwa [← heval_φ]
    rw [heval_φ, heval_φ]
    exact hr (w 0) ((mem_unitTorus_iff.1 hw) 0) hqw0
  obtain ⟨hp0_mv, β₀, t₀, hβ₀T, hform⟩ := prop_1_6_part2 hQ0 hPQ hrMv
  have hp0 : p ≠ 0 := fun h ↦ hp0_mv (by simp [h])
  have hsplit := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  let α : Fin p.natDegree → ℂ := fun k ↦ p.roots.toList[k.1]'(by simp [hcard])
  have hp_prod : ∀ w : ℂ, p.eval w = p.leadingCoeff * ∏ k : Fin p.natDegree, (w - α k) := by
    intro w
    have hfac := hsplit.eq_prod_roots
    have hev := congrArg (Polynomial.eval w) hfac
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hev
    rw [hev]
    congr 1
    have hfn : (Polynomial.eval w ∘ fun x : ℂ ↦ Polynomial.X - Polynomial.C x) =
        fun a : ℂ ↦ w - a := by
      ext a; simp
    rw [hfn, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 ↦ ?_
    simp [α]
  have hlead0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  let β : ℂ := β₀ * (p.leadingCoeff / starRingEnd ℂ p.leadingCoeff)
  have hβT : β ∈ unitCircle := by
    refine mul_mem_unitCircle hβ₀T ?_
    rw [mem_unitCircle_iff, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hlead0)]
  refine ⟨β, t₀ 0 + (p.natDegree : ℤ), α, hβT, fun z hz0 hqz hden ↦ ?_⟩
  let w : Fin 1 → ℂ := fun _ ↦ z
  have hw_nz : w ∈ nonzeroTorus 1 := mem_nonzeroTorus_iff.2 fun _ ↦ hz0
  have hqw' : MvPolynomial.eval w (φ q) ≠ 0 := by simpa [heval_φ, w] using hqz
  have hconj_ev : MvPolynomial.eval (invTuple w) (conjMvPoly (φ p)) =
      starRingEnd ℂ p.leadingCoeff *
        (z⁻¹) ^ p.natDegree * ∏ k : Fin p.natDegree, (1 - starRingEnd ℂ (α k) * z) := by
    rw [eval_conjMvPoly, heval_φ, hp_prod]
    have hconj_inv : conjTuple (invTuple w) 0 = starRingEnd ℂ z⁻¹ := by simp [w]
    rw [hconj_inv, map_mul, map_prod]
    have hprod_eq : ∏ k : Fin p.natDegree, starRingEnd ℂ (starRingEnd ℂ z⁻¹ - α k) =
        (z⁻¹) ^ p.natDegree * ∏ k : Fin p.natDegree, (1 - starRingEnd ℂ (α k) * z) := by
      calc ∏ k : Fin p.natDegree, starRingEnd ℂ (starRingEnd ℂ z⁻¹ - α k)
          = ∏ k : Fin p.natDegree, (z⁻¹ - starRingEnd ℂ (α k)) := by simp [map_sub]
        _ = ∏ k : Fin p.natDegree, (z⁻¹ * (1 - starRingEnd ℂ (α k) * z)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            field_simp [hz0]
        _ = (z⁻¹) ^ p.natDegree * ∏ k : Fin p.natDegree, (1 - starRingEnd ℂ (α k) * z) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    ring
  have hconj_ne : MvPolynomial.eval (invTuple w) (conjMvPoly (φ p)) ≠ 0 := by
    rw [hconj_ev]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 hlead0) (pow_ne_zero _ (inv_ne_zero hz0)))
      (Finset.prod_ne_zero_iff.2 fun k _ ↦ hden k)
  have hres := hform w hw_nz hqw' hconj_ne
  rw [heval_φ, heval_φ] at hres
  change p.eval z / q.eval z = _ at hres
  rw [hres, monomialTuple_def, MultiplicativeTorus.laurentEval_def, Fin.prod_univ_one]
  dsimp [w]
  rw [hconj_ev, hp_prod z, Finset.prod_div_distrib]
  have hzpow : z ^ (t₀ 0 + (p.natDegree : ℤ)) = z ^ (t₀ 0) * z ^ (p.natDegree : ℤ) :=
    zpow_add₀ hz0 _ _
  rw [hzpow, zpow_natCast]
  have hden_prod : ∏ k : Fin p.natDegree, (1 - starRingEnd ℂ (α k) * z) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ hden k
  dsimp [β]
  field_simp [hz0, hlead0, star_ne_zero.2 hlead0, hden_prod]
  have hmul_z : (1 / z) ^ p.natDegree * z ^ p.natDegree = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  rw [mul_assoc (β₀ * ∏ k, (z - α k)), hmul_z, mul_one]

/-- Erratum 4 disproof (`tori.tex:280-281, 508-509`): `r(z) = z⁻¹` fixes `𝕊₁` setwise, yet
cannot be written as a pure Blaschke product `∏ (z - α_k)/(1 - ᾱ_k z)` without a monomial factor
`β z^t`. -/
theorem prop_1_6_univariate_unrepaired_counterexample :
    ¬ ∃ (m : ℕ) (α : Fin m → ℂ),
      ∀ z ∈ unitCircle, (∀ k, 1 - starRingEnd ℂ (α k) * z ≠ 0) →
        z⁻¹ = ∏ k : Fin m, (z - α k) / (1 - starRingEnd ℂ (α k) * z) := by
  rintro ⟨m, α, h⟩
  let Q : Polynomial ℂ := ∏ k : Fin m, (1 - Polynomial.C (starRingEnd ℂ (α k)) * Polynomial.X)
  let P : Polynomial ℂ := Polynomial.X * ∏ k : Fin m, (Polynomial.X - Polynomial.C (α k))
  have hQ0 : Q ≠ 0 := fun h0 ↦ by
    have hc : Q.eval 0 = 0 := by simp [h0]
    simp [Q, Polynomial.eval_prod] at hc
  have hsub_inf : unitCircle \ (Q.roots.toFinset : Set ℂ) ⊆
      {z : ℂ | z ∈ unitCircle ∧ Q.eval z ≠ 0} := fun z ⟨hzT, hnot⟩ ↦
    ⟨hzT, fun hQz ↦ hnot (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hQ0).2 hQz))⟩
  have hinf : ({z : ℂ | z ∈ unitCircle ∧ Q.eval z ≠ 0}).Infinite :=
    (infinite_unitCircle.sdiff Q.roots.toFinset.finite_toSet).mono hsub_inf
  have heq_on : ∀ z ∈ {z : ℂ | z ∈ unitCircle ∧ Q.eval z ≠ 0}, Q.eval z = P.eval z := by
    rintro z ⟨hzT, hQz⟩
    have hden : ∀ k, 1 - starRingEnd ℂ (α k) * z ≠ 0 := fun k hk ↦ by
      apply hQz
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk
    have hz0 := ne_zero_of_mem_unitCircle hzT
    have hz_eq := h z hzT hden
    have hQp0 : (∏ k : Fin m, (1 - starRingEnd ℂ (α k) * z)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ ↦ hden k
    calc Q.eval z = ∏ k : Fin m, (1 - starRingEnd ℂ (α k) * z) := by simp [Q, Polynomial.eval_prod]
      _ = z * (z⁻¹ * ∏ k : Fin m, (1 - starRingEnd ℂ (α k) * z)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      _ = z * ((∏ k : Fin m, (z - α k) / (1 - starRingEnd ℂ (α k) * z)) *
            ∏ k : Fin m, (1 - starRingEnd ℂ (α k) * z)) := by rw [← hz_eq]
      _ = z * ∏ k : Fin m, (z - α k) := by
          rw [Finset.prod_div_distrib, div_mul_cancel₀ _ hQp0]
      _ = P.eval z := by simp [P, Polynomial.eval_prod]
  have hpoly : Q = P := Polynomial.eq_of_infinite_eval_eq Q P (hinf.mono fun z hz ↦ heq_on z hz)
  have h0 := congrArg (Polynomial.eval 0) hpoly
  simp [Q, P, Polynomial.eval_prod] at h0

/-! ### Section 4: Exercise 5.3 (`tori.tex:645`) -/

/-- Exercise 5.3 (`tori.tex:645`): the rational function `((z - 2)(1 - 3z)) / ((1 - 2z)(z - 3))`
is well-defined and non-constant on `𝕊₁`, maps `𝕊₁` into `𝕊₁`, and omits `-1 ∈ 𝕊₁`. -/
theorem exercise_5_3 :
    let r : ℂ → ℂ := fun z ↦ ((z - 2) * (1 - 3 * z)) / ((1 - 2 * z) * (z - 3))
    (∀ z ∈ unitCircle, (1 - 2 * z) * (z - 3) ≠ 0) ∧
      (∀ z ∈ unitCircle, r z ∈ unitCircle) ∧
      r Complex.I ≠ r 1 ∧
      (-1 : ℂ) ∈ unitCircle ∧
      ∀ z ∈ unitCircle, r z ≠ -1 := by
  intro r
  have hden : ∀ z ∈ unitCircle, (1 - 2 * z) * (z - 3) ≠ 0 := by
    intro z hz
    have hnorm : ‖z‖ = 1 := mem_unitCircle_iff.1 hz
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hn := congrArg norm (sub_eq_zero.1 h0).symm
      rw [norm_mul, Complex.norm_ofNat, hnorm, norm_one] at hn
      norm_num at hn
    · intro h0
      have hn := congrArg norm (sub_eq_zero.1 h0)
      rw [hnorm] at hn
      norm_num at hn
  refine ⟨hden, fun z hz ↦ ?_, ?_, ?_, fun z hz hr1 ↦ ?_⟩
  · have hzsq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_unitCircle_iff.1 hz, one_pow]
    have hid₁ : Complex.normSq (z - 2) - Complex.normSq (1 - 2 * z) =
        3 * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hid₂ : Complex.normSq (1 - 3 * z) - Complex.normSq (z - 3) =
        8 * (Complex.normSq z - 1) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hzsq, sub_self, mul_zero, sub_eq_zero] at hid₁ hid₂
    have hsq : Complex.normSq ((z - 2) * (1 - 3 * z)) =
        Complex.normSq ((1 - 2 * z) * (z - 3)) := by
      rw [Complex.normSq_mul, Complex.normSq_mul, hid₁, hid₂]
    have hnorm : ‖(z - 2) * (1 - 3 * z)‖ = ‖(1 - 2 * z) * (z - 3)‖ := by
      have hn1 : ‖(z - 2) * (1 - 3 * z)‖ ^ 2 = ‖(1 - 2 * z) * (z - 3)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn1
    rw [mem_unitCircle_iff, norm_div, hnorm, div_self (norm_ne_zero_iff.2 (hden z hz))]
  · intro heq
    have hc : r 1 = 1 := by norm_num [r]
    rw [hc] at heq
    have hdenI : (1 - 2 * Complex.I) * (Complex.I - 3) ≠ 0 :=
      hden Complex.I (mem_unitCircle_iff.2 Complex.norm_I)
    have hmul : ((Complex.I - 2) * (1 - 3 * Complex.I)) =
        ((1 - 2 * Complex.I) * (Complex.I - 3)) := (div_eq_one_iff_eq hdenI).1 heq
    have hre := congrArg Complex.re hmul
    norm_num at hre
  · rw [mem_unitCircle_iff, norm_neg, norm_one]
  · have heq : (z - 2) * (1 - 3 * z) = -1 * ((1 - 2 * z) * (z - 3)) :=
      (div_eq_iff (hden z hz)).1 hr1
    have hquad : 5 * z ^ 2 - 14 * z + 5 = 0 := by linear_combination -heq
    have hmul : z * starRingEnd ℂ z = 1 := mem_unitCircle_iff_mul_star_eq_one.1 hz
    have hre_eq : 5 * (z + starRingEnd ℂ z) = 14 := by
      calc 5 * (z + starRingEnd ℂ z)
          = 14 + (5 * z - 14) * (1 - z * starRingEnd ℂ z) +
              starRingEnd ℂ z * (5 * z ^ 2 - 14 * z + 5) := by ring
        _ = 14 := by rw [hmul, sub_self, mul_zero, add_zero, hquad, mul_zero, add_zero]
    have hadd : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hadd] at hre_eq
    have hre_real : 5 * (2 * z.re) = 14 :=
      Complex.ofReal_injective (by simpa using hre_eq)
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    rw [mem_unitCircle_iff.1 hz] at hle
    linarith

end Papers.arxiv_2409_12867

end
