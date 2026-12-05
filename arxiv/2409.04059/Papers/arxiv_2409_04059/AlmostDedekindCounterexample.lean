module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafail Alizade, Engin Büyükaşık,
   Yılmaz Durğun, "Co-Kasch Modules", arXiv:2409.04059, https://arxiv.org/abs/2409.04059.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_04059/README.md.
-/

public import PaperLib.RingTheory.DedekindDomain.AlmostDedekind
public import PaperLib.RingTheory.DedekindDomain.FiniteCharacter
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Papers.arxiv_2409_04059.Defs

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dyadic Laurent Group Algebra Counterexample to Proposition 4.3 `(3) ⇒ (4)`

Constructs the dyadic rational group algebra $R = \mathbb{Q}[\mathbb{Z}[1/2]]$, where
$\mathbb{Z}[1/2] = \{k / 2^n \mid n \in \mathbb{N}, k \in \mathbb{Z}\} \le \mathbb{Q}$, and proves
under standard Lean axioms that:

* `DyadicLaurent` is an integral domain that is not a field (`not_isField_dyadicLaurent`).
* Every localization of `DyadicLaurent` at a maximal ideal is a discrete valuation ring
  (`isDiscreteValuationRing_localization_dyadicLaurent`), so `DyadicLaurent` is an almost Dedekind
  domain (`isAlmostDedekindDomain_dyadicLaurent`) and a Prüfer domain
  (`isPruferDomain_dyadicLaurent`).
* `DyadicLaurent` fails finite maximal character (`not_hasFiniteMaxCharacter_dyadicLaurent`),
  witnessed by $X_0 - 1 \in M_k$ for an infinite family of distinct maximal ideals $M_k$
  containing $X_k + 1$, hence is not a Dedekind domain (`not_isDedekindDomain_dyadicLaurent`).
* Every ideal of `DyadicLaurent` (`isCoKasch_ideal_dyadicLaurent`) and every ideal of each maximal
  localization (`isCoKasch_ideal_localization_dyadicLaurent`) is a co-Kasch module.
* Together these yield `exists_counterexample_prop_4_3`, refuting the unguarded `(3) ⇒ (4)`
  implication of Proposition 4.3 in `main.tex`.

## Main declarations

* `Papers.arxiv_2409_04059.dyadicRat`
* `Papers.arxiv_2409_04059.DyadicLaurent`
* `Papers.arxiv_2409_04059.not_isField_dyadicLaurent`
* `Papers.arxiv_2409_04059.isDiscreteValuationRing_localization_dyadicLaurent`
* `Papers.arxiv_2409_04059.isAlmostDedekindDomain_dyadicLaurent`
* `Papers.arxiv_2409_04059.isPruferDomain_dyadicLaurent`
* `Papers.arxiv_2409_04059.not_hasFiniteMaxCharacter_dyadicLaurent`
* `Papers.arxiv_2409_04059.not_isDedekindDomain_dyadicLaurent`
* `Papers.arxiv_2409_04059.isCoKasch_ideal_dyadicLaurent`
* `Papers.arxiv_2409_04059.isCoKasch_ideal_localization_dyadicLaurent`
* `Papers.arxiv_2409_04059.exists_counterexample_prop_4_3`

## Source correspondence

* Proposition 4.3 (`main.tex:768-788`), specifically the failure of `(3) ⇒ (4)` for non-Noetherian
  almost Dedekind Prüfer domains.

## Formalization Notes

See `README.md#formalization-notes` for the `(3) ⇒ (4)` gap in Proposition 4.3.
-/

public section

namespace Papers.arxiv_2409_04059

section DyadicGroupAlgebra

/-- The additive subgroup $\mathbb{Z}[1/2] \le \mathbb{Q}$ of dyadic rationals
$\{k / 2^n \mid n \in \mathbb{N},\ k \in \mathbb{Z}\}$. -/
def dyadicRat : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ n : ℕ, ∃ k : ℤ, q = (k : ℚ) / 2 ^ n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, k₁, rfl⟩ ⟨n₂, k₂, rfl⟩
    refine ⟨n₁ + n₂, k₁ * (2 : ℤ) ^ n₂ + k₂ * (2 : ℤ) ^ n₁, ?_⟩
    push_cast
    rw [pow_add]
    have h1 : (2 : ℚ) ^ n₁ ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2 : (2 : ℚ) ^ n₂ ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  neg_mem' := by
    rintro _ ⟨n, k, rfl⟩
    refine ⟨n, -k, ?_⟩
    push_cast
    ring

@[simp]
theorem mem_dyadicRat_iff {q : ℚ} :
    q ∈ dyadicRat ↔ ∃ n : ℕ, ∃ k : ℤ, q = (k : ℚ) / 2 ^ n :=
  Iff.rfl

/-- The dyadic Laurent group algebra $\mathbb{Q}[\mathbb{Z}[1/2]]$. -/
def DyadicLaurent : Type :=
  AddMonoidAlgebra ℚ dyadicRat

noncomputable instance : CommRing DyadicLaurent :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℚ dyadicRat))

instance : IsDomain DyadicLaurent := by
  let _ : UniqueSums dyadicRat :=
    (TwoUniqueSums.of_injective_addHom
      dyadicRat.subtype.toAddHom Subtype.coe_injective inferInstance).toUniqueSums
  exact inferInstanceAs (IsDomain (AddMonoidAlgebra ℚ dyadicRat))

/-- Internal ring equivalence bridging the opaque `DyadicLaurent` carrier with
`AddMonoidAlgebra ℚ dyadicRat`. -/
private noncomputable def toAddMonoidAlg :
    DyadicLaurent ≃+* AddMonoidAlgebra ℚ dyadicRat where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma toAddMonoidAlg_injective : Function.Injective toAddMonoidAlg :=
  toAddMonoidAlg.injective

/-- Canonical generator $1 / 2^n$ in `dyadicRat`. -/
private def dyadicGen (n : ℕ) : dyadicRat :=
  ⟨(1 : ℚ) / 2 ^ n, n, 1, by simp⟩

private lemma dyadicGen_pos (n : ℕ) : (0 : ℚ) < (dyadicGen n : ℚ) := by
  change (0 : ℚ) < 1 / 2 ^ n
  positivity

private lemma dyadicGen_ne_zero (n : ℕ) : dyadicGen n ≠ 0 := by
  intro h
  exact (dyadicGen_pos n).ne' (congrArg Subtype.val h)

private lemma two_pow_nsmul_dyadicGen {n m : ℕ} (hnm : n ≤ m) :
    (2 ^ (m - n)) • dyadicGen m = dyadicGen n := by
  ext
  change ((2 ^ (m - n) : ℕ) : ℚ) * ((1 : ℚ) / 2 ^ m) = 1 / 2 ^ n
  have h2 : (2 : ℚ) ^ (m - n) * (2 : ℚ) ^ n = (2 : ℚ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hnm]
  have hn : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [← h2]
  field_simp

/-- The indeterminate $X_n = X^{1/2^n}$ in `DyadicLaurent`. -/
private noncomputable def dyadicX (n : ℕ) : DyadicLaurent :=
  toAddMonoidAlg.symm (AddMonoidAlgebra.single (dyadicGen n) (1 : ℚ))

private lemma isUnit_dyadicX (n : ℕ) : IsUnit (dyadicX n) := by
  refine ⟨⟨dyadicX n, toAddMonoidAlg.symm (AddMonoidAlgebra.single (-dyadicGen n) 1),
      ?_, ?_⟩, rfl⟩
  · apply toAddMonoidAlg.injective
    simp only [dyadicX, map_mul, RingEquiv.apply_symm_apply, map_one]
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  · apply toAddMonoidAlg.injective
    simp only [dyadicX, map_mul, RingEquiv.apply_symm_apply, map_one]
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    rfl

private lemma dyadicX_pow_eq {n m : ℕ} (hnm : n ≤ m) :
    dyadicX m ^ (2 ^ (m - n)) = dyadicX n := by
  apply toAddMonoidAlg.injective
  simp only [dyadicX, map_pow, RingEquiv.apply_symm_apply]
  rw [AddMonoidAlgebra.single_pow, one_pow, two_pow_nsmul_dyadicGen hnm]

/-- Coefficient-sum augmentation `DyadicLaurent →+* ℚ`, sending every `dyadicX n` to `1`. -/
private noncomputable def dyadicAug : DyadicLaurent →+* ℚ :=
  (AddMonoidAlgebra.liftNCRingHom (RingHom.id ℚ) 1 fun _ _ ↦ Commute.one_right _).comp
    toAddMonoidAlg.toRingHom

private lemma dyadicAug_dyadicX (n : ℕ) : dyadicAug (dyadicX n) = 1 := by
  simp [dyadicAug, dyadicX]

private lemma dyadicX_zero_sub_one_ne_zero : dyadicX 0 - 1 ≠ 0 := by
  intro h
  have h1 : (toAddMonoidAlg (dyadicX 0 - 1)).coeff (dyadicGen 0) = 1 := by
    rw [map_sub, map_one, AddMonoidAlgebra.coeff_sub, dyadicX, RingEquiv.apply_symm_apply,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (dyadicGen_ne_zero 0), sub_zero]
  rw [h, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero h1.symm

/-- `DyadicLaurent` is not a field (`X₀ - 1` is nonzero and non-unit). -/
theorem not_isField_dyadicLaurent : ¬ IsField DyadicLaurent := by
  intro hF
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel dyadicX_zero_sub_one_ne_zero
  have h0 : dyadicAug (dyadicX 0 - 1) = 0 := by
    rw [map_sub, dyadicAug_dyadicX, map_one, sub_self]
  have h1 := congrArg dyadicAug hu
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

end DyadicGroupAlgebra

section LevelEmbeddings

private noncomputable def zsmulGenHom (n : ℕ) : ℤ →+ dyadicRat where
  toFun k := k • dyadicGen n
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul (dyadicGen n) a b

private lemma zsmulGenHom_injective (n : ℕ) : Function.Injective (zsmulGenHom n) := by
  intro a b hab
  have hval := congrArg Subtype.val hab
  change (a : ℚ) * ((1 : ℚ) / 2 ^ n) = (b : ℚ) * ((1 : ℚ) / 2 ^ n) at hval
  have hpos : (1 : ℚ) / 2 ^ n ≠ 0 := by positivity
  exact Int.cast_injective (mul_right_cancel₀ hpos hval)

/-- Embedding `ℚ[T;T⁻¹] →+* DyadicLaurent` at level `n` (`T 1 ↦ Xₙ`). -/
private noncomputable def levelLaurentHom (n : ℕ) : LaurentPolynomial ℚ →+* DyadicLaurent :=
  toAddMonoidAlg.symm.toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom n))

private lemma levelLaurentHom_injective (n : ℕ) :
    Function.Injective (levelLaurentHom n) :=
  toAddMonoidAlg.symm.injective.comp
    (AddMonoidAlgebra.mapDomain_injective (zsmulGenHom_injective n))

private lemma levelLaurentHom_T (n : ℕ) (k : ℤ) :
    levelLaurentHom n (LaurentPolynomial.T k) =
      toAddMonoidAlg.symm (AddMonoidAlgebra.single (zsmulGenHom n k) (1 : ℚ)) := by
  change toAddMonoidAlg.symm
      ((AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom n)) (AddMonoidAlgebra.single k 1)) = _
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private lemma levelLaurentHom_T_one (n : ℕ) :
    levelLaurentHom n (LaurentPolynomial.T 1) = dyadicX n := by
  rw [levelLaurentHom_T]
  have h1 : zsmulGenHom n 1 = dyadicGen n := one_zsmul _
  rw [h1]
  rfl

/-- Embedding `ℚ[X] →+* DyadicLaurent` at level `n` (`X ↦ Xₙ`). -/
private noncomputable def levelPolyHom (n : ℕ) : Polynomial ℚ →+* DyadicLaurent :=
  (levelLaurentHom n).comp Polynomial.toLaurent

private lemma levelPolyHom_injective (n : ℕ) : Function.Injective (levelPolyHom n) :=
  (levelLaurentHom_injective n).comp Polynomial.toLaurent_injective

private lemma levelPolyHom_X (n : ℕ) : levelPolyHom n Polynomial.X = dyadicX n := by
  rw [levelPolyHom, RingHom.comp_apply, Polynomial.toLaurent_X, levelLaurentHom_T_one]

private lemma levelPolyHom_C (n : ℕ) (q : ℚ) :
    levelPolyHom n (Polynomial.C q) = toAddMonoidAlg.symm (AddMonoidAlgebra.single 0 q) := by
  rw [levelPolyHom, RingHom.comp_apply, Polynomial.toLaurent_C]
  change toAddMonoidAlg.symm
      ((AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom n)) (AddMonoidAlgebra.single 0 q)) = _
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]

private lemma levelPolyHom_comp_pow {n m : ℕ} (hnm : n ≤ m) (p : Polynomial ℚ) :
    levelPolyHom m (p.comp (Polynomial.X ^ (2 ^ (m - n)))) = levelPolyHom n p := by
  have hhom : (levelPolyHom m).comp (Polynomial.compRingHom (Polynomial.X ^ (2 ^ (m - n)))) =
      levelPolyHom n := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [Polynomial.compRingHom, levelPolyHom_C]
    · simp [Polynomial.compRingHom, levelPolyHom_X, dyadicX_pow_eq hnm]
  exact RingHom.congr_fun hhom p

private lemma exists_levelLaurentHom_eq (a : DyadicLaurent) (m₀ : ℕ) :
    ∃ n ≥ m₀, ∃ f : LaurentPolynomial ℚ, levelLaurentHom n f = a := by
  classical
  let aAlg : AddMonoidAlgebra ℚ dyadicRat := toAddMonoidAlg a
  let s : Finset dyadicRat := aAlg.coeff.support
  have hmem : ∀ q ∈ s, ∃ n : ℕ, ∃ k : ℤ, (q : ℚ) = (k : ℚ) / 2 ^ n :=
    fun q _ ↦ q.2
  choose nq kq hq using hmem
  let N : ℕ := max m₀ (s.attach.sup fun q ↦ nq q.1 q.2)
  have hN_ge : m₀ ≤ N := le_max_left _ _
  have hN_q : ∀ (q : dyadicRat) (hq_mem : q ∈ s), nq q hq_mem ≤ N := fun q hq_mem ↦
    (Finset.le_sup (f := fun x : {x // x ∈ s} ↦ nq x.1 x.2)
      (Finset.mem_attach s ⟨q, hq_mem⟩)).trans (le_max_right _ _)
  let exp (q : dyadicRat) : ℤ :=
    if h : q ∈ s then kq q h * (2 : ℤ) ^ (N - nq q h) else 0
  have hexp_eq : ∀ (q : dyadicRat) (hq_mem : q ∈ s),
      zsmulGenHom N (exp q) = q := fun q hq_mem ↦ by
    ext
    have hexp : exp q = kq q hq_mem * (2 : ℤ) ^ (N - nq q hq_mem) := by
      dsimp only [exp]
      split_ifs
      rfl
    change ((exp q : ℤ) : ℚ) * (1 / 2 ^ N) = (q : ℚ)
    rw [hexp, hq q hq_mem]
    have hpow : (2 : ℚ) ^ (N - nq q hq_mem) * (2 : ℚ) ^ (nq q hq_mem) = (2 : ℚ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel (hN_q q hq_mem)]
    have h1 : (2 : ℚ) ^ (nq q hq_mem) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2 : (2 : ℚ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [← hpow]
    field_simp
  let f : LaurentPolynomial ℚ :=
    ∑ q ∈ s.attach, LaurentPolynomial.C (aAlg.coeff q.1) * LaurentPolynomial.T (exp q.1)
  refine ⟨N, hN_ge, f, ?_⟩
  apply toAddMonoidAlg.injective
  simp only [f, map_sum, map_mul, levelLaurentHom, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply]
  have hsum : ∑ q ∈ s.attach, (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
        (LaurentPolynomial.C (aAlg.coeff q.1)) *
      (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
        (LaurentPolynomial.T (exp q.1)) =
      ∑ q ∈ s.attach, AddMonoidAlgebra.single q.1 (aAlg.coeff q.1) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hC : (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
        (LaurentPolynomial.C (aAlg.coeff q.1)) =
        AddMonoidAlgebra.single 0 (aAlg.coeff q.1) := by
      change (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
          (AddMonoidAlgebra.single 0 (aAlg.coeff q.1)) = _
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
    have hT : (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
        (LaurentPolynomial.T (exp q.1)) =
        AddMonoidAlgebra.single q.1 1 := by
      change (AddMonoidAlgebra.mapDomainRingHom ℚ (zsmulGenHom N))
          (AddMonoidAlgebra.single (exp q.1) 1) = _
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        hexp_eq q.1 q.2]
    rw [hC, hT, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hsum, Finset.sum_attach (s := s) (f := fun q ↦ AddMonoidAlgebra.single q (aAlg.coeff q))]
  exact AddMonoidAlgebra.sum_coeff_single aAlg

private lemma exists_levelPolyHom_eq_mul_dyadicX_pow (a : DyadicLaurent) (m₀ : ℕ) :
    ∃ n ≥ m₀, ∃ k : ℕ, ∃ g : Polynomial ℚ,
      a * dyadicX n ^ k = levelPolyHom n g := by
  obtain ⟨n, hn, f, rfl⟩ := exists_levelLaurentHom_eq a m₀
  obtain ⟨k, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨n, hn, k, g, ?_⟩
  have hpow : levelLaurentHom n (LaurentPolynomial.T 1 ^ k) = dyadicX n ^ k := by
    rw [map_pow, levelLaurentHom_T_one]
  rw [← hpow, ← map_mul, LaurentPolynomial.T_pow, mul_one, ← hg]
  rfl

end LevelEmbeddings

section AlmostDedekindAndPrufer

private lemma exists_dvd_comp_pow_of_monic (g : Polynomial ℚ) (hg_mon : g.Monic)
    (hg_ne : g ≠ 1) (d : ℕ) :
    ∃ f : Polynomial ℚ, f ≠ 0 ∧ g ∣ f.comp (Polynomial.X ^ d) := by
  classical
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have h0' : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact hg_ne (Polynomial.eq_one_of_monic_natDegree_zero hg_mon h0')
  let r : Fin (g.natDegree + 1) → Polynomial ℚ := fun j ↦ (Polynomial.X ^ (d * j.1)) %ₘ g
  let L : (Fin (g.natDegree + 1) → ℚ) →ₗ[ℚ] (Fin g.natDegree → ℚ) :=
    { toFun := fun c i ↦ ∑ j : Fin (g.natDegree + 1), c j * (r j).coeff i.1
      map_add' := fun c₁ c₂ ↦ by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext i
        simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank ℚ (Fin g.natDegree → ℚ) <
      Module.finrank ℚ (Fin (g.natDegree + 1) → ℚ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfin
  obtain ⟨c, hc_mem, hc_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hc_mem
  let f : Polynomial ℚ := ∑ j : Fin (g.natDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j.1
  have hf_ne : f ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    intro hf0
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff j₀.1) hf0
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact hj₀ hcoeff
    · intro j _ hj
      simp only [ite_eq_right_iff]
      intro h_eq
      exact False.elim (hj (Fin.ext h_eq.symm))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₀))
  let rem : Polynomial ℚ := ∑ j : Fin (g.natDegree + 1), Polynomial.C (c j) * r j
  have hrem_zero : rem = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    simp only [rem, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hk : k < g.natDegree
    · exact congrArg (fun v : Fin g.natDegree → ℚ ↦ v ⟨k, hk⟩) hc_mem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hdeg : (r j).degree < g.degree := Polynomial.degree_modByMonic_lt _ hg_mon
      have hgk : g.degree ≤ (k : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le hgk), mul_zero]
  have hf_comp : f.comp (Polynomial.X ^ d) =
      ∑ j : Fin (g.natDegree + 1), Polynomial.C (c j) * Polynomial.X ^ (d * j.1) := by
    simp only [f, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, ← pow_mul]
  refine ⟨f, hf_ne, ?_⟩
  refine ⟨∑ j : Fin (g.natDegree + 1),
      Polynomial.C (c j) * ((Polynomial.X ^ (d * j.1)) /ₘ g), ?_⟩
  have hsub : f.comp (Polynomial.X ^ d) - rem =
      g * ∑ j : Fin (g.natDegree + 1),
        Polynomial.C (c j) * ((Polynomial.X ^ (d * j.1)) /ₘ g) := by
    rw [hf_comp, Finset.mul_sum]
    dsimp only [rem]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ (d * j.1)) g
    calc
      Polynomial.C (c j) * Polynomial.X ^ (d * j.1) - Polynomial.C (c j) * r j
          = Polynomial.C (c j) * (Polynomial.X ^ (d * j.1) - r j) := by ring
      _ = Polynomial.C (c j) * (g * (Polynomial.X ^ (d * j.1) /ₘ g)) := by
          congr 1
          exact sub_eq_of_eq_add' hdiv.symm
      _ = g * (Polynomial.C (c j) * (Polynomial.X ^ (d * j.1) /ₘ g)) := by ring
  simpa [hrem_zero] using hsub

private lemma comap_levelPolyHom_ne_bot (M : Ideal DyadicLaurent) [M.IsMaximal] (n : ℕ) :
    M.comap (levelPolyHom n) ≠ ⊥ := by
  have hM0 : M ≠ ⊥ := Ideal.ne_bot_of_isMaximal_of_not_isField not_isField_dyadicLaurent M
  obtain ⟨a, haM, ha0⟩ := (Submodule.ne_bot_iff M).mp hM0
  obtain ⟨m, hnm, k, g, hga⟩ := exists_levelPolyHom_eq_mul_dyadicX_pow a n
  have hgM : levelPolyHom m g ∈ M := hga ▸ M.mul_mem_right _ haM
  have hg0 : g ≠ 0 := by
    intro hg0
    rw [hg0, map_zero] at hga
    exact ha0 (((isUnit_dyadicX m).pow k).mul_left_eq_zero.mp hga)
  let g' : Polynomial ℚ := Polynomial.C (g.leadingCoeff)⁻¹ * g
  have hg'_mon : g'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
  have hg'_M : levelPolyHom m g' ∈ M := by
    rw [map_mul]
    exact M.mul_mem_left _ hgM
  have hg'_ne : g' ≠ 1 := by
    intro h1
    rw [h1, map_one] at hg'_M
    exact (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one M).mpr hg'_M)
  obtain ⟨f, hf0, hfdvd⟩ := exists_dvd_comp_pow_of_monic g' hg'_mon hg'_ne (2 ^ (m - n))
  have hfM : levelPolyHom n f ∈ M := by
    rw [← levelPolyHom_comp_pow hnm f]
    obtain ⟨q, hq⟩ := hfdvd
    rw [hq, map_mul]
    exact M.mul_mem_right _ hg'_M
  exact (Submodule.ne_bot_iff _).mpr ⟨f, hfM, hf0⟩

private lemma exists_irreducible_generator_comap (M : Ideal DyadicLaurent) [hM : M.IsMaximal]
    (n : ℕ) :
    ∃ h : Polynomial ℚ, Irreducible h ∧ M.comap (levelPolyHom n) = Ideal.span {h} ∧
      ¬ (h ∣ Polynomial.X) := by
  have hP_prime : (M.comap (levelPolyHom n)).IsPrime := hM.isPrime.comap (levelPolyHom n)
  have hP_ne : M.comap (levelPolyHom n) ≠ ⊥ := comap_levelPolyHom_ne_bot M n
  obtain ⟨h, hh⟩ := (IsPrincipalIdealRing.principal (M.comap (levelPolyHom n))).principal
  have hh0 : h ≠ 0 := by
    intro h0
    apply hP_ne
    rw [hh, h0, Ideal.span_singleton_eq_bot]
  have hh_prime : Prime h := by
    rw [hh] at hP_prime
    exact (Ideal.span_singleton_prime hh0).mp hP_prime
  refine ⟨h, hh_prime.irreducible, hh, ?_⟩
  intro hdvd
  have hX_mem : levelPolyHom n Polynomial.X ∈ M := by
    change Polynomial.X ∈ M.comap (levelPolyHom n)
    rw [hh, Ideal.mem_span_singleton]
    exact hdvd
  have hunit : IsUnit (levelPolyHom n Polynomial.X) := by
    rw [levelPolyHom_X n]
    exact isUnit_dyadicX n
  exact hM.ne_top (M.eq_top_of_isUnit_mem hX_mem hunit)

private lemma factor_comp_pow_squarefree {M : Ideal DyadicLaurent}
    {n m : ℕ} (hnm : n ≤ m) {hn hm : Polynomial ℚ}
    (hn_irr : Irreducible hn) (hm_irr : Irreducible hm)
    (hn_gen : M.comap (levelPolyHom n) = Ideal.span {hn})
    (hm_gen : M.comap (levelPolyHom m) = Ideal.span {hm})
    (hm_nX : ¬ (hm ∣ Polynomial.X)) :
    ∃ q : Polynomial ℚ,
      hn.comp (Polynomial.X ^ (2 ^ (m - n))) = hm * q ∧ levelPolyHom m q ∉ M := by
  let d : ℕ := 2 ^ (m - n)
  have hdvd : hm ∣ hn.comp (Polynomial.X ^ d) := by
    have hmem : hn.comp (Polynomial.X ^ d) ∈ M.comap (levelPolyHom m) := by
      change levelPolyHom m (hn.comp (Polynomial.X ^ d)) ∈ M
      rw [levelPolyHom_comp_pow hnm]
      have hn_mem : hn ∈ M.comap (levelPolyHom n) := by
        rw [hn_gen]
        exact Ideal.subset_span rfl
      exact hn_mem
    rw [hm_gen, Ideal.mem_span_singleton] at hmem
    exact hmem
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, hq, ?_⟩
  intro hqM
  have hq_mem : hm ∣ q := by
    have : q ∈ M.comap (levelPolyHom m) := hqM
    rwa [hm_gen, Ideal.mem_span_singleton] at this
  obtain ⟨r, rfl⟩ := hq_mem
  have hsq : hm * (hm * r) = hn.comp (Polynomial.X ^ d) := hq.symm
  have hderiv_dvd : hm ∣ Polynomial.derivative (hn.comp (Polynomial.X ^ d)) := by
    rw [← hsq, Polynomial.derivative_mul, Polynomial.derivative_mul]
    refine dvd_add (dvd_mul_of_dvd_right (dvd_mul_right hm r) _) ?_
    exact dvd_mul_right hm _
  rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow] at hderiv_dvd
  have hm_prime : Prime hm := UniqueFactorizationMonoid.irreducible_iff_prime.mp hm_irr
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hC_unit : IsUnit (Polynomial.C (d : ℚ)) := Polynomial.isUnit_C.mpr hd_ne.isUnit
  have hnot_C : ¬ (hm ∣ Polynomial.C (d : ℚ)) :=
    fun hC ↦ hm_irr.not_isUnit (isUnit_of_dvd_unit hC hC_unit)
  have hnot_Xpow : ¬ (hm ∣ Polynomial.X ^ (d - 1)) :=
    fun hX ↦ hm_nX (hm_prime.dvd_of_dvd_pow hX)
  have hderiv_comp_dvd : hm ∣ (Polynomial.derivative hn).comp (Polynomial.X ^ d) := by
    rcases hm_prime.dvd_or_dvd hderiv_dvd with h1 | h2
    · rcases hm_prime.dvd_or_dvd h1 with hC | hX
      · exact absurd hC hnot_C
      · exact absurd hX hnot_Xpow
    · exact h2
  have hsep : hn.Separable := hn_irr.separable
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' hn).mp hsep
  have hab_comp := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X ^ d)) hab
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at hab_comp
  have hm_dvd_one : hm ∣ 1 := by
    rw [← hab_comp]
    exact dvd_add (dvd_mul_of_dvd_right ⟨hm * r, hsq.symm⟩ _)
      (dvd_mul_of_dvd_right hderiv_comp_dvd _)
  exact hm_irr.not_isUnit (isUnit_of_dvd_one hm_dvd_one)

private lemma exists_pow_mul_not_dvd {R : Type*} [CommRing R] (p : R) :
    ∀ (r : ℕ) {g : R}, ¬ (p ^ r ∣ g) → ∃ j < r, ∃ w : R, g = p ^ j * w ∧ ¬ (p ∣ w)
  | 0, _, h => absurd (one_dvd _) (by simp only [pow_zero] at h; exact h)
  | r + 1, g, h => by
    by_cases hp : p ∣ g
    · obtain ⟨g', rfl⟩ := hp
      have hg' : ¬ (p ^ r ∣ g') := fun ⟨c, hc⟩ ↦ h ⟨c, by rw [hc, pow_succ', mul_assoc]⟩
      obtain ⟨j, hj, w, rfl, hw⟩ := exists_pow_mul_not_dvd p r hg'
      exact ⟨j + 1, Nat.succ_lt_succ hj, w, by rw [pow_succ', mul_assoc], hw⟩
    · exact ⟨0, Nat.succ_pos r, g, by simp, hp⟩

/-- Every localization of `DyadicLaurent` at a maximal ideal is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_dyadicLaurent
    (M : Ideal DyadicLaurent) [hM : M.IsMaximal] :
    IsDiscreteValuationRing (Localization.AtPrime M) := by
  let S := Localization.AtPrime M
  have hgen : ∀ n : ℕ, ∃ h : Polynomial ℚ,
      Irreducible h ∧ M.comap (levelPolyHom n) = Ideal.span {h} ∧ ¬ (h ∣ Polynomial.X) :=
    fun n ↦ exists_irreducible_generator_comap M n
  choose h hh_irr hh_span hh_nX using hgen
  let π₀ : DyadicLaurent := levelPolyHom 0 (h 0)
  let ϖ : S := algebraMap DyadicLaurent S π₀
  have hπ₀_ne : π₀ ≠ 0 := by
    intro h0
    have h0' : h 0 = 0 := levelPolyHom_injective 0 (h0.trans (map_zero _).symm)
    exact (hh_irr 0).ne_zero h0'
  have hinj : Function.Injective (algebraMap DyadicLaurent S) :=
    IsLocalization.injective S M.primeCompl_le_nonZeroDivisors
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦ hπ₀_ne (hinj (h0.trans (map_zero _).symm))
  have hmax : IsLocalRing.maximalIdeal S = Ideal.span {ϖ} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl x
      have ha_mem_loc : algebraMap DyadicLaurent S a ∈ IsLocalRing.maximalIdeal S := by
        have hspec := IsLocalization.mk'_spec' S a s
        rw [← hspec]
        exact (IsLocalRing.maximalIdeal S).mul_mem_left _ hx
      have haM : a ∈ M := by
        by_contra ha_not
        have hu : IsUnit (algebraMap DyadicLaurent S a) :=
          (IsLocalization.AtPrime.isUnit_to_map_iff S M a).mpr ha_not
        exact IsLocalRing.notMem_maximalIdeal.mpr hu ha_mem_loc
      obtain ⟨m, _, k, g, hga⟩ := exists_levelPolyHom_eq_mul_dyadicX_pow a 0
      have hg_mem : g ∈ M.comap (levelPolyHom m) := by
        change levelPolyHom m g ∈ M
        rw [← hga]
        exact M.mul_mem_right _ haM
      rw [hh_span m, Ideal.mem_span_singleton] at hg_mem
      obtain ⟨r, rfl⟩ := hg_mem
      obtain ⟨q, hq_comp, hqM⟩ :=
        factor_comp_pow_squarefree (Nat.zero_le m) (hh_irr 0) (hh_irr m) (hh_span 0)
          (hh_span m) (hh_nX m)
      have hπ₀_eq : π₀ = levelPolyHom m (h m) * levelPolyHom m q := by
        dsimp only [π₀]
        rw [← levelPolyHom_comp_pow (Nat.zero_le m) (h 0), hq_comp, map_mul]
      have hu_q : IsUnit (algebraMap DyadicLaurent S (levelPolyHom m q)) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff S M _).mpr hqM
      have hu_s : IsUnit (algebraMap DyadicLaurent S s.1) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff S M s.1).mpr s.2
      have hu_x : IsUnit (algebraMap DyadicLaurent S (dyadicX m ^ k)) :=
        ((isUnit_dyadicX m).pow k).map (algebraMap DyadicLaurent S)
      obtain ⟨uq, huq⟩ := hu_q
      obtain ⟨us, hus⟩ := hu_s
      obtain ⟨ux, hux⟩ := hu_x
      have hmul : IsLocalization.mk' S a s * (algebraMap DyadicLaurent S s.1 *
          algebraMap DyadicLaurent S (dyadicX m ^ k) *
          algebraMap DyadicLaurent S (levelPolyHom m q)) =
          ϖ * algebraMap DyadicLaurent S (levelPolyHom m r) := by
        have hspec : IsLocalization.mk' S a s * algebraMap DyadicLaurent S s.1 =
            algebraMap DyadicLaurent S a := by
          rw [mul_comm, IsLocalization.mk'_spec' S a s]
        calc
          IsLocalization.mk' S a s * (algebraMap DyadicLaurent S s.1 *
              algebraMap DyadicLaurent S (dyadicX m ^ k) *
              algebraMap DyadicLaurent S (levelPolyHom m q))
              = (IsLocalization.mk' S a s * algebraMap DyadicLaurent S s.1) *
                  algebraMap DyadicLaurent S (dyadicX m ^ k) *
                  algebraMap DyadicLaurent S (levelPolyHom m q) := by ring
          _ = algebraMap DyadicLaurent S a * algebraMap DyadicLaurent S (dyadicX m ^ k) *
                algebraMap DyadicLaurent S (levelPolyHom m q) := by rw [hspec]
          _ = algebraMap DyadicLaurent S (a * dyadicX m ^ k) *
                algebraMap DyadicLaurent S (levelPolyHom m q) := by rw [map_mul]
          _ = algebraMap DyadicLaurent S (levelPolyHom m (h m * r)) *
                algebraMap DyadicLaurent S (levelPolyHom m q) := by rw [hga]
          _ = (algebraMap DyadicLaurent S (levelPolyHom m (h m)) *
                algebraMap DyadicLaurent S (levelPolyHom m q)) *
                algebraMap DyadicLaurent S (levelPolyHom m r) := by
                rw [map_mul, map_mul]
                ring
          _ = ϖ * algebraMap DyadicLaurent S (levelPolyHom m r) := by
                dsimp only [ϖ]
                rw [← map_mul, ← hπ₀_eq]
      rw [Ideal.mem_span_singleton]
      refine ⟨algebraMap DyadicLaurent S (levelPolyHom m r) * ↑(us * ux * uq)⁻¹, ?_⟩
      have hunit_eq : algebraMap DyadicLaurent S s.1 *
          algebraMap DyadicLaurent S (dyadicX m ^ k) *
          algebraMap DyadicLaurent S (levelPolyHom m q) = ↑(us * ux * uq) := by
        rw [← hus, ← hux, ← huq]
        rfl
      rw [hunit_eq] at hmul
      calc
        IsLocalization.mk' S a s
            = (IsLocalization.mk' S a s * ↑(us * ux * uq)) * ↑(us * ux * uq)⁻¹ := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (ϖ * algebraMap DyadicLaurent S (levelPolyHom m r)) * ↑(us * ux * uq)⁻¹ := by
              rw [hmul]
        _ = ϖ * (algebraMap DyadicLaurent S (levelPolyHom m r) * ↑(us * ux * uq)⁻¹) := by
              ring
    · rw [Ideal.span_singleton_le_iff_mem, ← IsLocalization.AtPrime.map_eq_maximalIdeal M S]
      apply Ideal.mem_map_of_mem
      change h 0 ∈ M.comap (levelPolyHom 0)
      rw [hh_span 0]
      exact Ideal.subset_span rfl
  have hiInf : (⨅ r : ℕ, Ideal.span ({ϖ ^ r} : Set S)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl x
    have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
    obtain ⟨m, _, k, g, hga⟩ := exists_levelPolyHom_eq_mul_dyadicX_pow a 0
    have hg0 : g ≠ 0 := by
      intro hg
      rw [hg, map_zero] at hga
      exact ha0 (((isUnit_dyadicX m).pow k).mul_left_eq_zero.mp hga)
    have hm_deg : 1 ≤ (h m).natDegree := by
      by_contra hlt
      have h0 : (h m).natDegree = 0 := Nat.eq_zero_of_not_pos hlt
      have hC : h m = Polynomial.C ((h m).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : (h m).coeff 0 ≠ 0 := fun hc ↦ (hh_irr m).ne_zero (by rw [hC, hc, map_zero])
      exact (hh_irr m).not_isUnit (hC ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
    let r : ℕ := g.natDegree + 1
    have hnot_dvd : ¬ (h m ^ r ∣ g) := by
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hg0
      rw [Polynomial.natDegree_pow] at hle
      have hmul : r ≤ r * (h m).natDegree := Nat.le_mul_of_pos_right r hm_deg
      omega
    obtain ⟨j, hj, w, hgw, hw_ndvd⟩ := exists_pow_mul_not_dvd (h m) r hnot_dvd
    have hwM : levelPolyHom m w ∉ M := by
      intro hw
      have : w ∈ M.comap (levelPolyHom m) := hw
      rw [hh_span m, Ideal.mem_span_singleton] at this
      exact hw_ndvd this
    have hxr := (Ideal.mem_iInf.mp hx) r
    rw [Ideal.mem_span_singleton] at hxr
    obtain ⟨y, hy⟩ := hxr
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl y
    have hcross : t.1 * a = s.1 * b * π₀ ^ r := by
      apply hinj
      have hs_eq : IsLocalization.mk' S a s * algebraMap DyadicLaurent S s.1 =
          algebraMap DyadicLaurent S a := by
        rw [mul_comm, IsLocalization.mk'_spec' S a s]
      have ht_eq : IsLocalization.mk' S b t * algebraMap DyadicLaurent S t.1 =
          algebraMap DyadicLaurent S b := by
        rw [mul_comm, IsLocalization.mk'_spec' S b t]
      calc
        algebraMap DyadicLaurent S (t.1 * a)
            = algebraMap DyadicLaurent S t.1 *
                (IsLocalization.mk' S a s * algebraMap DyadicLaurent S s.1) := by
              rw [map_mul, hs_eq]
        _ = algebraMap DyadicLaurent S t.1 *
              ((ϖ ^ r * IsLocalization.mk' S b t) * algebraMap DyadicLaurent S s.1) := by
              rw [← hy]
        _ = (IsLocalization.mk' S b t * algebraMap DyadicLaurent S t.1) *
              algebraMap DyadicLaurent S s.1 * ϖ ^ r := by ring
        _ = algebraMap DyadicLaurent S (s.1 * b * π₀ ^ r) := by
              rw [ht_eq, map_mul, map_mul, map_pow]
              dsimp only [ϖ]
              ring
    obtain ⟨N₁, hmN₁, l₁, pt, hpt⟩ := exists_levelPolyHom_eq_mul_dyadicX_pow t.1 m
    obtain ⟨N, hN₁N, l₂, pu, hpu⟩ := exists_levelPolyHom_eq_mul_dyadicX_pow (s.1 * b) N₁
    have hmN : m ≤ N := hmN₁.trans hN₁N
    let pt' : Polynomial ℚ := pt.comp (Polynomial.X ^ (2 ^ (N - N₁)))
    have hpt'_eq : t.1 * dyadicX N ^ (2 ^ (N - N₁) * l₁) = levelPolyHom N pt' := by
      dsimp only [pt']
      rw [levelPolyHom_comp_pow hN₁N, ← hpt, pow_mul, dyadicX_pow_eq hN₁N]
    let l₁' : ℕ := 2 ^ (N - N₁) * l₁
    have hpt'M : levelPolyHom N pt' ∉ M := by
      rw [← hpt'_eq]
      intro hmem
      rcases hM.isPrime.mem_or_mem hmem with htM | hXM
      · exact t.2 htM
      · exact hM.ne_top (M.eq_top_of_isUnit_mem hXM ((isUnit_dyadicX N).pow l₁'))
    obtain ⟨q₀, hq₀_comp, hq₀M⟩ :=
      factor_comp_pow_squarefree (Nat.zero_le N) (hh_irr 0) (hh_irr N) (hh_span 0) (hh_span N)
        (hh_nX N)
    obtain ⟨q', hq'_comp, hq'M⟩ :=
      factor_comp_pow_squarefree hmN (hh_irr m) (hh_irr N) (hh_span m) (hh_span N) (hh_nX N)
    let d' : ℕ := 2 ^ (N - m)
    have hpow_m_eq : dyadicX m ^ k = levelPolyHom N (Polynomial.X ^ (d' * k)) := by
      rw [map_pow, levelPolyHom_X, pow_mul, dyadicX_pow_eq hmN]
    have hπ₀_N : π₀ = levelPolyHom N (h N * q₀) := by
      dsimp only [π₀]
      rw [← levelPolyHom_comp_pow (Nat.zero_le N) (h 0), hq₀_comp]
    have hmul_eq : levelPolyHom N (pt' * g.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂) =
        levelPolyHom N (pu * Polynomial.X ^ (d' * k + l₁') * (h N * q₀) ^ r) := by
      have hLHS : levelPolyHom N (pt' * g.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂) =
          (t.1 * a) * (dyadicX m ^ k * dyadicX N ^ (l₁' + l₂)) := by
        rw [map_mul, map_mul, ← hpt'_eq, levelPolyHom_comp_pow hmN, ← hga, map_pow,
          levelPolyHom_X]
        ring
      have hRHS : levelPolyHom N (pu * Polynomial.X ^ (d' * k + l₁') * (h N * q₀) ^ r) =
          ((s.1 * b) * π₀ ^ r) * (dyadicX m ^ k * dyadicX N ^ (l₁' + l₂)) := by
        have hq₀r : levelPolyHom N ((h N * q₀) ^ r) = π₀ ^ r := by
          rw [map_pow, ← hπ₀_N]
        have hXpow : levelPolyHom N (Polynomial.X ^ (d' * k + l₁')) =
            dyadicX m ^ k * dyadicX N ^ l₁' := by
          rw [map_pow, levelPolyHom_X, pow_add, pow_mul, dyadicX_pow_eq hmN]
        rw [map_mul, map_mul, hq₀r, hXpow, ← hpu, pow_add]
        ring
      rw [hLHS, hRHS, hcross]
    have hpoly_eq := levelPolyHom_injective N hmul_eq
    have hg_comp : g.comp (Polynomial.X ^ d') =
        (h N * q') ^ j * w.comp (Polynomial.X ^ d') := by
      rw [hgw, Polynomial.mul_comp, Polynomial.pow_comp, hq'_comp]
    rw [hg_comp] at hpoly_eq
    have hfactor : h N ^ j * (pt' * q' ^ j * w.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂) =
        h N ^ j * (h N ^ (r - j) * pu * Polynomial.X ^ (d' * k + l₁') * q₀ ^ r) := by
      calc
        h N ^ j * (pt' * q' ^ j * w.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂)
            = pt' * ((h N * q') ^ j * w.comp (Polynomial.X ^ d')) * Polynomial.X ^ l₂ := by
              rw [mul_pow]; ring
        _ = pu * Polynomial.X ^ (d' * k + l₁') * (h N * q₀) ^ r := hpoly_eq
        _ = h N ^ r * (pu * Polynomial.X ^ (d' * k + l₁') * q₀ ^ r) := by
              rw [mul_pow]; ring
        _ = (h N ^ j * h N ^ (r - j)) * (pu * Polynomial.X ^ (d' * k + l₁') * q₀ ^ r) := by
              rw [← pow_add, Nat.add_sub_cancel' hj.le]
        _ = h N ^ j * (h N ^ (r - j) * pu * Polynomial.X ^ (d' * k + l₁') * q₀ ^ r) := by
              ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero j (hh_irr N).ne_zero) hfactor
    have hdvd_prod : h N ∣ pt' * q' ^ j * w.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂ := by
      have hrj : (r - j - 1) + 1 = r - j := by omega
      have hpow_sub : h N ^ (r - j) = h N ^ (r - j - 1) * h N := by
        symm
        rw [← pow_succ, hrj]
      refine ⟨h N ^ (r - j - 1) * pu * Polynomial.X ^ (d' * k + l₁') * q₀ ^ r, ?_⟩
      rw [hcancel, hpow_sub]
      ring
    have hprod_mem : levelPolyHom N
        (pt' * q' ^ j * w.comp (Polynomial.X ^ d') * Polynomial.X ^ l₂) ∈ M := by
      obtain ⟨z, hz⟩ := hdvd_prod
      rw [hz, map_mul]
      have hhN_mem : levelPolyHom N (h N) ∈ M := by
        change h N ∈ M.comap (levelPolyHom N)
        rw [hh_span N]
        exact Ideal.subset_span rfl
      exact M.mul_mem_right _ hhN_mem
    simp only [map_mul, map_pow, levelPolyHom_X] at hprod_mem
    rcases hM.isPrime.mem_or_mem hprod_mem with h123 | h4
    · rcases hM.isPrime.mem_or_mem h123 with h12 | h3
      · rcases hM.isPrime.mem_or_mem h12 with h1 | h2
        · exact hpt'M h1
        · exact hq'M (hM.isPrime.mem_of_pow_mem j h2)
      · have h3' : levelPolyHom m w ∈ M := by
          simpa only [d', levelPolyHom_comp_pow hmN] using h3
        exact hwM h3'
    · exact hM.ne_top (M.eq_top_of_isUnit_mem h4 ((isUnit_dyadicX N).pow l₂))
  exact isDiscreteValuationRing_of_maximalIdeal_eq_span_of_iInf_eq_bot hmax hϖ0 hiInf

/-- `DyadicLaurent` is an almost Dedekind domain. -/
theorem isAlmostDedekindDomain_dyadicLaurent : IsAlmostDedekindDomain DyadicLaurent :=
  fun M _ _ ↦ isDiscreteValuationRing_localization_dyadicLaurent M

/-- `DyadicLaurent` is a Prüfer domain. -/
theorem isPruferDomain_dyadicLaurent : IsPruferDomain DyadicLaurent :=
  isPruferDomain_iff_forall_maximalSpectrum_valuationRing.mpr fun M ↦ by
    have : M.asIdeal.IsMaximal := M.isMaximal
    have : IsDiscreteValuationRing (Localization.AtPrime M.asIdeal) :=
      isDiscreteValuationRing_localization_dyadicLaurent M.asIdeal
    infer_instance

end AlmostDedekindAndPrufer

section NonFiniteCharacter

private lemma not_isUnit_dyadicX_add_one (k : ℕ) : ¬ IsUnit (dyadicX k + 1) := by
  classical
  rintro ⟨u, hu⟩
  let gAlg : AddMonoidAlgebra ℚ dyadicRat := toAddMonoidAlg (u⁻¹ : DyadicLaurentˣ)
  have hmul : toAddMonoidAlg (dyadicX k + 1) * gAlg = 1 := by
    rw [← map_mul, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hg_ne : gAlg ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hsupp : gAlg.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hg_ne (AddMonoidAlgebra.coeff_inj.mp h)
  let s : dyadicRat := gAlg.coeff.support.min' hsupp
  let t : dyadicRat := gAlg.coeff.support.max' hsupp
  have hs_mem : gAlg.coeff s ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
  have ht_mem : gAlg.coeff t ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hst : s ≤ t := Finset.min'_le _ t (Finset.max'_mem _ hsupp)
  have hmin_coeff : (toAddMonoidAlg (dyadicX k + 1) * gAlg).coeff s = gAlg.coeff s := by
    have hsplit : toAddMonoidAlg (dyadicX k + 1) * gAlg =
        AddMonoidAlgebra.single (dyadicGen k) (1 : ℚ) * gAlg + gAlg := by
      simp only [dyadicX, map_add, map_one, RingEquiv.apply_symm_apply, add_mul, one_mul]
    rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
    have hlt : s - dyadicGen k < s :=
      Subtype.coe_lt_coe.mp (sub_lt_self (s : ℚ) (dyadicGen_pos k))
    have hnot : s - dyadicGen k ∉ gAlg.coeff.support :=
      fun hm ↦ hlt.not_ge (Finset.min'_le _ _ hm)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_add]
  have hmax_coeff : (toAddMonoidAlg (dyadicX k + 1) * gAlg).coeff (dyadicGen k + t) =
      gAlg.coeff t := by
    have hsplit : toAddMonoidAlg (dyadicX k + 1) * gAlg =
        AddMonoidAlgebra.single (dyadicGen k) (1 : ℚ) * gAlg + gAlg := by
      simp only [dyadicX, map_add, map_one, RingEquiv.apply_symm_apply, add_mul, one_mul]
    rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel_left, one_mul]
    have hgt : t < dyadicGen k + t :=
      Subtype.coe_lt_coe.mp (lt_add_of_pos_left (t : ℚ) (dyadicGen_pos k))
    have hnot : dyadicGen k + t ∉ gAlg.coeff.support :=
      fun hm ↦ hgt.not_ge (Finset.le_max' _ _ hm)
    rw [Finsupp.notMem_support_iff.mp hnot, add_zero]
  have hs0 : s = 0 := by
    by_contra hs_ne
    have hc : (1 : AddMonoidAlgebra ℚ dyadicRat).coeff s = 0 := by
      change (AddMonoidAlgebra.single (0 : dyadicRat) (1 : ℚ)).coeff s = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hs_ne]
    rw [← hmul, hmin_coeff] at hc
    exact hs_mem hc
  have ht0 : dyadicGen k + t = 0 := by
    by_contra ht_ne
    have hc : (1 : AddMonoidAlgebra ℚ dyadicRat).coeff (dyadicGen k + t) = 0 := by
      change (AddMonoidAlgebra.single (0 : dyadicRat) (1 : ℚ)).coeff (dyadicGen k + t) = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ht_ne]
    rw [← hmul, hmax_coeff] at hc
    exact ht_mem hc
  have hlt : t < dyadicGen k + t :=
    Subtype.coe_lt_coe.mp (lt_add_of_pos_left (t : ℚ) (dyadicGen_pos k))
  rw [ht0, ← hs0] at hlt
  exact hlt.not_ge hst

private lemma two_pow_pred_dvd_sub {x : DyadicLaurent} {d : ℕ} (hd : 1 ≤ d) :
    x ^ 2 - 1 ∣ x ^ (2 ^ d) - 1 := by
  have hd_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hd_eq, pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (x ^ 2) 1 (2 ^ (d - 1))

private lemma add_one_dvd_pow_sub_one {x : DyadicLaurent} {d : ℕ} (hd : 1 ≤ d) :
    x + 1 ∣ x ^ (2 ^ d) - 1 := by
  refine dvd_trans ?_ (two_pow_pred_dvd_sub hd)
  exact ⟨x - 1, by ring⟩

/-- `DyadicLaurent` does not have finite maximal character (`X₀ - 1` lies in infinitely many
maximal ideals). -/
theorem not_hasFiniteMaxCharacter_dyadicLaurent : ¬ HasFiniteMaxCharacter DyadicLaurent := by
  intro hFC
  have hex : ∀ k : ℕ, ∃ M : Ideal DyadicLaurent, M.IsMaximal ∧ dyadicX k + 1 ∈ M := fun k ↦ by
    have hne : Ideal.span ({dyadicX k + 1} : Set DyadicLaurent) ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact not_isUnit_dyadicX_add_one k
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact ⟨M, hM, hle (Ideal.subset_span rfl)⟩
  choose M hM_max hM_mem using hex
  have hM_lt : ∀ m₁ m₂ : ℕ, m₁ < m₂ → M (m₁ + 1) = M (m₂ + 1) → False := by
    intro m₁ m₂ hlt heq
    have hsub : dyadicX (m₁ + 1) - 1 ∈ M (m₂ + 1) := by
      have hdvd := add_one_dvd_pow_sub_one (x := dyadicX (m₂ + 1))
        (Nat.sub_pos_of_lt (Nat.succ_lt_succ hlt))
      rw [dyadicX_pow_eq (Nat.succ_le_succ hlt.le)] at hdvd
      obtain ⟨r, hr⟩ := hdvd
      rw [hr]
      exact (M (m₂ + 1)).mul_mem_right r (hM_mem (m₂ + 1))
    have h2 : (2 : DyadicLaurent) ∈ M (m₂ + 1) := by
      have h2_eq : (2 : DyadicLaurent) = (dyadicX (m₁ + 1) + 1) - (dyadicX (m₁ + 1) - 1) := by
        ring
      rw [h2_eq]
      exact (M (m₂ + 1)).sub_mem (heq ▸ hM_mem (m₁ + 1)) hsub
    have hu2 : IsUnit (2 : DyadicLaurent) := by
      refine ⟨⟨2, toAddMonoidAlg.symm (AddMonoidAlgebra.single 0 (1 / 2 : ℚ)), ?_, ?_⟩, rfl⟩
      · apply toAddMonoidAlg.injective
        have htwo : toAddMonoidAlg (2 : DyadicLaurent) =
            AddMonoidAlgebra.single (0 : dyadicRat) (2 : ℚ) := by
          rw [show (2 : DyadicLaurent) = 1 + 1 by ring, map_add, map_one,
            AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
          norm_num
        rw [map_mul, RingEquiv.apply_symm_apply, htwo, AddMonoidAlgebra.single_mul_single,
          add_zero, map_one]
        norm_num
        rfl
      · apply toAddMonoidAlg.injective
        have htwo : toAddMonoidAlg (2 : DyadicLaurent) =
            AddMonoidAlgebra.single (0 : dyadicRat) (2 : ℚ) := by
          rw [show (2 : DyadicLaurent) = 1 + 1 by ring, map_add, map_one,
            AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
          norm_num
        rw [map_mul, RingEquiv.apply_symm_apply, htwo, AddMonoidAlgebra.single_mul_single,
          add_zero, map_one]
        norm_num
        rfl
    exact (hM_max (m₂ + 1)).ne_top ((M (m₂ + 1)).eq_top_of_isUnit_mem h2 hu2)
  have hM_inj : Function.Injective (fun m : ℕ ↦ M (m + 1)) := by
    intro m₁ m₂ heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact False.elim (hM_lt m₁ m₂ hlt heq)
    · rfl
    · exact False.elim (hM_lt m₂ m₁ hgt heq.symm)
  have hmem_set : ∀ m : ℕ,
      M (m + 1) ∈ {P ∈ Ideal.maxSpectrum DyadicLaurent | dyadicX 0 - 1 ∈ P} := by
    intro m
    have := hM_max (m + 1)
    refine ⟨⟨hM_max (m + 1),
      Ideal.ne_bot_of_isMaximal_of_not_isField not_isField_dyadicLaurent (M (m + 1))⟩, ?_⟩
    have hdvd := add_one_dvd_pow_sub_one (x := dyadicX (m + 1)) (Nat.succ_le_succ (Nat.zero_le m))
    have hpow : dyadicX (m + 1) ^ 2 ^ m.succ = dyadicX 0 := by
      simpa only [Nat.sub_zero] using dyadicX_pow_eq (Nat.zero_le (m + 1))
    rw [hpow] at hdvd
    obtain ⟨r, hr⟩ := hdvd
    rw [hr]
    exact (M (m + 1)).mul_mem_right r (hM_mem (m + 1))
  have hinf : ({P ∈ Ideal.maxSpectrum DyadicLaurent | dyadicX 0 - 1 ∈ P}).Infinite :=
    Set.infinite_of_injective_forall_mem hM_inj hmem_set
  exact hinf (hFC (dyadicX 0 - 1) dyadicX_zero_sub_one_ne_zero)

/-- `DyadicLaurent` is not a Dedekind domain. -/
theorem not_isDedekindDomain_dyadicLaurent : ¬ IsDedekindDomain DyadicLaurent := by
  intro hD
  exact not_hasFiniteMaxCharacter_dyadicLaurent HasFiniteMaxCharacter.of_isDedekindDomain

end NonFiniteCharacter

section CoKaschProperty

/-- Every ideal of `Localization.AtPrime p` at any maximal ideal `p` of `DyadicLaurent` is
co-Kasch. -/
theorem isCoKasch_ideal_localization_dyadicLaurent
    (p : Ideal DyadicLaurent) [hp : p.IsMaximal]
    (B : Ideal (Localization.AtPrime p)) :
    IsCoKasch (Localization.AtPrime p) B := by
  let A := Localization.AtPrime p
  have : IsDiscreteValuationRing A := isDiscreteValuationRing_localization_dyadicLaurent p
  by_cases hB : B = ⊥
  · subst hB
    exact isCoKasch_of_subsingleton
  · obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal B).principal
    have hb0 : b ≠ 0 := by
      intro h0
      apply hB
      rw [hb, h0, Ideal.span_singleton_eq_bot]
    let f : A →ₗ[A] B :=
      { toFun := fun a ↦ ⟨a * b, by rw [hb, Ideal.mem_span_singleton]; exact dvd_mul_left b a⟩
        map_add' := fun a₁ a₂ ↦ Subtype.ext (add_mul a₁ a₂ b)
        map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a b) }
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        exact mul_right_cancel₀ hb0 hval
      · rw [hb, Ideal.mem_span_singleton] at hy
        obtain ⟨a, rfl⟩ := hy
        exact ⟨a, Subtype.ext (mul_comm a b)⟩
    let e : A ≃ₗ[A] B := LinearEquiv.ofBijective f hf_bij
    exact (isCoKasch_congr e).mp (IsCoKasch.of_free A)

/-- Every ideal of `DyadicLaurent` is co-Kasch. -/
theorem isCoKasch_ideal_dyadicLaurent (I : Ideal DyadicLaurent) :
    IsCoKasch DyadicLaurent I := by
  by_cases hI : I = ⊥
  · subst hI
    exact isCoKasch_of_subsingleton
  · refine isCoKasch_iff.mpr fun K S hS ↦ ?_
    obtain ⟨J, hJ, ⟨eS⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    have : IsSimpleModule DyadicLaurent (DyadicLaurent ⧸ J) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
    let R := DyadicLaurent
    let RJ := Localization.AtPrime J
    have : IsDiscreteValuationRing RJ := isDiscreteValuationRing_localization_dyadicLaurent J
    let IJ : Ideal RJ := I.map (algebraMap R RJ)
    have hIJ_ne : IJ ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
      have hinj : Function.Injective (algebraMap R RJ) :=
        IsLocalization.injective RJ J.primeCompl_le_nonZeroDivisors
      exact (Submodule.ne_bot_iff IJ).mpr
        ⟨algebraMap R RJ a, Ideal.mem_map_of_mem _ haI,
          fun h0 ↦ ha0 (hinj (h0.trans (map_zero _).symm))⟩
    obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal IJ).principal
    have hc0 : c ≠ 0 := by
      intro h0
      apply hIJ_ne
      rw [hc, h0, Ideal.span_singleton_eq_bot]
    let g_loc : I →ₗ[R] IJ :=
      { toFun := fun x ↦ ⟨algebraMap R RJ x.1, Ideal.mem_map_of_mem _ x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          change algebraMap R RJ (r * x.1) = r • algebraMap R RJ x.1
          rw [map_mul, Algebra.smul_def]) }
    let mult_c : RJ →ₗ[RJ] IJ :=
      { toFun := fun r ↦ ⟨r * c, by rw [hc, Ideal.mem_span_singleton]; exact dvd_mul_left c r⟩
        map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ c)
        map_smul' := fun r₁ r₂ ↦ Subtype.ext (mul_assoc r₁ r₂ c) }
    have hmc_bij : Function.Bijective mult_c := by
      refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · exact mul_right_cancel₀ hc0 (congrArg Subtype.val h)
      · rw [hc, Ideal.mem_span_singleton] at hy
        obtain ⟨r, rfl⟩ := hy
        exact ⟨r, Subtype.ext (mul_comm r c)⟩
    let ec : RJ ≃ₗ[RJ] IJ := LinearEquiv.ofBijective mult_c hmc_bij
    let qEquiv : (R ⧸ J) ≃ₗ[R] (RJ ⧸ IsLocalRing.maximalIdeal RJ) :=
      (IsLocalization.AtPrime.equivQuotMaximalIdeal J RJ).toLinearEquiv
    let Φ : I →ₗ[R] (R ⧸ J) :=
      qEquiv.symm.toLinearMap ∘ₗ
        (IsLocalRing.maximalIdeal RJ).mkQ.restrictScalars R ∘ₗ
        ec.symm.toLinearMap.restrictScalars R ∘ₗ
        g_loc
    have hΦ_ne : Φ ≠ 0 := by
      intro h0
      have hsub : IJ ≤ IsLocalRing.maximalIdeal RJ * Ideal.span {c} := by
        dsimp only [IJ]
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        have hfx := congrArg qEquiv (LinearMap.congr_fun h0 ⟨x, hx⟩)
        change qEquiv (qEquiv.symm
          ((IsLocalRing.maximalIdeal RJ).mkQ (ec.symm (g_loc ⟨x, hx⟩)))) = qEquiv 0 at hfx
        rw [qEquiv.apply_symm_apply, map_zero, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hfx
        have heq_mul : (ec.symm (g_loc ⟨x, hx⟩) : RJ) * c = algebraMap R RJ x := by
          exact congrArg Subtype.val (ec.apply_symm_apply (g_loc ⟨x, hx⟩))
        rw [Ideal.mem_comap, ← heq_mul]
        exact Ideal.mul_mem_mul hfx (Ideal.subset_span rfl)
      have hc_mem : c ∈ IsLocalRing.maximalIdeal RJ * Ideal.span {c} :=
        hsub (by rw [hc]; exact Ideal.subset_span rfl)
      obtain ⟨m, hm, hmc⟩ := (Ideal.mem_mul_span_singleton).mp hc_mem
      have hm1 : m = 1 := mul_right_cancel₀ hc0 (hmc.trans (one_mul c).symm)
      exact (IsLocalRing.maximalIdeal.isMaximal RJ).ne_top
        ((Ideal.eq_top_iff_one _).mpr (hm1 ▸ hm))
    have hnontriv : Nontrivial (I →ₗ[R] (R ⧸ J)) := ⟨⟨Φ, 0, hΦ_ne⟩⟩
    obtain ⟨f₀, hf₀⟩ :=
      exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr hnontriv
    exact ⟨eS.symm.toLinearMap ∘ₗ f₀, eS.symm.surjective.comp hf₀⟩

/-- Counterexample to Proposition 4.3 `(3) ⇒ (4)` (`main.tex`,
lines 768–788): the dyadic Laurent group algebra `DyadicLaurent` is an integral domain that is
not a field, is Prüfer, has every ideal and every localization ideal co-Kasch, and has DVR
localizations at all maximal ideals, yet is not a Dedekind domain. -/
theorem exists_counterexample_prop_4_3 :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      ¬ IsField R ∧ IsPruferDomain R ∧
        (∀ I : Ideal R, IsCoKasch R I) ∧
        (∀ (p : Ideal R) [p.IsMaximal],
          ∀ B : Ideal (Localization.AtPrime p), IsCoKasch (Localization.AtPrime p) B) ∧
        (∀ (p : Ideal R) [p.IsMaximal],
          IsDiscreteValuationRing (Localization.AtPrime p)) ∧
        ¬ IsDedekindDomain R :=
  ⟨DyadicLaurent, inferInstance, inferInstance,
    not_isField_dyadicLaurent, isPruferDomain_dyadicLaurent,
    isCoKasch_ideal_dyadicLaurent, isCoKasch_ideal_localization_dyadicLaurent,
    fun p _ ↦ isDiscreteValuationRing_localization_dyadicLaurent p,
    not_isDedekindDomain_dyadicLaurent⟩

end CoKaschProperty

end Papers.arxiv_2409_04059
