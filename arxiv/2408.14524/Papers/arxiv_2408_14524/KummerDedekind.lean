module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Exponent

/-!
# Kummer–Dedekind Factorization, Monic Lifts, and Dedekind Cofactor

This module formalizes the Kummer–Dedekind prime-ideal factorization theorem and the canonical
Dedekind cofactor polynomial $M(X) = \frac{1}{p}(f(X) - \prod_i G_i(X)^{e_i}) \in \mathbb{Z}[X]$
with lift-invariance modulo $p$ at repeated factors:

1. **Kummer–Dedekind prime-ideal factorization**: when
   $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ and $\bar{f}(X) = \prod_j \varphi_j(X)^{a_j}$ is
   the factorization of $f = \mathrm{minpoly}_{\mathbb{Z}}(\theta)$ modulo $p$ into powers of
   distinct monic irreducibles lifted to $F_j \in \mathbb{Z}[X]$, the ideals
   $\mathfrak{p}_j = p\mathcal{O}_K + F_j(\theta)\mathcal{O}_K$ are distinct primes satisfying
   $p\mathcal{O}_K = \prod_j \mathfrak{p}_j^{a_j}$ and
   $N(\mathfrak{p}_j) = p^{\deg \varphi_j}$.
2. **Canonical monic lift and Dedekind cofactor**: explicit monic lift `zmodMonicLift` from
   $(\mathbb{Z}/p\mathbb{Z})[X]$ to $\mathbb{Z}[X]$ and canonical Dedekind cofactor
   `dedekindCofactor`, together with lift-invariance `dvd_map_dedekindCofactor_iff` at factors of
   multiplicity $\ge 2$.

## Main declarations

* `Papers.arxiv_2408_14524.kummer_dedekind_factorization`,
  `Papers.arxiv_2408_14524.kummer_dedekind_factorization_of_monic`: Kummer–Dedekind prime-ideal
  factorization of $p\mathcal{O}_K$ when $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$.
* `Papers.arxiv_2408_14524.zmodMonicLift`,
  `Papers.arxiv_2408_14524.zmodMonicLift_def`,
  `Papers.arxiv_2408_14524.natDegree_zmodMonicLift`,
  `Papers.arxiv_2408_14524.monic_zmodMonicLift`,
  `Papers.arxiv_2408_14524.map_zmodMonicLift`: canonical monic lift from
  $(\mathbb{Z}/p\mathbb{Z})[X]$ to $\mathbb{Z}[X]$.
* `Papers.arxiv_2408_14524.dedekindCofactor`,
  `Papers.arxiv_2408_14524.dedekindCofactor_def`,
  `Papers.arxiv_2408_14524.C_mul_dedekindCofactor_eq_sub_prod`,
  `Papers.arxiv_2408_14524.dvd_map_dedekindCofactor_iff`: canonical Dedekind cofactor $M(X)$
  and lift-invariance at repeated factors.

## Source correspondence

* Unlabelled introductory Kummer–Dedekind theorem (lines 141–144):
  `kummer_dedekind_factorization`, `kummer_dedekind_factorization_of_monic`.
* Display `\label{E1}` (second equation, lines 155–158):
  `zmodMonicLift`, `dedekindCofactor`, `C_mul_dedekindCofactor_eq_sub_prod`.

## Formalization Notes

None.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-! ### 1. Kummer–Dedekind prime ideal factorization -/

private theorem multiset_prod_eq_finset_prod_count {M : Type*} [CommMonoid M] [DecidableEq M] :
    ∀ s : Multiset M, s.prod = ∏ x ∈ s.toFinset, x ^ s.count x := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha,
        ← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ (a ::ₘ s).count x) ha,
        ← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ s.count x) ha,
        Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
    · have hanot : a ∉ s := mt Multiset.mem_toFinset.mpr ha
      rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem hanot, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hxa]

private theorem multiplicity_prod_pow_of_irreducible {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {φ : ι → F[X]} {a : ι → ℕ} (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic)
    (hinj : Function.Injective φ) (j : ι) :
    multiplicity (φ j) (∏ k, φ k ^ a k) = a j := by
  classical
  refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
  · rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k ^ a k) (Finset.mem_univ j)]
    exact dvd_mul_right _ _
  · rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k ^ a k) (Finset.mem_univ j),
      pow_succ, mul_dvd_mul_iff_left (pow_ne_zero (a j) (hφ j).ne_zero)]
    intro hdvd
    have hprime : Prime (φ j) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hφ j)
    obtain ⟨k, hk, hjk⟩ := hprime.exists_mem_finset_dvd hdvd
    have hdvd_k : φ j ∣ φ k := hprime.dvd_of_dvd_pow hjk
    have heq : φ j = φ k :=
      eq_of_monic_of_associated (hφm j) (hφm k) ((hφ j).associated_of_dvd (hφ k) hdvd_k)
    exact (Finset.mem_erase.mp hk).1 (hinj heq).symm

/-- **Kummer–Dedekind prime-ideal factorization.** Let `θ` be an integral primitive element of a
number field `K` and `p` a prime with `p ∤ [𝓞 K : ℤ[θ]]`. If `minpoly ℤ θ` factors modulo `p` as
`∏ j, φ j ^ a j` for distinct monic irreducibles `φ j` over `ZMod p` with positive exponents `a j`
and integer lifts `F j : ℤ[X]` reducing modulo `p` to `φ j`, then the ideals
`P j = (p) ⊔ (F j (θ))` are distinct prime ideals of `𝓞 K` satisfying `(p) = ∏ j, P j ^ a j` and
`Ideal.absNorm (P j) = p ^ (φ j).natDegree`. -/
theorem kummer_dedekind_factorization {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {a : ι → ℕ} {F : ι → ℤ[X]}
    (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic) (hinj : Function.Injective φ)
    (ha : ∀ j, 0 < a j) (hF : ∀ j, (F j).map (Int.castRingHom (ZMod p)) = φ j)
    (hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = ∏ j, φ j ^ a j)
    (hp : ¬ p ∣ θ.index) :
    let P : ι → Ideal (𝓞 K) :=
      fun j ↦ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {aeval θ.1 (F j)}
    (∀ j, (P j).IsPrime) ∧
      Function.Injective P ∧
      Ideal.span {(p : 𝓞 K)} = ∏ j, P j ^ a j ∧
      ∀ j, Ideal.absNorm (P j) = p ^ (φ j).natDegree := by
  classical
  intro P
  have hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ.1 :=
    mt θ.dvd_index_iff_dvd_exponent.mpr hp
  have hmem : ∀ j, φ j ∈ NumberField.RingOfIntegers.monicFactorsMod θ.1 p := fun j ↦ by
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff]
    refine ⟨hφ j, hφm j, ?_⟩
    rw [hfact]
    exact (dvd_pow_self (φ j) (ha j).ne').trans
      (Finset.dvd_prod_of_mem (fun k ↦ φ k ^ a k) (Finset.mem_univ j))
  have hmem_F : ∀ j,
      (F j).map (Int.castRingHom (ZMod p)) ∈
        NumberField.RingOfIntegers.monicFactorsMod θ.1 p := fun j ↦ by
    rw [hF j]
    exact hmem j
  have hbij_φ : Function.Bijective
      (fun j : ι ↦ (⟨φ j, hmem j⟩ : NumberField.RingOfIntegers.monicFactorsMod θ.1 p)) := by
    refine ⟨fun j₁ j₂ h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨Q, hQ⟩ ↦ ?_⟩
    obtain ⟨hQ_irr, hQ_mon, hQ_dvd⟩ := NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp hQ
    rw [hfact] at hQ_dvd
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
    obtain ⟨j, -, hj⟩ := hQ_prime.exists_mem_finset_dvd hQ_dvd
    have hdvd_j : Q ∣ φ j := hQ_prime.dvd_of_dvd_pow hj
    have heq : Q = φ j :=
      eq_of_monic_of_associated hQ_mon (hφm j) (hQ_irr.associated_of_dvd (hφ j) hdvd_j)
    exact ⟨j, Subtype.ext heq.symm⟩
  let e_idx : ι ≃ NumberField.RingOfIntegers.monicFactorsMod θ.1 p := Equiv.ofBijective _ hbij_φ
  let e_kd := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp
  let eP : ι ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := e_idx.trans e_kd.symm
  have heP_eq : ∀ j, (eP j : Ideal (𝓞 K)) = P j := fun j ↦ by
    dsimp [eP, e_idx, e_kd, P]
    have h1 := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
      hexp (hmem_F j)
    have hsub : (⟨(F j).map (Int.castRingHom (ZMod p)), hmem_F j⟩ :
        NumberField.RingOfIntegers.monicFactorsMod θ.1 p) = ⟨φ j, hmem j⟩ :=
      Subtype.ext (hF j)
    rw [hsub] at h1
    rw [h1, ← Ideal.span_insert]
  have hP_prime : ∀ j, (P j).IsPrime := fun j ↦ heP_eq j ▸ (eP j).2.1
  have hP_inj : Function.Injective P := fun j₁ j₂ h ↦
    eP.injective (Subtype.ext ((heP_eq j₁).trans (h.trans (heP_eq j₂).symm)))
  refine ⟨hP_prime, hP_inj, ?_, ?_⟩
  · let pInt : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpInt_ne_bot : pInt ≠ ⊥ := by
      simp [pInt, (Fact.out : p.Prime).ne_zero]
    let J : Ideal (𝓞 K) := pInt.map (algebraMap ℤ (𝓞 K))
    have hJ_eq : J = Ideal.span {(p : 𝓞 K)} := by
      simp [J, pInt, Ideal.map_span]
    have hJ_ne_bot : J ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hpInt_ne_bot
    have hJ_ne_zero : J ≠ 0 := (Ideal.zero_eq_bot (R := 𝓞 K)).symm ▸ hJ_ne_bot
    let nf := UniqueFactorizationMonoid.normalizedFactors J
    have hprod_nf : nf.prod = J :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne_zero)
    rw [← hJ_eq, ← hprod_nf, multiset_prod_eq_finset_prod_count nf]
    refine Finset.prod_bij' (fun Q hQ ↦ eP.symm ⟨Q, ?_⟩) (fun j _ ↦ P j)
      (fun Q _ ↦ Finset.mem_univ _) (fun j _ ↦ ?_)
      (fun Q hQ ↦ ?_) (fun j _ ↦ ?_) (fun Q hQ ↦ ?_)
    · rw [Multiset.mem_toFinset] at hQ
      exact (pInt.mem_primesOver_iff_mem_normalizedFactors (𝓞 K) hpInt_ne_bot).mpr hQ
    · rw [Multiset.mem_toFinset, ← pInt.mem_primesOver_iff_mem_normalizedFactors (𝓞 K) hpInt_ne_bot,
        ← heP_eq j]
      exact (eP j).2
    · rw [← heP_eq]
      exact congrArg Subtype.val (eP.apply_symm_apply _)
    · apply eP.injective
      ext
      simp [heP_eq]
    · set j := eP.symm ⟨Q, (pInt.mem_primesOver_iff_mem_normalizedFactors (𝓞 K) hpInt_ne_bot).mpr
        (Multiset.mem_toFinset.mp hQ)⟩
      have hjQ : P j = Q := by
        rw [← heP_eq j]
        exact congrArg Subtype.val (eP.apply_symm_apply _)
      rw [← hjQ]
      congr 1
      have hLO : (P j).LiesOver pInt := heP_eq j ▸ (eP j).2.2
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pInt (P j) hJ_ne_bot,
        ← heP_eq j]
      dsimp [eP, e_idx, e_kd]
      rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
        hexp (hmem j), hfact, multiplicity_prod_pow_of_irreducible hφ hφm hinj j]
  · intro j
    let _ : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
    have hP_span : P j = Ideal.span {(p : 𝓞 K), aeval θ.1 (F j)} := by
      dsimp [P]
      rw [Ideal.span_insert]
    have hquot_equiv := NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpanPair hexp (hmem_F j)
    rw [Ideal.absNorm_eq_natCard, hP_span, ← Nat.card_congr hquot_equiv.toEquiv, hF j]
    let pb := AdjoinRoot.powerBasis (hφ j).ne_zero
    change Nat.card (AdjoinRoot (φ j)) = p ^ (φ j).natDegree
    rw [Nat.card_congr pb.basis.equivFun.toEquiv]
    simp [pb]

/-- Specialization of `kummer_dedekind_factorization` when the integer lifts `F j` are monic, so
`(F j).natDegree = (φ j).natDegree` and `Ideal.absNorm (P j) = p ^ (F j).natDegree`. -/
theorem kummer_dedekind_factorization_of_monic {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {a : ι → ℕ} {F : ι → ℤ[X]}
    (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic) (hinj : Function.Injective φ)
    (ha : ∀ j, 0 < a j) (hFm : ∀ j, (F j).Monic)
    (hF : ∀ j, (F j).map (Int.castRingHom (ZMod p)) = φ j)
    (hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = ∏ j, φ j ^ a j)
    (hp : ¬ p ∣ θ.index) :
    let P : ι → Ideal (𝓞 K) :=
      fun j ↦ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {aeval θ.1 (F j)}
    (∀ j, (P j).IsPrime) ∧
      Function.Injective P ∧
      Ideal.span {(p : 𝓞 K)} = ∏ j, P j ^ a j ∧
      ∀ j, Ideal.absNorm (P j) = p ^ (F j).natDegree := by
  obtain ⟨h1, h2, h3, h4⟩ := kummer_dedekind_factorization θ hφ hφm hinj ha hF hfact hp
  refine ⟨h1, h2, h3, fun j ↦ ?_⟩
  rw [h4 j, ← hF j, (hFm j).natDegree_map]

/-! ### 2. Canonical monic lift and Dedekind cofactor -/

/-- Canonical monic lift of `q : (ZMod p)[X]` to `ℤ[X]`, taking representatives in `{0, …, p - 1}`
(or `ℕ` for `p = 0`) for all coefficients below `q.natDegree` and `1` in degree `q.natDegree`. -/
noncomputable def zmodMonicLift {p : ℕ} (q : (ZMod p)[X]) : ℤ[X] :=
  X ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree, C ((q.coeff i).val : ℤ) * X ^ i

/-- Unfolding equation for `zmodMonicLift`. -/
theorem zmodMonicLift_def {p : ℕ} (q : (ZMod p)[X]) :
    zmodMonicLift q =
      X ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree, C ((q.coeff i).val : ℤ) * X ^ i := by
  rw [zmodMonicLift]

private theorem coeff_sum_zmodMonicLift_eq_zero {p : ℕ} (q : (ZMod p)[X]) {m : ℕ}
    (hm : q.natDegree ≤ m) :
    (∑ i ∈ Finset.range q.natDegree, C ((q.coeff i).val : ℤ) * X ^ i).coeff m = 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

@[simp]
theorem natDegree_zmodMonicLift {p : ℕ} (q : (ZMod p)[X]) :
    (zmodMonicLift q).natDegree = q.natDegree := by
  rw [zmodMonicLift_def]
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_add, coeff_X_pow, ite_eq_right (by omega),
      coeff_sum_zmodMonicLift_eq_zero q hm.le, add_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, coeff_X_pow, ite_eq_left rfl,
      coeff_sum_zmodMonicLift_eq_zero q le_rfl, add_zero]
    exact one_ne_zero

@[simp]
theorem monic_zmodMonicLift {p : ℕ} (q : (ZMod p)[X]) :
    (zmodMonicLift q).Monic := by
  rw [Monic, leadingCoeff, natDegree_zmodMonicLift, zmodMonicLift_def, coeff_add,
    coeff_X_pow, ite_eq_left rfl, coeff_sum_zmodMonicLift_eq_zero q le_rfl, add_zero]

@[simp]
theorem map_zmodMonicLift {p : ℕ} [NeZero p] {q : (ZMod p)[X]} (hq : q.Monic) :
    (zmodMonicLift q).map (Int.castRingHom (ZMod p)) = q := by
  ext m
  rw [coeff_map, eq_intCast, zmodMonicLift_def, coeff_add, coeff_X_pow]
  rcases lt_trichotomy m q.natDegree with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, zero_add, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range q.natDegree) m, ite_eq_left (Finset.mem_range.mpr hlt),
      Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [ite_eq_left rfl, coeff_sum_zmodMonicLift_eq_zero q le_rfl, add_zero, Int.cast_one,
      ← leadingCoeff, hq.leadingCoeff]
  · rw [ite_eq_right hgt.ne', coeff_sum_zmodMonicLift_eq_zero q hgt.le, add_zero, Int.cast_zero,
      coeff_eq_zero_of_natDegree_lt hgt]

/-- Canonical Dedekind cofactor $M(X) = \frac{1}{p}(f(X) - \prod_i G_i(X)^{e_i}) \in \mathbb{Z}[X]$
associated to an integer polynomial `f` and a prime `p`, using `zmodMonicLift` on the normalized
irreducible factors of `f mod p` (and `0` if `p` is not prime). -/
noncomputable def dedekindCofactor (f : ℤ[X]) (p : ℕ) : ℤ[X] :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    let G : ℤ[X] :=
      ((UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p)))).map
        zmodMonicLift).prod
    ∑ i ∈ Finset.range ((f - G).natDegree + 1), C (((f - G).coeff i) / (p : ℤ)) * X ^ i
  else 0

/-- Unfolding equation for `dedekindCofactor`. -/
theorem dedekindCofactor_def (f : ℤ[X]) (p : ℕ) :
    dedekindCofactor f p =
      if hp : p.Prime then
        let _ : Fact p.Prime := ⟨hp⟩
        let G : ℤ[X] :=
          ((UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p)))).map
            zmodMonicLift).prod
        ∑ i ∈ Finset.range ((f - G).natDegree + 1), C (((f - G).coeff i) / (p : ℤ)) * X ^ i
      else 0 := by
  rw [dedekindCofactor]

private theorem normalizedFactors_prod_pow_eq {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {φ : ι → (ZMod p)[X]} (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic)
    (e : ι → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ j, φ j ^ e j) =
      Finset.univ.val.bind fun j ↦ Multiset.replicate (e j) (φ j) := by
  classical
  have hnorm_monic : ∀ {q : (ZMod p)[X]}, q.Monic → normalize q = q := fun {q} hq ↦
    eq_of_monic_of_associated (Polynomial.monic_normalize hq.ne_zero) hq (normalize_associated q)
  have hprod_nz : ∀ s : Multiset ι, (s.map fun k ↦ φ k ^ e k).prod ≠ 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons k s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_ne_zero (pow_ne_zero _ (hφ k).ne_zero) ih
  have hbind : ∀ s : Multiset ι,
      UniqueFactorizationMonoid.normalizedFactors (s.map fun j ↦ φ j ^ e j).prod =
        s.bind fun j ↦ Multiset.replicate (e j) (φ j) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons j s ih =>
      have hj_nz : φ j ^ e j ≠ 0 := pow_ne_zero _ (hφ j).ne_zero
      rw [Multiset.map_cons, Multiset.prod_cons,
        UniqueFactorizationMonoid.normalizedFactors_mul hj_nz (hprod_nz s),
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (hφ j),
        hnorm_monic (hφm j), Multiset.nsmul_singleton, ih, Multiset.cons_bind]
  exact hbind Finset.univ.val

/-- If `f : ℤ[X]` reduces modulo a prime `p` to `∏ j, φ j ^ e j` for monic irreducibles `φ j`
over `ZMod p`, then `C p * dedekindCofactor f p = f - ∏ j, zmodMonicLift (φ j) ^ e j`. -/
theorem C_mul_dedekindCofactor_eq_sub_prod {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ}
    (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic)
    (hfact : f.map (Int.castRingHom (ZMod p)) = ∏ j, φ j ^ e j) :
    C (p : ℤ) * dedekindCofactor f p = f - ∏ j, zmodMonicLift (φ j) ^ e j := by
  classical
  have hp : p.Prime := Fact.out
  let G : ℤ[X] :=
    ((UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p)))).map
      zmodMonicLift).prod
  have hG_eq : G = ∏ j, zmodMonicLift (φ j) ^ e j := by
    dsimp [G]
    rw [hfact, normalizedFactors_prod_pow_eq hφ hφm e, Multiset.map_bind]
    have hrep : (fun j ↦ (Multiset.replicate (e j) (φ j)).map zmodMonicLift) =
        fun j ↦ Multiset.replicate (e j) (zmodMonicLift (φ j)) := by
      funext j
      simp
    rw [hrep]
    have hprod_bind : ∀ s : Multiset ι,
        (s.bind fun j ↦ Multiset.replicate (e j) (zmodMonicLift (φ j))).prod =
          (s.map fun j ↦ zmodMonicLift (φ j) ^ e j).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons j s ih => simp [ih]
    exact hprod_bind Finset.univ.val
  have hmap_sub : (f - G).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, hfact, hG_eq, Polynomial.map_prod]
    simp only [Polynomial.map_pow, map_zmodMonicLift (hφm _), sub_self]
  have hdvd_all : (p : ℤ[X]) ∣ (f - G) :=
    (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (n := p) (f - G)).mp hmap_sub
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff] at hdvd_all
  have hsum : C (p : ℤ) *
      (∑ i ∈ Finset.range ((f - G).natDegree + 1), C (((f - G).coeff i) / (p : ℤ)) * X ^ i) =
      f - G := by
    ext m
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hm : m ∈ Finset.range ((f - G).natDegree + 1)
    · rw [ite_eq_left hm, Int.mul_ediv_cancel' (hdvd_all m)]
    · rw [ite_eq_right hm, mul_zero, coeff_eq_zero_of_natDegree_lt (by simp at hm; omega)]
  rw [dedekindCofactor_def, dite_eq_left hp]
  simpa [G, hG_eq] using hsum

/-- **Lift-invariance of Dedekind cofactor divisibility.** If `f : ℤ[X]` reduces modulo `p` to
`∏ j, φ j ^ e j` for monic irreducibles `φ j`, `Φ : ι → ℤ[X]` are arbitrary integer lifts of `φ`
with `C p * H = f - ∏ j, Φ j ^ e j`, and `e i ≥ 2` (`0 < e i` and `e i ≠ 1`), then `φ i` divides
`dedekindCofactor f p mod p` if and only if `φ i` divides `H mod p`. -/
theorem dvd_map_dedekindCofactor_iff {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ j, Irreducible (φ j)) (hφm : ∀ j, (φ j).Monic)
    (hΦ : ∀ j, (Φ j).map (Int.castRingHom (ZMod p)) = φ j)
    (hH : C (p : ℤ) * H = f - ∏ j, Φ j ^ e j)
    {i : ι} (he_pos : 0 < e i) (he_ne : e i ≠ 1) :
    φ i ∣ (dedekindCofactor f p).map (Int.castRingHom (ZMod p)) ↔
      φ i ∣ H.map (Int.castRingHom (ZMod p)) := by
  classical
  set φp := Int.castRingHom (ZMod p)
  have hp_nz : (C (p : ℤ) : ℤ[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hfact : f.map φp = ∏ j, φ j ^ e j := by
    have h0 : (C (p : ℤ) * H).map φp = 0 :=
      (Polynomial.map_intCastRingHom_zmod_eq_zero_iff _).mpr
        (by rw [← C_eq_natCast]; exact dvd_mul_right _ _)
    rw [hH, Polynomial.map_sub, Polynomial.map_prod] at h0
    simp only [Polynomial.map_pow, hΦ] at h0
    exact sub_eq_zero.mp h0
  have hM := C_mul_dedekindCofactor_eq_sub_prod hφ hφm hfact
  let Φ₀ : ι → ℤ[X] := fun j ↦ zmodMonicLift (φ j)
  suffices hdvd_diff : φ i ∣ (dedekindCofactor f p - H).map φp by
    rw [Polynomial.map_sub] at hdvd_diff
    exact ⟨fun h1 ↦ by simpa using dvd_sub h1 hdvd_diff,
      fun h2 ↦ by simpa using dvd_add hdvd_diff h2⟩
  have hC_diff : C (p : ℤ) * (dedekindCofactor f p - H) =
      ∏ j, Φ j ^ e j - ∏ j, Φ₀ j ^ e j := by
    rw [mul_sub, hM, hH]
    ring
  obtain ⟨m, hm⟩ : ∃ m, e i = m + 2 := ⟨e i - 2, by omega⟩
  let B₁ : ℤ[X] := ∏ j ∈ Finset.univ.erase i, Φ j ^ e j
  let B₀ : ℤ[X] := ∏ j ∈ Finset.univ.erase i, Φ₀ j ^ e j
  have hsplit1 : ∏ j, Φ j ^ e j = Φ i ^ e i * B₁ :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hsplit0 : ∏ j, Φ₀ j ^ e j = Φ₀ i ^ e i * B₀ :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  obtain ⟨DB, hDB⟩ : ∃ DB : ℤ[X], C (p : ℤ) * DB = B₁ - B₀ :=
    Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (by
      dsimp [B₁, B₀, Φ₀]
      rw [Polynomial.map_prod, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_pow, Polynomial.map_pow, hΦ j, map_zmodMonicLift (hφm j)])
  obtain ⟨Dᵢ, hDᵢ⟩ : ∃ Dᵢ : ℤ[X], C (p : ℤ) * Dᵢ = Φ i - Φ₀ i :=
    Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (by
      dsimp [Φ₀]; rw [hΦ i, map_zmodMonicLift (hφm i)])
  have hΦi_eq : Φ i = Φ₀ i + C (p : ℤ) * Dᵢ := eq_add_of_sub_eq' hDᵢ.symm
  have hpow_diff : ∃ Qᵢ Rᵢ : ℤ[X],
      Φ i ^ e i - Φ₀ i ^ e i = C (p : ℤ) * (Φ₀ i * Qᵢ + C (p : ℤ) * Rᵢ) := by
    rw [hm, hΦi_eq, add_pow (Φ₀ i) (C (p : ℤ) * Dᵢ) (m + 2)]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one, add_sub_cancel_right]
    have hsplit_zero : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_notMem : 0 ∉ Finset.Ico 1 (m + 2) := by simp
    rw [hsplit_zero, Finset.sum_insert h0_notMem]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    refine ⟨∑ k ∈ Finset.Ico 1 (m + 2),
        Φ₀ i ^ (k - 1) * C (p : ℤ) ^ (m + 1 - k) * Dᵢ ^ (m + 2 - k) * ((m + 2).choose k : ℤ[X]),
      C (p : ℤ) ^ m * Dᵢ ^ (m + 2), ?_⟩
    have hterm0 : (C (p : ℤ) * Dᵢ) ^ (m + 2) =
        C (p : ℤ) * (C (p : ℤ) * (C (p : ℤ) ^ m * Dᵢ ^ (m + 2))) := by
      rw [mul_pow]
      have hexp : m + 2 = m + 1 + 1 := by omega
      nth_rw 1 [hexp]
      rw [pow_succ, pow_succ]
      ring
    have hrest :
        ∑ k ∈ Finset.Ico 1 (m + 2),
            Φ₀ i ^ k * (C (p : ℤ) * Dᵢ) ^ (m + 2 - k) * ((m + 2).choose k : ℤ[X]) =
          C (p : ℤ) * (Φ₀ i *
            ∑ k ∈ Finset.Ico 1 (m + 2),
              Φ₀ i ^ (k - 1) * C (p : ℤ) ^ (m + 1 - k) * Dᵢ ^ (m + 2 - k) *
                ((m + 2).choose k : ℤ[X])) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      have hk2 : m + 2 - k = (m + 1 - k) + 1 := by omega
      nth_rw 1 [hk1]
      rw [hk2, mul_pow, pow_succ, pow_succ, pow_succ]
      ring
    rw [hterm0, hrest]
    ring
  obtain ⟨Qᵢ, Rᵢ, hQR⟩ := hpow_diff
  have hprod_diff :
      ∏ j, Φ j ^ e j - ∏ j, Φ₀ j ^ e j =
        C (p : ℤ) * ((Φ₀ i * Qᵢ + C (p : ℤ) * Rᵢ) * B₁ + Φ₀ i ^ e i * DB) := by
    rw [hsplit1, hsplit0]
    have halg : Φ i ^ e i * B₁ - Φ₀ i ^ e i * B₀ =
        (Φ i ^ e i - Φ₀ i ^ e i) * B₁ + Φ₀ i ^ e i * (B₁ - B₀) := by ring
    rw [halg, hQR, ← hDB]
    ring
  have hdiff_eq :
      dedekindCofactor f p - H = (Φ₀ i * Qᵢ + C (p : ℤ) * Rᵢ) * B₁ + Φ₀ i ^ e i * DB :=
    mul_left_cancel₀ hp_nz (hC_diff.trans hprod_diff)
  rw [hdiff_eq]
  have hCp_map : (C (p : ℤ) : ℤ[X]).map φp = 0 := by
    rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, CharP.cast_eq_zero, C_0]
  have hΦ₀_map : (Φ₀ i).map φp = φ i := map_zmodMonicLift (hφm i)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, hCp_map, zero_mul,
    add_zero, hΦ₀_map]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right (φ i) _) _) ?_
  exact dvd_mul_of_dvd_left (dvd_pow_self (φ i) he_pos.ne') _

end Papers.arxiv_2408_14524
