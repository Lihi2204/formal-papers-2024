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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2408_14524.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion

/-!
# Dedekind Criterion, Repeated-Root Reformulation, and `AdjoinRoot` Primitive Elements

This module formalizes Dedekind's index criterion, its repeated-root formulation over
$\overline{\mathbb{F}}_p$, the Eisenstein-type index criterion when $p$ divides all non-leading
coefficients, and the canonical `IntegralPrimitiveElement` attached to an `AdjoinRoot` number
field:

1. **Dedekind's criterion**: equivalence between $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$,
   non-divisibility of $\bar{M}(X)$ by repeated irreducible factors of $\bar{f}(X)$ (both for
   arbitrary lifts and for `dedekindCofactor`), and non-vanishing of $\bar{M}(\zeta)$ at every
   common root $\zeta \in \overline{\mathbb{F}}_p$ of $\bar{f}$ and $\bar{f}'$.
2. **Eisenstein-type index criterion**: when $p$ divides every non-leading coefficient of
   $\mathrm{minpoly}_{\mathbb{Z}}(\theta)$ (of degree $\ge 2$),
   $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ holds if and only if $p^2 \nmid a_0$.
3. **Concrete `AdjoinRoot` number-field constructor**: canonical `IntegralPrimitiveElement`
   attached to any monic integer polynomial $f \in \mathbb{Z}[X]$ whose image in $\mathbb{Q}[X]$
   is irreducible.

## Main declarations

* `Papers.arxiv_2408_14524.dedekind_criterion_iff`,
  `Papers.arxiv_2408_14524.not_dvd_index_iff_dedekindCofactor_of_prod`,
  `Papers.arxiv_2408_14524.not_dvd_index_iff_dedekindCofactor`: Dedekind's criterion for
  arbitrary lifts and for `dedekindCofactor`.
* `Papers.arxiv_2408_14524.not_dvd_index_iff_forall_repeated_root_of_lifts`,
  `Papers.arxiv_2408_14524.not_dvd_index_iff_forall_repeated_root`: repeated-root
  characterization of $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ over $\overline{\mathbb{F}}_p$.
* `Papers.arxiv_2408_14524.not_dvd_index_iff_not_prime_sq_dvd_coeff_zero`: criterion
  $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]] \iff p^2 \nmid a_0$ when $p$ divides all
  non-leading coefficients of $\mathrm{minpoly}_{\mathbb{Z}}(\theta)$.
* `Papers.arxiv_2408_14524.irreducible_map_rat_of_monic`,
  `Papers.arxiv_2408_14524.isIntegral_adjoinRoot_root`,
  `Papers.arxiv_2408_14524.adjoinRootIntegralPrimitiveElement`,
  `Papers.arxiv_2408_14524.adjoinRootIntegralPrimitiveElement_def`,
  `Papers.arxiv_2408_14524.coe_coe_adjoinRootIntegralPrimitiveElement`,
  `Papers.arxiv_2408_14524.minpoly_adjoinRootIntegralPrimitiveElement`: canonical primitive
  element of $\mathbb{Q}[X]/(f)$ for a monic irreducible $f \in \mathbb{Z}[X]$.

## Source correspondence

* Theorem 2.2 (`\label{T4}`, lines 250–252):
  `dedekind_criterion_iff`, `not_dvd_index_iff_dedekindCofactor_of_prod`,
  `not_dvd_index_iff_dedekindCofactor`, `not_dvd_index_iff_forall_repeated_root_of_lifts`,
  `not_dvd_index_iff_forall_repeated_root`.
* Lemma 2.4 (`\label{L5}`, lines 261–266):
  `not_dvd_index_iff_not_prime_sq_dvd_coeff_zero`.

## Formalization Notes

None.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-! ### 1. Dedekind's criterion and repeated-root reformulation -/

/-- **Dedekind's criterion.** If `minpoly ℤ θ` reduces modulo `p` to `∏ i, φ i ^ e i` for distinct
monic irreducibles `φ i` with `0 < e i`, `Φ i` lifts `φ i`, and
`C p * H = minpoly ℤ θ - ∏ i, Φ i ^ e i`, then `p ∤ [𝓞 K : ℤ[θ]]` iff for each `i`, either
`e i = 1` or `φ i ∤ H mod p`. -/
theorem dedekind_criterion_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic) (hinj : Function.Injective φ)
    (he : ∀ i, 0 < e i) (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i) :
    ¬ p ∣ θ.index ↔ ∀ i, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod p)) :=
  θ.not_dvd_index_iff hφ hφm hinj he hΦ hH

/-- Dedekind's criterion stated directly in terms of `dedekindCofactor (minpoly ℤ θ.1) p` for an
explicit mod-`p` factorization `∏ i, φ i ^ e i`. -/
theorem not_dvd_index_iff_dedekindCofactor_of_prod {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic) (hinj : Function.Injective φ)
    (he : ∀ i, 0 < e i)
    (hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = ∏ i, φ i ^ e i) :
    ¬ p ∣ θ.index ↔
      ∀ i, e i = 1 ∨
        ¬ φ i ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p)) :=
  θ.not_dvd_index_iff hφ hφm hinj he (fun i ↦ map_zmodMonicLift (hφm i))
    (C_mul_dedekindCofactor_eq_sub_prod hφ hφm hfact)

private theorem multiset_prod_eq_finset_prod_count' {M : Type*} [CommMonoid M] [DecidableEq M] :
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

private theorem canonical_mod_factorization {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic) :
    let nf := UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p)))
    f.map (Int.castRingHom (ZMod p)) =
      ∏ q : nf.toFinset, (q : (ZMod p)[X]) ^ nf.count (q : (ZMod p)[X]) := by
  classical
  intro nf
  have hfBar_mon : (f.map (Int.castRingHom (ZMod p))).Monic := hf.map _
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hfBar_mon.ne_zero
  have hmult_mon : ∀ s : Multiset (ZMod p)[X], (∀ q ∈ s, q.Monic) → s.prod.Monic := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact monic_one
    | cons q s ih =>
      rw [Multiset.prod_cons]
      exact (hs q (Multiset.mem_cons_self q s)).mul
        (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
  have hnf_mon : nf.prod.Monic :=
    hmult_mon nf fun q hq ↦
      ((Polynomial.mem_normalizedFactors_iff hfBar_mon.ne_zero).mp hq).2.1
  have hprod_eq : nf.prod = f.map (Int.castRingHom (ZMod p)) :=
    eq_of_monic_of_associated hnf_mon hfBar_mon hassoc
  rw [← hprod_eq, multiset_prod_eq_finset_prod_count' nf, ← Finset.prod_coe_sort]

/-- Intrinsic formulation of Dedekind's criterion using `dedekindCofactor`: for a prime `p`,
`p ∤ [𝓞 K : ℤ[θ]]` if and only if no monic irreducible polynomial `φ` over `ZMod p` whose square
divides `minpoly ℤ θ mod p` also divides `dedekindCofactor (minpoly ℤ θ) p mod p`. -/
theorem not_dvd_index_iff_dedekindCofactor {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] :
    ¬ p ∣ θ.index ↔
      ∀ φ : (ZMod p)[X], Irreducible φ → φ.Monic →
        φ ^ 2 ∣ (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) →
          ¬ φ ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p)) := by
  classical
  set f := minpoly ℤ θ.1
  have hf_mon : f.Monic := minpoly.monic θ.1.isIntegral
  set fBar := f.map (Int.castRingHom (ZMod p))
  have hfBar_nz : fBar ≠ 0 := (hf_mon.map _).ne_zero
  let nf := UniqueFactorizationMonoid.normalizedFactors fBar
  let S := nf.toFinset
  have hφ : ∀ q : S, Irreducible (q : (ZMod p)[X]) := fun q ↦
    ((Polynomial.mem_normalizedFactors_iff hfBar_nz).mp (Multiset.mem_toFinset.mp q.2)).1
  have hφm : ∀ q : S, (q : (ZMod p)[X]).Monic := fun q ↦
    ((Polynomial.mem_normalizedFactors_iff hfBar_nz).mp (Multiset.mem_toFinset.mp q.2)).2.1
  have he : ∀ q : S, 0 < nf.count (q : (ZMod p)[X]) := fun q ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp q.2)
  have hfact : fBar = ∏ q : S, (q : (ZMod p)[X]) ^ nf.count (q : (ZMod p)[X]) :=
    canonical_mod_factorization hf_mon
  rw [not_dvd_index_iff_dedekindCofactor_of_prod θ hφ hφm Subtype.val_injective he hfact]
  constructor
  · intro hall φ hφ_irr hφ_mon hφ2
    have hφ_dvd : φ ∣ fBar := (dvd_pow_self φ (by omega : 2 ≠ 0)).trans hφ2
    have hφ_mem : φ ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hfBar_nz]
      exact ⟨hφ_irr, hφ_mon, hφ_dvd⟩
    let q : S := ⟨φ, hφ_mem⟩
    have hcount_ne1 : nf.count (q : (ZMod p)[X]) ≠ 1 := by
      intro h1
      have hsplit : fBar = φ * ∏ r ∈ Finset.univ.erase q, (r : (ZMod p)[X]) ^ nf.count r.1 := by
        rw [hfact, ← Finset.mul_prod_erase Finset.univ
          (fun r : S ↦ r.1 ^ nf.count r.1) (Finset.mem_univ q), h1, pow_one]
      have hφ2' : φ * φ ∣ φ * ∏ r ∈ Finset.univ.erase q, (r : (ZMod p)[X]) ^ nf.count r.1 := by
        rwa [← sq, ← hsplit]
      have hdvd_rest : φ ∣ ∏ r ∈ Finset.univ.erase q, (r : (ZMod p)[X]) ^ nf.count r.1 :=
        (mul_dvd_mul_iff_left hφ_irr.ne_zero).mp hφ2'
      have hprime : Prime φ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hφ_irr
      obtain ⟨r, hr, hφr⟩ := hprime.exists_mem_finset_dvd hdvd_rest
      have hdvd_r : φ ∣ r.1 := hprime.dvd_of_dvd_pow hφr
      have heq : φ = r.1 :=
        eq_of_monic_of_associated hφ_mon (hφm r) (hφ_irr.associated_of_dvd (hφ r) hdvd_r)
      exact (Finset.mem_erase.mp hr).1 (Subtype.ext heq.symm)
    exact (hall q).resolve_left hcount_ne1
  · intro hall q
    by_cases h1 : nf.count (q : (ZMod p)[X]) = 1
    · exact Or.inl h1
    · refine Or.inr (hall q.1 (hφ q) (hφm q) ?_)
      have hge2 : 2 ≤ nf.count (q : (ZMod p)[X]) := by have := he q; omega
      rw [hfact]
      exact (pow_dvd_pow (q : (ZMod p)[X]) hge2).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ q))

/-- **Repeated-root Dedekind criterion (arbitrary lifts).** Suppose `minpoly ℤ θ` reduces modulo
`p` to `∏ i, φ i ^ e i` for distinct monic irreducibles `φ i` over `ZMod p` with `0 < e i`, `Φ i`
lifts `φ i`, and `C p * H = minpoly ℤ θ - ∏ i, Φ i ^ e i`. Then `p ∤ [𝓞 K : ℤ[θ]]` if and only if
no common root `ζ : AlgebraicClosure (ZMod p)` of `minpoly ℤ θ mod p` and its derivative is a root
of `H mod p`. -/
theorem not_dvd_index_iff_forall_repeated_root_of_lifts {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic) (hinj : Function.Injective φ)
    (he : ∀ i, 0 < e i) (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i) :
    let φp := Int.castRingHom (ZMod p)
    let fBar := (minpoly ℤ θ.1).map φp
    ¬ p ∣ θ.index ↔
      ∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ fBar = 0 → aeval ζ (derivative fBar) = 0 → aeval ζ (H.map φp) ≠ 0 := by
  classical
  intro φp fBar
  have hfact : fBar = ∏ i, φ i ^ e i := θ.map_minpoly_eq_prod_of_C_mul_eq hΦ hH
  rw [θ.not_dvd_index_iff hφ hφm hinj he hΦ hH]
  have hrep_iff : ∀ ζ : AlgebraicClosure (ZMod p),
      (aeval ζ fBar = 0 ∧ aeval ζ (derivative fBar) = 0) ↔
        ∃ i, e i ≠ 1 ∧ aeval ζ (φ i) = 0 := by
    intro ζ
    constructor
    · rintro ⟨hf0, hdf0⟩
      have hprod0 : ∏ j, aeval ζ (φ j) ^ e j = 0 := by
        simpa [hfact, map_prod, map_pow] using hf0
      obtain ⟨i, -, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hζi : aeval ζ (φ i) = 0 := by
        by_contra hnz
        exact pow_ne_zero (e i) hnz hi0
      refine ⟨i, ?_, hζi⟩
      intro he1
      let R : (ZMod p)[X] := ∏ j ∈ Finset.univ.erase i, φ j ^ e j
      have hf_split : fBar = φ i * R := by
        rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), he1, pow_one]
      have hR_nz : aeval ζ R ≠ 0 := by
        dsimp [R]
        rw [map_prod]
        intro h0
        obtain ⟨j, hj, hzj⟩ := Finset.prod_eq_zero_iff.mp h0
        rw [map_pow] at hzj
        refine pow_ne_zero (e j) (fun hζj ↦ ?_) hzj
        have hji : φ i ≠ φ j := fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h).symm
        have hndvd : ¬ φ i ∣ φ j := fun hdvd ↦
          hji (eq_of_monic_of_associated (hφm i) (hφm j) ((hφ i).associated_of_dvd (hφ j) hdvd))
        obtain ⟨u, v, huv⟩ := (hφ i).coprime_iff_not_dvd.mpr hndvd
        have h1 := congrArg (aeval ζ) huv
        simp only [map_add, map_mul, hζi, hζj, mul_zero, add_zero, map_one] at h1
        exact zero_ne_one h1
      have hdf_split : aeval ζ (derivative (φ i)) = 0 := by
        rw [hf_split, derivative_mul, map_add, map_mul, map_mul, hζi, zero_mul, add_zero] at hdf0
        exact (mul_eq_zero.mp hdf0).resolve_right hR_nz
      have hsep : (φ i).Separable := PerfectField.separable_of_irreducible (hφ i)
      obtain ⟨u, v, huv⟩ := hsep
      have h1 := congrArg (aeval ζ) huv
      simp only [map_add, map_mul, hζi, hdf_split, mul_zero, add_zero, map_one] at h1
      exact zero_ne_one h1
    · rintro ⟨i, he_ne, hζi⟩
      have hei_pos : 0 < e i := he i
      obtain ⟨m, hm⟩ : ∃ m, e i = m + 2 := ⟨e i - 2, by omega⟩
      let Q : (ZMod p)[X] := φ i ^ m * ∏ j ∈ Finset.univ.erase i, φ j ^ e j
      have hf_sq : fBar = φ i * (φ i * Q) := by
        rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hm]
        ring
      refine ⟨by rw [hf_sq, map_mul, hζi, zero_mul], ?_⟩
      simp only [hf_sq, derivative_mul, map_add, map_mul, hζi, zero_mul, mul_zero, add_zero]
  have hdvd_iff_aeval : ∀ (i : ι) (ζ : AlgebraicClosure (ZMod p)),
      aeval ζ (φ i) = 0 → (aeval ζ (H.map φp) = 0 ↔ φ i ∣ H.map φp) := by
    intro i ζ hζi
    constructor
    · intro hζH
      have hint : IsIntegral (ZMod p) ζ := ⟨φ i, hφm i, hζi⟩
      have hmin_dvd_φ : minpoly (ZMod p) ζ ∣ φ i := minpoly.dvd (ZMod p) ζ hζi
      have hmin_eq : minpoly (ZMod p) ζ = φ i :=
        eq_of_monic_of_associated (minpoly.monic hint) (hφm i)
          ((minpoly.irreducible hint).associated_of_dvd (hφ i) hmin_dvd_φ)
      exact hmin_eq ▸ minpoly.dvd (ZMod p) ζ hζH
    · rintro ⟨Q, hQ⟩
      rw [hQ, map_mul, hζi, zero_mul]
  constructor
  · intro hall ζ hf0 hdf0
    obtain ⟨i, he_ne, hζi⟩ := (hrep_iff ζ).mp ⟨hf0, hdf0⟩
    have hndvd : ¬ φ i ∣ H.map φp := (hall i).resolve_left he_ne
    exact mt (hdvd_iff_aeval i ζ hζi).mp hndvd
  · intro hall i
    by_cases he1 : e i = 1
    · exact Or.inl he1
    · refine Or.inr fun hdvd ↦ ?_
      have hdeg_ne : (φ i).degree ≠ 0 := (degree_pos_of_irreducible (hφ i)).ne'
      obtain ⟨ζ, hζi⟩ :=
        IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) (φ i) hdeg_ne
      obtain ⟨hf0, hdf0⟩ := (hrep_iff ζ).mpr ⟨i, he1, hζi⟩
      exact hall ζ hf0 hdf0 ((hdvd_iff_aeval i ζ hζi).mpr hdvd)

/-- **Repeated-root Dedekind criterion (intrinsic cofactor form).** For a prime `p`,
`p ∤ [𝓞 K : ℤ[θ]]` if and only if every common root `ζ : AlgebraicClosure (ZMod p)` of
`minpoly ℤ θ mod p` and its derivative satisfies
`aeval ζ ((dedekindCofactor (minpoly ℤ θ) p) mod p) ≠ 0`. -/
theorem not_dvd_index_iff_forall_repeated_root {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] :
    let φp := Int.castRingHom (ZMod p)
    let fBar := (minpoly ℤ θ.1).map φp
    ¬ p ∣ θ.index ↔
      ∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ fBar = 0 → aeval ζ (derivative fBar) = 0 →
          aeval ζ ((dedekindCofactor (minpoly ℤ θ.1) p).map φp) ≠ 0 := by
  classical
  let f := minpoly ℤ θ.1
  have hf_mon : f.Monic := minpoly.monic θ.1.isIntegral
  let fBar := f.map (Int.castRingHom (ZMod p))
  have hfBar_nz : fBar ≠ 0 := (hf_mon.map _).ne_zero
  let nf := UniqueFactorizationMonoid.normalizedFactors fBar
  let S := nf.toFinset
  have hφ : ∀ q : S, Irreducible (q : (ZMod p)[X]) := fun q ↦
    ((Polynomial.mem_normalizedFactors_iff hfBar_nz).mp (Multiset.mem_toFinset.mp q.2)).1
  have hφm : ∀ q : S, (q : (ZMod p)[X]).Monic := fun q ↦
    ((Polynomial.mem_normalizedFactors_iff hfBar_nz).mp (Multiset.mem_toFinset.mp q.2)).2.1
  have he : ∀ q : S, 0 < nf.count (q : (ZMod p)[X]) := fun q ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp q.2)
  have hfact : fBar = ∏ q : S, (q : (ZMod p)[X]) ^ nf.count (q : (ZMod p)[X]) :=
    canonical_mod_factorization hf_mon
  exact not_dvd_index_iff_forall_repeated_root_of_lifts θ hφ hφm Subtype.val_injective he
    (fun q ↦ map_zmodMonicLift (hφm q)) (C_mul_dedekindCofactor_eq_sub_prod hφ hφm hfact)

/-! ### 2. Eisenstein-type Dedekind criterion -/

/-- If `minpoly ℤ θ` has degree at least `2` and a prime `p` divides every coefficient below the
leading term, then `p ∤ [𝓞 K : ℤ[θ]]` if and only if `p ^ 2 ∤ (minpoly ℤ θ).coeff 0`. -/
theorem not_dvd_index_iff_not_prime_sq_dvd_coeff_zero {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    (hn : 2 ≤ (minpoly ℤ θ.1).natDegree)
    (hdvd : ∀ i < (minpoly ℤ θ.1).natDegree, (p : ℤ) ∣ (minpoly ℤ θ.1).coeff i) :
    ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ (minpoly ℤ θ.1).coeff 0 := by
  let f := minpoly ℤ θ.1
  let n := f.natDegree
  have hn2 : 2 ≤ n := hn
  have hf_mon : f.Monic := minpoly.monic θ.1.isIntegral
  let φp := Int.castRingHom (ZMod p)
  have hf_map : f.map φp = ∏ _ : Unit, (X : (ZMod p)[X]) ^ n := by
    rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    ext i
    rw [coeff_map, eq_intCast, coeff_X_pow]
    rcases lt_trichotomy i n with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdvd i hlt)]
    · rw [ite_eq_left rfl, ← leadingCoeff, hf_mon.leadingCoeff, Int.cast_one]
    · rw [ite_eq_right hgt.ne', coeff_eq_zero_of_natDegree_lt hgt, Int.cast_zero]
  obtain ⟨H, hH⟩ := θ.exists_C_mul_eq_minpoly_sub_prod (Φ := fun _ : Unit ↦ (X : ℤ[X])) hf_map
    (fun _ ↦ Polynomial.map_X φp)
  rw [θ.not_dvd_index_iff (fun _ ↦ Polynomial.irreducible_X) (fun _ ↦ Polynomial.monic_X)
    (Function.injective_of_subsingleton _) (fun _ ↦ by omega) (fun _ ↦ Polynomial.map_X φp) hH]
  have hall_unit : (∀ _ : Unit, n = 1 ∨ ¬ (X : (ZMod p)[X]) ∣ H.map φp) ↔ ¬ X ∣ H.map φp := by
    simp [show n ≠ 1 by omega]
  rw [hall_unit, X_dvd_iff, coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hH0 : (p : ℤ) * H.coeff 0 = f.coeff 0 := by
    have hn0 : 0 ≠ n := by omega
    have hc := congrArg (fun P : ℤ[X] ↦ P.coeff 0) hH
    rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
      coeff_C_mul, coeff_sub, coeff_X_pow, ite_eq_right hn0, sub_zero] at hc
    exact hc
  have hp_nz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← hH0, sq, mul_dvd_mul_iff_left hp_nz]

/-! ### 3. Concrete `AdjoinRoot` number-field primitive element -/

/-- By Gauss's lemma, a monic irreducible integer polynomial remains irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_monic {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f) :
    Irreducible (f.map (algebraMap ℤ ℚ)) :=
  (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr

/-- For any monic integer polynomial `f : ℤ[X]` whose image in `ℚ[X]` is irreducible, the adjoined
root in `AdjoinRoot (f.map (algebraMap ℤ ℚ))` is integral over `ℤ`. -/
theorem isIntegral_adjoinRoot_root (f : ℤ[X]) (hf : f.Monic)
    [Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    IsIntegral ℤ (AdjoinRoot.root (f.map (algebraMap ℤ ℚ))) :=
  ⟨f, hf, by
    rw [← aeval_def, ← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self⟩

/-- Canonical `IntegralPrimitiveElement` attached to the adjoined root of a monic integer polynomial
`f : ℤ[X]` whose image in `ℚ[X]` is irreducible. -/
noncomputable def adjoinRootIntegralPrimitiveElement (f : ℤ[X]) (hf : f.Monic)
    [Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    IntegralPrimitiveElement (AdjoinRoot (f.map (algebraMap ℤ ℚ))) :=
  ⟨⟨AdjoinRoot.root (f.map (algebraMap ℤ ℚ)), isIntegral_adjoinRoot_root f hf⟩,
    AdjoinRoot.adjoinRoot_eq_top⟩

/-- Unfolding equation for `adjoinRootIntegralPrimitiveElement`. -/
theorem adjoinRootIntegralPrimitiveElement_def (f : ℤ[X]) (hf : f.Monic)
    [Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    adjoinRootIntegralPrimitiveElement f hf =
      ⟨⟨AdjoinRoot.root (f.map (algebraMap ℤ ℚ)), isIntegral_adjoinRoot_root f hf⟩,
        AdjoinRoot.adjoinRoot_eq_top⟩ := by
  rw [adjoinRootIntegralPrimitiveElement]

/-- Coercion of `adjoinRootIntegralPrimitiveElement f hf` to `AdjoinRoot` equals
`AdjoinRoot.root`. -/
theorem coe_coe_adjoinRootIntegralPrimitiveElement (f : ℤ[X]) (hf : f.Monic)
    [Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    (((adjoinRootIntegralPrimitiveElement f hf :
        𝓞 (AdjoinRoot (f.map (algebraMap ℤ ℚ)))) :
          AdjoinRoot (f.map (algebraMap ℤ ℚ)))) =
      AdjoinRoot.root (f.map (algebraMap ℤ ℚ)) := by
  rw [adjoinRootIntegralPrimitiveElement_def]
  rfl

@[simp]
theorem minpoly_adjoinRootIntegralPrimitiveElement (f : ℤ[X]) (hf : f.Monic)
    [hirr : Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    minpoly ℤ (adjoinRootIntegralPrimitiveElement f hf).1 = f := by
  let x : 𝓞 (AdjoinRoot (f.map (algebraMap ℤ ℚ))) := (adjoinRootIntegralPrimitiveElement f hf).1
  have hx : (x : AdjoinRoot (f.map (algebraMap ℤ ℚ))) =
      AdjoinRoot.root (f.map (algebraMap ℤ ℚ)) :=
    coe_coe_adjoinRootIntegralPrimitiveElement f hf
  have hhirr_Z : Irreducible f :=
    (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr hirr.out
  have haeval : aeval x f = 0 := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap (𝓞 (AdjoinRoot (f.map (algebraMap ℤ ℚ))))
        (AdjoinRoot (f.map (algebraMap ℤ ℚ))) (aeval x f) =
      algebraMap (𝓞 (AdjoinRoot (f.map (algebraMap ℤ ℚ))))
        (AdjoinRoot (f.map (algebraMap ℤ ℚ))) 0
    rw [map_zero, ← aeval_algebraMap_apply, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      hx, ← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hdvd : minpoly ℤ x ∣ f := minpoly.isIntegrallyClosed_dvd x.isIntegral haeval
  have hmon : (minpoly ℤ x).Monic := minpoly.monic x.isIntegral
  have hnu : ¬ IsUnit (minpoly ℤ x) := by
    intro hu
    have h1 : minpoly ℤ x = 1 :=
      eq_one_of_monic_natDegree_zero hmon (Polynomial.natDegree_eq_zero_of_isUnit hu)
    have h0 := minpoly.aeval ℤ x
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  obtain ⟨q, hq⟩ := hdvd
  have hq_unit : IsUnit q := (hhirr_Z.isUnit_or_isUnit hq).resolve_left hnu
  exact eq_of_monic_of_associated hmon hf ⟨hq_unit.unit, hq.symm⟩

end Papers.arxiv_2408_14524
