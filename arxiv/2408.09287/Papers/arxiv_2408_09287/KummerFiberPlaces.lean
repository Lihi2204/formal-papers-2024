module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09287.Preliminaries
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Kummer Curve Place Fibers and Frobenius Characteristic Reduction

This module establishes the function-field place-extension fiber counts and Frobenius characteristic
reductions used to prove Theorem 2 (`thm:number of zeros`, Schmidt's Kummer curve point-count bound)
of Amir Tasbihi and Frank R. Kschischang, *"On Binary Shadow Codes"* (`arXiv:2408.09287v1`).

## Main declarations

* `ncard_aeval_eq_zero_eq_card_roots`: for $P \ne 0$, the number of distinct zeros of $P$ in
  $\overline{F}$ equals `(P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card`.
* `isAbsolutelyIrreducible_kummerBivariate_of_mul` and `card_kummerBivariate_mul_prime`:
  characteristic-$p$ Frobenius reduction from $y^{p m} - P(x)$ to $y^m - P(x)$.
* `card_places_over_le_and_eq_one_of_gcd_eq_one`: ramification-degree bound on degree-1 places of a
  radical extension $E = F(x)(y)$ ($y^k = u$) lying above a rational place of $F(x)$.
* `card_fiber_eq_at_good_kummer_point`: Kummer Dedekind-criterion bijection between degree-1 places
  above $(x - a)$ and rational solutions $b \in F$ of $b^k = P(a)$ when $P(a) \ne 0$ and
  $(k : F) \ne 0$.

## Source correspondence
- Supporting function-field infrastructure for Theorem 2 (`main.tex` lines 178–193, citing
  W. M. Schmidt, *Equations over Finite Fields*, Sec. 2.11), `arXiv:2408.09287v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators IntermediateField Polynomial.Bivariate

namespace Papers.arxiv_2408_09287

/-! ### 1. Distinct-root count in `AlgebraicClosure F` and characteristic reduction -/

/-- When `P ≠ 0`, the number of distinct zeros of `P` in `AlgebraicClosure F` equals
`(P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card`. -/
theorem ncard_aeval_eq_zero_eq_card_roots {F : Type*} [Field F]
    [DecidableEq (AlgebraicClosure F)] {P : F[X]} (hP : P ≠ 0) :
    {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard =
      (P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card := by
  have hP' : P.map (algebraMap F (AlgebraicClosure F)) ≠ 0 :=
    Polynomial.map_ne_zero hP
  have hset : {α : AlgebraicClosure F | Polynomial.aeval α P = 0} =
      ((P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset : Set (AlgebraicClosure F)) := by
    ext α
    simp [Polynomial.mem_roots hP', Polynomial.IsRoot.def, Polynomial.aeval_def,
      Polynomial.eval_map]
  rw [hset, Set.ncard_coe_finset]

/-- If $y^k - P(x)$ is absolutely irreducible with $k \ge 2$, then $P \ne 0$. -/
theorem ne_zero_of_kummer_absIrred {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {P : F[X]} (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) : P ≠ 0 := by
  rintro rfl
  have hmul : kummerBivariate k (0 : F[X]) =
      MvPolynomial.X 1 * (MvPolynomial.X 1) ^ (k - 1) := by
    rw [kummerBivariate_def, map_zero, sub_zero, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hirr := habs.irreducible
  rw [hmul] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hu0 := hu.map (MvPolynomial.eval ![0, 0])
    simp at hu0
  · have hu0 := hu.map (MvPolynomial.eval ![0, 0])
    simp [zero_pow (by omega : k - 1 ≠ 0)] at hu0

/-- If $y^k - P(x)$ is absolutely irreducible with $k \ge 2$, then $P$ is nonconstant and has at
least one root in $\overline{F}$. -/
theorem one_le_ncard_aeval_of_kummer_absIrred {F : Type*} [Field F] {k : ℕ}
    (hk : 2 ≤ k) {P : F[X]} (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) :
    1 ≤ {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard := by
  classical
  set K := AlgebraicClosure F
  have hP0 : P ≠ 0 := ne_zero_of_kummer_absIrred hk habs
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K c) (by omega : 0 < k)
    have hirr : Irreducible
        (X ^ k - C (algebraMap K[X] (RatFunc K) (C (algebraMap F K c))) : (RatFunc K)[X]) := by
      have h1 := MvPolynomial.isAbsolutelyIrreducible_iff.mp habs
      rw [map_kummerBivariate, map_C,
        irreducible_kummerBivariate_iff_ratFunc (by omega : 0 < k)] at h1
      exact h1
    set r' : RatFunc K := algebraMap K[X] (RatFunc K) (C r)
    have hr'_pow : r' ^ k = algebraMap K[X] (RatFunc K) (C (algebraMap F K c)) := by
      dsimp only [r']
      rw [← map_pow, ← C_pow, hr]
    rw [← hr'_pow] at hirr
    have hdvd : (X - C r' : (RatFunc K)[X]) ∣ X ^ k - C (r' ^ k) :=
      dvd_iff_isRoot.mpr (by simp)
    have hass := (irreducible_X_sub_C r').associated_of_dvd hirr hdvd
    have heq := eq_of_monic_of_associated (monic_X_sub_C r')
      (monic_X_pow_sub_C (r' ^ k) (by omega)) hass
    have hdeg := congrArg natDegree heq
    rw [natDegree_X_sub_C, natDegree_X_pow_sub_C] at hdeg
    omega
  have hsp : (P.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hcard : (P.map (algebraMap F K)).roots.card = P.natDegree := by
    rw [← hsp.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap F K).injective]
  have hne_roots : (P.map (algebraMap F K)).roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact Multiset.card_pos.mp (hcard ▸ hdeg_pos)
  rw [ncard_aeval_eq_zero_eq_card_roots hP0]
  exact hne_roots.card_pos

/-- If $y^{p m} - P(x)$ is absolutely irreducible with $p \ge 2$ and $m \ge 1$, then $y^m - P(x)$
is also absolutely irreducible. -/
theorem isAbsolutelyIrreducible_kummerBivariate_of_mul {F : Type*} [Field F]
    {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) {P : F[X]}
    (habs : (kummerBivariate (p * m) P).IsAbsolutelyIrreducible) :
    (kummerBivariate m P).IsAbsolutelyIrreducible := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [MvPolynomial.isAbsolutelyIrreducible_iff, map_kummerBivariate,
      irreducible_kummerBivariate_iff_ratFunc Nat.one_pos, pow_one]
    exact irreducible_X_sub_C _
  · set K := AlgebraicClosure F
    set PK : K[X] := P.map (algebraMap F K)
    rw [MvPolynomial.isAbsolutelyIrreducible_iff, map_kummerBivariate] at habs ⊢
    have hK_irr : Irreducible (Y ^ (p * m) - Polynomial.C PK : K[X][Y]) := by
      rw [← equivMvPolynomial_Y_pow_sub_C] at habs
      exact (MulEquiv.irreducible_iff
        (Polynomial.Bivariate.equivMvPolynomial K).toRingEquiv.toMulEquiv).mp habs
    rw [← equivMvPolynomial_Y_pow_sub_C]
    refine (MulEquiv.irreducible_iff
      (Polynomial.Bivariate.equivMvPolynomial K).toRingEquiv.toMulEquiv).mpr ?_
    refine ⟨fun hu ↦ ?_, fun A B hAB ↦ ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_pow_sub_C] at this
      omega
    · by_contra! hboth
      obtain ⟨hnuA, hnuB⟩ := hboth
      have hmon_m : (Y ^ m - Polynomial.C PK : K[X][Y]).Monic := monic_X_pow_sub_C PK (by omega)
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hAB]; exact hmon_m.leadingCoeff
      have huA : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one B.leadingCoeff hlc
      have huB : IsUnit B.leadingCoeff :=
        IsUnit.of_mul_eq_one A.leadingCoeff (mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc)
      have hdA : 1 ≤ A.natDegree := by
        by_contra h0
        have ha0 : A.natDegree = 0 := by omega
        apply hnuA
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        rw [Polynomial.leadingCoeff, ha0] at huA
        exact huA.map C
      have hdB : 1 ≤ B.natDegree := by
        by_contra h0
        have hb0 : B.natDegree = 0 := by omega
        apply hnuB
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        rw [Polynomial.leadingCoeff, hb0] at huB
        exact huB.map C
      have hcomp : (Y ^ (p * m) - Polynomial.C PK : K[X][Y]) =
          A.comp (Y ^ p) * B.comp (Y ^ p) := by
        have hcomp_mul := congrArg (fun q : K[X][Y] ↦ q.comp (Y ^ p)) hAB
        rw [sub_comp, pow_comp, X_comp, C_comp, ← pow_mul, mul_comm p m, mul_comp] at hcomp_mul
        simpa [mul_comm m p] using hcomp_mul
      have hnuAp : ¬ IsUnit (A.comp (Y ^ p)) := fun h ↦ by
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
        rw [natDegree_comp, natDegree_X_pow] at hdeg
        nlinarith
      have hnuBp : ¬ IsUnit (B.comp (Y ^ p)) := fun h ↦ by
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
        rw [natDegree_comp, natDegree_X_pow] at hdeg
        nlinarith
      rcases hK_irr.isUnit_or_isUnit hcomp with h | h
      · exact hnuAp h
      · exact hnuBp h

/-- Over a finite field $F$ of characteristic $p$, Frobenius bijectivity on $y$ identifies the
$F$-rational point counts of $y^{p m} - P(x) = 0$ and $y^m - P(x) = 0$. -/
theorem card_kummerBivariate_mul_prime {F : Type*} [Field F] [Fintype F]
    {p m : ℕ} (hp : p.Prime) [CharP F p] (P : F[X]) :
    MvPolynomial.affineHypersurfaceCard F (kummerBivariate (p * m) P) =
      MvPolynomial.affineHypersurfaceCard F (kummerBivariate m P) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hfrob : Function.Bijective (frobenius F p) :=
    ⟨frobenius_inj F p, Finite.surjective_of_injective (frobenius_inj F p)⟩
  let e : F ≃ F := Equiv.ofBijective (frobenius F p) hfrob
  rw [MvPolynomial.affineHypersurfaceCard_eq_natCard,
    MvPolynomial.affineHypersurfaceCard_eq_natCard]
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨![v.1 0, e (v.1 1)], by
        have hv : (v.1 1) ^ (p * m) - P.eval (v.1 0) = 0 := by simpa using v.2
        have hev : e (v.1 1) = (v.1 1) ^ p := rfl
        rw [eval_kummerBivariate, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hev, ← pow_mul]
        exact hv⟩
      invFun := fun w ↦ ⟨![w.1 0, e.symm (w.1 1)], by
        have hw : (w.1 1) ^ m - P.eval (w.1 0) = 0 := by simpa using w.2
        have heq : (e.symm (w.1 1)) ^ p = w.1 1 := e.apply_symm_apply (w.1 1)
        rw [eval_kummerBivariate, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, pow_mul, heq]
        exact hw⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp) }

/-! ### 2. Place-extension fibers in separable radical extensions $E = F(x)(y)$ -/

private lemma separable_X_pow_sub_C_of_ne_zero {F : Type*} [Field F] {k : ℕ}
    (hk : 1 ≤ k) (hkF : (k : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    (X ^ k - C a : F[X]).Separable := by
  rw [Polynomial.separable_def, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  refine ⟨-(C a⁻¹), C (a⁻¹ * (k : F)⁻¹) * X, ?_⟩
  calc -(C a⁻¹) * (X ^ k - C a) + C (a⁻¹ * (k : F)⁻¹) * X * (C (k : F) * X ^ (k - 1))
      = -(C a⁻¹ * X ^ k) + C a⁻¹ * C a +
          C a⁻¹ * (C (k : F)⁻¹ * C (k : F)) * (X * X ^ (k - 1)) := by
        rw [C_mul]; ring
    _ = -(C a⁻¹ * X ^ k) + 1 + C a⁻¹ * 1 * X ^ k := by
        rw [← C_mul, inv_mul_cancel₀ ha, map_one, ← C_mul, inv_mul_cancel₀ hkF, map_one,
          ← pow_succ', Nat.sub_add_cancel hk]
    _ = 1 := by ring

/-- Above any degree-1 place $P$ of $F(x)$, the number of degree-1 places of $E = F(x)(y)$
($y^k = u$, $[E : F(x)] = k$, $(k : F) \ne 0$) is at most $r = \gcd(k, \mathrm{ord}_P(u))$, and
equals $1$ whenever $r = 1$. -/
theorem card_places_over_le_and_eq_one_of_gcd_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra (RatFunc F) E] [IsScalarTower F (RatFunc F) E]
    [FiniteDimensional (RatFunc F) E] [Algebra.IsSeparable (RatFunc F) E]
    {y : E} {k : ℕ} {u : RatFunc F} (hk : 1 ≤ k) (hkF : (k : F) ≠ 0)
    (hgen : (RatFunc F)⟮y⟯ = ⊤) (hy : y ^ k = algebraMap (RatFunc F) E u)
    (hfin : Module.finrank (RatFunc F) E = k)
    (P : Place F (RatFunc F)) (hPdeg : P.degree = 1) :
    let r := Int.gcd k (P.ord u)
    Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P} ≤ r ∧
      (r = 1 → Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P} = 1) := by
  classical
  intro r
  have hfin_all : ({Q : Place F E | Q.restrict F (RatFunc F) = P}).Finite :=
    Place.finite_setOf_restrict_eq F (RatFunc F) P
  set s : Finset (Place F E) := hfin_all.toFinset
  have hs : ∀ Q : Place F E, Q ∈ s ↔ Q.restrict F (RatFunc F) = P := fun Q ↦
    hfin_all.mem_toFinset
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
    (k := F) (k' := F) (F := RatFunc F) (F' := E) P hs
  rw [hfin] at hfund
  have hr_dvd : r ∣ k := by exact_mod_cast Int.gcd_dvd_left (k : ℤ) (P.ord u)
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hk
  have hkr_pos : 0 < k / r := Nat.div_pos (Nat.le_of_dvd hk hr_dvd) hr_pos
  have he_eq : ∀ Q ∈ s, Place.ramificationIdx (RatFunc F) Q = k / r := fun Q hQ ↦ by
    have hQ_res : Q.restrict F (RatFunc F) = P := (hs Q).mp hQ
    rw [Place.ramificationIdx_eq_of_pow_eq F (RatFunc F) (P' := Q) hgen hy hkF, hQ_res]
  have hsum_rel : ∑ Q ∈ s, Place.relativeDegree F (RatFunc F) Q = r := by
    have hmul : (k / r) * ∑ Q ∈ s, Place.relativeDegree F (RatFunc F) Q = (k / r) * r := by
      rw [Finset.mul_sum]
      calc ∑ Q ∈ s, (k / r) * Place.relativeDegree F (RatFunc F) Q
          = ∑ Q ∈ s, Place.ramificationIdx (RatFunc F) Q *
              Place.relativeDegree F (RatFunc F) Q :=
            Finset.sum_congr rfl fun Q hQ ↦ by rw [he_eq Q hQ]
        _ = k := hfund
        _ = (k / r) * r := (Nat.div_mul_cancel hr_dvd).symm
    exact Nat.mul_left_cancel hkr_pos hmul
  have hfin1 : ({Q : Place F E | Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P}).Finite :=
    hfin_all.subset fun _ hQ ↦ hQ.2
  have hcard1_eq : Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P} =
      hfin1.toFinset.card := by
    change Nat.card ({Q : Place F E | Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P}) = _
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin1]
  have hsub1 : hfin1.toFinset ⊆ s := fun Q hQ ↦
    (hs Q).mpr ((hfin1.mem_toFinset.mp hQ).2)
  refine ⟨?_, ?_⟩
  · rw [hcard1_eq]
    calc hfin1.toFinset.card
        = ∑ _Q ∈ hfin1.toFinset, 1 := by simp
      _ ≤ ∑ Q ∈ hfin1.toFinset, Place.relativeDegree F (RatFunc F) Q :=
          Finset.sum_le_sum fun Q _ ↦ Place.one_le_relativeDegree F (RatFunc F) Q
      _ ≤ ∑ Q ∈ s, Place.relativeDegree F (RatFunc F) Q :=
          Finset.sum_le_sum_of_subset hsub1
      _ = r := hsum_rel
  · intro hr1
    rw [hr1] at hsum_rel
    have hs_le : s.card ≤ 1 := by
      calc s.card = ∑ _Q ∈ s, 1 := by simp
        _ ≤ ∑ Q ∈ s, Place.relativeDegree F (RatFunc F) Q :=
            Finset.sum_le_sum fun Q _ ↦ Place.one_le_relativeDegree F (RatFunc F) Q
        _ = 1 := hsum_rel
    have hs_pos : 0 < s.card := by
      by_contra h0
      have hemp : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hemp] at hsum_rel
    have hs1 : s.card = 1 := by omega
    obtain ⟨Q₀, hQ₀_eq⟩ := Finset.card_eq_one.mp hs1
    have hQ₀_mem : Q₀ ∈ s := hQ₀_eq ▸ Finset.mem_singleton_self Q₀
    have hrel0 : Place.relativeDegree F (RatFunc F) Q₀ = 1 := by
      simpa [hQ₀_eq] using hsum_rel
    have hdegQ₀ : Q₀.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q₀,
        (hs Q₀).mp hQ₀_mem, hPdeg, hrel0, mul_one]
    have hfin1_eq : hfin1.toFinset = {Q₀} := by
      ext Q
      rw [hfin1.mem_toFinset, Finset.mem_singleton]
      constructor
      · intro hQ
        have hQs : Q ∈ s := (hs Q).mpr hQ.2
        rw [hQ₀_eq, Finset.mem_singleton] at hQs
        exact hQs
      · intro hQEq
        rw [hQEq]
        exact ⟨hdegQ₀, (hs Q₀).mp hQ₀_mem⟩
    rw [hcard1_eq, hfin1_eq, Finset.card_singleton]

/-- At any $a \in F$ with $P(a) \ne 0$ and $(k : F) \ne 0$, Kummer's theorem identifies the degree-1
places of $E = F(x)(y)$ ($y^k = P(x)$) above $(x - a)$ with the $F$-rational points $(a, b)$ of
$y^k - P(x) = 0$. -/
theorem card_fiber_eq_at_good_kummer_point {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra (RatFunc F) E] [IsScalarTower F (RatFunc F) E]
    [FiniteDimensional (RatFunc F) E]
    {P : F[X]} {y : E} {k : ℕ} (hk : 1 ≤ k) (hkF : (k : F) ≠ 0)
    (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : minpoly (RatFunc F) y =
      X ^ k - C (algebraMap F[X] (RatFunc F) P))
    {a : F} (hPa : P.eval a ≠ 0) :
    let P_a := Place.adicOfIrreducible (irreducible_X_sub_C a)
    Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P_a} =
      Nat.card {b : F // MvPolynomial.eval ![a, b] (kummerBivariate k P) = 0} := by
  classical
  intro P_a
  have hPa_deg : P_a.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  let e_a : F ≃ₐ[F] P_a.ResidueField := P_a.residueFieldEquivOfDegreeEqOne hPa_deg
  let ι_a : F[X] →+* P_a.integers :=
    { toFun := fun p ↦ ⟨algebraMap F[X] (RatFunc F) p, by
        by_contra h
        exact Place.adicOfIrreducible_ne_infty _
          (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨p, h⟩)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hres_ι : (IsLocalRing.residue P_a.integers).comp ι_a =
      e_a.toRingHom.comp (Polynomial.evalRingHom a) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      change IsLocalRing.residue P_a.integers (ι_a (Polynomial.C c)) = e_a c
      rw [Place.residueFieldEquivOfDegreeEqOne_apply]
      have hC : ι_a (Polynomial.C c) = algebraMap F P_a.integers c := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) (Polynomial.C c) = algebraMap F (RatFunc F) c
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      rw [hC, IsScalarTower.algebraMap_apply F P_a.integers P_a.ResidueField]
      rfl
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change IsLocalRing.residue P_a.integers (ι_a Polynomial.X) = e_a a
      rw [Place.residueFieldEquivOfDegreeEqOne_apply]
      have hX : ι_a Polynomial.X =
          ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩ := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) Polynomial.X = RatFunc.X
        exact RatFunc.algebraMap_X
      rw [hX]
      exact Place.residue_X_adicOfIrreducible_X_sub_C a
  let φ_int : P_a.integers[X] := X ^ k - C (ι_a P)
  have hφ_int_min : φ_int.map (algebraMap P_a.integers (RatFunc F)) = minpoly (RatFunc F) y := by
    rw [hmin_eq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  let ψ_a : F[X] := X ^ k - C (P.eval a)
  have hφ_int_res : φ_int.map (IsLocalRing.residue P_a.integers) = ψ_a.map e_a.toRingHom := by
    have hcomp_P : IsLocalRing.residue P_a.integers (ι_a P) = e_a (P.eval a) := by
      simpa using RingHom.congr_fun hres_ι P
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hcomp_P]
    simp [ψ_a]
  have hψ_a_monic : ψ_a.Monic := monic_X_pow_sub_C _ (by omega)
  have hψ_a_sep : ψ_a.Separable := separable_X_pow_sub_C_of_ne_zero hk hkF hPa
  have hψ_a_sqf : Squarefree ψ_a := hψ_a_sep.squarefree
  set fac := UniqueFactorizationMonoid.normalizedFactors ψ_a
  have hfac_nodup : fac.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro q
    by_contra hgt
    have h2 : 2 ≤ fac.count q := by omega
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q
        (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by decide) h2))
    have hle_m : ({q, q} : Multiset F[X]) ≤ fac := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r = q
      · subst hr; simp [h2]
      · simp [hr]
    have hdvd_ψ : q * q ∣ ψ_a :=
      (by simpa using Multiset.prod_dvd_prod_of_le hle_m : q * q ∣ fac.prod).trans
        (UniqueFactorizationMonoid.prod_normalizedFactors hψ_a_monic.ne_zero).dvd
    exact hq_irr.not_isUnit (hψ_a_sqf q hdvd_ψ)
  set S : Finset F[X] := fac.toFinset
  have hS_irr : ∀ q : S, Irreducible q.1 := fun q ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q.1 (Multiset.mem_toFinset.mp q.2)
  have hS_monic : ∀ q : S, q.1.Monic := fun q ↦ by
    have hnorm : normalize q.1 = q.1 :=
      UniqueFactorizationMonoid.normalize_normalized_factor q.1 (Multiset.mem_toFinset.mp q.2)
    have hmon := Polynomial.monic_normalize (hS_irr q).ne_zero
    rwa [hnorm] at hmon
  have hS_prod : ∏ q : S, q.1 = ψ_a := by
    have hprod_eq : ∏ q : S, q.1 = fac.prod := by
      rw [show (∏ q : S, q.1) = ∏ q ∈ S, q from Finset.prod_coe_sort S id]
      change (S.val.map id).prod = fac.prod
      rw [Multiset.map_id, show S.val = fac from Multiset.toFinset_val fac ▸ hfac_nodup.dedup]
    rw [hprod_eq]
    refine Polynomial.eq_of_monic_of_associated ?_ hψ_a_monic
      (UniqueFactorizationMonoid.prod_normalizedFactors hψ_a_monic.ne_zero)
    rw [← hprod_eq]
    exact Polynomial.monic_prod_of_monic Finset.univ (fun q : S ↦ q.1) fun q _ ↦ hS_monic q
  let γ : S → P_a.ResidueField[X] := fun q ↦ q.1.map e_a.toRingHom
  have hγ_monic : ∀ q : S, (γ q).Monic := fun q ↦ (hS_monic q).map e_a.toRingHom
  have hγ_irr : ∀ q : S, Irreducible (γ q) := fun q ↦
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e_a.toRingEquiv).toMulEquiv).mpr (hS_irr q)
  have hγ_inj : Function.Injective γ := fun _ _ h ↦
    Subtype.ext (Polynomial.map_injective e_a.toRingHom e_a.injective h)
  have hγ_prod : ∏ q : S, γ q = φ_int.map (IsLocalRing.residue P_a.integers) := by
    rw [hφ_int_res, ← hS_prod, Polynomial.map_prod]
  obtain ⟨eK, heK⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
    (k := F) (k' := F) (F := RatFunc F) (F' := E) (IsFunctionField.ratFunc F)
    P_a hgen hφ_int_min hγ_monic hγ_irr hγ_inj hγ_prod
  have hdeg_iff : ∀ Q : {Q : Place F E // Q.restrict F (RatFunc F) = P_a},
      Q.1.degree = 1 ↔ (eK.symm Q).1.natDegree = 1 := fun Q ↦ by
    have hdegQ := Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q.1
    rw [Q.2, hPa_deg, one_mul] at hdegQ
    have hrel := heK (eK.symm Q)
    rw [Equiv.apply_symm_apply] at hrel
    rw [hdegQ, hrel]
    simp [γ]
  have hcard1 : Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P_a} =
      Nat.card {q : S // q.1.natDegree = 1} :=
    Nat.card_congr
      { toFun := fun Q ↦ ⟨eK.symm ⟨Q.1, Q.2.2⟩, (hdeg_iff ⟨Q.1, Q.2.2⟩).mp Q.2.1⟩
        invFun := fun q ↦ ⟨(eK q.1).1,
          (hdeg_iff (eK q.1)).mpr (by simpa using q.2), (eK q.1).2⟩
        left_inv := fun Q ↦ Subtype.ext (by simp)
        right_inv := fun q ↦ Subtype.ext (by simp) }
  rw [hcard1]
  have heval_iff : ∀ b : F,
      MvPolynomial.eval ![a, b] (kummerBivariate k P) = 0 ↔ ψ_a.eval b = 0 := fun b ↦ by
    simp [ψ_a]
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨-(q.1.1.coeff 0), by
        rw [heval_iff]
        have hq_eq : q.1.1 = X - C (-(q.1.1.coeff 0)) := by
          rw [map_neg, sub_neg_eq_add]
          exact (hS_monic q.1).eq_X_add_C q.2
        have hdvd : q.1.1 ∣ ψ_a := by
          rw [← hS_prod]
          exact Finset.dvd_prod_of_mem (fun r : S ↦ r.1) (Finset.mem_univ q.1)
        rw [hq_eq] at hdvd
        exact Polynomial.dvd_iff_isRoot.mp hdvd⟩
      invFun := fun b ↦ ⟨⟨X - C b.1, by
        rw [Multiset.mem_toFinset]
        have hdvd : X - C b.1 ∣ ψ_a := Polynomial.dvd_iff_isRoot.mpr ((heval_iff b.1).mp b.2)
        obtain ⟨r, hr_mem, hr_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hψ_a_monic.ne_zero
            (irreducible_X_sub_C b.1) hdvd
        have hr_eq : r = X - C b.1 :=
          Polynomial.eq_of_monic_of_associated
            (hS_monic ⟨r, Multiset.mem_toFinset.mpr hr_mem⟩) (monic_X_sub_C b.1) hr_assoc.symm
        exact hr_eq ▸ hr_mem⟩, natDegree_X_sub_C b.1⟩
      left_inv := fun q ↦ Subtype.ext (Subtype.ext <| by
        simp only [map_neg, sub_neg_eq_add]
        exact ((hS_monic q.1).eq_X_add_C q.2).symm)
      right_inv := fun b ↦ Subtype.ext (by simp) }

end Papers.arxiv_2408_09287
