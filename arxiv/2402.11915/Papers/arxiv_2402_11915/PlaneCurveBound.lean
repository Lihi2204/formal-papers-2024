module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.HasseWeil
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Affine Plane Curve Point-Count Bound (`arXiv:2402.11915`)

This module derives the affine plane curve Weil bound
$|N_{\mathrm{aff}}(g) - q| \le (d - 1)(d - 2) \sqrt{q} + 6 d^3$
for every bivariate polynomial $g \in \mathbb{F}_q[X, Y]$ of total degree $d \ge 1$ that is
irreducible over $\overline{\mathbb{F}}_q$, unconditionally in all characteristics under standard
Lean axioms.

The proof constructs the plane curve function field $F = \mathbb{F}_q(X)[Y]/(g(X, Y))$ (swapping
$X$ and $Y$ if $\partial g / \partial Y = 0$, which is always possible over the perfect field
$\mathbb{F}_q$), applies the Hasse–Weil bound (`hasse_weil_bound`) with the plane-model genus bound
$g(F) \le (d - 1)(d - 2)/2$, and compares affine $\mathbb{F}_q$-points with rational places of $F$
outside the discriminant/leading-coefficient locus via Kummer's theorem.

## Main results

* `card_affine_plane_curve_sub_le`:
  $|\{(a, b) \in \mathbb{F}_q^2 : g(a, b) = 0\}| - q \in [-(d-1)(d-2)\sqrt{q} - 6 d^3,
  (d-1)(d-2)\sqrt{q} + 6 d^3]$.
-/

public section

namespace Papers.arxiv_2402_11915

open TauCeti AlgebraicGeometry
open scoped IntermediateField

/-! ### 1. Basic Bivariate Polynomial Helpers -/

/-- If `g : MvPolynomial (Fin 2) Fq` is irreducible over `AlgebraicClosure Fq`, it is irreducible
over `Fq`. -/
private lemma irreducible_of_irreducible_map_algClosure {Fq : Type*} [Field Fq]
    {g : MvPolynomial (Fin 2) Fq}
    (hirr : Irreducible (g.map (algebraMap Fq (AlgebraicClosure Fq)))) :
    Irreducible g := by
  let ι : Fq →+* AlgebraicClosure Fq := algebraMap Fq (AlgebraicClosure Fq)
  have hnu : ¬ IsUnit g := fun hu ↦ hirr.not_isUnit (hu.map (MvPolynomial.map ι))
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have hmap : g.map ι = a.map ι * b.map ι := by rw [hab, map_mul]
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have hdeg0 : (a.map ι).totalDegree = 0 := by
      obtain ⟨u, hu⟩ := hua.exists_right_inv
      have ha_ne : a.map ι ≠ 0 := hua.ne_zero
      have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hu; exact hu.symm)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hu_ne
      rw [hu, MvPolynomial.totalDegree_one] at hsum; omega
    have hsupp : (a.map ι).support = a.support := by
      ext s; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    have ha_deg : a.totalDegree = 0 := by
      change a.support.sup _ = 0; rw [← hsupp]; exact hdeg0
    have ha_ne : a ≠ 0 := fun h0 ↦ hua.ne_zero (by rw [h0, map_zero])
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha_deg
    rw [ha_deg]
    exact (isUnit_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mp (ha_deg ▸ ha_ne))).map MvPolynomial.C
  · right
    have hdeg0 : (b.map ι).totalDegree = 0 := by
      obtain ⟨u, hu⟩ := hub.exists_right_inv
      have hb_ne : b.map ι ≠ 0 := hub.ne_zero
      have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hu; exact hu.symm)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hb_ne hu_ne
      rw [hu, MvPolynomial.totalDegree_one] at hsum; omega
    have hsupp : (b.map ι).support = b.support := by
      ext s; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    have hb_deg : b.totalDegree = 0 := by
      change b.support.sup _ = 0; rw [← hsupp]; exact hdeg0
    have hb_ne : b ≠ 0 := fun h0 ↦ hub.ne_zero (by rw [h0, map_zero])
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb_deg
    rw [hb_deg]
    exact (isUnit_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mp (hb_deg ▸ hb_ne))).map MvPolynomial.C

/-- Over a finite field, every irreducible bivariate polynomial has at least one nonzero partial
derivative. -/
private lemma exists_pderiv_ne_zero_of_irreducible {Fq : Type*} [Field Fq] [Finite Fq]
    {g : MvPolynomial (Fin 2) Fq} (hdeg : 1 ≤ g.totalDegree) (hirr : Irreducible g) :
    MvPolynomial.pderiv 0 g ≠ 0 ∨ MvPolynomial.pderiv 1 g ≠ 0 := by
  classical
  have : Fintype Fq := Fintype.ofFinite Fq
  by_contra hboth
  push Not at hboth
  obtain ⟨h0, h1⟩ := hboth
  let p := ringChar Fq
  have hp_ch : CharP Fq p := ringChar.charP Fq
  obtain ⟨r, hp, _⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Fq p := hp_ch
  have : CharP (MvPolynomial (Fin 2) Fq) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 2) Fq) p
  have hdvd : ∀ s ∈ g.support, ∀ i : Fin 2, p ∣ s i := by
    intro s hs i
    have hdi : MvPolynomial.pderiv i g = 0 := by fin_cases i <;> assumption
    by_cases hsi : s i = 0
    · rw [hsi]; exact dvd_zero p
    · have hc := congr_arg (fun q : MvPolynomial (Fin 2) Fq ↦ q.coeff (s - Finsupp.single i 1)) hdi
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
      have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      have hval : ((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i) + 1 = s i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega
      have hcast_eq : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : Fq) + 1 =
          ((s i : ℕ) : Fq) := by
        simpa [Nat.cast_add, Nat.cast_one] using congr_arg (Nat.cast (R := Fq)) hval
      rw [hadd, hcast_eq] at hc
      have hcoeff_ne : g.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have hcast0 : ((s i : ℕ) : Fq) = 0 := (mul_eq_zero.mp hc).resolve_left hcoeff_ne
      exact (ringChar.spec Fq (s i)).mp hcast0
  have hfrob_surj : Function.Surjective (fun c : Fq ↦ c ^ p) :=
    Finite.injective_iff_surjective.mp (frobenius_inj Fq p)
  choose root_p hroot_p using hfrob_surj
  have hroot_p' : ∀ b : Fq, root_p b ^ p = b := hroot_p
  let h : MvPolynomial (Fin 2) Fq :=
    ∑ s ∈ g.support, MvPolynomial.monomial (s.mapRange (· / p) (Nat.zero_div p))
      (root_p (g.coeff s))
  have hg_pow : h ^ p = g := by
    have hfrob_sum : h ^ p = ∑ s ∈ g.support,
        (MvPolynomial.monomial (s.mapRange (· / p) (Nat.zero_div p))
          (root_p (g.coeff s))) ^ p := by
      change frobenius (MvPolynomial (Fin 2) Fq) p _ = _
      rw [map_sum]; rfl
    rw [hfrob_sum]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.monomial_pow, hroot_p']
    refine congr_arg (fun e ↦ MvPolynomial.monomial e (g.coeff s)) (Finsupp.ext fun i ↦ ?_)
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hdvd s hs i)
  have hh_deg : 1 ≤ h.totalDegree := by
    by_contra hlt
    have hdeg0 : h.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have : g.totalDegree = 0 := by
      rw [← hg_pow, hdeg0, ← map_pow, MvPolynomial.totalDegree_C]
    omega
  have hfac : g = h * h ^ (p - 1) := by
    rw [← hg_pow, ← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hnu : ∀ q : MvPolynomial (Fin 2) Fq, 1 ≤ q.totalDegree → ¬ IsUnit q := fun q hq hu ↦ by
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have hq0 : q ≠ 0 := hu.ne_zero
    have hu0 : u ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hu'; exact hu'.symm)
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hq0 hu0
    rw [hu', MvPolynomial.totalDegree_one] at hsum; omega
  have hpm1 : 1 ≤ (h ^ (p - 1)).totalDegree := by
    have hp2 : 2 ≤ p := hp.two_le
    have hne : h ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hh_deg; omega
    have hpow_deg : ∀ k : ℕ, 1 ≤ k → 1 ≤ (h ^ k).totalDegree := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hne) hne]; omega
    exact hpow_deg (p - 1) (by omega)
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · exact hnu h hh_deg hu1
  · exact hnu (h ^ (p - 1)) hpm1 hu2

/-- Coefficients of `(Polynomial.Bivariate.equivMvPolynomial R).symm g`. -/
private lemma coeff_coeff_equivMvPolynomial_symm {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin 2) R) (k j : ℕ) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm g).coeff k).coeff j =
      g.coeff (Finsupp.single 0 j + Finsupp.single 1 k) := by
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq]
  | monomial s c =>
    have hmon : MvPolynomial.monomial s c =
        MvPolynomial.C c * MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
        Fin.prod_univ_two, mul_assoc]
    have hsymm : (Polynomial.Bivariate.equivMvPolynomial R).symm (MvPolynomial.monomial s c) =
        Polynomial.monomial (s 1) (Polynomial.monomial (s 0) c) := by
      apply (Polynomial.Bivariate.equivMvPolynomial R).injective
      rw [AlgEquiv.apply_symm_apply, hmon, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [Polynomial.Bivariate.equivMvPolynomial]
    rw [hsymm]
    have hseq : s = Finsupp.single 0 j + Finsupp.single 1 k ↔ s 1 = k ∧ s 0 = j := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨h1, h0⟩
        ext i; fin_cases i <;> simp [h0, h1]
    by_cases hs : s = Finsupp.single 0 j + Finsupp.single 1 k
    · subst hs; simp
    · by_cases hk : s 1 = k
      · have hj : s 0 ≠ j := fun hj ↦ hs (hseq.mpr ⟨hk, hj⟩)
        simp [hk, hj, hs]
      · simp [hk, hs]

private lemma natDegree_coeff_equivMvPolynomial_symm_le {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin 2) R) (k : ℕ) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm g).coeff k).natDegree ≤ g.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_coeff_equivMvPolynomial_symm]
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.add_le_totalDegree_of_mem_support hmem
  simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero,
    one_ne_zero, zero_add] at hle
  omega

private lemma natDegree_equivMvPolynomial_symm_le {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin 2) R) :
    ((Polynomial.Bivariate.equivMvPolynomial R).symm g).natDegree ≤ g.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  ext j
  rw [Polynomial.coeff_zero, coeff_coeff_equivMvPolynomial_symm]
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.add_le_totalDegree_of_mem_support hmem
  simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero,
    one_ne_zero, zero_add] at hle
  omega

private lemma eval_map_equivMvPolynomial_symm {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin 2) R) (a b : R) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm g).map (Polynomial.evalRingHom a)).eval b =
      MvPolynomial.eval ![a, b] g := by
  have h1 : Polynomial.aevalAeval a b ((Polynomial.Bivariate.equivMvPolynomial R).symm g) =
      MvPolynomial.aeval ![a, b] g :=
    AlgHom.congr_fun (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm a b) g
  rw [Polynomial.eval_map, ← MvPolynomial.aeval_eq_eval, ← h1, Polynomial.aevalAeval_eq_eval₂]
  congr 1

/-- Degree bound on the resultant of two polynomials in `Fq[X][Y]` whose coefficients have
`X`-degree `≤ d`. -/
private lemma natDegree_resultant_le {Fq : Type*} [Field Fq]
    (p q : Polynomial (Polynomial Fq)) {m n d : ℕ}
    (hp : ∀ k, (p.coeff k).natDegree ≤ d) (hq : ∀ k, (q.coeff k).natDegree ≤ d) :
    (p.resultant q m n).natDegree ≤ (m + n) * d := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.fold_max_le _ |>.mpr ⟨Nat.zero_le _, ?_⟩)
  intro σ _
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (m + n),
      Polynomial.sylvester p q m n (σ i) i).natDegree ≤
      (∏ i : Fin (m + n), Polynomial.sylvester p q m n (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin (m + n), (Polynomial.sylvester p q m n (σ i) i).natDegree
      ≤ ∑ _i : Fin (m + n), d := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (m + n) * d := by simp
  by_cases hi : (i : ℕ) < m
  · rw [Polynomial.sylvester_apply_of_lt p q (σ i) i hi]
    split_ifs
    · exact hq _
    · simp
  · rw [Polynomial.sylvester_apply_of_le p q (σ i) i (by omega)]
    split_ifs
    · exact hp _
    · simp

/-! ### 2. Plane-Curve Function Field and Kummer Point Comparison -/

/-- For a non-bad fiber `a : Fq` (where the leading coefficients of `φ` and `φ'` and their
resultant do not vanish at `a`), Kummer's theorem identifies degree-1 places of `F` over `P_a`
bijectively with affine roots `b : Fq` of `g(a, b) = 0`. -/
private lemma kummer_good_fiber_card_eq {Fq F : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field F] [Algebra Fq F] [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F]
    [FiniteDimensional (RatFunc Fq) F]
    (g : MvPolynomial (Fin 2) Fq) (φ : Polynomial (Polynomial Fq))
    (hφ_def : φ = (Polynomial.Bivariate.equivMvPolynomial Fq).symm g)
    (q_rat : Polynomial (RatFunc Fq))
    (hq_def : q_rat = φ.map (algebraMap (Polynomial Fq) (RatFunc Fq)))
    (hq_irr : Irreducible q_rat)
    (y : F) (hxy_rat : (RatFunc Fq)⟮y⟯ = ⊤) (hy_root : Polynomial.aeval y q_rat = 0)
    (a : Fq) (hLa_ne : φ.leadingCoeff.eval a ≠ 0)
    (hL'a_ne : φ.derivative.leadingCoeff.eval a ≠ 0)
    (hRa_ne : (φ.resultant φ.derivative φ.natDegree φ.derivative.natDegree).eval a ≠ 0) :
    {P' : Place Fq F | P'.degree = 1 ∧
      P'.restrict Fq (RatFunc Fq) =
        Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)}.ncard =
    (Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0).card := by
  classical
  have hRatF : IsFunctionField Fq (RatFunc Fq) := IsFunctionField.ratFunc Fq
  have hinj_rat : Function.Injective (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
  let L_X : Polynomial Fq := φ.leadingCoeff
  let R_X : Polynomial Fq := φ.resultant φ.derivative φ.natDegree φ.derivative.natDegree
  have hLX_ne : L_X ≠ 0 := fun h0 ↦ hLa_ne (by simp [L_X, h0])
  let p_a := IsDedekindDomain.HeightOneSpectrum.ofIrreducible (Polynomial.irreducible_X_sub_C a)
  let P_a : Place Fq (RatFunc Fq) := Place.ofPrime Fq (RatFunc Fq) p_a
  have hPa_eq : Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) = P_a :=
    Place.adicOfIrreducible_def (Polynomial.irreducible_X_sub_C a)
  rw [hPa_eq]
  have hPa_deg : P_a.degree = 1 := hPa_eq ▸ Place.degree_adicOfIrreducible_X_sub_C a
  have h_int : ∀ r : Polynomial Fq, algebraMap (Polynomial Fq) (RatFunc Fq) r ∈ P_a.integers :=
    fun r ↦ Place.algebraMap_mem_integers_ofPrime Fq (RatFunc Fq) p_a r
  let ι_int : Polynomial Fq →+* P_a.integers :=
    (algebraMap (Polynomial Fq) (RatFunc Fq)).codRestrict P_a.integers.toSubring h_int
  have h_res_a : ∀ r : Polynomial Fq,
      (Place.residueFieldEquivOfDegreeEqOne P_a hPa_deg).symm
        (IsLocalRing.residue P_a.integers (ι_int r)) = r.eval a := by
    let e_a := (Place.residueFieldEquivOfDegreeEqOne P_a hPa_deg).symm
    let ψ : Polynomial Fq →+* Fq := e_a.toRingHom.comp
      ((IsLocalRing.residue P_a.integers).comp ι_int)
    have hψ_C : ∀ c : Fq, ψ (Polynomial.C c) = c := fun c ↦ by
      change e_a (IsLocalRing.residue P_a.integers (ι_int (Polynomial.C c))) = c
      have h1 : ι_int (Polynomial.C c) = algebraMap Fq P_a.integers c := by
        ext; change algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c) =
          algebraMap Fq (RatFunc Fq) c
        rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      rw [h1]
      change e_a (algebraMap Fq P_a.ResidueField c) = c
      rw [← Place.residueFieldEquivOfDegreeEqOne_apply P_a hPa_deg c]
      exact e_a.apply_symm_apply c
    have hψ_X : ψ Polynomial.X = a := by
      have hmem_p : Polynomial.X - Polynomial.C a ∈ p_a.asIdeal := by
        rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hzero :
          IsLocalRing.residue P_a.integers (ι_int (Polynomial.X - Polynomial.C a)) = 0 :=
        (Place.algebraMap_residueField_ofPrime_eq_zero_iff (k := Fq)
          (F := RatFunc Fq) (p := p_a) (r := Polynomial.X - Polynomial.C a)).mpr hmem_p
      have hsub0 : ψ (Polynomial.X - Polynomial.C a) = 0 := by
        change e_a (IsLocalRing.residue P_a.integers (ι_int (Polynomial.X - Polynomial.C a))) = 0
        rw [hzero, map_zero]
      rw [map_sub, hψ_C] at hsub0
      exact sub_eq_zero.mp hsub0
    intro r
    have heq : ψ = Polynomial.evalRingHom a := by
      apply Polynomial.ringHom_ext
      · intro c; simpa using hψ_C c
      · simpa using hψ_X
    exact congr_arg (fun f : Polynomial Fq →+* Fq ↦ f r) heq
  have hu_LX : IsUnit (ι_int L_X) := by
    by_contra hnu
    have hres0 : IsLocalRing.residue P_a.integers (ι_int L_X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have h1 := h_res_a L_X
    rw [hres0, map_zero] at h1
    exact hLa_ne h1.symm
  obtain ⟨uL, huL⟩ := hu_LX
  let uLInv : P_a.integers := ((uL⁻¹ : (P_a.integers)ˣ) : P_a.integers)
  let φ_int : Polynomial P_a.integers := Polynomial.C uLInv * φ.map ι_int
  have hmin_eq : φ_int.map (algebraMap P_a.integers (RatFunc Fq)) = minpoly (RatFunc Fq) y := by
    have hmap_φ : φ_int.map (algebraMap P_a.integers (RatFunc Fq)) =
        Polynomial.C (algebraMap (Polynomial Fq) (RatFunc Fq) L_X)⁻¹ * q_rat := by
      dsimp [φ_int]
      rw [hq_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      have hcomp : (algebraMap P_a.integers (RatFunc Fq)).comp ι_int =
          algebraMap (Polynomial Fq) (RatFunc Fq) := by
        apply RingHom.ext; intro r; rfl
      rw [hcomp]
      congr 2
      have hmul : algebraMap P_a.integers (RatFunc Fq) uLInv *
          algebraMap (Polynomial Fq) (RatFunc Fq) L_X = 1 := by
        change algebraMap P_a.integers (RatFunc Fq) uLInv *
          algebraMap P_a.integers (RatFunc Fq) (ι_int L_X) = 1
        rw [← map_mul, ← huL]
        change algebraMap P_a.integers (RatFunc Fq) (((uL⁻¹ * uL : (P_a.integers)ˣ) : _)) = 1
        rw [inv_mul_cancel, Units.val_one, map_one]
      exact eq_inv_of_mul_eq_one_left hmul
    rw [hmap_φ]
    have hmon : (Polynomial.C (algebraMap (Polynomial Fq) (RatFunc Fq) L_X)⁻¹ * q_rat).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        show q_rat.leadingCoeff = algebraMap (Polynomial Fq) (RatFunc Fq) L_X from
          hq_def ▸ Polynomial.leadingCoeff_map_of_injective hinj_rat φ]
      exact inv_mul_cancel₀ (hinj_rat.ne_iff' (map_zero _) |>.mpr hLX_ne)
    have hirr_m :
        Irreducible (Polynomial.C (algebraMap (Polynomial Fq) (RatFunc Fq) L_X)⁻¹ * q_rat) :=
      (associated_unit_mul_left q_rat _
        (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
          (inv_ne_zero (hinj_rat.ne_iff' (map_zero _) |>.mpr hLX_ne))))).irreducible_iff.mpr
        hq_irr
    have hroot_m : Polynomial.aeval y
        (Polynomial.C (algebraMap (Polynomial Fq) (RatFunc Fq) L_X)⁻¹ * q_rat) = 0 := by
      rw [map_mul, Polynomial.aeval_C, hy_root, mul_zero]
    exact minpoly.eq_of_irreducible_of_monic hirr_m hroot_m hmon
  let e_a : Fq ≃ₐ[Fq] P_a.ResidueField := Place.residueFieldEquivOfDegreeEqOne P_a hPa_deg
  let φ_a : Polynomial Fq := φ.map (Polynomial.evalRingHom a)
  let φBar_a : Polynomial Fq := Polynomial.C (L_X.eval a)⁻¹ * φ_a
  have hred_eq : φ_int.map (IsLocalRing.residue P_a.integers) = φBar_a.map e_a.toRingHom := by
    dsimp [φ_int, φBar_a, φ_a]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map]
    have hcomp1 : (IsLocalRing.residue P_a.integers).comp ι_int =
        e_a.toRingHom.comp (Polynomial.evalRingHom a) := by
      apply RingHom.ext; intro r
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change IsLocalRing.residue P_a.integers (ι_int r) = e_a (r.eval a)
      rw [← h_res_a r, e_a.apply_symm_apply]
    rw [hcomp1]
    congr 2
    have hmul : IsLocalRing.residue P_a.integers uLInv * e_a (L_X.eval a) = 1 := by
      rw [← h_res_a L_X, e_a.apply_symm_apply, ← map_mul, ← huL]
      change IsLocalRing.residue P_a.integers (((uL⁻¹ * uL : (P_a.integers)ˣ) : _)) = 1
      rw [inv_mul_cancel, Units.val_one, map_one]
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hmul
  have hφa_deg : φ_a.natDegree = φ.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) hLa_ne
  have hφa_der_eq : φ_a.derivative = φ.derivative.map (Polynomial.evalRingHom a) :=
    Polynomial.derivative_map φ (Polynomial.evalRingHom a)
  have hφa_der_deg : φ_a.derivative.natDegree = φ.derivative.natDegree := by
    rw [hφa_der_eq]
    exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) hL'a_ne
  have hφa_lc : φ_a.leadingCoeff = L_X.eval a :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) hLa_ne
  have hφBar_mon : φBar_a.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hφa_lc,
      inv_mul_cancel₀ hLa_ne]
  have hφa_sep : φ_a.Separable := by
    change IsCoprime φ_a φ_a.derivative
    by_contra hnc
    have hres0 : φ_a.resultant φ_a.derivative = 0 :=
      Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hφa_lc; exact hLa_ne hφa_lc.symm), hnc⟩
    rw [hφa_deg, hφa_der_deg] at hres0
    have hmap_res : φ_a.resultant φ_a.derivative φ.natDegree φ.derivative.natDegree =
      R_X.eval a := by
      rw [hφa_der_eq]
      exact Polynomial.resultant_map_map φ φ.derivative φ.natDegree φ.derivative.natDegree
        (Polynomial.evalRingHom a)
    exact hRa_ne (hmap_res.symm.trans hres0)
  have hφBar_sep : φBar_a.Separable := by
    obtain ⟨u, v, huv⟩ := hφa_sep
    refine ⟨Polynomial.C (L_X.eval a) * u, Polynomial.C (L_X.eval a) * v, ?_⟩
    have hder : φBar_a.derivative = Polynomial.C (L_X.eval a)⁻¹ * φ_a.derivative := by
      simp [φBar_a]
    rw [hder]
    calc Polynomial.C (L_X.eval a) * u * φBar_a +
            Polynomial.C (L_X.eval a) * v * (Polynomial.C (L_X.eval a)⁻¹ * φ_a.derivative)
        = Polynomial.C ((L_X.eval a) * (L_X.eval a)⁻¹) * (u * φ_a + v * φ_a.derivative) := by
          dsimp only [φBar_a]; rw [map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hLa_ne, map_one, one_mul, huv]
  have hφBar_sqf : Squarefree φBar_a := hφBar_sep.squarefree
  let facs : Multiset (Polynomial Fq) := UniqueFactorizationMonoid.normalizedFactors φBar_a
  have hmon_of_fac : ∀ p ∈ facs, p.Monic := fun p hp ↦ by
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hp
    have hirr_p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    rw [Polynomial.Monic, ← hnorm, Polynomial.leadingCoeff_normalize]
    exact normalize_coe_units
      (IsUnit.unit (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hirr_p.ne_zero)))
  have hfacs_prod : facs.prod = φBar_a := by
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hφBar_mon.ne_zero
    have hprod_mon : facs.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic facs id hmon_of_fac
    exact Polynomial.eq_of_monic_of_associated hprod_mon hφBar_mon hassoc
  have hfacs_nodup : facs.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro p
    by_contra hgt
    have h2 : 2 ≤ facs.count p := by omega
    have hle : ({p, p} : Multiset (Polynomial Fq)) ≤ facs := by
      rw [Multiset.le_iff_count]
      intro q
      by_cases hqp : q = p
      · subst hqp; simp [h2]
      · simp [hqp]
    have hdvd_sq : p * p ∣ φBar_a := by
      rw [← hfacs_prod]
      have := Multiset.prod_dvd_prod_of_le hle
      simpa using this
    have hp_mem : p ∈ facs := Multiset.count_pos.mp (by omega)
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_mem).not_isUnit
      (hφBar_sqf p hdvd_sq)
  let facsFin : Finset (Polynomial Fq) := facs.toFinset
  let γ : facsFin → Polynomial P_a.ResidueField := fun p ↦ p.1.map e_a.toRingHom
  have hγ_mon : ∀ p : facsFin, (γ p).Monic := fun p ↦
    (hmon_of_fac p.1 (Multiset.mem_toFinset.mp p.2)).map _
  have hγ_irr : ∀ p : facsFin, Irreducible (γ p) := fun p ↦ by
    have hp : p.1 ∈ facs := Multiset.mem_toFinset.mp p.2
    have hirr_p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p.1 hp
    have hcompL : e_a.symm.toRingHom.comp e_a.toRingHom = RingHom.id Fq := by
      apply RingHom.ext; intro x; exact e_a.symm_apply_apply x
    have hcompR : e_a.toRingHom.comp e_a.symm.toRingHom = RingHom.id P_a.ResidueField := by
      apply RingHom.ext; intro x; exact e_a.apply_symm_apply x
    have hmap_back : ∀ q : Polynomial Fq, (q.map e_a.toRingHom).map e_a.symm.toRingHom = q :=
      fun q ↦ by rw [Polynomial.map_map, hcompL, Polynomial.map_id]
    have hmap_fwd : ∀ q : Polynomial P_a.ResidueField,
        (q.map e_a.symm.toRingHom).map e_a.toRingHom = q :=
      fun q ↦ by rw [Polynomial.map_map, hcompR, Polynomial.map_id]
    refine ⟨fun hu ↦ hirr_p.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · have hu' : IsUnit ((p.1.map e_a.toRingHom).map e_a.symm.toRingHom) :=
        hu.map (Polynomial.mapRingHom e_a.symm.toRingHom)
      rwa [hmap_back] at hu'
    · have hback : p.1 = a.map e_a.symm.toRingHom * b.map e_a.symm.toRingHom := by
        have h1 := congr_arg (Polynomial.map e_a.symm.toRingHom) hab
        change (p.1.map e_a.toRingHom).map e_a.symm.toRingHom =
          (a * b).map e_a.symm.toRingHom at h1
        rwa [hmap_back, Polynomial.map_mul] at h1
      rcases hirr_p.isUnit_or_isUnit hback with hu | hu
      · left
        have hu' : IsUnit ((a.map e_a.symm.toRingHom).map e_a.toRingHom) :=
          hu.map (Polynomial.mapRingHom e_a.toRingHom)
        rwa [hmap_fwd] at hu'
      · right
        have hu' : IsUnit ((b.map e_a.symm.toRingHom).map e_a.toRingHom) :=
          hu.map (Polynomial.mapRingHom e_a.toRingHom)
        rwa [hmap_fwd] at hu'
  have hγ_inj : Function.Injective γ := fun p₁ p₂ h ↦
    Subtype.ext (Polynomial.map_injective e_a.toRingHom e_a.injective h)
  have hγ_prod : ∏ p : facsFin, γ p = φ_int.map (IsLocalRing.residue P_a.integers) := by
    rw [hred_eq, ← hfacs_prod]
    have h1 : (∏ p : facsFin, p.1) = facs.prod := by
      rw [Finset.prod_coe_sort facsFin (fun p ↦ p)]
      simp [Finset.prod_eq_multiset_prod, facsFin, Multiset.dedup_eq_self.mpr hfacs_nodup]
    rw [← h1, Polynomial.map_prod]
  obtain ⟨eK, heK⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := Fq)
    hRatF P_a hxy_rat hmin_eq hγ_mon hγ_irr hγ_inj hγ_prod
  have hdeg_eq : ∀ p : facsFin, (eK p).1.degree = p.1.natDegree := fun p ↦ by
    have h1 := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict Fq (RatFunc Fq)
      (eK p).1
    rw [Module.finrank_self, one_mul, (eK p).2, hPa_deg, mul_one, heK p] at h1
    rw [h1, Polynomial.natDegree_map_eq_of_injective e_a.injective]
  have hfin_over : {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = P_a}.Finite :=
    (Place.finite_setOf_restrict_eq Fq (RatFunc Fq) P_a).subset fun _ h ↦ h.2
  rw [Set.ncard_eq_toFinset_card _ hfin_over]
  have hstep1 : hfin_over.toFinset.card = (facsFin.filter fun p ↦ p.natDegree = 1).card := by
    refine Finset.card_bij (fun P' hP' ↦ (eK.symm ⟨P', (hfin_over.mem_toFinset.mp hP').2⟩).1)
      (fun P' hP' ↦ ?_) (fun P₁ hP₁ P₂ hP₂ h ↦ ?_) (fun p hp ↦ ?_)
    · have hP'_m := hfin_over.mem_toFinset.mp hP'
      let q := eK.symm ⟨P', hP'_m.2⟩
      refine Finset.mem_filter.mpr ⟨q.2, ?_⟩
      have hd1 := hdeg_eq q
      rw [Equiv.apply_symm_apply] at hd1
      exact hd1.symm.trans hP'_m.1
    · have h1 := hfin_over.mem_toFinset.mp hP₁
      have h2 := hfin_over.mem_toFinset.mp hP₂
      have heq := eK.symm.injective (Subtype.ext h)
      exact congr_arg Subtype.val heq
    · have hp_m := Finset.mem_filter.mp hp
      refine ⟨(eK ⟨p, hp_m.1⟩).1, hfin_over.mem_toFinset.mpr ⟨?_, (eK ⟨p, hp_m.1⟩).2⟩, ?_⟩
      · rw [hdeg_eq ⟨p, hp_m.1⟩, hp_m.2]
      · simp
  rw [hstep1]
  refine Finset.card_bij (fun p _ ↦ -p.coeff 0) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun b hb ↦ ?_)
  · have hp_m := Finset.mem_filter.mp hp
    have hp_fac : p ∈ facs := Multiset.mem_toFinset.mp hp_m.1
    have hmon_p : p.Monic := hmon_of_fac p hp_fac
    have hp_lin : p = Polynomial.X - Polynomial.C (-p.coeff 0) := by
      rw [map_neg, sub_neg_eq_add]; exact hmon_p.eq_X_add_C hp_m.2
    have hdvd : p ∣ φBar_a := by rw [← hfacs_prod]; exact Multiset.dvd_prod hp_fac
    have hrt : φBar_a.eval (-p.coeff 0) = 0 :=
      Polynomial.dvd_iff_isRoot.mp (hp_lin ▸ hdvd)
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hrt
    have hφa0 : φ_a.eval (-p.coeff 0) = 0 :=
      (mul_eq_zero.mp hrt).resolve_left (inv_ne_zero hLa_ne)
    rw [show φ_a = ((Polynomial.Bivariate.equivMvPolynomial Fq).symm g).map
      (Polynomial.evalRingHom a) from hφ_def ▸ rfl, eval_map_equivMvPolynomial_symm] at hφa0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφa0⟩
  · have hp₁_m := Finset.mem_filter.mp hp₁
    have hp₂_m := Finset.mem_filter.mp hp₂
    have hmon1 : p₁.Monic := hmon_of_fac p₁ (Multiset.mem_toFinset.mp hp₁_m.1)
    have hmon2 : p₂.Monic := hmon_of_fac p₂ (Multiset.mem_toFinset.mp hp₂_m.1)
    rw [hmon1.eq_X_add_C hp₁_m.2, hmon2.eq_X_add_C hp₂_m.2, neg_inj.mp h]
  · have hb0 : φ_a.eval b = 0 := by
      rw [show φ_a = ((Polynomial.Bivariate.equivMvPolynomial Fq).symm g).map
        (Polynomial.evalRingHom a) from hφ_def ▸ rfl, eval_map_equivMvPolynomial_symm]
      exact (Finset.mem_filter.mp hb).2
    have hrt : φBar_a.IsRoot b := by
      rw [Polynomial.IsRoot, show φBar_a = Polynomial.C (L_X.eval a)⁻¹ * φ_a from rfl,
        Polynomial.eval_mul, hb0, mul_zero]
    have hdvd : Polynomial.X - Polynomial.C b ∣ φBar_a := Polynomial.dvd_iff_isRoot.mpr hrt
    obtain ⟨p, hp_fac, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hφBar_mon.ne_zero (Polynomial.irreducible_X_sub_C b) hdvd
    have hmon_p : p.Monic := hmon_of_fac p hp_fac
    have hp_eq : p = Polynomial.X - Polynomial.C b :=
      Polynomial.eq_of_monic_of_associated hmon_p (Polynomial.monic_X_sub_C b) hassoc.symm
    refine ⟨p, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp_fac, ?_⟩, ?_⟩
    · rw [hp_eq, Polynomial.natDegree_X_sub_C]
    · rw [hp_eq]; simp

/-- Affine plane curve Weil bound assuming `∂g/∂Y ≠ 0`. -/
private theorem card_affine_plane_curve_sub_le_of_pderiv_one_ne_zero {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] {g : MvPolynomial (Fin 2) Fq} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : g.totalDegree = d)
    (hirr : Irreducible (g.map (algebraMap Fq (AlgebraicClosure Fq))))
    (hdy : MvPolynomial.pderiv 1 g ≠ 0) :
    |((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (Fintype.card Fq : ℝ)| ≤
      ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq : ℝ) +
        6 * (d : ℝ) ^ 3 := by
  classical
  let q := Fintype.card Fq
  have hirr_Fq : Irreducible g := irreducible_of_irreducible_map_algClosure hirr
  let φ : Polynomial (Polynomial Fq) := (Polynomial.Bivariate.equivMvPolynomial Fq).symm g
  have hφ_irr : Irreducible φ :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial Fq).symm.toMulEquiv).mpr
      hirr_Fq
  have hφ_der_ne : φ.derivative ≠ 0 := by
    intro h0
    apply hdy
    have h1 := Polynomial.Bivariate.pderiv_one_equivMvPolynomial φ
    rw [AlgEquiv.apply_symm_apply, h0, map_zero] at h1
    exact h1
  have hφ_ne : φ ≠ 0 := hφ_irr.ne_zero
  let m := φ.natDegree
  let m' := φ.derivative.natDegree
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hm0, Polynomial.derivative_C] at hφ_der_ne
    exact hφ_der_ne rfl
  have hm_le_d : m ≤ d := hdeg ▸ natDegree_equivMvPolynomial_symm_le g
  have hm'_lt_m : m' < m := Polynomial.natDegree_derivative_lt (by omega)
  have hφ_prim : φ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q0, hq0⟩ := hr
    rcases hφ_irr.isUnit_or_isUnit hq0 with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · have h0 : q0.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_eq : m = (Polynomial.C r * q0).natDegree := congr_arg Polynomial.natDegree hq0
      have hr0 : r ≠ 0 := fun h ↦ hφ_ne (by rw [hq0, h, map_zero, zero_mul])
      rw [Polynomial.natDegree_C_mul hr0, h0] at hdeg_eq; omega
  let q_rat : Polynomial (RatFunc Fq) := φ.map (algebraMap (Polynomial Fq) (RatFunc Fq))
  have hq_irr : Irreducible q_rat :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hφ_prim).mp hφ_irr
  have hq_ne : q_rat ≠ 0 := hq_irr.ne_zero
  have hinj_rat : Function.Injective (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
  have hq_deg : q_rat.natDegree = m := Polynomial.natDegree_map_eq_of_injective hinj_rat _
  have hq_der : q_rat.derivative =
      φ.derivative.map (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    Polynomial.derivative_map φ (algebraMap (Polynomial Fq) (RatFunc Fq))
  have hq_der_deg : q_rat.derivative.natDegree = m' := by
    rw [hq_der, Polynomial.natDegree_map_eq_of_injective hinj_rat _]
  -- Construct the plane curve function field `F = AdjoinRoot q_rat` over `RatFunc Fq`.
  let F := AdjoinRoot q_rat
  have : Fact (Irreducible q_rat) := ⟨hq_irr⟩
  let x : F := algebraMap (RatFunc Fq) F RatFunc.X
  let y : F := AdjoinRoot.root q_rat
  have hx_tr : Transcendental Fq x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc Fq) F).injective).mpr
      RatFunc.transcendental_X
  have hxy_rat : (RatFunc Fq)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]; rintro z -
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)) k)
  have hxy_top : Fq⟮x, y⟯ = ⊤ := by
    have hle_x : ∀ r : RatFunc Fq, algebraMap (RatFunc Fq) F r ∈ Fq⟮x, y⟯ := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      have hpoly : ∀ p : Polynomial Fq, algebraMap (RatFunc Fq) F
          (algebraMap (Polynomial Fq) (RatFunc Fq) p) ∈ Fq⟮x, y⟯ := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            RatFunc.algebraMap_X]
          have hC : algebraMap (RatFunc Fq) F
              (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c)) =
              algebraMap Fq F c := by
            rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
          rw [hC]
          exact mul_mem (IntermediateField.algebraMap_mem _ c)
            (pow_mem (IntermediateField.subset_adjoin _ _ (by simp [x])) k)
      exact div_mem (hpoly r.num) (hpoly r.denom)
    rw [eq_top_iff]; rintro z -
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (hle_x c)
        (pow_mem (IntermediateField.subset_adjoin _ _ (by simp [y])) k)
  have hgx_y : MvPolynomial.aeval ![x, y] g = 0 := by
    have h1 := Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial (R := Fq)
      (K := RatFunc Fq) (F := F) φ y
    rw [AlgEquiv.apply_symm_apply, RatFunc.algebraMap_X] at h1
    change Polynomial.aeval y q_rat = MvPolynomial.aeval ![x, y] g at h1
    rw [← h1, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hF : IsFunctionField Fq F :=
    TauCeti.isFunctionField_of_aeval_eq_zero hirr_Fq.ne_zero hx_tr hxy_top hgx_y
  have hex : IsIntegrallyClosedIn Fq F := by
    have hφ_bar :
        Irreducible (φ.map (Polynomial.mapRingHom (algebraMap Fq (AlgebraicClosure Fq)))) := by
      have h1 := (MulEquiv.irreducible_iff
        (Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure Fq)).symm).mpr hirr
      simpa only [φ, Polynomial.Bivariate.equivMvPolynomial_symm_map] using h1
    have haeval : Polynomial.aevalAeval x y φ = 0 := by
      have h1 : Polynomial.aevalAeval x y φ = MvPolynomial.aeval ![x, y] g :=
        AlgHom.congr_fun (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm x y) g
      exact h1.trans hgx_y
    exact TauCeti.isIntegrallyClosedIn_of_irreducible_map hx_tr hxy_top hφ_bar haeval
  have hgen_le : genus Fq F ≤ (d - 1) * (d - 2) / 2 := by
    have := TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two hF hex hxy_top
      hirr_Fq.ne_zero hgx_y
    rwa [hdeg] at this
  have hhw := hasse_weil_bound hF hex
  have hfinrank : Module.finrank (RatFunc Fq) F = m := by
    rw [(AdjoinRoot.powerBasis hq_ne).finrank, AdjoinRoot.powerBasis_dim, hq_deg]
  have : FiniteDimensional (RatFunc Fq) F := (AdjoinRoot.powerBasis hq_ne).finite
  have : Algebra.IsAlgebraic (RatFunc Fq) F := Algebra.IsAlgebraic.of_finite (RatFunc Fq) F
  -- Define bad locus `Bad ⊆ Fq` where leading coeffs or resultant vanish.
  let L_X : Polynomial Fq := φ.leadingCoeff
  let L'_X : Polynomial Fq := φ.derivative.leadingCoeff
  let R_X : Polynomial Fq := φ.resultant φ.derivative m m'
  have hLX_ne : L_X ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ_ne
  have hL'X_ne : L'_X ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ_der_ne
  have hRX_ne : R_X ≠ 0 := by
    intro h0
    have hmap0 : q_rat.resultant q_rat.derivative m m' = 0 := by
      have := congr_arg (algebraMap (Polynomial Fq) (RatFunc Fq)) h0
      rw [map_zero, ← Polynomial.resultant_map_map, ← hq_der] at this
      exact this
    have hcop : IsCoprime q_rat q_rat.derivative := by
      refine hq_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hq'_ne : q_rat.derivative ≠ 0 := by
        rw [hq_der]
        exact (Polynomial.map_ne_zero_iff hinj_rat).mpr hφ_der_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
      omega
    have hne := Polynomial.resultant_ne_zero q_rat q_rat.derivative hcop
    rw [hq_deg, hq_der_deg] at hne
    exact hne hmap0
  let Bad : Finset Fq := Finset.univ.filter fun a ↦
    L_X.eval a = 0 ∨ L'_X.eval a = 0 ∨ R_X.eval a = 0
  have hBad_card : Bad.card ≤ 2 * d ^ 2 + 2 * d := by
    have hsub : Bad ⊆ L_X.roots.toFinset ∪ L'_X.roots.toFinset ∪ R_X.roots.toFinset := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLX_ne).mpr h1)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL'X_ne).mpr h2)))
      · exact Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRX_ne).mpr h3))
    have h1 : L_X.roots.toFinset.card ≤ d :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (hdeg ▸ natDegree_coeff_equivMvPolynomial_symm_le g m))
    have h2 : L'_X.roots.toFinset.card ≤ d := by
      refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
      have hcoeff : L'_X = (φ.coeff (m' + 1)) * ((m' : Polynomial Fq) + 1) := by
        dsimp [L'_X]; rw [Polynomial.leadingCoeff, Polynomial.coeff_derivative]
      rw [hcoeff]
      refine Polynomial.natDegree_mul_le.trans ?_
      have hnat : ((m' : Polynomial Fq) + 1).natDegree = 0 := by
        rw [show ((m' : Polynomial Fq) + 1) = Polynomial.C ((m' : Fq) + 1) by simp]
        exact Polynomial.natDegree_C _
      rw [hnat, add_zero]
      exact hdeg ▸ natDegree_coeff_equivMvPolynomial_symm_le g (m' + 1)
    have h3 : R_X.roots.toFinset.card ≤ 2 * d ^ 2 := by
      refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
      have hder_c : ∀ k, (φ.derivative.coeff k).natDegree ≤ d := fun k ↦ by
        rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have hnat : ((k : Polynomial Fq) + 1).natDegree = 0 := by
          rw [show ((k : Polynomial Fq) + 1) = Polynomial.C ((k : Fq) + 1) by simp]
          exact Polynomial.natDegree_C _
        rw [hnat, add_zero]
        exact hdeg ▸ natDegree_coeff_equivMvPolynomial_symm_le g (k + 1)
      have hres_deg := natDegree_resultant_le φ φ.derivative (m := m) (n := m')
        (fun k ↦ hdeg ▸ natDegree_coeff_equivMvPolynomial_symm_le g k) hder_c
      nlinarith
    calc Bad.card
        ≤ (L_X.roots.toFinset ∪ L'_X.roots.toFinset ∪ R_X.roots.toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (L_X.roots.toFinset ∪ L'_X.roots.toFinset).card + R_X.roots.toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ L_X.roots.toFinset.card + L'_X.roots.toFinset.card + R_X.roots.toFinset.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * d ^ 2 + 2 * d := by omega
  -- For EVERY `a : Fq`, the fiber `g(a, ·)` is nonzero (else `X - a ∣ g`, contradicting `∂g/∂Y ≠
  -- 0`).
  -- and therefore has at most `m ≤ d` roots `b ∈ Fq`.
  have hfiber_aff_le : ∀ a : Fq,
      (Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0).card ≤ d := by
    intro a
    let φ_a : Polynomial Fq := φ.map (Polynomial.evalRingHom a)
    have hφa_ne : φ_a ≠ 0 := by
      intro h0
      have hdvd_coeff : ∀ k, (Polynomial.X - Polynomial.C a) ∣ φ.coeff k := fun k ↦ by
        refine Polynomial.dvd_iff_isRoot.mpr ?_
        have := congr_arg (fun p : Polynomial Fq ↦ p.coeff k) h0
        simpa [φ_a, Polynomial.coeff_map] using this
      choose qk hqk using hdvd_coeff
      let ψ : Polynomial (Polynomial Fq) := ∑ k ∈ φ.support, Polynomial.monomial k (qk k)
      have hφ_eq : φ = Polynomial.C (Polynomial.X - Polynomial.C a) * ψ := by
        ext k
        rw [Polynomial.coeff_C_mul]
        dsimp [ψ]
        rw [show (∑ j ∈ φ.support, Polynomial.monomial j (qk j)).coeff k =
          ∑ j ∈ φ.support, (Polynomial.monomial j (qk j)).coeff k from
            map_sum (Polynomial.lcoeff _ k) _ _]
        by_cases hk : k ∈ φ.support
        · rw [Finset.sum_eq_single k]
          · simp [hqk k]
          · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
          · intro h'; exact absurd hk h'
        · rw [Polynomial.notMem_support_iff.mp hk]
          have : ∑ j ∈ φ.support, (Polynomial.monomial j (qk j)).coeff k = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
              simp [Polynomial.coeff_monomial, hjk]
          rw [this, mul_zero]
      rcases hφ_irr.isUnit_or_isUnit hφ_eq with hu | hu
      · have hdeg1 : (Polynomial.X - Polynomial.C a : Polynomial Fq).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
        rw [Polynomial.natDegree_X_sub_C] at hdeg1; omega
      · have hdeg0 : ψ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hm0 : m = 0 := by
          change φ.natDegree = 0
          rw [hφ_eq, Polynomial.natDegree_C_mul (Polynomial.X_sub_C_ne_zero a), hdeg0]
        omega
    have hsub : (Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0) ⊆
        φ_a.roots.toFinset := by
      intro b hb
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hφa_ne]
      have h1 := (Finset.mem_filter.mp hb).2
      rw [← eval_map_equivMvPolynomial_symm] at h1
      exact h1
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le).trans hm_le_d)))
  -- For every GOOD `a ∉ Bad`, Kummer's theorem matches degree-1 places over `P_a` 1:1 with
  -- affine roots `b ∈ Fq` of `g(a, b) = 0`.
  have hRatF : IsFunctionField Fq (RatFunc Fq) := IsFunctionField.ratFunc Fq
  have hy_root : Polynomial.aeval y q_rat = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hgood_eq : ∀ a : Fq, a ∉ Bad →
      {P' : Place Fq F | P'.degree = 1 ∧
        P'.restrict Fq (RatFunc Fq) =
          Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)}.ncard =
      (Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0).card := by
    intro a ha
    have hnot : ¬ (L_X.eval a = 0 ∨ L'_X.eval a = 0 ∨ R_X.eval a = 0) := by
      intro h; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
    push Not at hnot
    exact kummer_good_fiber_card_eq g φ rfl q_rat rfl hq_irr y hxy_rat hy_root a
      hnot.1 hnot.2.1 hnot.2.2
  -- Partition `numPlacesDegOne Fq F` by restriction to `{P : Place Fq (RatFunc Fq) | P.degree = 1}`
  -- (`Option Fq`, i.e., `∞` plus `a ∈ Fq`), and compare with `N_aff(g)`!
  have hfin_P1 : {P' : Place Fq F | P'.degree = 1}.Finite := finite_places_deg_one hF
  have hfin_rat1 : {P : Place Fq (RatFunc Fq) | P.degree = 1}.Finite :=
    finite_places_deg_one hRatF
  have hrest_deg1 : ∀ P' ∈ hfin_P1.toFinset,
      P'.restrict Fq (RatFunc Fq) ∈ hfin_rat1.toFinset := by
    intro P' hP'
    have hdeg1 : P'.degree = 1 := hfin_P1.mem_toFinset.mp hP'
    have hmul := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict Fq (RatFunc Fq) P'
    rw [Module.finrank_self, one_mul, hdeg1] at hmul
    have hrel_pos := Place.one_le_relativeDegree Fq (RatFunc Fq) P'
    have hP_pos := (P'.restrict Fq (RatFunc Fq)).one_le_degree_of_isFunctionField hRatF
    exact hfin_rat1.mem_toFinset.mpr (show (P'.restrict Fq (RatFunc Fq)).degree = 1 by nlinarith)
  have hN1_split : numPlacesDegOne Fq F =
      {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = Place.infty Fq}.ncard +
        ∑ a : Fq, {P' : Place Fq F | P'.degree = 1 ∧
          P'.restrict Fq (RatFunc Fq) =
            Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)}.ncard := by
    rw [numPlacesDegOne_eq_ncard, Set.ncard_eq_toFinset_card _ hfin_P1,
      Finset.card_eq_sum_card_fiberwise hrest_deg1]
    have hrat_eq : hfin_rat1.toFinset =
        insert (Place.infty Fq) (Finset.univ.image fun a : Fq ↦
          Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) := by
      ext P
      simp only [hfin_rat1.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hP
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP with rfl | ⟨a, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, rfl⟩
      · rintro (rfl | ⟨a, rfl⟩)
        · exact Place.degree_infty Fq
        · exact Place.degree_adicOfIrreducible_X_sub_C a
    rw [hrat_eq, Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a h; exact Place.adicOfIrreducible_ne_infty _ h),
      Finset.sum_image (fun a _ b _ h ↦ Place.adicOfIrreducible_X_sub_C_injective h)]
    have hfib : ∀ P : Place Fq (RatFunc Fq),
        (hfin_P1.toFinset.filter fun P' ↦ P'.restrict Fq (RatFunc Fq) = P).card =
        {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = P}.ncard := fun P ↦ by
      have hset : ({P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = P} :
          Set (Place Fq F)) =
          ↑(hfin_P1.toFinset.filter fun P' ↦ P'.restrict Fq (RatFunc Fq) = P) := by
        ext P'; simp [hfin_P1.mem_toFinset]
      rw [hset, Set.ncard_coe_finset]
    rw [hfib (Place.infty Fq)]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ hfib _
  have hfiber_pl_le : ∀ P : Place Fq (RatFunc Fq),
      {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = P}.ncard ≤ d := fun P ↦ by
    have hsub : {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = P} ⊆
        {P' : Place Fq F | P'.restrict Fq (RatFunc Fq) = P} := fun _ h ↦ h.2
    exact (Set.ncard_le_ncard hsub (Place.finite_setOf_restrict_eq Fq (RatFunc Fq) P)).trans
      ((Place.ncard_setOf_restrict_eq_le_finrank Fq (RatFunc Fq) P).trans (by omega))
  have hNaff_split :
      (Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card =
      ∑ a : Fq, (Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0).card := by
    have hmap : ∀ p ∈ (Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0),
        p.1 ∈ (Finset.univ : Finset Fq) := fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun b hb ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1.2⟩
    · rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩, rfl⟩
  -- Bound `|(N_aff : ℝ) - (numPlacesDegOne Fq F : ℝ)| ≤ (Bad.card + 1) * d`!
  have hdiff_le : |((Finset.univ.filter fun p : Fq × Fq ↦
        MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) - (numPlacesDegOne Fq F : ℝ)| ≤
      ((Bad.card : ℝ) + 1) * (d : ℝ) := by
    rw [hNaff_split, hN1_split, Nat.cast_sum, Nat.cast_add, Nat.cast_sum]
    set nInf :=
      {P' : Place Fq F | P'.degree = 1 ∧ P'.restrict Fq (RatFunc Fq) = Place.infty Fq}.ncard
    let fAff : Fq → ℝ := fun a ↦
      ((Finset.univ.filter fun b : Fq ↦ MvPolynomial.eval ![a, b] g = 0).card : ℝ)
    let fPl : Fq → ℝ := fun a ↦
      ({P' : Place Fq F | P'.degree = 1 ∧
        P'.restrict Fq (RatFunc Fq) =
          Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)}.ncard : ℝ)
    have hrew : (∑ a : Fq, fAff a) - ((nInf : ℝ) + ∑ a : Fq, fPl a) =
        (∑ a : Fq, (fAff a - fPl a)) - (nInf : ℝ) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hsum_abs : |∑ a : Fq, (fAff a - fPl a)| ≤ (Bad.card : ℝ) * (d : ℝ) := by
      have hbad_eq : (∑ a : Fq, (fAff a - fPl a)) = ∑ a ∈ Bad, (fAff a - fPl a) := by
        rw [← Finset.sum_subset (Finset.subset_univ Bad)]
        intro a _ ha
        dsimp [fAff, fPl]
        rw [hgood_eq a ha, sub_self]
      rw [hbad_eq]
      calc |∑ a ∈ Bad, (fAff a - fPl a)|
          ≤ ∑ a ∈ Bad, |fAff a - fPl a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Bad, (d : ℝ) := Finset.sum_le_sum fun a _ ↦ ?_
        _ = (Bad.card : ℝ) * (d : ℝ) := by simp
      have h1 : 0 ≤ fAff a := Nat.cast_nonneg _
      have h2 : fAff a ≤ (d : ℝ) := by dsimp only [fAff]; exact_mod_cast hfiber_aff_le a
      have h3 : 0 ≤ fPl a := Nat.cast_nonneg _
      have h4 : fPl a ≤ (d : ℝ) := by dsimp only [fPl]; exact_mod_cast hfiber_pl_le _
      rw [abs_le]; constructor <;> linarith
    have hinf_abs : |(nInf : ℝ)| ≤ (d : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hfiber_pl_le (Place.infty Fq)
    calc |(∑ a : Fq, (fAff a - fPl a)) - (nInf : ℝ)|
        ≤ |∑ a : Fq, (fAff a - fPl a)| + |(nInf : ℝ)| := abs_sub _ _
      _ ≤ (Bad.card : ℝ) * (d : ℝ) + (d : ℝ) := add_le_add hsum_abs hinf_abs
      _ = ((Bad.card : ℝ) + 1) * (d : ℝ) := by ring
  -- Combine `hdiff_le` with `hhw` (`|N₁ - (q + 1)| ≤ 2 g √q`) and `2 g ≤ (d - 1)(d - 2)`!
  have h2g_le : 2 * (genus Fq F : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) := by
    have hnat : 2 * genus Fq F ≤ (d - 1) * (d - 2) := by omega
    exact_mod_cast hnat
  have hBad_real : ((Bad.card : ℝ) + 1) * (d : ℝ) + 1 ≤ 6 * (d : ℝ) ^ 3 := by
    have h1 : (Bad.card : ℝ) ≤ 2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) := by exact_mod_cast hBad_card
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have htri :
      |((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (Fintype.card Fq : ℝ)| ≤
      |((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (numPlacesDegOne Fq F : ℝ)| +
      |(numPlacesDegOne Fq F : ℝ) - ((Fintype.card Fq : ℝ) + 1)| + 1 := by
    have h1 := abs_add_le
      (((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (numPlacesDegOne Fq F : ℝ))
      ((numPlacesDegOne Fq F : ℝ) - ((Fintype.card Fq : ℝ) + 1))
    have h2 := abs_add_le
      (((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        ((Fintype.card Fq : ℝ) + 1)) (1 : ℝ)
    have hsum1 :
        ((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (numPlacesDegOne Fq F : ℝ) + ((numPlacesDegOne Fq F : ℝ) - ((Fintype.card Fq : ℝ) + 1)) =
        ((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        ((Fintype.card Fq : ℝ) + 1) := by ring
    have hsum2 :
        ((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        ((Fintype.card Fq : ℝ) + 1) + 1 =
        ((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (Fintype.card Fq : ℝ) := by ring
    rw [hsum1] at h1
    rw [hsum2, abs_one] at h2
    linarith
  have hhw' : |(numPlacesDegOne Fq F : ℝ) - ((Fintype.card Fq : ℝ) + 1)| ≤
      ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq : ℝ) :=
    hhw.trans (mul_le_mul_of_nonneg_right h2g_le (Real.sqrt_nonneg _))
  linarith

/-- **Affine Plane Curve Weil Bound** (all characteristics): for any bivariate polynomial
$g \in \mathbb{F}_q[X, Y]$ of total degree $d \ge 1$ that is irreducible over
$\overline{\mathbb{F}}_q$, the number of affine $\mathbb{F}_q$-zeros of $g$ satisfies
$|N_{\mathrm{aff}}(g) - q| \le (d - 1)(d - 2) \sqrt{q} + 6 d^3$. -/
theorem card_affine_plane_curve_sub_le {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {g : MvPolynomial (Fin 2) Fq} {d : ℕ} (hd : 1 ≤ d) (hdeg : g.totalDegree = d)
    (hirr : Irreducible (g.map (algebraMap Fq (AlgebraicClosure Fq)))) :
    |((Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card : ℝ) -
        (Fintype.card Fq : ℝ)| ≤
      ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq : ℝ) +
        6 * (d : ℝ) ^ 3 := by
  classical
  have hirr_Fq : Irreducible g := irreducible_of_irreducible_map_algClosure hirr
  rcases exists_pderiv_ne_zero_of_irreducible (hdeg.symm ▸ hd) hirr_Fq with hdx | hdy
  · -- Swap variables `0 ↔ 1` so `∂(swap g)/∂Y ≠ 0`.
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let g' : MvPolynomial (Fin 2) Fq := MvPolynomial.rename σ g
    have hdeg' : g'.totalDegree = d := by
      rw [← hdeg]
      exact le_antisymm (MvPolynomial.totalDegree_rename_le σ g) (by
        have hinv : MvPolynomial.rename σ.symm g' = g := by
          simp [g', MvPolynomial.rename_rename]
        rw [← hinv]
        exact MvPolynomial.totalDegree_rename_le σ.symm g')
    have hirr' : Irreducible (g'.map (algebraMap Fq (AlgebraicClosure Fq))) := by
      have hcomm : g'.map (algebraMap Fq (AlgebraicClosure Fq)) =
          MvPolynomial.rename σ (g.map (algebraMap Fq (AlgebraicClosure Fq))) :=
        MvPolynomial.map_rename _ σ g
      rw [hcomm]
      exact (MulEquiv.irreducible_iff
        (MvPolynomial.renameEquiv (AlgebraicClosure Fq) σ).toMulEquiv).mpr hirr
    have hdy' : MvPolynomial.pderiv 1 g' ≠ 0 := by
      intro h0
      apply hdx
      have hcomm : MvPolynomial.pderiv (σ 0) (MvPolynomial.rename σ g) =
          MvPolynomial.rename σ (MvPolynomial.pderiv 0 g) :=
        MvPolynomial.pderiv_rename σ.injective 0 g
      have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
      rw [hσ0] at hcomm
      have hr0 : MvPolynomial.rename σ (MvPolynomial.pderiv 0 g) = 0 := hcomm.symm.trans h0
      exact (MvPolynomial.renameEquiv Fq σ).injective (hr0.trans (map_zero _).symm)
    have hcard_eq :
        (Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g = 0).card =
        (Finset.univ.filter fun p : Fq × Fq ↦ MvPolynomial.eval ![p.1, p.2] g' = 0).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)) (fun p hp ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [MvPolynomial.eval_rename]
        have hev : ![p.2, p.1] ∘ ⇑σ = ![p.1, p.2] := by ext i; fin_cases i <;> simp [σ]
        rw [hev]
        exact (Finset.mem_filter.mp hp).2
      · refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have h1 := (Finset.mem_filter.mp hp).2
        rw [MvPolynomial.eval_rename] at h1
        have hev : ![p.1, p.2] ∘ ⇑σ = ![p.2, p.1] := by ext i; fin_cases i <;> simp [σ]
        rw [hev] at h1
        exact h1
    rw [hcard_eq]
    exact card_affine_plane_curve_sub_le_of_pderiv_one_ne_zero hd hdeg' hirr' hdy'
  · exact card_affine_plane_curve_sub_le_of_pderiv_one_ne_zero hd hdeg hirr hdy

end Papers.arxiv_2402_11915
