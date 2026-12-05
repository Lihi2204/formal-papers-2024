module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan F. Pulido, José L. Ramírez, Andrés R.
   Vindas-Meléndez, "Generating Trees and Fibonacci Polyominoes", arXiv:2411.17812,
   https://arxiv.org/abs/2411.17812v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2411_17812.PolyominoBijections

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multivariate Area and Semi-Perimeter Generating Functions for $p$-Fibonacci Polyominoes

This module formalizes the trivariate length–area–semi-perimeter generating function $F_p(x; y, z)$
and its specializations for $p$-Fibonacci polyominoes from *Generating Trees and Fibonacci
Polyominoes* (Pulido, Ramírez, and Vindas-Meléndez, `arXiv:2411.17812v1`).

## Main declarations

- `fibPolyAreaSperMvSeries`, `fibPolyAreaSperLastColMvSeries`, `fibPolyAreaSperSeries`,
  `fibPolyAreaSperLastColSeries`, `areaSperSeriesToMvSeries`: trivariate formal power series
  $F_p(x; y, z)$ and $F_{p,i}(x; y, z)$ in `MvPowerSeries (Fin 3) K` and
  `(MvPolynomial (Fin 2) K)⟦X⟧`, plus the ring-homomorphism and coefficient-level bridge.
- `fibPolyAreaSperSeries_eq_one_add_sum`, `fibPolyAreaSperLastColSeries_case1`,
  `fibPolyAreaSperLastColSeries_case2`, `fibPolyAreaSperLastColSeries_iterated`,
  `fibPolyAreaSperMvSeries_eq_one_add_sum`, `fibPolyAreaSperLastColMvSeries_case1`,
  `fibPolyAreaSperLastColMvSeries_case2`, `fibPolyAreaSperLastColMvSeries_iterated`:
  recurrence system for $F_p$ and $F_{p,i}$ ($1 \le i \le p$) and its iterated form.
- `areaSperMvNum`, `areaSperMvDen`, `areaSperNumSeries`, `areaSperDenSeries`,
  `fibPolyAreaSperSeries_mul_den`, `fibPolyAreaSperMvSeries_eq_rat`,
  `fibPolyAreaSperMvSeries_two_eq`, `fibPolyAreaSperMvSeries_three_eq`,
  `fibPolyAreaSperMvSeries_four_eq`, `coeff_three_fibPolyAreaSperSeries_four`:
  rational expression for $F_p(x; y, z)$, explicit $p = 2, 3, 4$ formulas, and $[x^3] F_4$.
- `totalAreaSeries`, `fibPolyAreaOneZSeries`, `pderivPolySeries`,
  `totalAreaSeries_eq_pderiv_eval_one`, `totalAreaSeries_eq_rat_sum`,
  `totalAreaSeries_eq_rat_closed`: total-area generating function $A_p(x)$ and rational forms.
- `fibPolyFixedAreaSeries`, `fibPolyByAreaSeries`, `map_eval_one_one_fibPolyByAreaSeries`,
  `fibPolyFixedAreaSeries_eq_rat`: fixed-area specialization $F_p(1; y, 1)$ and rational form.
- `totalSperSeries`, `fibPolyOneYSperSeries`, `totalSperSeries_eq_pderiv_eval_one`,
  `totalSperSeries_eq_rat`: total semi-perimeter generating function $S_p(x)$ and rational form.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17812v1`), Subsection 2.2
(`\label{def:multiv_gen_fun}`,
Figure 6 `\label{grafo2}`, lines 258–335) and Subsubsections 2.2.1–2.2.3 (lines 345–430).

## Formalization Notes

None for the results formalized in this module (the printed discrepancy for $d_2(9)$ in Table 2
of Subsubsection 2.2.2 is handled in `Papers.arxiv-2411.17812.PolyominoBijections`).
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section GeneratingFunctions

/-- Trivariate formal power series $F_p(x; y, z)$ in `MvPowerSeries (Fin 3) K`, where
variables `0`, `1`, `2` represent $x, y, z$ (length, area, semi-perimeter). -/
noncomputable def fibPolyAreaSperMvSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    MvPowerSeries (Fin 3) K := fun d ↦ (((fibPolyominoesOfLen p (d 0)).filter fun P ↦
  polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K)

/-- Definitional unfolding of `fibPolyAreaSperMvSeries`. -/
lemma fibPolyAreaSperMvSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyAreaSperMvSeries K p = fun d ↦ (((fibPolyominoesOfLen p (d 0)).filter fun P ↦
      polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K) := rfl

/-- Coefficient formula for `fibPolyAreaSperMvSeries`. -/
@[simp] lemma coeff_fibPolyAreaSperMvSeries (K : Type*) [CommSemiring K] (p : ℕ)
    (d : Fin 3 →₀ ℕ) : MvPowerSeries.coeff d (fibPolyAreaSperMvSeries K p) =
      (((fibPolyominoesOfLen p (d 0)).filter fun P ↦
        polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K) := rfl

/-- Trivariate formal power series $F_{p,i}(x; y, z)$ in `MvPowerSeries (Fin 3) K`. -/
noncomputable def fibPolyAreaSperLastColMvSeries (K : Type*) [CommSemiring K] (p i : ℕ) :
    MvPowerSeries (Fin 3) K := fun d ↦ (((fibPolyominoesLastCol p (d 0) i).filter fun P ↦
  polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K)

/-- Definitional unfolding of `fibPolyAreaSperLastColMvSeries`. -/
lemma fibPolyAreaSperLastColMvSeries_def (K : Type*) [CommSemiring K] (p i : ℕ) :
    fibPolyAreaSperLastColMvSeries K p i = fun d ↦ (((fibPolyominoesLastCol p (d 0) i).filter
      fun P ↦ polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K) := rfl

/-- Coefficient formula for `fibPolyAreaSperLastColMvSeries`. -/
@[simp] lemma coeff_fibPolyAreaSperLastColMvSeries (K : Type*) [CommSemiring K] (p i : ℕ)
    (d : Fin 3 →₀ ℕ) : MvPowerSeries.coeff d (fibPolyAreaSperLastColMvSeries K p i) =
      (((fibPolyominoesLastCol p (d 0) i).filter fun P ↦
        polyominoArea P = d 1 ∧ polyominoSper P = d 2).card : K) := rfl

/-- Iterated formal power series $F_p(x; y, z)$ in `(MvPolynomial (Fin 2) K)⟦X⟧`, where
`MvPolynomial.X 0` is $y$ and `MvPolynomial.X 1` is $z$. -/
noncomputable def fibPolyAreaSperSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) K) := PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesOfLen p n,
  MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P

/-- Definitional unfolding of `fibPolyAreaSperSeries`. -/
lemma fibPolyAreaSperSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyAreaSperSeries K p = PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesOfLen p n,
      MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P := rfl

/-- Coefficient formula for `fibPolyAreaSperSeries`. -/
@[simp] lemma coeff_fibPolyAreaSperSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (fibPolyAreaSperSeries K p) = ∑ P ∈ fibPolyominoesOfLen p n,
      MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P :=
  PowerSeries.coeff_mk n _

/-- Iterated formal power series $F_{p,i}(x; y, z)$ in `(MvPolynomial (Fin 2) K)⟦X⟧`. -/
noncomputable def fibPolyAreaSperLastColSeries (K : Type*) [CommSemiring K] (p i : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) K) := PowerSeries.mk fun n ↦
  ∑ P ∈ fibPolyominoesLastCol p n i,
    MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P

/-- Definitional unfolding of `fibPolyAreaSperLastColSeries`. -/
lemma fibPolyAreaSperLastColSeries_def (K : Type*) [CommSemiring K] (p i : ℕ) :
    fibPolyAreaSperLastColSeries K p i = PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesLastCol p n i,
      MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P := rfl

/-- Coefficient formula for `fibPolyAreaSperLastColSeries`. -/
@[simp] lemma coeff_fibPolyAreaSperLastColSeries (K : Type*) [CommSemiring K] (p i n : ℕ) :
    PowerSeries.coeff n (fibPolyAreaSperLastColSeries K p i) = ∑ P ∈ fibPolyominoesLastCol p n i,
      MvPolynomial.X 0 ^ polyominoArea P * MvPolynomial.X 1 ^ polyominoSper P :=
  PowerSeries.coeff_mk n _

/-- Canonical ring embedding `(MvPolynomial (Fin 2) K)⟦X⟧ →+* MvPowerSeries (Fin 3) K`. -/
noncomputable def areaSperSeriesToMvSeries (K : Type*) [CommSemiring K] :
    PowerSeries (MvPolynomial (Fin 2) K) →+* MvPowerSeries (Fin 3) K :=
  (MvPowerSeries.finSuccEquiv K 2).symm.toRingHom.comp
    (PowerSeries.map MvPolynomial.coeToMvPowerSeries.ringHom)

/-- Definitional unfolding of `areaSperSeriesToMvSeries`. -/
lemma areaSperSeriesToMvSeries_def (K : Type*) [CommSemiring K] :
    areaSperSeriesToMvSeries K = (MvPowerSeries.finSuccEquiv K 2).symm.toRingHom.comp
      (PowerSeries.map MvPolynomial.coeToMvPowerSeries.ringHom) := rfl

private lemma areaSperSeriesToMvSeries_C_eq {K : Type*} [CommSemiring K]
    (a : MvPolynomial (Fin 2) K) (b : MvPowerSeries (Fin 3) K)
    (h : PowerSeries.C (a : MvPowerSeries (Fin 2) K) = MvPowerSeries.finSuccEquiv K 2 b) :
    areaSperSeriesToMvSeries K (PowerSeries.C a) = b := by
  change (MvPowerSeries.finSuccEquiv K 2).symm (PowerSeries.map
    MvPolynomial.coeToMvPowerSeries.ringHom (PowerSeries.C a)) = b
  rw [PowerSeries.map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply, h]
  exact (MvPowerSeries.finSuccEquiv K 2).symm_apply_eq.mpr rfl

@[simp] lemma areaSperSeriesToMvSeries_X (K : Type*) [CommSemiring K] :
    areaSperSeriesToMvSeries K PowerSeries.X = MvPowerSeries.X 0 := by
  change (MvPowerSeries.finSuccEquiv K 2).symm (PowerSeries.map
    MvPolynomial.coeToMvPowerSeries.ringHom PowerSeries.X) = MvPowerSeries.X 0
  rw [PowerSeries.map_X]
  exact (MvPowerSeries.finSuccEquiv K 2).symm_apply_eq.mpr MvPowerSeries.finSuccEquiv_X_zero.symm

@[simp] lemma areaSperSeriesToMvSeries_C_X_zero (K : Type*) [CommSemiring K] :
    areaSperSeriesToMvSeries K (PowerSeries.C (MvPolynomial.X 0)) = MvPowerSeries.X 1 :=
  areaSperSeriesToMvSeries_C_eq _ _
    (by rw [MvPolynomial.coe_X]; exact (MvPowerSeries.finSuccEquiv_X_succ 0).symm)

@[simp] lemma areaSperSeriesToMvSeries_C_X_one (K : Type*) [CommSemiring K] :
    areaSperSeriesToMvSeries K (PowerSeries.C (MvPolynomial.X 1)) = MvPowerSeries.X 2 :=
  areaSperSeriesToMvSeries_C_eq _ _
    (by rw [MvPolynomial.coe_X]; exact (MvPowerSeries.finSuccEquiv_X_succ 1).symm)

@[simp] lemma areaSperSeriesToMvSeries_C_C (K : Type*) [CommSemiring K] (r : K) :
    areaSperSeriesToMvSeries K (PowerSeries.C (MvPolynomial.C r)) = MvPowerSeries.C r :=
  areaSperSeriesToMvSeries_C_eq _ _
    (by rw [MvPolynomial.coe_C]; exact (MvPowerSeries.finSuccEquiv_C r).symm)

private lemma coeff_areaSperSeriesToMvSeries (K : Type*) [CommSemiring K]
    (f : PowerSeries (MvPolynomial (Fin 2) K)) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (areaSperSeriesToMvSeries K f) =
      (PowerSeries.coeff (d 0) f).coeff (Finsupp.tail d) := by
  have h1 := MvPowerSeries.coeff_coeff_finSuccEquiv ((MvPowerSeries.finSuccEquiv K 2).symm
    (PowerSeries.map MvPolynomial.coeToMvPowerSeries.ringHom f)) (k := d 0) (x := Finsupp.tail d)
  rw [AlgEquiv.apply_symm_apply, Finsupp.cons_tail, PowerSeries.coeff_map,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe] at h1
  exact h1.symm

private lemma mvPolynomial_coeff_X_pow_mul_X_pow {K : Type*} [CommSemiring K]
    (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K).coeff e =
      if a = e 0 ∧ b = e 1 then 1 else 0 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single 0 a + Finsupp.single 1 b = e ↔ a = e 0 ∧ b = e 1 := by
    rw [Finsupp.ext_iff]
    refine ⟨fun h ↦ ⟨by simpa [Finsupp.add_apply] using h 0,
      by simpa [Finsupp.add_apply] using h 1⟩, ?_⟩
    rintro ⟨rfl, rfl⟩ k; fin_cases k <;> simp
  simp only [heq]

private lemma coeff_sum_X_pow_mul_X_pow {K : Type*} [CommSemiring K]
    (S : Finset (Finset (ℤ × ℤ))) (f g : Finset (ℤ × ℤ) → ℕ) (e : Fin 2 →₀ ℕ) :
    (∑ P ∈ S, (MvPolynomial.X 0 ^ f P * MvPolynomial.X 1 ^ g P :
      MvPolynomial (Fin 2) K)).coeff e = ((S.filter fun P ↦ f P = e 0 ∧ g P = e 1).card : K) := by
  rw [MvPolynomial.coeff_sum]; simp [mvPolynomial_coeff_X_pow_mul_X_pow, Finset.sum_boole]

private lemma finsupp_tail_eq_single_add (d : Fin 3 →₀ ℕ) :
    Finsupp.tail d = Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2) := by
  ext k; fin_cases k <;> simp [Finsupp.tail_apply]

/-- Coefficient bridge between `fibPolyAreaSperSeries` and `fibPolyAreaSperMvSeries` via
`Finsupp.tail d`. -/
theorem coeff_coeff_fibPolyAreaSperSeries_tail (K : Type*) [CommSemiring K] (p : ℕ)
    (d : Fin 3 →₀ ℕ) : (PowerSeries.coeff (d 0) (fibPolyAreaSperSeries K p)).coeff
      (Finsupp.tail d) = MvPowerSeries.coeff d (fibPolyAreaSperMvSeries K p) := by
  rw [coeff_fibPolyAreaSperSeries, coeff_sum_X_pow_mul_X_pow, coeff_fibPolyAreaSperMvSeries]; rfl

/-- Coefficient bridge between `fibPolyAreaSperSeries` and `fibPolyAreaSperMvSeries`. -/
theorem coeff_coeff_fibPolyAreaSperSeries (K : Type*) [CommSemiring K] (p : ℕ) (d : Fin 3 →₀ ℕ) :
    (PowerSeries.coeff (d 0) (fibPolyAreaSperSeries K p)).coeff
      (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) =
      MvPowerSeries.coeff d (fibPolyAreaSperMvSeries K p) := by
  rw [← finsupp_tail_eq_single_add d]; exact coeff_coeff_fibPolyAreaSperSeries_tail K p d

/-- Coefficient bridge between `fibPolyAreaSperLastColSeries` and
`fibPolyAreaSperLastColMvSeries` via `Finsupp.tail d`. -/
theorem coeff_coeff_fibPolyAreaSperLastColSeries_tail (K : Type*) [CommSemiring K] (p i : ℕ)
    (d : Fin 3 →₀ ℕ) : (PowerSeries.coeff (d 0) (fibPolyAreaSperLastColSeries K p i)).coeff
      (Finsupp.tail d) = MvPowerSeries.coeff d (fibPolyAreaSperLastColMvSeries K p i) := by
  rw [coeff_fibPolyAreaSperLastColSeries, coeff_sum_X_pow_mul_X_pow,
    coeff_fibPolyAreaSperLastColMvSeries]; rfl

/-- Coefficient bridge between `fibPolyAreaSperLastColSeries` and
`fibPolyAreaSperLastColMvSeries`. -/
theorem coeff_coeff_fibPolyAreaSperLastColSeries (K : Type*) [CommSemiring K] (p i : ℕ)
    (d : Fin 3 →₀ ℕ) : (PowerSeries.coeff (d 0) (fibPolyAreaSperLastColSeries K p i)).coeff
      (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) =
      MvPowerSeries.coeff d (fibPolyAreaSperLastColMvSeries K p i) := by
  rw [← finsupp_tail_eq_single_add d]; exact coeff_coeff_fibPolyAreaSperLastColSeries_tail K p i d

/-- `areaSperSeriesToMvSeries` maps `fibPolyAreaSperSeries K p` to
`fibPolyAreaSperMvSeries K p`. -/
@[simp] theorem areaSperSeriesToMvSeries_fibPolyAreaSperSeries (K : Type*) [CommSemiring K]
    (p : ℕ) : areaSperSeriesToMvSeries K (fibPolyAreaSperSeries K p) =
      fibPolyAreaSperMvSeries K p := by
  ext d; rw [coeff_areaSperSeriesToMvSeries, coeff_coeff_fibPolyAreaSperSeries_tail]

/-- `areaSperSeriesToMvSeries` maps `fibPolyAreaSperLastColSeries K p i` to
`fibPolyAreaSperLastColMvSeries K p i`. -/
@[simp] theorem areaSperSeriesToMvSeries_fibPolyAreaSperLastColSeries (K : Type*) [CommSemiring K]
    (p i : ℕ) : areaSperSeriesToMvSeries K (fibPolyAreaSperLastColSeries K p i) =
      fibPolyAreaSperLastColMvSeries K p i := by
  ext d; rw [coeff_areaSperSeriesToMvSeries, coeff_coeff_fibPolyAreaSperLastColSeries_tail]

end GeneratingFunctions

section SystemOfEquations

/-- Decomposition of $F_p$ by last-column height (`1 ≤ p`) in `(MvPolynomial (Fin 2) K)⟦X⟧`. -/
theorem fibPolyAreaSperSeries_eq_one_add_sum (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperSeries K p = 1 + ∑ i ∈ Finset.Icc 1 p, fibPolyAreaSperLastColSeries K p i := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_sum, coeff_fibPolyAreaSperSeries]; simp only [coeff_fibPolyAreaSperLastColSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [fibPolyominoesOfLen_zero, fibPolyominoesLastCol_zero]
  · rw [PowerSeries.coeff_one, ite_eq_right hn0, zero_add,
      fibPolyominoesOfLen_eq_biUnion_lastCol hp (Nat.pos_of_ne_zero hn0), Finset.sum_biUnion]
    exact fun i hi j hj hij ↦ pairwiseDisjoint_fibPolyominoesLastCol p n hi hj hij

/-- Case 1 recurrence (`1 ≤ i ≤ p - 1`) in `(MvPolynomial (Fin 2) K)⟦X⟧`:
$F_{p,i}(x; y, z) = x y^i z F_{p,i+1}(x; y, z)$. -/
theorem fibPolyAreaSperLastColSeries_case1 (K : Type*) [CommSemiring K] {p i : ℕ}
    (hp : 1 ≤ p) (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    fibPolyAreaSperLastColSeries K p i = PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ i *
      PowerSeries.C (MvPolynomial.X 1) * fibPolyAreaSperLastColSeries K p (i + 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  have hfact : PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ i *
      PowerSeries.C (MvPolynomial.X 1) * fibPolyAreaSperLastColSeries K p (i + 1) =
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0 ^ i * MvPolynomial.X 1) *
        fibPolyAreaSperLastColSeries K p (i + 1) := by simp only [map_mul, map_pow, mul_assoc]
  rw [hfact]; match n with
  | 0 => simp [fibPolyominoesLastCol_zero]
  | 1 =>
    have h0 : PowerSeries.coeff 0 (fibPolyAreaSperLastColSeries K p (i + 1)) = 0 := by
      simp [fibPolyominoesLastCol_zero]
    rw [coeff_fibPolyAreaSperLastColSeries, fibPolyominoesLastCol_one_of_ne (by omega),
      Finset.sum_empty, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      h0, mul_zero]
  | m + 2 =>
    rw [coeff_fibPolyAreaSperLastColSeries, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, coeff_fibPolyAreaSperLastColSeries, Finset.mul_sum,
      ← Finset.sum_coe_sort (fibPolyominoesLastCol p (m + 2) i),
      ← Finset.sum_coe_sort (fibPolyominoesLastCol p (m + 1) (i + 1))]
    refine (Fintype.sum_equiv (fibPolyLastColCase1Equiv hp (by omega) hi1 hip).symm _ _
      fun Q ↦ ?_).symm
    have hp1 := fibPolyLastColCase1_params hp (by omega) hi1 hip Q
    dsimp only at hp1 ⊢; rw [hp1.1, hp1.2.1, pow_add, pow_add, pow_one]; ring

/-- Case 2 recurrence (`1 ≤ p`) in `(MvPolynomial (Fin 2) K)⟦X⟧`:
$F_{p,p}(x; y, z) = x y^p z^{p+1} + x y^p \sum_{j=1}^p z^{p+1-j} F_{p,j}(x; y, z)$. -/
theorem fibPolyAreaSperLastColSeries_case2 (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperLastColSeries K p p = PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p *
        PowerSeries.C (MvPolynomial.X 1) ^ (p + 1) +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p * ∑ j ∈ Finset.Icc 1 p,
        PowerSeries.C (MvPolynomial.X 1) ^ (p + 1 - j) * fibPolyAreaSperLastColSeries K p j := by
  refine PowerSeries.ext fun n ↦ ?_
  have hfact : PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p *
        PowerSeries.C (MvPolynomial.X 1) ^ (p + 1) + PowerSeries.X *
        PowerSeries.C (MvPolynomial.X 0) ^ p * ∑ j ∈ Finset.Icc 1 p,
        PowerSeries.C (MvPolynomial.X 1) ^ (p + 1 - j) * fibPolyAreaSperLastColSeries K p j =
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ (p + 1)) +
        PowerSeries.X * PowerSeries.C (MvPolynomial.X 0 ^ p) * ∑ j ∈ Finset.Icc 1 p,
          PowerSeries.C (MvPolynomial.X 1 ^ (p + 1 - j)) *
            fibPolyAreaSperLastColSeries K p j := by simp only [map_mul, map_pow, mul_assoc]
  rw [hfact]; match n with
  | 0 => simp [fibPolyominoesLastCol_zero]
  | 1 =>
    have h0 : ∀ j, PowerSeries.constantCoeff (fibPolyAreaSperLastColSeries K p j) = 0 := fun j ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fibPolyAreaSperLastColSeries,
        fibPolyominoesLastCol_zero, Finset.sum_empty]
    rw [coeff_fibPolyAreaSperLastColSeries, fibPolyominoesLastCol_one_self, Finset.sum_singleton,
      polyominoArea_bargraphCells_singleton, polyominoSper_bargraphCells_singleton hp, map_add,
      PowerSeries.coeff_succ_X_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]; simp [h0]
  | m + 2 =>
    rw [coeff_fibPolyAreaSperLastColSeries, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_add, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, coeff_fibPolyAreaSperLastColSeries, Finset.mul_sum]
    rw [← Finset.sum_coe_sort (fibPolyominoesLastCol p (m + 2) p),
      ← Finset.sum_coe_sort (Finset.Icc 1 p), show (∑ j : Finset.Icc 1 p, ∑ Q ∈
        fibPolyominoesLastCol p (m + 1) j.1, (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ p *
        (MvPolynomial.X 1 ^ (p + 1 - j.1) * (MvPolynomial.X 0 ^ polyominoArea Q *
          MvPolynomial.X 1 ^ polyominoSper Q))) = ∑ jq : (j : Finset.Icc 1 p) ×
        fibPolyominoesLastCol p (m + 1) j.1, MvPolynomial.X 0 ^ p * (MvPolynomial.X 1 ^
        (p + 1 - jq.1.1) * (MvPolynomial.X 0 ^ polyominoArea jq.2.1 * MvPolynomial.X 1 ^
        polyominoSper jq.2.1)) by
      rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_coe_sort _ _).symm]
    refine (Fintype.sum_equiv (fibPolyLastColCase2Equiv hp (by omega)).symm _ _ fun jq ↦ ?_).symm
    rcases jq with ⟨j, Q⟩; have hp2 := fibPolyLastColCase2_params hp (by omega) j Q
    dsimp only at hp2 ⊢; rw [hp2.1, hp2.2.1, pow_add, pow_add]; ring

private lemma two_dvd_sub_mul_add {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    2 ∣ (p - j) * (p - 1 + j) := by
  rcases (by omega : (p - j) % 2 = 0 ∨ (p - 1 + j) % 2 = 0) with h | h
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _

/-- Arithmetic bridge: `p + (p - j) * (p - 1 + j) / 2 = fibPartVal p j` for `1 ≤ j ≤ p`. -/
theorem add_half_mul_eq_fibPartVal {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    p + (p - j) * (p - 1 + j) / 2 = fibPartVal p j := by
  have h2a := Nat.mul_div_cancel' (two_dvd_sub_mul_add hj1 hjp); have h2b := two_mul_fibPartVal hjp
  have hz : (2 : ℤ) * p + ((p - j : ℕ) : ℤ) * ((p - 1 + j : ℕ) : ℤ) =
      ((p + j : ℕ) : ℤ) * ((p - j + 1 : ℕ) : ℤ) := by
    rw [show ((p - j : ℕ) : ℤ) = (p : ℤ) - j by omega, show ((p - 1 + j : ℕ) : ℤ) =
      (p : ℤ) - 1 + j by omega, show ((p - j + 1 : ℕ) : ℤ) = (p : ℤ) - j + 1 by omega]
    push_cast; ring
  have hnat : 2 * p + (p - j) * (p - 1 + j) = (p + j) * (p - j + 1) := by exact_mod_cast hz
  omega

private lemma iter_exponent_step {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    i + (p - (i + 1)) * (p - 1 + (i + 1)) / 2 = (p - i) * (p - 1 + i) / 2 := by
  have h1 := Nat.mul_div_cancel' (two_dvd_sub_mul_add (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ p))
  have h2 := Nat.mul_div_cancel' (two_dvd_sub_mul_add hi1 (by omega : i ≤ p))
  have hz : (2 : ℤ) * i + ((p - (i + 1) : ℕ) : ℤ) * ((p - 1 + (i + 1) : ℕ) : ℤ) =
      ((p - i : ℕ) : ℤ) * ((p - 1 + i : ℕ) : ℤ) := by
    rw [show ((p - (i + 1) : ℕ) : ℤ) = (p : ℤ) - (i + 1) by omega,
      show ((p - 1 + (i + 1) : ℕ) : ℤ) = (p : ℤ) - 1 + (i + 1) by omega,
      show ((p - i : ℕ) : ℤ) = (p : ℤ) - i by omega,
      show ((p - 1 + i : ℕ) : ℤ) = (p : ℤ) - 1 + i by omega]; ring
  have hnat : 2 * i + (p - (i + 1)) * (p - 1 + (i + 1)) = (p - i) * (p - 1 + i) := by
    exact_mod_cast hz
  omega

/-- Iterated Case 1 relation (`1 ≤ i ≤ p`) in `(MvPolynomial (Fin 2) K)⟦X⟧`:
$F_{p,i}(x; y, z) = x^{p-i} y^{(p-i)(p-1+i)/2} z^{p-i} F_{p,p}(x; y, z)$. -/
theorem fibPolyAreaSperLastColSeries_iterated (K : Type*) [CommSemiring K] {p i : ℕ}
    (hp : 1 ≤ p) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    fibPolyAreaSperLastColSeries K p i =
      PowerSeries.X ^ (p - i) * PowerSeries.C (MvPolynomial.X 0) ^ ((p - i) * (p - 1 + i) / 2) *
        PowerSeries.C (MvPolynomial.X 1) ^ (p - i) * fibPolyAreaSperLastColSeries K p p := by
  have haux : ∀ d, d ≤ p - 1 → fibPolyAreaSperLastColSeries K p (p - d) =
      PowerSeries.X ^ d * PowerSeries.C (MvPolynomial.X 0) ^ (d * (2 * p - d - 1) / 2) *
        PowerSeries.C (MvPolynomial.X 1) ^ d * fibPolyAreaSperLastColSeries K p p := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
      have hi1' : 1 ≤ p - (d + 1) := by omega
      have hip' : p - (d + 1) ≤ p - 1 := by omega
      have hstep := fibPolyAreaSperLastColSeries_case1 K hp hi1' hip'
      rw [show p - (d + 1) + 1 = p - d by omega, ih (by omega)] at hstep
      have hexp := iter_exponent_step hi1' hip'
      rw [show p - (p - (d + 1)) = d + 1 by omega, show p - (p - (d + 1) + 1) = d by omega,
        show p - 1 + (p - (d + 1) + 1) = 2 * p - d - 1 by omega,
        show p - 1 + (p - (d + 1)) = 2 * p - (d + 1) - 1 by omega] at hexp
      rw [hstep, ← hexp, pow_succ', pow_add, pow_succ']; ring
  have hres := haux (p - i) (by omega)
  rwa [show p - (p - i) = i by omega, show 2 * p - (p - i) - 1 = p - 1 + i by omega] at hres

/-- Decomposition of $F_p$ by last-column height (`1 ≤ p`) in `MvPowerSeries (Fin 3) K`. -/
theorem fibPolyAreaSperMvSeries_eq_one_add_sum (K : Type*) [CommSemiring K] {p : ℕ}
    (hp : 1 ≤ p) : fibPolyAreaSperMvSeries K p =
      1 + ∑ i ∈ Finset.Icc 1 p, fibPolyAreaSperLastColMvSeries K p i := by
  have h := congrArg (areaSperSeriesToMvSeries K) (fibPolyAreaSperSeries_eq_one_add_sum K hp)
  simpa only [map_add, map_one, map_sum, areaSperSeriesToMvSeries_fibPolyAreaSperSeries,
    areaSperSeriesToMvSeries_fibPolyAreaSperLastColSeries] using h

/-- Case 1 recurrence (`1 ≤ i ≤ p - 1`) in `MvPowerSeries (Fin 3) K`. -/
theorem fibPolyAreaSperLastColMvSeries_case1 (K : Type*) [CommSemiring K] {p i : ℕ}
    (hp : 1 ≤ p) (hi1 : 1 ≤ i) (hip : i ≤ p - 1) : fibPolyAreaSperLastColMvSeries K p i =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ i * MvPowerSeries.X 2 *
        fibPolyAreaSperLastColMvSeries K p (i + 1) := by
  have h := congrArg (areaSperSeriesToMvSeries K) (fibPolyAreaSperLastColSeries_case1 K hp hi1 hip)
  simpa only [map_mul, map_pow, areaSperSeriesToMvSeries_fibPolyAreaSperLastColSeries,
    areaSperSeriesToMvSeries_X, areaSperSeriesToMvSeries_C_X_zero,
    areaSperSeriesToMvSeries_C_X_one] using h

/-- Case 2 recurrence (`1 ≤ p`) in `MvPowerSeries (Fin 3) K`. -/
theorem fibPolyAreaSperLastColMvSeries_case2 (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperLastColMvSeries K p p = MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ p *
        MvPowerSeries.X 2 ^ (p + 1) + MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ p *
        ∑ j ∈ Finset.Icc 1 p, MvPowerSeries.X 2 ^ (p + 1 - j) *
          fibPolyAreaSperLastColMvSeries K p j := by
  have h := congrArg (areaSperSeriesToMvSeries K) (fibPolyAreaSperLastColSeries_case2 K hp)
  simpa only [map_add, map_mul, map_pow, map_sum,
    areaSperSeriesToMvSeries_fibPolyAreaSperLastColSeries, areaSperSeriesToMvSeries_X,
    areaSperSeriesToMvSeries_C_X_zero, areaSperSeriesToMvSeries_C_X_one] using h

/-- Iterated Case 1 relation (`1 ≤ i ≤ p`) in `MvPowerSeries (Fin 3) K`. -/
theorem fibPolyAreaSperLastColMvSeries_iterated (K : Type*) [CommSemiring K] {p i : ℕ}
    (hp : 1 ≤ p) (hi1 : 1 ≤ i) (hip : i ≤ p) : fibPolyAreaSperLastColMvSeries K p i =
      MvPowerSeries.X 0 ^ (p - i) * MvPowerSeries.X 1 ^ ((p - i) * (p - 1 + i) / 2) *
        MvPowerSeries.X 2 ^ (p - i) * fibPolyAreaSperLastColMvSeries K p p := by
  have h := congrArg (areaSperSeriesToMvSeries K)
    (fibPolyAreaSperLastColSeries_iterated K hp hi1 hip)
  simpa only [map_mul, map_pow, areaSperSeriesToMvSeries_fibPolyAreaSperLastColSeries,
    areaSperSeriesToMvSeries_X, areaSperSeriesToMvSeries_C_X_zero,
    areaSperSeriesToMvSeries_C_X_one] using h

end SystemOfEquations

section RationalGeneratingFunction

private lemma sum_Icc_top_split {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 1 ≤ p) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 p, f j = (∑ j ∈ Finset.Icc 1 (p - 1), f j) + f p := by
  conv_lhs => rw [← Nat.sub_add_cancel hp]
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_add_cancel hp]

private lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 1 ≤ p) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 p, f j = f 1 + ∑ j ∈ Finset.Icc 2 p, f j := by
  have h : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]

private lemma sum_Icc_reflect {M : Type*} [AddCommMonoid M] {a b p : ℕ} (hb : b ≤ p)
    (f : ℕ → M) :
    ∑ i ∈ Finset.Icc a b, f (p - i + 1) = ∑ j ∈ Finset.Icc (p + 1 - b) (p + 1 - a), f j := by
  refine Finset.sum_nbij' (fun i ↦ p - i + 1) (fun j ↦ p + 1 - j)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  all_goals (simp only [Finset.mem_Icc] at *; omega)

/-- Numerator of $F_p(x; y, z) - 1$ in `(MvPolynomial (Fin 2) K)⟦X⟧`. -/
noncomputable def areaSperNumSeries (K : Type*) [CommRing K] (p : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) K) := ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ (p - i + 1) *
  PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p i *
    PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - i + 1)

/-- Definitional unfolding of `areaSperNumSeries`. -/
lemma areaSperNumSeries_def (K : Type*) [CommRing K] (p : ℕ) :
    areaSperNumSeries K p = ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ (p - i + 1) *
      PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p i *
        PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - i + 1) := rfl

/-- Denominator of $F_p(x; y, z)$ in `(MvPolynomial (Fin 2) K)⟦X⟧`. -/
noncomputable def areaSperDenSeries (K : Type*) [CommRing K] (p : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) K) :=
  1 - PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p * PowerSeries.C (MvPolynomial.X 1) -
    ∑ i ∈ Finset.Icc 1 (p - 1), PowerSeries.X ^ (p - i + 1) *
      PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p i *
        PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - 2 * i + 1)

/-- Definitional unfolding of `areaSperDenSeries`. -/
lemma areaSperDenSeries_def (K : Type*) [CommRing K] (p : ℕ) :
    areaSperDenSeries K p =
      1 - PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p * PowerSeries.C (MvPolynomial.X 1) -
        ∑ i ∈ Finset.Icc 1 (p - 1), PowerSeries.X ^ (p - i + 1) *
          PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p i *
            PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - 2 * i + 1) := rfl

/-- Numerator of $F_p(x; y, z) - 1$ in `MvPowerSeries (Fin 3) K`. -/
noncomputable def areaSperMvNum (K : Type*) [CommRing K] (p : ℕ) : MvPowerSeries (Fin 3) K :=
  ∑ i ∈ Finset.Icc 1 p, MvPowerSeries.X 0 ^ (p - i + 1) * MvPowerSeries.X 1 ^ fibPartVal p i *
    MvPowerSeries.X 2 ^ (2 * p - i + 1)

/-- Definitional unfolding of `areaSperMvNum`. -/
lemma areaSperMvNum_def (K : Type*) [CommRing K] (p : ℕ) :
    areaSperMvNum K p = ∑ i ∈ Finset.Icc 1 p, MvPowerSeries.X 0 ^ (p - i + 1) *
      MvPowerSeries.X 1 ^ fibPartVal p i * MvPowerSeries.X 2 ^ (2 * p - i + 1) := rfl

/-- Denominator of $F_p(x; y, z)$ in `MvPowerSeries (Fin 3) K`. -/
noncomputable def areaSperMvDen (K : Type*) [CommRing K] (p : ℕ) : MvPowerSeries (Fin 3) K :=
  1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ p * MvPowerSeries.X 2 -
    ∑ i ∈ Finset.Icc 1 (p - 1), MvPowerSeries.X 0 ^ (p - i + 1) *
      MvPowerSeries.X 1 ^ fibPartVal p i * MvPowerSeries.X 2 ^ (2 * p - 2 * i + 1)

/-- Definitional unfolding of `areaSperMvDen`. -/
lemma areaSperMvDen_def (K : Type*) [CommRing K] (p : ℕ) :
    areaSperMvDen K p = 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ p * MvPowerSeries.X 2 -
      ∑ i ∈ Finset.Icc 1 (p - 1), MvPowerSeries.X 0 ^ (p - i + 1) *
        MvPowerSeries.X 1 ^ fibPartVal p i * MvPowerSeries.X 2 ^ (2 * p - 2 * i + 1) := rfl

@[simp] lemma areaSperSeriesToMvSeries_num (K : Type*) [CommRing K] (p : ℕ) :
    areaSperSeriesToMvSeries K (areaSperNumSeries K p) = areaSperMvNum K p := by
  simp [areaSperNumSeries_def, areaSperMvNum_def]

@[simp] lemma areaSperSeriesToMvSeries_den (K : Type*) [CommRing K] (p : ℕ) :
    areaSperSeriesToMvSeries K (areaSperDenSeries K p) = areaSperMvDen K p := by
  simp [areaSperDenSeries_def, areaSperMvDen_def]

/-- Constant-term evaluation of `areaSperMvDen K p`: `constantCoeff (areaSperMvDen K p) = 1`. -/
theorem constantCoeff_areaSperMvDen (K : Type*) [CommRing K] (p : ℕ) :
    MvPowerSeries.constantCoeff (areaSperMvDen K p) = 1 := by
  rw [areaSperMvDen_def, map_sub, map_sub, map_one, map_mul, map_mul, MvPowerSeries.constantCoeff_X,
    zero_mul, zero_mul, sub_zero, map_sum, Finset.sum_eq_zero (fun i _ ↦ by
      rw [map_mul, map_mul, map_pow, MvPowerSeries.constantCoeff_X,
        zero_pow (Nat.succ_ne_zero _), zero_mul, zero_mul]), sub_zero]

/-- Non-vanishing constant-term guard for `areaSperMvDen K p`. -/
theorem areaSperMvDen_constantCoeff_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (p : ℕ) :
    MvPowerSeries.constantCoeff (areaSperMvDen K p) ≠ 0 := by
  rw [constantCoeff_areaSperMvDen]; exact one_ne_zero

private lemma fibPolyAreaSperLastColSeries_last_mul_den (K : Type*) [CommRing K] {p : ℕ}
    (hp : 1 ≤ p) : fibPolyAreaSperLastColSeries K p p * areaSperDenSeries K p =
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p *
        PowerSeries.C (MvPolynomial.X 1) ^ (p + 1) := by
  have htop := sum_Icc_top_split hp fun j ↦
    PowerSeries.C (MvPolynomial.X 1) ^ (p + 1 - j) * fibPolyAreaSperLastColSeries K p j
  rw [show p + 1 - p = 1 by omega, pow_one] at htop
  have hc2 := fibPolyAreaSperLastColSeries_case2 K hp; rw [htop] at hc2
  have hiter : (PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) ^ p *
        ∑ j ∈ Finset.Icc 1 (p - 1), PowerSeries.C (MvPolynomial.X 1) ^ (p + 1 - j) *
          fibPolyAreaSperLastColSeries K p j) = (∑ j ∈ Finset.Icc 1 (p - 1),
        PowerSeries.X ^ (p - j + 1) * PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p j *
        PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - 2 * j + 1)) *
        fibPolyAreaSperLastColSeries K p p := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_icc := Finset.mem_Icc.mp hj
    rw [fibPolyAreaSperLastColSeries_iterated K hp hj_icc.1 (by omega),
      ← show 1 + (p - j) = p - j + 1 by omega,
      ← add_half_mul_eq_fibPartVal hj_icc.1 (by omega : j ≤ p),
      ← show (p + 1 - j) + (p - j) = 2 * p - 2 * j + 1 by omega,
      pow_add, pow_add, pow_add, pow_one]; ring
  rw [mul_add, hiter] at hc2; rw [areaSperDenSeries_def, mul_sub, mul_sub, mul_one]
  conv_lhs => arg 1; arg 1; rw [hc2]
  ring

/-- Cross-multiplied rational identity for $F_p(x; y, z)$ in `(MvPolynomial (Fin 2) K)⟦X⟧`
over any commutative ring (`1 ≤ p`). -/
theorem fibPolyAreaSperSeries_mul_den (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperSeries K p * areaSperDenSeries K p =
      areaSperDenSeries K p + areaSperNumSeries K p := by
  have hsum : (∑ i ∈ Finset.Icc 1 p, fibPolyAreaSperLastColSeries K p i) * areaSperDenSeries K p =
      areaSperNumSeries K p := by
    have h1 : (∑ i ∈ Finset.Icc 1 p, fibPolyAreaSperLastColSeries K p i) =
        (∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ (p - i) *
          PowerSeries.C (MvPolynomial.X 0) ^ ((p - i) * (p - 1 + i) / 2) *
          PowerSeries.C (MvPolynomial.X 1) ^ (p - i)) * fibPolyAreaSperLastColSeries K p p := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦
        fibPolyAreaSperLastColSeries_iterated K hp (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    rw [h1, mul_assoc, fibPolyAreaSperLastColSeries_last_mul_den K hp, Finset.sum_mul,
      areaSperNumSeries_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_icc := Finset.mem_Icc.mp hi
    rw [← add_half_mul_eq_fibPartVal hi_icc.1 hi_icc.2,
      ← show (p - i) + (p + 1) = 2 * p - i + 1 by omega, pow_add, pow_add, pow_add, pow_one]; ring
  rw [fibPolyAreaSperSeries_eq_one_add_sum K hp, add_mul, one_mul, hsum]

/-- Cross-multiplied rational identity for $F_p(x; y, z)$ in `MvPowerSeries (Fin 3) K`
over any commutative ring (`1 ≤ p`). -/
theorem fibPolyAreaSperMvSeries_mul_den (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperMvSeries K p * areaSperMvDen K p =
      areaSperMvDen K p + areaSperMvNum K p := by
  have h := congrArg (areaSperSeriesToMvSeries K) (fibPolyAreaSperSeries_mul_den K hp)
  simpa only [map_mul, map_add, areaSperSeriesToMvSeries_fibPolyAreaSperSeries,
    areaSperSeriesToMvSeries_den, areaSperSeriesToMvSeries_num] using h

/-- Rational generating function for $p$-Fibonacci polyominoes with respect to length, area, and
semi-perimeter (`1 ≤ p`, over any field `K`). -/
theorem fibPolyAreaSperMvSeries_eq_rat (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyAreaSperMvSeries K p = 1 + areaSperMvNum K p * (areaSperMvDen K p)⁻¹ := by
  have hne := areaSperMvDen_constantCoeff_ne_zero K p
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hne).mpr (fibPolyAreaSperMvSeries_mul_den K hp),
    add_mul, MvPowerSeries.mul_inv_cancel _ hne]

private lemma mvSeries_eq_of_mul_den {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    {num den : MvPowerSeries (Fin 3) K} (hden : areaSperMvDen K p = den)
    (hsum : areaSperMvDen K p + areaSperMvNum K p = num) :
    fibPolyAreaSperMvSeries K p = num * den⁻¹ := by
  refine (MvPowerSeries.eq_mul_inv_iff_mul_eq (by
    rw [← hden]; exact areaSperMvDen_constantCoeff_ne_zero K p)).mpr ?_
  rw [← hden, ← hsum]; exact fibPolyAreaSperMvSeries_mul_den K hp

private lemma fibPartVal_vals :
    (fibPartVal 2 1 = 3 ∧ fibPartVal 2 2 = 2) ∧
    (fibPartVal 3 1 = 6 ∧ fibPartVal 3 2 = 5 ∧ fibPartVal 3 3 = 3) ∧
    (fibPartVal 4 1 = 10 ∧ fibPartVal 4 2 = 9 ∧ fibPartVal 4 3 = 7 ∧ fibPartVal 4 4 = 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp [fibPartVal_def]

/-- Explicit rational expression for $F_2(x; y, z)$ over any field. -/
theorem fibPolyAreaSperMvSeries_two_eq (K : Type*) [Field K] :
    fibPolyAreaSperMvSeries K 2 =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 ^ 3 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 ^ 3 +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 ^ 4) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 ^ 3)⁻¹ := by
  have hden : areaSperMvDen K 2 = 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 *
      MvPowerSeries.X 2 - MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 ^ 3 :=
    by rw [areaSperMvDen_def, show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton,
      fibPartVal_vals.1.1]
  refine mvSeries_eq_of_mul_den (by omega) hden ?_
  rw [hden, areaSperMvNum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    fibPartVal_vals.1.1, fibPartVal_vals.1.2]; norm_num; ring

/-- Explicit rational expression for $F_3(x; y, z)$ over any field. -/
theorem fibPolyAreaSperMvSeries_three_eq (K : Type*) [Field K] :
    fibPolyAreaSperMvSeries K 3 =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 5 * MvPowerSeries.X 2 ^ 3 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 ^ 4 +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 5 * MvPowerSeries.X 2 ^ 5 -
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 6 * MvPowerSeries.X 2 ^ 5 +
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 6 * MvPowerSeries.X 2 ^ 6) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 5 * MvPowerSeries.X 2 ^ 3 -
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 6 * MvPowerSeries.X 2 ^ 5)⁻¹ := by
  have hden : areaSperMvDen K 3 = 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 3 *
      MvPowerSeries.X 2 - MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 5 * MvPowerSeries.X 2 ^ 3 -
      MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 6 * MvPowerSeries.X 2 ^ 5 := by
    rw [areaSperMvDen_def, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
      Finset.sum_pair (by decide), fibPartVal_vals.2.1.1, fibPartVal_vals.2.1.2.1]; norm_num; ring
  refine mvSeries_eq_of_mul_den (by omega) hden ?_
  rw [hden, areaSperMvNum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), fibPartVal_vals.2.1.1,
    fibPartVal_vals.2.1.2.1, fibPartVal_vals.2.1.2.2]; norm_num; ring

/-- Explicit rational expression for $F_4(x; y, z)$ over any field. -/
theorem fibPolyAreaSperMvSeries_four_eq (K : Type*) [Field K] :
    fibPolyAreaSperMvSeries K 4 =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 4 * MvPowerSeries.X 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 7 * MvPowerSeries.X 2 ^ 3 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 4 * MvPowerSeries.X 2 ^ 5 -
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 9 * MvPowerSeries.X 2 ^ 5 +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 7 * MvPowerSeries.X 2 ^ 6 +
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 9 * MvPowerSeries.X 2 ^ 7 -
        MvPowerSeries.X 0 ^ 4 * MvPowerSeries.X 1 ^ 10 * MvPowerSeries.X 2 ^ 7 +
        MvPowerSeries.X 0 ^ 4 * MvPowerSeries.X 1 ^ 10 * MvPowerSeries.X 2 ^ 8) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 4 * MvPowerSeries.X 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 7 * MvPowerSeries.X 2 ^ 3 -
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 9 * MvPowerSeries.X 2 ^ 5 -
        MvPowerSeries.X 0 ^ 4 * MvPowerSeries.X 1 ^ 10 * MvPowerSeries.X 2 ^ 7)⁻¹ := by
  have hden : areaSperMvDen K 4 = 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 4 *
      MvPowerSeries.X 2 - MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 7 * MvPowerSeries.X 2 ^ 3 -
      MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 9 * MvPowerSeries.X 2 ^ 5 -
      MvPowerSeries.X 0 ^ 4 * MvPowerSeries.X 1 ^ 10 * MvPowerSeries.X 2 ^ 7 := by
    rw [areaSperMvDen_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), fibPartVal_vals.2.2.1,
      fibPartVal_vals.2.2.2.1, fibPartVal_vals.2.2.2.2.1]; norm_num; ring
  refine mvSeries_eq_of_mul_den (by omega) hden ?_
  rw [hden, areaSperMvNum_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    fibPartVal_vals.2.2.1, fibPartVal_vals.2.2.2.1, fibPartVal_vals.2.2.2.2.1,
    fibPartVal_vals.2.2.2.2.2]; norm_num; ring

private lemma fibWordsOfLen_four_three_eq :
    fibWordsOfLen 4 3 = {[4, 3, 2], [4, 3, 4], [4, 4, 3], [4, 4, 4]} := by
  let S : Finset (List ℕ) := {[4, 3, 2], [4, 3, 4], [4, 4, 3], [4, 4, 4]}
  have hsub : S ⊆ fibWordsOfLen 4 3 := fun u hu ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> · rw [mem_fibWordsOfLen]; decide
  have hcardW : (fibWordsOfLen 4 3).card ≤ S.card := by
    rw [card_fibWordsOfLen_eq_genFibNat (by omega) 3, genFibNat_eq_two_pow (by omega) (by omega)]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub hcardW).symm

/-- Verification of the $[x^3]$ coefficient of $F_4(x; y, z)$:
$y^9 z^7 + y^{11} z^7 + y^{12} z^7 + y^{11} z^8$. -/
theorem coeff_three_fibPolyAreaSperSeries_four (K : Type*) [CommSemiring K] :
    PowerSeries.coeff 3 (fibPolyAreaSperSeries K 4) =
      MvPolynomial.X 0 ^ 9 * MvPolynomial.X 1 ^ 7 + MvPolynomial.X 0 ^ 11 * MvPolynomial.X 1 ^ 7 +
        MvPolynomial.X 0 ^ 12 * MvPolynomial.X 1 ^ 7 +
        MvPolynomial.X 0 ^ 11 * MvPolynomial.X 1 ^ 8 := by
  rw [coeff_fibPolyAreaSperSeries, fibPolyominoesOfLen_def,
    Finset.sum_image (injOn_bargraphCells_fibWordsOfLen (by omega) 3),
    fibWordsOfLen_four_three_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [polyominoArea_bargraphCells,
    polyominoSper_bargraphCells (by decide) (by decide : ∀ c ∈ [4, 3, 2], 1 ≤ c),
    polyominoSper_bargraphCells (by decide) (by decide : ∀ c ∈ [4, 3, 4], 1 ≤ c),
    polyominoSper_bargraphCells (by decide) (by decide : ∀ c ∈ [4, 4, 3], 1 ≤ c),
    polyominoSper_bargraphCells (by decide) (by decide : ∀ c ∈ [4, 4, 4], 1 ≤ c)]
  have hs : ∀ u : List ℕ, u ∈ ([([4, 3, 2] : List ℕ), [4, 3, 4], [4, 4, 3], [4, 4, 4]]) →
      u.length + u.sum - ∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0) =
      if u = [4, 3, 4] then 8 else 7 := by decide
  rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hs _ (by decide)]; norm_num; ring

end RationalGeneratingFunction

section DerivativeHelpers

/-- Coefficientwise polynomial differentiation on `(Polynomial K)⟦X⟧`, representing partial
differentiation with respect to the polynomial variable. -/
noncomputable def pderivPolySeries {K : Type*} [CommSemiring K]
    (S : PowerSeries (Polynomial K)) : PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n S)

/-- Definitional unfolding of `pderivPolySeries`. -/
lemma pderivPolySeries_def {K : Type*} [CommSemiring K] (S : PowerSeries (Polynomial K)) :
    pderivPolySeries S = PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n S) := rfl

/-- Coefficient formula for `pderivPolySeries`. -/
@[simp] lemma coeff_pderivPolySeries {K : Type*} [CommSemiring K] (S : PowerSeries (Polynomial K))
    (n : ℕ) : PowerSeries.coeff n (pderivPolySeries S) =
      Polynomial.derivative (PowerSeries.coeff n S) := PowerSeries.coeff_mk n _

private lemma pderivPolySeries_add {K : Type*} [CommSemiring K] (S T : PowerSeries (Polynomial K)) :
    pderivPolySeries (S + T) = pderivPolySeries S + pderivPolySeries T := by ext n; simp

private lemma pderivPolySeries_sub {K : Type*} [CommRing K] (S T : PowerSeries (Polynomial K)) :
    pderivPolySeries (S - T) = pderivPolySeries S - pderivPolySeries T := by ext n; simp

private lemma pderivPolySeries_sum {K : Type*} [CommSemiring K] {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (Polynomial K)) :
    pderivPolySeries (∑ i ∈ s, f i) = ∑ i ∈ s, pderivPolySeries (f i) := by ext n; simp

private lemma pderivPolySeries_mul {K : Type*} [CommSemiring K] (S T : PowerSeries (Polynomial K)) :
    pderivPolySeries (S * T) = pderivPolySeries S * T + S * pderivPolySeries T := by
  ext n; simp only [coeff_pderivPolySeries, map_add, PowerSeries.coeff_mul,
    Polynomial.derivative_sum, Polynomial.derivative_mul]
  rw [← Finset.sum_add_distrib]

private lemma pderivPolySeries_one {K : Type*} [CommSemiring K] :
    pderivPolySeries (1 : PowerSeries (Polynomial K)) = 0 := by
  ext n; simp only [coeff_pderivPolySeries, PowerSeries.coeff_one]; split_ifs <;> simp

private lemma pderivPolySeries_X_pow {K : Type*} [CommSemiring K] (k : ℕ) :
    pderivPolySeries (PowerSeries.X ^ k : PowerSeries (Polynomial K)) = 0 := by
  ext n; simp only [coeff_pderivPolySeries, PowerSeries.coeff_X_pow, map_zero]; split_ifs <;> simp

private lemma pderivPolySeries_C {K : Type*} [CommSemiring K] (q : Polynomial K) :
    pderivPolySeries (PowerSeries.C q) = PowerSeries.C (Polynomial.derivative q) := by
  ext n; simp only [coeff_pderivPolySeries, PowerSeries.coeff_C]; split_ifs <;> simp

private lemma eval_one_pderiv_X_pow_mul_C_X_pow {K : Type*} [CommSemiring K] (a b : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1)
      (pderivPolySeries (PowerSeries.X ^ a * PowerSeries.C (Polynomial.X ^ b : Polynomial K))) =
      (b : K) • PowerSeries.X ^ a := by
  rw [pderivPolySeries_mul, pderivPolySeries_X_pow, zero_mul, zero_add, pderivPolySeries_C,
    Polynomial.derivative_X_pow, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
  ext n; simp

private lemma eval_one_pderiv_oneZ_monom {K : Type*} [CommSemiring K] (a b c : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
      (PowerSeries.map (MvPolynomial.aeval (R := K) ![(Polynomial.X : Polynomial K), 1]).toRingHom
        ((PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) K)) ^ a *
          PowerSeries.C (MvPolynomial.X 0) ^ b * PowerSeries.C (MvPolynomial.X 1) ^ c))) =
      (b : K) • PowerSeries.X ^ a := by
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
  rw [one_pow, mul_one, ← map_pow PowerSeries.C]
  exact eval_one_pderiv_X_pow_mul_C_X_pow (K := K) a b

private lemma eval_one_pderiv_oneY_monom {K : Type*} [CommSemiring K] (a b c : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
      (PowerSeries.map (MvPolynomial.aeval (R := K) ![(1 : Polynomial K), Polynomial.X]).toRingHom
        ((PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) K)) ^ a *
          PowerSeries.C (MvPolynomial.X 0) ^ b * PowerSeries.C (MvPolynomial.X 1) ^ c))) =
      (c : K) • PowerSeries.X ^ a := by
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
  rw [one_pow, mul_one, ← map_pow PowerSeries.C]
  exact eval_one_pderiv_X_pow_mul_C_X_pow (K := K) a c

private lemma map_eval_one_comp {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin 2) K →+* Polynomial K) (S : PowerSeries (MvPolynomial (Fin 2) K)) :
    PowerSeries.map (Polynomial.evalRingHom 1) (PowerSeries.map f S) =
      PowerSeries.map ((Polynomial.evalRingHom 1).comp f) S := by ext n; simp

private lemma eval_one_comp_aeval_one_one {K : Type*} [CommSemiring K]
    (v : Fin 2 → Polynomial K) (hv0 : (v 0).eval 1 = 1) (hv1 : (v 1).eval 1 = 1) :
    (Polynomial.evalRingHom 1).comp (MvPolynomial.aeval v).toRingHom =
      MvPolynomial.eval ![1, 1] := by
  ext x; · simp
  · fin_cases x <;> simp [hv0, hv1]

private lemma map_eval_one_one_areaSperDen {K : Type*} [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    PowerSeries.map (MvPolynomial.eval ![1, 1]) (areaSperDenSeries K p) =
      1 - ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j := by
  rw [areaSperDenSeries_def]
  simp only [map_sub, map_one, map_mul, map_pow, map_sum, PowerSeries.map_X, PowerSeries.map_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [sum_Icc_reflect (by omega : p - 1 ≤ p), show p + 1 - (p - 1) = 2 by omega,
    show p + 1 - 1 = p by omega, sum_Icc_one_split hp]; ring

private lemma map_eval_one_one_areaSperNum {K : Type*} [CommRing K] (p : ℕ) :
    PowerSeries.map (MvPolynomial.eval ![1, 1]) (areaSperNumSeries K p) =
      ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j := by
  rw [areaSperNumSeries_def]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_pow, mul_one]
  rcases eq_or_ne p 0 with rfl | _
  · simp
  · rw [sum_Icc_reflect (le_refl p), show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega]

private lemma sum_Icc_reflect_one {K : Type*} [CommRing K] {p : ℕ} (hp : 1 ≤ p) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (p - 1), (g i : K) • (PowerSeries.X : PowerSeries K) ^ (p - i + 1) =
      ∑ j ∈ Finset.Icc 2 p, (g (p + 1 - j) : K) • (PowerSeries.X : PowerSeries K) ^ j := by
  have h1 : (∑ i ∈ Finset.Icc 1 (p - 1), (g i : K) •
      (PowerSeries.X : PowerSeries K) ^ (p - i + 1)) = ∑ i ∈ Finset.Icc 1 (p - 1),
      (g (p + 1 - (p - i + 1)) : K) • (PowerSeries.X : PowerSeries K) ^ (p - i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_Icc.mp hi; rw [show p + 1 - (p - i + 1) = i by omega]
  rw [h1, sum_Icc_reflect (a := 1) (Nat.sub_le p 1)
    (fun j ↦ (g (p + 1 - j) : K) • (PowerSeries.X : PowerSeries K) ^ j),
    show p + 1 - (p - 1) = 2 by omega, show p + 1 - 1 = p by omega]

private lemma eval_one_pderiv_map_areaSperDen {K : Type*} [CommRing K] {p : ℕ}
    (v : Fin 2 → Polynomial K) (g : ℕ → ℕ → ℕ)
    (hmon : ∀ a b c : ℕ, PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
      (PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom
        ((PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) K)) ^ a *
          PowerSeries.C (MvPolynomial.X 0) ^ b * PowerSeries.C (MvPolynomial.X 1) ^ c))) =
      (g b c : K) • PowerSeries.X ^ a) :
    PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
      (PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p))) =
      -((g p 1 : K) • (PowerSeries.X : PowerSeries K)) -
        ∑ i ∈ Finset.Icc 1 (p - 1), (g (fibPartVal p i) (2 * p - 2 * i + 1) : K) •
          (PowerSeries.X : PowerSeries K) ^ (p - i + 1) := by
  rw [areaSperDenSeries_def, map_sub, map_sub, map_one, map_sum, pderivPolySeries_sub,
    pderivPolySeries_sub, pderivPolySeries_sum, pderivPolySeries_one, map_sub, map_sub,
    map_zero, zero_sub, map_sum]
  have h1 : PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries (PowerSeries.map
      (MvPolynomial.aeval (R := K) v).toRingHom (PowerSeries.X * PowerSeries.C (MvPolynomial.X 0)
        ^ p * PowerSeries.C (MvPolynomial.X 1)))) = (g p 1 : K) • (PowerSeries.X : PowerSeries K) :=
    by simpa using hmon 1 p 1
  have h2 : (∑ i ∈ Finset.Icc 1 (p - 1), PowerSeries.map (Polynomial.evalRingHom 1)
      (pderivPolySeries (PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom
        (PowerSeries.X ^ (p - i + 1) * PowerSeries.C (MvPolynomial.X 0) ^ fibPartVal p i *
          PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - 2 * i + 1))))) =
      ∑ i ∈ Finset.Icc 1 (p - 1), (g (fibPartVal p i) (2 * p - 2 * i + 1) : K) •
        (PowerSeries.X : PowerSeries K) ^ (p - i + 1) := Finset.sum_congr rfl fun i _ ↦ hmon _ _ _
  rw [h1, h2]

private lemma deriv_of_mul_den {K : Type*} [CommRing K] {p : ℕ} (hp : 1 ≤ p)
    (v : Fin 2 → Polynomial K) (hv0 : (v 0).eval 1 = 1) (hv1 : (v 1).eval 1 = 1)
    (G : PowerSeries (Polynomial K))
    (hGD : G * PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p) =
      PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p) +
        PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperNumSeries K p)) :
    PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries G) *
        (1 - ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j) ^ 2 =
      (PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
          (PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p))) +
        PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
          (PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperNumSeries K p)))) *
        (1 - ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j) -
        PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries (PowerSeries.map
          (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p))) := by
  let Q : PowerSeries K := ∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j
  let D := PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperDenSeries K p)
  let N := PowerSeries.map (MvPolynomial.aeval (R := K) v).toRingHom (areaSperNumSeries K p)
  have hcomp := eval_one_comp_aeval_one_one v hv0 hv1
  have hD : PowerSeries.map (Polynomial.evalRingHom 1) D = 1 - Q := by
    dsimp only [D]; rw [map_eval_one_comp, hcomp]; exact map_eval_one_one_areaSperDen hp
  have hN : PowerSeries.map (Polynomial.evalRingHom 1) N = Q := by
    dsimp only [N]; rw [map_eval_one_comp, hcomp]; exact map_eval_one_one_areaSperNum p
  have he1 : PowerSeries.map (Polynomial.evalRingHom 1) G * (1 - Q) = 1 := by
    have h1 := congrArg (PowerSeries.map (Polynomial.evalRingHom 1)) hGD
    rw [map_mul, map_add, hD, hN] at h1; simpa [Q] using h1
  have hd := congrArg (fun S ↦ PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries S)) hGD
  rw [pderivPolySeries_mul, pderivPolySeries_add, map_add, map_add, map_mul, map_mul, hD] at hd
  have hm := congrArg (· * (1 - Q)) hd
  rw [add_mul, mul_assoc (PowerSeries.map (Polynomial.evalRingHom 1) G),
    mul_comm (PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries D)), ← mul_assoc,
    he1, one_mul] at hm
  change PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries G) * (1 - Q) ^ 2 =
    (PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries D) + PowerSeries.map
      (Polynomial.evalRingHom 1) (pderivPolySeries N)) * (1 - Q) - PowerSeries.map
      (Polynomial.evalRingHom 1) (pderivPolySeries D)
  rw [eq_sub_iff_add_eq, ← hm]; ring

private lemma one_sub_X_mul_sum_X_pow {K : Type*} [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) * ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ i =
      PowerSeries.X - PowerSeries.X ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, pow_succ]; ring

private lemma one_sub_X_mul_one_sub_sum {K : Type*} [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) * (1 - ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ i) =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1) := by
  rw [mul_sub, mul_one, one_sub_X_mul_sum_X_pow]; ring

private lemma one_sub_X_sq_mul_sum_i_X_pow {K : Type*} [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) ^ 2 *
      ∑ i ∈ Finset.Icc 1 p, (i : PowerSeries K) * PowerSeries.X ^ i = PowerSeries.X -
        ((p + 1 : ℕ) : PowerSeries K) * PowerSeries.X ^ (p + 1) +
        (p : PowerSeries K) * PowerSeries.X ^ (p + 2) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, pow_succ, pow_succ (PowerSeries.X) (p + 2)]
    push_cast; ring

end DerivativeHelpers

section TotalArea

/-- The univariate generating function $A_p(x) = \sum_{n \ge 0} a_p(n) x^n$ for the total area of
$p$-Fibonacci polyominoes with $n$ columns. -/
noncomputable def totalAreaSeries (K : Type*) [CommSemiring K] (p : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (totalArea p n : K)

/-- Definitional unfolding of `totalAreaSeries`. -/
lemma totalAreaSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    totalAreaSeries K p = PowerSeries.mk fun n ↦ (totalArea p n : K) := rfl

/-- Coefficient formula for `totalAreaSeries`. -/
@[simp] lemma coeff_totalAreaSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (totalAreaSeries K p) = (totalArea p n : K) := PowerSeries.coeff_mk n _

/-- Specialization $F_p(x; y, 1)$ in `(Polynomial K)⟦X⟧`, obtained by evaluating $y \mapsto X$
and $z \mapsto 1$. -/
noncomputable def fibPolyAreaOneZSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (Polynomial K) :=
  PowerSeries.map (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial K)]).toRingHom
    (fibPolyAreaSperSeries K p)

/-- Definitional unfolding of `fibPolyAreaOneZSeries`. -/
lemma fibPolyAreaOneZSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyAreaOneZSeries K p = PowerSeries.map (MvPolynomial.aeval ![Polynomial.X,
      (1 : Polynomial K)]).toRingHom (fibPolyAreaSperSeries K p) := rfl

/-- Partial-derivative identity for the total area generating function:
$A_p(x) = \left.\frac{\partial F_p(x; y, 1)}{\partial y}\right|_{y=1}$. -/
theorem totalAreaSeries_eq_pderiv_eval_one (K : Type*) [CommSemiring K] (p : ℕ) :
    totalAreaSeries K p = PowerSeries.map (Polynomial.evalRingHom 1)
      (pderivPolySeries (fibPolyAreaOneZSeries K p)) := by
  ext n; rw [coeff_totalAreaSeries, totalArea_def, PowerSeries.coeff_map, coeff_pderivPolySeries,
    fibPolyAreaOneZSeries_def, PowerSeries.coeff_map, coeff_fibPolyAreaSperSeries]
  simp only [map_sum, map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.derivative_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_sum]

private lemma constantCoeff_two_mul_one_sub_sum_sq_ne_zero (K : Type*) [CommRing K] [CharZero K]
    (p : ℕ) : PowerSeries.constantCoeff
      (2 * (1 - ∑ i ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ i) ^ 2) ≠ 0 := by
  have hz : (∑ i ∈ Finset.Icc 1 p, PowerSeries.constantCoeff
      ((PowerSeries.X : PowerSeries K) ^ i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega)]
  rw [map_mul, map_pow, map_sub, map_one, map_sum, hz, sub_zero, one_pow, mul_one, map_ofNat]
  norm_num

private lemma constantCoeff_two_mul_neg_one_add_X_mul_sq_ne_zero (K : Type*) [CommRing K]
    [CharZero K] (p : ℕ) : PowerSeries.constantCoeff (2 * (-1 + (PowerSeries.X : PowerSeries K)) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2) ≠ 0 := by
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat,
    PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero p)]; norm_num

private lemma totalAreaSeries_mul_den_sum (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    totalAreaSeries K p *
      (2 * (1 - ∑ i ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ i) ^ 2) =
      ∑ i ∈ Finset.Icc 1 p, ((i * (2 * p - i + 1) : ℕ) : K) • PowerSeries.X ^ i := by
  let v : Fin 2 → Polynomial K := ![(Polynomial.X : Polynomial K), 1]
  let φ := (MvPolynomial.aeval (R := K) v).toRingHom
  have hGD : fibPolyAreaOneZSeries K p * PowerSeries.map φ (areaSperDenSeries K p) =
      PowerSeries.map φ (areaSperDenSeries K p) + PowerSeries.map φ (areaSperNumSeries K p) := by
    have h := congrArg (PowerSeries.map φ) (fibPolyAreaSperSeries_mul_den K hp)
    rwa [map_mul, map_add, ← fibPolyAreaOneZSeries_def] at h
  have hsum1 : PowerSeries.map φ (areaSperDenSeries K p) +
      PowerSeries.map φ (areaSperNumSeries K p) = 1 := by
    rw [areaSperDenSeries_def, areaSperNumSeries_def]
    simp only [φ, v, map_sub, map_one, map_mul, map_pow, map_sum, PowerSeries.map_X,
      PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have hsplit := sum_Icc_top_split hp fun i ↦ (PowerSeries.X : PowerSeries (Polynomial K)) ^
      (p - i + 1) * PowerSeries.C (Polynomial.X : Polynomial K) ^ fibPartVal p i
    rw [Nat.sub_self, zero_add, pow_one,
      show fibPartVal p p = p by simp [fibPartVal_def]; omega] at hsplit; rw [hsplit]; ring
  have hderiv := deriv_of_mul_den hp v (by simp [v]) (by simp [v]) (fibPolyAreaOneZSeries K p) hGD
  rw [← totalAreaSeries_eq_pderiv_eval_one, ← map_add, ← pderivPolySeries_add, hsum1,
    pderivPolySeries_one, map_zero, zero_mul, zero_sub,
    eval_one_pderiv_map_areaSperDen v (fun b _ ↦ b) eval_one_pderiv_oneZ_monom] at hderiv
  have h2 := congrArg (2 * ·) hderiv
  rw [show 2 * (totalAreaSeries K p * (1 - ∑ j ∈ Finset.Icc 1 p,
      (PowerSeries.X : PowerSeries K) ^ j) ^ 2) = totalAreaSeries K p * (2 * (1 -
      ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j) ^ 2) by ring] at h2
  rw [h2, neg_sub, sub_neg_eq_add, sum_Icc_reflect_one hp (fibPartVal p), add_comm,
    show 2 * ((p : K) • (PowerSeries.X : PowerSeries K) + ∑ j ∈ Finset.Icc 2 p,
      (fibPartVal p (p + 1 - j) : K) • PowerSeries.X ^ j) = 2 * ∑ j ∈ Finset.Icc 1 p,
      (fibPartVal p (p + 1 - j) : K) • PowerSeries.X ^ j by
    rw [sum_Icc_one_split hp, show p + 1 - 1 = p by omega,
      show fibPartVal p p = p by simp [fibPartVal_def]; omega, pow_one], Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_icc := Finset.mem_Icc.mp hi
  have hval : 2 * fibPartVal p (p + 1 - i) = i * (2 * p - i + 1) := by
    rw [two_mul_fibPartVal (by omega : p + 1 - i ≤ p),
      show p + (p + 1 - i) = 2 * p - i + 1 by omega,
      show p - (p + 1 - i) + 1 = i by omega, mul_comm]
  rw [← hval, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, Nat.cast_mul, Nat.cast_ofNat,
    map_mul, map_ofNat]; ring

/-- First rational closed form for the total area generating function $A_p(x)$ (`1 ≤ p`, over any
characteristic-zero field `K`). -/
theorem totalAreaSeries_eq_rat_sum (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    totalAreaSeries K p =
      (∑ i ∈ Finset.Icc 1 p, ((i * (2 * p - i + 1) : ℕ) : K) • PowerSeries.X ^ i) *
        (2 * (1 - ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ i) ^ 2)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_two_mul_one_sub_sum_sq_ne_zero K p)).mpr
    (totalAreaSeries_mul_den_sum K hp)

private lemma area_num_closed_poly (K : Type*) [CommRing K] (p : ℕ) :
    (-1 + (PowerSeries.X : PowerSeries K)) * (1 - PowerSeries.X) ^ 2 *
      ∑ i ∈ Finset.Icc 1 p, ((i * (2 * p - i + 1) : ℕ) : K) • PowerSeries.X ^ i =
      PowerSeries.X * ((p : PowerSeries K) ^ 2 * (1 - PowerSeries.X) ^ 2 * PowerSeries.X ^ p +
        2 * PowerSeries.X * (1 - PowerSeries.X ^ p) - (p : PowerSeries K) * (1 - PowerSeries.X) *
          (2 - PowerSeries.X ^ p + PowerSeries.X ^ (p + 1))) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit : (∑ i ∈ Finset.Icc 1 (p + 1), ((i * (2 * (p + 1) - i + 1) : ℕ) : K) •
        (PowerSeries.X : PowerSeries K) ^ i) = (∑ i ∈ Finset.Icc 1 p,
        ((i * (2 * p - i + 1) : ℕ) : K) • PowerSeries.X ^ i) + 2 * ∑ i ∈ Finset.Icc 1 p,
        (i : PowerSeries K) * PowerSeries.X ^ i + (((p + 1) * (p + 2) : ℕ) : PowerSeries K) *
        PowerSeries.X ^ (p + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum, ← Finset.sum_add_distrib,
        show 2 * (p + 1) - (p + 1) + 1 = p + 2 by omega, PowerSeries.smul_eq_C_mul, map_natCast]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_icc := Finset.mem_Icc.mp hi
      have heq : i * (2 * (p + 1) - i + 1) = i * (2 * p - i + 1) + 2 * i := by
        rw [show 2 * (p + 1) - i + 1 = (2 * p - i + 1) + 2 by omega, mul_add, mul_comm i 2]
      simp only [heq, PowerSeries.smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        map_add, map_mul, map_natCast, map_ofNat]; ring
    rw [hsplit, mul_add, mul_add, ih, show (-1 + (PowerSeries.X : PowerSeries K)) *
        (1 - PowerSeries.X) ^ 2 * (2 * ∑ i ∈ Finset.Icc 1 p, (i : PowerSeries K) *
        PowerSeries.X ^ i) = 2 * (-1 + PowerSeries.X) * (PowerSeries.X - ((p + 1 : ℕ) :
        PowerSeries K) * PowerSeries.X ^ (p + 1) + (p : PowerSeries K) * PowerSeries.X ^ (p + 2))
        by rw [← one_sub_X_sq_mul_sum_i_X_pow p]; ring,
      pow_succ (PowerSeries.X) (p + 1), pow_succ (PowerSeries.X) p]; push_cast; ring

/-- Closed rational form for the total area generating function $A_p(x)$ (`1 ≤ p`, over any
characteristic-zero field `K`). -/
theorem totalAreaSeries_eq_rat_closed (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    totalAreaSeries K p =
      (PowerSeries.X * ((p : PowerSeries K) ^ 2 * (1 - PowerSeries.X) ^ 2 * PowerSeries.X ^ p +
          2 * PowerSeries.X * (1 - PowerSeries.X ^ p) - (p : PowerSeries K) * (1 - PowerSeries.X) *
            (2 - PowerSeries.X ^ p + PowerSeries.X ^ (p + 1)))) *
        (2 * (-1 + PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2)⁻¹ := by
  have hmul := congrArg (· * ((-1 + (PowerSeries.X : PowerSeries K)) * (1 - PowerSeries.X) ^ 2))
    (totalAreaSeries_mul_den_sum K hp)
  rw [mul_assoc, show 2 * (1 - ∑ i ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ i) ^ 2 *
      ((-1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 2) = 2 * (-1 + PowerSeries.X) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2 by
      rw [← one_sub_X_mul_one_sub_sum p]; ring,
    show (∑ i ∈ Finset.Icc 1 p, ((i * (2 * p - i + 1) : ℕ) : K) •
      (PowerSeries.X : PowerSeries K) ^ i) * ((-1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      _ by rw [mul_comm, area_num_closed_poly K p]] at hmul
  exact (PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_two_mul_neg_one_add_X_mul_sq_ne_zero K p)).mpr hmul

end TotalArea

section FixedArea

/-- The univariate generating function $\sum_{n \ge 0} d_p(n) y^n$ counting $p$-Fibonacci
polyominoes of fixed area $n$. -/
noncomputable def fibPolyFixedAreaSeries (K : Type*) [CommSemiring K] (p : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (fibPolyFixedAreaCount p n : K)

/-- Definitional unfolding of `fibPolyFixedAreaSeries`. -/
lemma fibPolyFixedAreaSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyFixedAreaSeries K p = PowerSeries.mk fun n ↦ (fibPolyFixedAreaCount p n : K) := rfl

/-- Coefficient formula for `fibPolyFixedAreaSeries`. -/
@[simp] lemma coeff_fibPolyFixedAreaSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (fibPolyFixedAreaSeries K p) = (fibPolyFixedAreaCount p n : K) :=
  PowerSeries.coeff_mk n _

/-- Area-indexed trivariate generating function $\sum_{a \ge 0} y^a \sum_{P : \mathrm{area}(P) = a}
x^{\mathrm{len}(P)} z^{\mathrm{sper}(P)}$ in `(MvPolynomial (Fin 2) K)⟦X⟧` (outer variable $y$,
`MvPolynomial.X 0` is $x$, `MvPolynomial.X 1` is $z$). -/
noncomputable def fibPolyByAreaSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (MvPolynomial (Fin 2) K) :=
  PowerSeries.mk fun a ↦ ∑ P ∈ fibPolyominoesOfArea p a,
    MvPolynomial.X 0 ^ (P.filter fun c ↦ c.2 = 0).card * MvPolynomial.X 1 ^ polyominoSper P

/-- Definitional unfolding of `fibPolyByAreaSeries`. -/
lemma fibPolyByAreaSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyByAreaSeries K p = PowerSeries.mk fun a ↦ ∑ P ∈ fibPolyominoesOfArea p a,
      MvPolynomial.X 0 ^ (P.filter fun c ↦ c.2 = 0).card * MvPolynomial.X 1 ^ polyominoSper P := rfl

/-- Coefficient formula for `fibPolyByAreaSeries`. -/
@[simp] lemma coeff_fibPolyByAreaSeries (K : Type*) [CommSemiring K] (p a : ℕ) :
    PowerSeries.coeff a (fibPolyByAreaSeries K p) = ∑ P ∈ fibPolyominoesOfArea p a,
      MvPolynomial.X 0 ^ (P.filter fun c ↦ c.2 = 0).card * MvPolynomial.X 1 ^ polyominoSper P :=
  PowerSeries.coeff_mk a _

private lemma card_filter_snd_zero_bargraph {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    ((bargraphCells u).filter fun c ↦ c.2 = 0).card = u.length := by
  have heq : (bargraphCells u).filter (fun c ↦ c.2 = 0) =
      (Finset.range u.length).image fun k : ℕ ↦ ((k : ℤ), (0 : ℤ)) := by
    ext c; simp only [Finset.mem_filter, mem_bargraphCells, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, hc1, _, _⟩, hc2⟩; exact ⟨k, hk, Prod.ext hc1.symm hc2.symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk, rfl, le_rfl, Nat.cast_pos.mpr (hu _ (List.getElem_mem hk))⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    have h1 := congrArg Prod.fst h; omega), Finset.card_range]

/-- Exact coefficient bridge between `fibPolyByAreaSeries` and `fibPolyAreaSperMvSeries`
(`1 ≤ p`). -/
theorem coeff_coeff_fibPolyByAreaSeries_eq_coeff_mvSeries (K : Type*) [CommSemiring K]
    {p : ℕ} (hp : 1 ≤ p) (d : Fin 3 →₀ ℕ) :
    (PowerSeries.coeff (d 1) (fibPolyByAreaSeries K p)).coeff
      (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 2)) =
      MvPowerSeries.coeff d (fibPolyAreaSperMvSeries K p) := by
  classical
  rw [coeff_fibPolyByAreaSeries, coeff_sum_X_pow_mul_X_pow, coeff_fibPolyAreaSperMvSeries,
    show (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 2) : Fin 2 →₀ ℕ) 0 = d 0 by simp,
    show (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 2) : Fin 2 →₀ ℕ) 1 = d 2 by simp]
  congr 2; ext P
  simp only [Finset.mem_filter, mem_fibPolyominoesOfArea hp, mem_fibPolyominoesOfLen,
    isFibPolyomino_iff_exists_isFibWord]
  constructor
  · rintro ⟨⟨⟨u, hu, rfl⟩, harea⟩, hlen, hsper⟩
    have hcol := card_filter_snd_zero_bargraph (fun c hc ↦ hu.pos_of_mem hp hc)
    exact ⟨⟨u, hu, by omega, rfl⟩, harea, hsper⟩
  · rintro ⟨⟨u, hu, hlen, rfl⟩, harea, hsper⟩
    have hcol := card_filter_snd_zero_bargraph (fun c hc ↦ hu.pos_of_mem hp hc)
    exact ⟨⟨⟨u, hu, rfl⟩, harea⟩, by omega, hsper⟩

/-- Evaluating $x = 1$ and $z = 1$ in `fibPolyByAreaSeries K p` yields
`fibPolyFixedAreaSeries K p`. -/
theorem map_eval_one_one_fibPolyByAreaSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries.map (MvPolynomial.eval ![1, 1]) (fibPolyByAreaSeries K p) =
      fibPolyFixedAreaSeries K p := by
  ext a; rw [PowerSeries.coeff_map, coeff_fibPolyByAreaSeries, coeff_fibPolyFixedAreaSeries,
    fibPolyFixedAreaCount_def, map_sum]; simp

private lemma constantCoeff_one_sub_sum_X_pow_fibPartVal_ne_zero (K : Type*) [CommRing K]
    [Nontrivial K] (p : ℕ) : PowerSeries.constantCoeff
      (1 - ∑ i ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ fibPartVal p i) ≠ 0 := by
  have hz : (∑ i ∈ Finset.Icc 1 p, PowerSeries.constantCoeff
      ((PowerSeries.X : PowerSeries K) ^ fibPartVal p i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hpos := fibPartVal_pos (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  rw [map_sub, map_one, map_sum, hz, sub_zero]; exact one_ne_zero

/-- Rational generating function for the fixed-area counts $d_p(n)$ (`1 ≤ p`,
over any field `K`). -/
theorem fibPolyFixedAreaSeries_eq_rat (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyFixedAreaSeries K p = (1 - ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ fibPartVal p i)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one
    (constantCoeff_one_sub_sum_X_pow_fibPartVal_ne_zero K p)).mpr ?_
  ext n; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, coeff_fibPolyFixedAreaSeries,
    Finset.mul_sum, map_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, fibPolyFixedAreaCount_zero, Nat.cast_one]
    rw [Finset.sum_eq_zero (fun i hi ↦ by
      have hpos := fibPartVal_pos (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]), sub_zero]
  · rw [ite_eq_right hn0, sub_eq_zero,
      fibPolyFixedAreaCount_eq_sum_parts hp (Nat.pos_of_ne_zero hn0), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_mul_X_pow', coeff_fibPolyFixedAreaSeries]; split_ifs <;> simp

end FixedArea

section TotalSemiPerimeter

/-- The univariate generating function $S_p(x) = \sum_{n \ge 0} s_p(n) x^n$ for the total
semi-perimeter of $p$-Fibonacci polyominoes with $n$ columns. -/
noncomputable def totalSperSeries (K : Type*) [CommSemiring K] (p : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (totalSper p n : K)

/-- Definitional unfolding of `totalSperSeries`. -/
lemma totalSperSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    totalSperSeries K p = PowerSeries.mk fun n ↦ (totalSper p n : K) := rfl

/-- Coefficient formula for `totalSperSeries`. -/
@[simp] lemma coeff_totalSperSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (totalSperSeries K p) = (totalSper p n : K) := PowerSeries.coeff_mk n _

/-- Specialization $F_p(x; 1, z)$ in `(Polynomial K)⟦X⟧`, obtained by evaluating $y \mapsto 1$
and $z \mapsto X$. -/
noncomputable def fibPolyOneYSperSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (Polynomial K) :=
  PowerSeries.map (MvPolynomial.aeval ![(1 : Polynomial K), Polynomial.X]).toRingHom
    (fibPolyAreaSperSeries K p)

/-- Definitional unfolding of `fibPolyOneYSperSeries`. -/
lemma fibPolyOneYSperSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyOneYSperSeries K p = PowerSeries.map (MvPolynomial.aeval ![(1 : Polynomial K),
      Polynomial.X]).toRingHom (fibPolyAreaSperSeries K p) := rfl

/-- Partial-derivative identity for the total semi-perimeter generating function:
$S_p(x) = \left.\frac{\partial F_p(x; 1, z)}{\partial z}\right|_{z=1}$. -/
theorem totalSperSeries_eq_pderiv_eval_one (K : Type*) [CommSemiring K] (p : ℕ) :
    totalSperSeries K p = PowerSeries.map (Polynomial.evalRingHom 1)
      (pderivPolySeries (fibPolyOneYSperSeries K p)) := by
  ext n; rw [coeff_totalSperSeries, totalSper_def, PowerSeries.coeff_map, coeff_pderivPolySeries,
    fibPolyOneYSperSeries_def, PowerSeries.coeff_map, coeff_fibPolyAreaSperSeries]
  simp only [map_sum, map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.derivative_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, mul_one, Nat.cast_sum]

private lemma constantCoeff_one_sub_X_mul_sq_ne_zero (K : Type*) [CommRing K] [Nontrivial K]
    (p : ℕ) : PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries K)) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2) ≠ 0 := by
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
    PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero p)]; norm_num

private lemma totalSperSeries_mul_one_sub_sum_sq (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    let Q := ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j
    let R := ∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j
    totalSperSeries K p * (1 - Q) ^ 2 =
      R * (1 + Q) + (p : PowerSeries K) * Q - ((p + 1 : ℕ) : PowerSeries K) * Q ^ 2 := by
  intro Q R
  let v : Fin 2 → Polynomial K := ![(1 : Polynomial K), Polynomial.X]
  let ψ := (MvPolynomial.aeval (R := K) v).toRingHom
  have hGD : fibPolyOneYSperSeries K p * PowerSeries.map ψ (areaSperDenSeries K p) =
      PowerSeries.map ψ (areaSperDenSeries K p) + PowerSeries.map ψ (areaSperNumSeries K p) := by
    have h := congrArg (PowerSeries.map ψ) (fibPolyAreaSperSeries_mul_den K hp)
    rwa [map_mul, map_add, ← fibPolyOneYSperSeries_def] at h
  have hderiv := deriv_of_mul_den hp v (by simp [v]) (by simp [v]) (fibPolyOneYSperSeries K p) hGD
  rw [← totalSperSeries_eq_pderiv_eval_one,
    eval_one_pderiv_map_areaSperDen v (fun _ c ↦ c) eval_one_pderiv_oneY_monom, Nat.cast_one]
    at hderiv
  have hN : PowerSeries.map (Polynomial.evalRingHom 1)
      (pderivPolySeries (PowerSeries.map ψ (areaSperNumSeries K p))) =
      (p : PowerSeries K) * Q + R := by
    rw [areaSperNumSeries_def, map_sum, pderivPolySeries_sum, map_sum,
      show (∑ i ∈ Finset.Icc 1 p, PowerSeries.map (Polynomial.evalRingHom 1) (pderivPolySeries
        (PowerSeries.map ψ (PowerSeries.X ^ (p - i + 1) * PowerSeries.C (MvPolynomial.X 0) ^
          fibPartVal p i * PowerSeries.C (MvPolynomial.X 1) ^ (2 * p - i + 1))))) =
        ∑ i ∈ Finset.Icc 1 p, ((p + (p - i + 1) : ℕ) : K) • (PowerSeries.X : PowerSeries K) ^
          (p - i + 1) from Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_Icc.mp hi
        rw [eval_one_pderiv_oneY_monom (K := K), show 2 * p - i + 1 = p + (p - i + 1) by omega],
      sum_Icc_reflect (a := 1) (le_refl p) (fun j ↦ ((p + j : ℕ) : K) •
        (PowerSeries.X : PowerSeries K) ^ j), show p + 1 - p = 1 by omega,
      show p + 1 - 1 = p by omega, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, Nat.cast_add, map_add, map_natCast, map_natCast]; ring
  have hD : -((1 : K) • (PowerSeries.X : PowerSeries K)) - ∑ i ∈ Finset.Icc 1 (p - 1),
      ((2 * p - 2 * i + 1 : ℕ) : K) • (PowerSeries.X : PowerSeries K) ^ (p - i + 1) =
      Q - 2 * R := by
    rw [sum_Icc_reflect_one hp (fun i ↦ 2 * p - 2 * i + 1),
      show (∑ j ∈ Finset.Icc 2 p, ((2 * p - 2 * (p + 1 - j) + 1 : ℕ) : K) •
        (PowerSeries.X : PowerSeries K) ^ j) = ∑ j ∈ Finset.Icc 2 p,
        ((2 * j - 1 : ℕ) : K) • PowerSeries.X ^ j from Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; rw [show 2 * p - 2 * (p + 1 - j) + 1 = 2 * j - 1 by omega],
      show -((1 : K) • (PowerSeries.X : PowerSeries K)) - ∑ j ∈ Finset.Icc 2 p,
        ((2 * j - 1 : ℕ) : K) • PowerSeries.X ^ j = -∑ j ∈ Finset.Icc 1 p,
        ((2 * j - 1 : ℕ) : K) • PowerSeries.X ^ j by rw [sum_Icc_one_split hp]; norm_num; ring,
      ← Finset.sum_neg_distrib, show (Q - 2 * R) = ∑ j ∈ Finset.Icc 1 p,
        (PowerSeries.X ^ j - 2 * (j : PowerSeries K) * PowerSeries.X ^ j) by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcast := congrArg (Nat.cast : ℕ → PowerSeries K) (by omega : (2 * j - 1) + 1 = 2 * j)
    push_cast at hcast; rw [PowerSeries.smul_eq_C_mul, map_natCast, eq_sub_of_add_eq hcast]; ring
  rw [hderiv, hN, hD]; dsimp only [Q]; push_cast; ring

/-- Closed rational form for the total semi-perimeter generating function $S_p(x)$ (`1 ≤ p`, over
any field `K`). -/
theorem totalSperSeries_eq_rat (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    totalSperSeries K p =
      ((p : PowerSeries K) * (1 - PowerSeries.X) * PowerSeries.X *
        (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ p + 3 * PowerSeries.X ^ (p + 1)) -
        PowerSeries.X * (1 - PowerSeries.X ^ p) *
          (-1 + PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ (p + 2))) *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2)⁻¹ := by
  have hmul := congrArg (· * (1 - (PowerSeries.X : PowerSeries K)) ^ 3)
    (totalSperSeries_mul_one_sub_sum_sq K hp)
  have hQ := one_sub_X_mul_sum_X_pow (K := K) p
  have h1Q := one_sub_X_mul_one_sub_sum (K := K) p
  have hR := one_sub_X_sq_mul_sum_i_X_pow (K := K) p
  have h1addQ : (1 - (PowerSeries.X : PowerSeries K)) *
      (1 + ∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) = 1 - PowerSeries.X ^ (p + 1) := by
    rw [mul_add, mul_one, hQ]; ring
  rw [show totalSperSeries K p * (1 - ∑ j ∈ Finset.Icc 1 p,
      (PowerSeries.X : PowerSeries K) ^ j) ^ 2 * (1 - PowerSeries.X) ^ 3 = totalSperSeries K p *
      ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2) by
      rw [← h1Q]; ring, show ((∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j) *
      (1 + ∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) + (p : PowerSeries K) * (∑ j ∈ Finset.Icc 1 p,
      PowerSeries.X ^ j) - ((p + 1 : ℕ) : PowerSeries K) * (∑ j ∈ Finset.Icc 1 p,
      PowerSeries.X ^ j) ^ 2) * (1 - PowerSeries.X) ^ 3 = (p : PowerSeries K) *
      (1 - PowerSeries.X) * PowerSeries.X * (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ p + 3 *
      PowerSeries.X ^ (p + 1)) - PowerSeries.X * (1 - PowerSeries.X ^ p) * (-1 + PowerSeries.X -
      PowerSeries.X ^ 2 + PowerSeries.X ^ (p + 2)) by
    calc _ = ((1 - PowerSeries.X) ^ 2 * ∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) *
            PowerSeries.X ^ j) * ((1 - PowerSeries.X) * (1 + ∑ j ∈ Finset.Icc 1 p,
            PowerSeries.X ^ j)) + (p : PowerSeries K) * (1 - PowerSeries.X) ^ 2 *
            ((1 - PowerSeries.X) * ∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) -
          ((p + 1 : ℕ) : PowerSeries K) * (1 - PowerSeries.X) * ((1 - PowerSeries.X) *
            ∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) ^ 2 := by ring
      _ = (PowerSeries.X - ((p + 1 : ℕ) : PowerSeries K) * PowerSeries.X ^ (p + 1) +
            (p : PowerSeries K) * PowerSeries.X ^ (p + 2)) * (1 - PowerSeries.X ^ (p + 1)) +
          (p : PowerSeries K) * (1 - PowerSeries.X) ^ 2 * (PowerSeries.X - PowerSeries.X ^ (p + 1))
          - ((p + 1 : ℕ) : PowerSeries K) * (1 - PowerSeries.X) *
            (PowerSeries.X - PowerSeries.X ^ (p + 1)) ^ 2 := by rw [hR, h1addQ, hQ]
      _ = _ := by
        rw [pow_succ (PowerSeries.X) (p + 1), pow_succ (PowerSeries.X) p]; push_cast; ring] at hmul
  exact (PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_one_sub_X_mul_sq_ne_zero K p)).mpr hmul

end TotalSemiPerimeter

end Papers.arxiv_2411_17812
