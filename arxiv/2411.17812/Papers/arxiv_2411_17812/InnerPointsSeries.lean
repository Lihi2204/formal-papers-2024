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

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2411_17812.PolyominoBijections

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner-Point Generating Functions for $p$-Fibonacci Polyominoes

This module formalizes Subsection 2.3 and Subsubsection 2.3.1 of *Generating Trees and Fibonacci
Polyominoes* (Pulido, Ramírez, and Vindas-Meléndez, `arXiv:2411.17812v1`), deriving the bivariate
length/inner-points generating function $G_p(x; q)$, its explicit specializations for $p = 2, 3, 4$,
the univariate generating function $I_p(x)$ for total inner points, and the generating-function
Pick–Fibonacci identity.

## Main declarations

- `fibPolyInnMvSeries`, `fibPolyInnLastColMvSeries`, `fibPolyInnSeries`,
  `fibPolyInnLastColSeries`, `polyPowerSeriesToMv`:
  bivariate formal power series $G_p(x; q)$ and $G_{p,i}(x; q)$ in both `MvPowerSeries (Fin 2) K`
  and `(Polynomial K)⟦X⟧`, together with the canonical ring embedding and coefficient bridges.
- `innNumExp`, `innDenExp`, `two_mul_innNumExp_int`, `two_mul_innDenExp_int`, `innDenExp_eq_add`,
  `sum_Ico_sub_one_eq_innNumExp`:
  exact exponent helpers and non-truncated integer parity identities for $1 \le i \le p$.
- `fibPolyInnSeries_eq_one_add_sum`, `fibPolyInnLastColSeries_case1`,
  `fibPolyInnLastColSeries_case2`, `fibPolyInnLastColSeries_eq_pow_mul_last`,
  `fibPolyInnMvSeries_eq_one_add_sum`, `fibPolyInnLastColMvSeries_case1`,
  `fibPolyInnLastColMvSeries_case2`, `fibPolyInnLastColMvSeries_eq_pow_mul_last`:
  the recurrence system and iterated last-column formula in both power series rings.
- `innNumSeries`, `innDenSeries`, `innMvNum`, `innMvDen`, `constantCoeff_innMvDen`,
  `fibPolyInnSeries_mul_innDenSeries`, `fibPolyInnMvSeries_eq_rat`:
  the cross-multiplied identity in `(Polynomial K)⟦X⟧`, the constant-term invertibility guard,
  and the rational formula for $G_p(x; q)$ in `MvPowerSeries (Fin 2) K`.
- `fibPolyInnMvSeries_two_eq_rat`, `fibPolyInnMvSeries_three_eq_rat`,
  `fibPolyInnMvSeries_four_eq_rat`, `coeff_three_fibPolyInnSeries_four`:
  rational specializations for $p = 2, 3, 4$ and verification of the $x^3$ term of $G_4(x; q)$.
- `totalInnSeries`, `totalInnSeries_eq_pderiv_eval_one`, `totalInnSeries_eq_rat`,
  `genFibSuccSeries`, `totalAreaSeries_add_genFibSuccSeries_eq`, `genFibSuccSeries_eq_rat`:
  total inner points series $I_p(x)$, partial-derivative evaluation identity at $q = 1$, closed
  rational expression for $I_p(x)$, and the generating-function Pick–Fibonacci relation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17812v1`):
- Section 2 (`\label{EqFibo}`, lines 216–225): `genFibSuccSeries`,
  `totalAreaSeries_add_genFibSuccSeries_eq`, `genFibSuccSeries_eq_rat`.
- Subsection 2.3 (lines 449–474): `fibPolyInnMvSeries`,
  `fibPolyInnLastColMvSeries`, `fibPolyInnSeries`, `fibPolyInnLastColSeries`, `innNumExp`,
  `innDenExp`, system of equations, `fibPolyInnSeries_mul_innDenSeries`, and
  `fibPolyInnMvSeries_eq_rat`.
- Subsection 2.3 (lines 476–494, Figure 7 `\label{grafo3}`): `fibPolyInnMvSeries_two_eq_rat`,
  `fibPolyInnMvSeries_three_eq_rat`, `fibPolyInnMvSeries_four_eq_rat`,
  `coeff_three_fibPolyInnSeries_four`.
- Subsubsection 2.3.1 (lines 500–507): `totalInnSeries`, `totalInnSeries_eq_pderiv_eval_one`,
  `totalInnSeries_eq_rat`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section BivariateGeneratingFunctions

private lemma fin_two_finsupp_eq_iff {a b : Fin 2 →₀ ℕ} :
    a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma fin_two_finsupp_eq_zero_iff {a : Fin 2 →₀ ℕ} :
    a = 0 ↔ a 0 = 0 ∧ a 1 = 0 :=
  fin_two_finsupp_eq_iff

/-- Canonical ring homomorphism embedding iterated formal power series `(Polynomial K)⟦X⟧` into
bivariate formal power series `MvPowerSeries (Fin 2) K`, mapping the outer variable `PowerSeries.X`
to variable `0` ($x$) and the inner polynomial variable `Polynomial.X` to variable `1` ($q$). -/
noncomputable def polyPowerSeriesToMv (K : Type*) [CommSemiring K] :
    PowerSeries (Polynomial K) →+* MvPowerSeries (Fin 2) K where
  toFun f d := (PowerSeries.coeff (d 0) f).coeff (d 1)
  map_zero' := rfl
  map_one' := by
    apply MvPowerSeries.ext
    intro d
    change (PowerSeries.coeff (d 0) (1 : PowerSeries (Polynomial K))).coeff (d 1) =
      MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) K)
    rw [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · have hor : d 0 ≠ 0 ∨ d 1 ≠ 0 :=
        not_and_or.mp (mt fin_two_finsupp_eq_zero_iff.mpr hd)
      rw [ite_eq_right hd]
      rcases hor with h0 | h1
      · rw [ite_eq_right h0]; simp
      · split_ifs
        · simp [Polynomial.coeff_one, h1]
        · simp
  map_add' f g := by
    apply MvPowerSeries.ext
    intro d
    change (PowerSeries.coeff (d 0) (f + g)).coeff (d 1) =
      (PowerSeries.coeff (d 0) f).coeff (d 1) + (PowerSeries.coeff (d 0) g).coeff (d 1)
    simp
  map_mul' f g := by
    apply MvPowerSeries.ext
    intro d
    let f' : MvPowerSeries (Fin 2) K := fun e ↦ (PowerSeries.coeff (e 0) f).coeff (e 1)
    let g' : MvPowerSeries (Fin 2) K := fun e ↦ (PowerSeries.coeff (e 0) g).coeff (e 1)
    change (PowerSeries.coeff (d 0) (f * g)).coeff (d 1) = MvPowerSeries.coeff d (f' * g')
    rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, MvPowerSeries.coeff_mul]
    simp_rw [Polynomial.coeff_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun x ↦ (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.2.1,
        Finsupp.single 0 x.1.2 + Finsupp.single 1 x.2.2))
      (fun e ↦ ((e.1 0, e.2 0), (e.1 1, e.2 1))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ hx
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hx
      rw [Finset.mem_antidiagonal]
      exact fin_two_finsupp_eq_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩
    · rintro ⟨e1, e2⟩ he
      rw [Finset.mem_antidiagonal] at he
      simp only [Finset.mem_product, Finset.mem_antidiagonal]
      exact ⟨by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) he,
        by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) he⟩
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ _; simp
    · rintro ⟨e1, e2⟩ _
      refine Prod.ext ?_ ?_ <;> refine fin_two_finsupp_eq_iff.mpr ⟨by simp, by simp⟩
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ _
      change ((PowerSeries.coeff a0) f).coeff a1 * ((PowerSeries.coeff b0) g).coeff b1 =
        ((PowerSeries.coeff ((Finsupp.single (0 : Fin 2) a0 +
            Finsupp.single (1 : Fin 2) a1) 0)) f).coeff
          ((Finsupp.single (0 : Fin 2) a0 + Finsupp.single (1 : Fin 2) a1) 1) *
        ((PowerSeries.coeff ((Finsupp.single (0 : Fin 2) b0 +
            Finsupp.single (1 : Fin 2) b1) 0)) g).coeff
          ((Finsupp.single (0 : Fin 2) b0 + Finsupp.single (1 : Fin 2) b1) 1)
      simp

/-- Coefficient formula for `polyPowerSeriesToMv`. -/
@[simp]
lemma coeff_polyPowerSeriesToMv (K : Type*) [CommSemiring K]
    (f : PowerSeries (Polynomial K)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (polyPowerSeriesToMv K f) =
      (PowerSeries.coeff (d 0) f).coeff (d 1) :=
  rfl

private lemma coeff_single_add_polyPowerSeriesToMv (K : Type*) [CommSemiring K]
    (f : PowerSeries (Polynomial K)) (n m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m)
        (polyPowerSeriesToMv K f) =
      (PowerSeries.coeff n f).coeff m := by
  rw [coeff_polyPowerSeriesToMv]
  have h0 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) 0 = n := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  have h1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) 1 = m := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]
  rw [h0, h1]

/-- `polyPowerSeriesToMv` maps `PowerSeries.C (Polynomial.C c)` to `MvPowerSeries.C c`. -/
@[simp]
lemma polyPowerSeriesToMv_C_C (K : Type*) [CommSemiring K] (c : K) :
    polyPowerSeriesToMv K (PowerSeries.C (Polynomial.C c)) = MvPowerSeries.C c := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_polyPowerSeriesToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have hor : d 0 ≠ 0 ∨ d 1 ≠ 0 :=
      not_and_or.mp (mt fin_two_finsupp_eq_zero_iff.mpr hd)
    rw [ite_eq_right hd]
    rcases hor with h0 | h1
    · rw [ite_eq_right h0]; simp
    · split_ifs
      · rw [Polynomial.coeff_C, ite_eq_right h1]
      · simp

/-- `polyPowerSeriesToMv` maps `PowerSeries.X` to `MvPowerSeries.X 0`. -/
@[simp]
lemma polyPowerSeriesToMv_X (K : Type*) [CommSemiring K] :
    polyPowerSeriesToMv K PowerSeries.X = MvPowerSeries.X 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_polyPowerSeriesToMv, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 0 1
  · subst hd; simp
  · have hor : d 0 ≠ 1 ∨ d 1 ≠ 0 := by
      contrapose! hd
      exact fin_two_finsupp_eq_iff.mpr ⟨by simp [hd.1], by simp [hd.2]⟩
    rw [ite_eq_right hd]
    rcases hor with h0 | h1
    · rw [ite_eq_right h0]; simp
    · split_ifs
      · rw [Polynomial.coeff_one, ite_eq_right h1]
      · simp

/-- `polyPowerSeriesToMv` maps `PowerSeries.C Polynomial.X` to `MvPowerSeries.X 1`. -/
@[simp]
lemma polyPowerSeriesToMv_C_X (K : Type*) [CommSemiring K] :
    polyPowerSeriesToMv K (PowerSeries.C Polynomial.X) = MvPowerSeries.X 1 := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_polyPowerSeriesToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 1 1
  · subst hd; simp
  · have hor : d 0 ≠ 0 ∨ d 1 ≠ 1 := by
      contrapose! hd
      exact fin_two_finsupp_eq_iff.mpr ⟨by simp [hd.1], by simp [hd.2]⟩
    rw [ite_eq_right hd]
    rcases hor with h0 | h1
    · rw [ite_eq_right h0]; simp
    · split_ifs
      · rw [Polynomial.coeff_X, ite_eq_right h1.symm]
      · simp

/-- `polyPowerSeriesToMv` maps `PowerSeries.C (Polynomial.X ^ m)` to `MvPowerSeries.X 1 ^ m`. -/
lemma polyPowerSeriesToMv_C_X_pow (K : Type*) [CommSemiring K] (m : ℕ) :
    polyPowerSeriesToMv K (PowerSeries.C (Polynomial.X ^ m)) = MvPowerSeries.X 1 ^ m := by
  rw [map_pow (PowerSeries.C : Polynomial K →+* PowerSeries (Polynomial K)) Polynomial.X m,
    map_pow, polyPowerSeriesToMv_C_X]

/-- `polyPowerSeriesToMv` is injective. -/
lemma polyPowerSeriesToMv_injective (K : Type*) [CommSemiring K] :
    Function.Injective (polyPowerSeriesToMv K) := by
  intro f g hfg
  apply PowerSeries.ext
  intro n
  ext m
  rw [← coeff_single_add_polyPowerSeriesToMv K f n m, hfg,
    coeff_single_add_polyPowerSeriesToMv K g n m]

/-- Bivariate formal power series $G_p(x; q) = \sum_{n \ge 0} x^n \sum_{P \in \mathcal{B}_n^{(p)}}
q^{\mathrm{inn}(P)}$ in `MvPowerSeries (Fin 2) K` with variable `0` for $x$ and variable `1` for
$q$. -/
noncomputable def fibPolyInnMvSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    MvPowerSeries (Fin 2) K :=
  fun d ↦ (((fibPolyominoesOfLen p (d 0)).filter fun P ↦ polyominoInn P = d 1).card : K)

/-- Definitional unfolding of `fibPolyInnMvSeries`. -/
lemma fibPolyInnMvSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyInnMvSeries K p =
      fun d ↦ (((fibPolyominoesOfLen p (d 0)).filter fun P ↦ polyominoInn P = d 1).card : K) :=
  rfl

/-- Coefficient formula for `fibPolyInnMvSeries`. -/
@[simp]
lemma coeff_fibPolyInnMvSeries (K : Type*) [CommSemiring K] (p : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (fibPolyInnMvSeries K p) =
      (((fibPolyominoesOfLen p (d 0)).filter fun P ↦ polyominoInn P = d 1).card : K) :=
  rfl

/-- Bivariate formal power series $G_{p,i}(x; q) = \sum_{n \ge 0} x^n
\sum_{P \in \mathcal{B}_n^{(p,i)}} q^{\mathrm{inn}(P)}$ in `MvPowerSeries (Fin 2) K`. -/
noncomputable def fibPolyInnLastColMvSeries (K : Type*) [CommSemiring K] (p i : ℕ) :
    MvPowerSeries (Fin 2) K :=
  fun d ↦ (((fibPolyominoesLastCol p (d 0) i).filter fun P ↦ polyominoInn P = d 1).card : K)

/-- Definitional unfolding of `fibPolyInnLastColMvSeries`. -/
lemma fibPolyInnLastColMvSeries_def (K : Type*) [CommSemiring K] (p i : ℕ) :
    fibPolyInnLastColMvSeries K p i =
      fun d ↦
        (((fibPolyominoesLastCol p (d 0) i).filter fun P ↦ polyominoInn P = d 1).card : K) :=
  rfl

/-- Coefficient formula for `fibPolyInnLastColMvSeries`. -/
@[simp]
lemma coeff_fibPolyInnLastColMvSeries (K : Type*) [CommSemiring K] (p i : ℕ)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (fibPolyInnLastColMvSeries K p i) =
      (((fibPolyominoesLastCol p (d 0) i).filter fun P ↦ polyominoInn P = d 1).card : K) :=
  rfl

/-- Iterated formal power series $G_p(x; q) = \sum_{n \ge 0} x^n \sum_{P \in \mathcal{B}_n^{(p)}}
q^{\mathrm{inn}(P)}$ in `(Polynomial K)⟦X⟧`. -/
noncomputable def fibPolyInnSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesOfLen p n, Polynomial.X ^ polyominoInn P

/-- Definitional unfolding of `fibPolyInnSeries`. -/
lemma fibPolyInnSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    fibPolyInnSeries K p =
      PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesOfLen p n, Polynomial.X ^ polyominoInn P :=
  rfl

/-- Coefficient formula for `fibPolyInnSeries`. -/
@[simp]
lemma coeff_fibPolyInnSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (fibPolyInnSeries K p) =
      ∑ P ∈ fibPolyominoesOfLen p n, Polynomial.X ^ polyominoInn P :=
  PowerSeries.coeff_mk n _

/-- Iterated formal power series $G_{p,i}(x; q) = \sum_{n \ge 0} x^n
\sum_{P \in \mathcal{B}_n^{(p,i)}} q^{\mathrm{inn}(P)}$ in `(Polynomial K)⟦X⟧`. -/
noncomputable def fibPolyInnLastColSeries (K : Type*) [CommSemiring K] (p i : ℕ) :
    PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesLastCol p n i, Polynomial.X ^ polyominoInn P

/-- Definitional unfolding of `fibPolyInnLastColSeries`. -/
lemma fibPolyInnLastColSeries_def (K : Type*) [CommSemiring K] (p i : ℕ) :
    fibPolyInnLastColSeries K p i =
      PowerSeries.mk fun n ↦ ∑ P ∈ fibPolyominoesLastCol p n i, Polynomial.X ^ polyominoInn P :=
  rfl

/-- Coefficient formula for `fibPolyInnLastColSeries`. -/
@[simp]
lemma coeff_fibPolyInnLastColSeries (K : Type*) [CommSemiring K] (p i n : ℕ) :
    PowerSeries.coeff n (fibPolyInnLastColSeries K p i) =
      ∑ P ∈ fibPolyominoesLastCol p n i, Polynomial.X ^ polyominoInn P :=
  PowerSeries.coeff_mk n _

/-- Exact coefficient formula for the $q^m$-coefficient of the $x^n$-term in `fibPolyInnSeries`. -/
lemma coeff_coeff_fibPolyInnSeries (K : Type*) [CommSemiring K] (p n m : ℕ) :
    (PowerSeries.coeff n (fibPolyInnSeries K p)).coeff m =
      (((fibPolyominoesOfLen p n).filter fun P ↦ polyominoInn P = m).card : K) := by
  rw [coeff_fibPolyInnSeries, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]

/-- Exact coefficient formula for the $q^m$-coefficient of the $x^n$-term in
`fibPolyInnLastColSeries`. -/
lemma coeff_coeff_fibPolyInnLastColSeries (K : Type*) [CommSemiring K] (p i n m : ℕ) :
    (PowerSeries.coeff n (fibPolyInnLastColSeries K p i)).coeff m =
      (((fibPolyominoesLastCol p n i).filter fun P ↦ polyominoInn P = m).card : K) := by
  rw [coeff_fibPolyInnLastColSeries, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]

/-- Coefficient bridge between `fibPolyInnMvSeries` and `fibPolyInnSeries`. -/
lemma coeff_fibPolyInnMvSeries_eq_coeff_coeff (K : Type*) [CommSemiring K] (p : ℕ)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (fibPolyInnMvSeries K p) =
      (PowerSeries.coeff (d 0) (fibPolyInnSeries K p)).coeff (d 1) := by
  rw [coeff_fibPolyInnMvSeries, coeff_coeff_fibPolyInnSeries]

/-- Coefficient bridge between `fibPolyInnLastColMvSeries` and `fibPolyInnLastColSeries`. -/
lemma coeff_fibPolyInnLastColMvSeries_eq_coeff_coeff (K : Type*) [CommSemiring K] (p i : ℕ)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (fibPolyInnLastColMvSeries K p i) =
      (PowerSeries.coeff (d 0) (fibPolyInnLastColSeries K p i)).coeff (d 1) := by
  rw [coeff_fibPolyInnLastColMvSeries, coeff_coeff_fibPolyInnLastColSeries]

/-- `polyPowerSeriesToMv` maps `fibPolyInnSeries K p` to `fibPolyInnMvSeries K p`. -/
@[simp]
lemma polyPowerSeriesToMv_fibPolyInnSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    polyPowerSeriesToMv K (fibPolyInnSeries K p) = fibPolyInnMvSeries K p := by
  ext d
  rw [coeff_polyPowerSeriesToMv, coeff_fibPolyInnMvSeries_eq_coeff_coeff]

/-- `polyPowerSeriesToMv` maps `fibPolyInnLastColSeries K p i` to
`fibPolyInnLastColMvSeries K p i`. -/
@[simp]
lemma polyPowerSeriesToMv_fibPolyInnLastColSeries (K : Type*) [CommSemiring K] (p i : ℕ) :
    polyPowerSeriesToMv K (fibPolyInnLastColSeries K p i) = fibPolyInnLastColMvSeries K p i := by
  ext d
  rw [coeff_polyPowerSeriesToMv, coeff_fibPolyInnLastColMvSeries_eq_coeff_coeff]

end BivariateGeneratingFunctions

section ExponentHelpers

/-- Numerator exponent $\frac{1}{2}(p - i)(p + i - 3)$ appearing in the rational form of
$G_p(x; q)$. -/
def innNumExp (p i : ℕ) : ℕ :=
  (p - i) * (p + i - 3) / 2

/-- Definitional unfolding of `innNumExp`. -/
lemma innNumExp_def (p i : ℕ) : innNumExp p i = (p - i) * (p + i - 3) / 2 := rfl

/-- Denominator exponent $\frac{1}{2}((p - i)(p + i - 3) + 2(i - 1))$ appearing in the rational
form of $G_p(x; q)$. -/
def innDenExp (p i : ℕ) : ℕ :=
  ((p - i) * (p + i - 3) + 2 * (i - 1)) / 2

/-- Definitional unfolding of `innDenExp`. -/
lemma innDenExp_def (p i : ℕ) : innDenExp p i = ((p - i) * (p + i - 3) + 2 * (i - 1)) / 2 := rfl

private lemma even_mul_innNumExp_aux {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    2 ∣ (p - i) * (p + i - 3) := by
  rcases eq_or_lt_of_le hip with rfl | hilt
  · simp
  · have hp2 : 2 ≤ p := by omega
    rcases show (p - i) % 2 = 0 ∨ (p + i - 3) % 2 = 0 by omega with h1 | h2
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _

/-- Exact integer non-truncation identity for `innNumExp` on `1 ≤ i ≤ p`:
$2\,\mathrm{innNumExp}(p, i) = (p - i)(p + i - 3)$ in $\mathbb{Z}$. -/
lemma two_mul_innNumExp_int {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    2 * (innNumExp p i : ℤ) = ((p : ℤ) - i) * ((p : ℤ) + i - 3) := by
  rw [innNumExp_def]
  have hdvd := even_mul_innNumExp_aux hi1 hip
  have hmul : 2 * ((p - i) * (p + i - 3) / 2) = (p - i) * (p + i - 3) :=
    Nat.mul_div_cancel' hdvd
  have hmul_z : (2 : ℤ) * (((p - i) * (p + i - 3) / 2 : ℕ) : ℤ) =
      ((p - i : ℕ) : ℤ) * ((p + i - 3 : ℕ) : ℤ) := by exact_mod_cast hmul
  rw [hmul_z]
  rcases eq_or_lt_of_le hip with rfl | hilt
  · simp
  · rw [show ((p - i : ℕ) : ℤ) = (p : ℤ) - i by omega,
      show ((p + i - 3 : ℕ) : ℤ) = (p : ℤ) + i - 3 by omega]

/-- Exact relation between `innDenExp` and `innNumExp` for `1 ≤ i ≤ p`:
$\mathrm{innDenExp}(p, i) = \mathrm{innNumExp}(p, i) + (i - 1)$. -/
lemma innDenExp_eq_add {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    innDenExp p i = innNumExp p i + (i - 1) := by
  rw [innDenExp_def, innNumExp_def]
  have hdvd := even_mul_innNumExp_aux hi1 hip
  have h2 := Nat.mul_div_cancel' (dvd_add hdvd (dvd_mul_right 2 (i - 1)))
  have h1 := Nat.mul_div_cancel' hdvd
  omega

/-- Exact integer non-truncation identity for `innDenExp` on `1 ≤ i ≤ p`:
$2\,\mathrm{innDenExp}(p, i) = (p - i)(p + i - 3) + 2(i - 1)$ in $\mathbb{Z}$. -/
lemma two_mul_innDenExp_int {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    2 * (innDenExp p i : ℤ) =
      ((p : ℤ) - i) * ((p : ℤ) + i - 3) + 2 * ((i : ℤ) - 1) := by
  rw [innDenExp_eq_add hi1 hip]
  have h1 := two_mul_innNumExp_int hi1 hip
  have hsub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  push_cast
  rw [hsub]
  linarith

/-- At `i = p`, `innNumExp p p = 0`. -/
@[simp]
lemma innNumExp_self (p : ℕ) : innNumExp p p = 0 := by simp [innNumExp_def]

/-- Step recurrence for `innNumExp` (`1 ≤ i < p`):
$(i - 1) + \mathrm{innNumExp}(p, i + 1) = \mathrm{innNumExp}(p, i)$. -/
lemma innNumExp_succ_add_sub_one {p i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    (i - 1) + innNumExp p (i + 1) = innNumExp p i := by
  have h1 := two_mul_innNumExp_int hi1 (le_of_lt hip)
  have h2 := two_mul_innNumExp_int (p := p) (i := i + 1) (by omega) hip
  have hz : (((i - 1 : ℕ) : ℤ) + (innNumExp p (i + 1) : ℤ)) = (innNumExp p i : ℤ) := by
    have hsub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    push_cast at h2 ⊢
    linarith [show ((p : ℤ) - ((i : ℤ) + 1)) * ((p : ℤ) + ((i : ℤ) + 1) - 3) +
        2 * ((i : ℤ) - 1) = ((p : ℤ) - i) * ((p : ℤ) + i - 3) by ring]
  exact_mod_cast hz

/-- Telescoping sum identity for `1 ≤ i ≤ p`:
$\sum_{k = i}^{p - 1} (k - 1) = \mathrm{innNumExp}(p, i)$. -/
lemma sum_Ico_sub_one_eq_innNumExp {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (∑ k ∈ Finset.Ico i p, (k - 1)) = innNumExp p i := by
  have aux : ∀ d j, 1 ≤ j → j ≤ p → j + d = p →
      (∑ k ∈ Finset.Ico j p, (k - 1)) = innNumExp p j := by
    intro d
    induction d with
    | zero =>
      intro j _ _ hd
      have hjp : j = p := by omega
      subst hjp
      simp
    | succ d ih =>
      intro j hj1 hjp hd
      have hlt : j < p := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (j + 1) (by omega) hlt (by omega)]
      exact innNumExp_succ_add_sub_one hj1 hlt
  exact aux (p - i) i hi1 hip (by omega)

end ExponentHelpers

section SystemAndRationalForm

/-- System equation (1) in `(Polynomial K)⟦X⟧` (`1 ≤ p`):
$G_p(x; q) = 1 + \sum_{i=1}^p G_{p,i}(x; q)$. -/
theorem fibPolyInnSeries_eq_one_add_sum (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnSeries K p =
      1 + ∑ i ∈ Finset.Icc 1 p, fibPolyInnLastColSeries K p i := by
  apply PowerSeries.ext
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [coeff_fibPolyInnSeries, fibPolyominoesOfLen_zero, Finset.sum_singleton,
      polyominoInn_empty, pow_zero, map_add, PowerSeries.coeff_one, ite_eq_left rfl, map_sum]
    simp [coeff_fibPolyInnLastColSeries]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [coeff_fibPolyInnSeries, fibPolyominoesOfLen_eq_biUnion_lastCol hp hn,
      Finset.sum_biUnion (fun i hi j hj hij ↦ pairwiseDisjoint_fibPolyominoesLastCol p n hi hj hij),
      map_add, PowerSeries.coeff_one, ite_eq_right hn0, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_fibPolyInnLastColSeries]

/-- System equation (2) in `(Polynomial K)⟦X⟧` (`1 ≤ p`, `1 ≤ i ≤ p - 1`):
$G_{p,i}(x; q) = x q^{i-1} G_{p,i+1}(x; q)$. -/
theorem fibPolyInnLastColSeries_case1 (K : Type*) [CommSemiring K] {p i : ℕ} (hp : 1 ≤ p)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    fibPolyInnLastColSeries K p i =
      PowerSeries.X * PowerSeries.C (Polynomial.X ^ (i - 1)) *
        fibPolyInnLastColSeries K p (i + 1) := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | m
  · simp
  · rcases m with _ | k
    · have hine : i ≠ p := by omega
      rw [coeff_fibPolyInnLastColSeries, fibPolyominoesLastCol_one_of_ne hine, Finset.sum_empty,
        mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        coeff_fibPolyInnLastColSeries, fibPolyominoesLastCol_zero, Finset.sum_empty, mul_zero]
    · have hk : 1 ≤ k + 1 := by omega
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        coeff_fibPolyInnLastColSeries, coeff_fibPolyInnLastColSeries, Finset.mul_sum,
        ← Finset.sum_coe_sort (fibPolyominoesLastCol p (k + 2) i),
        ← Finset.sum_coe_sort (fibPolyominoesLastCol p (k + 1) (i + 1)),
        ← (Equiv.sum_comp (fibPolyLastColCase1Equiv hp hk hi1 hip).symm
          (fun P ↦ (Polynomial.X : Polynomial K) ^ polyominoInn P.1))]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [polyominoInn_fibPolyLastColCase1_symm hp hk hi1 hip Q, pow_add, mul_comm]

/-- System equation (3) in `(Polynomial K)⟦X⟧` (`1 ≤ p`):
$G_{p,p}(x; q) = x + \sum_{i=1}^p x q^{i-1} G_{p,i}(x; q)$. -/
theorem fibPolyInnLastColSeries_case2 (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnLastColSeries K p p =
      PowerSeries.X +
        ∑ i ∈ Finset.Icc 1 p,
          PowerSeries.X * PowerSeries.C (Polynomial.X ^ (i - 1)) *
            fibPolyInnLastColSeries K p i := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | m
  · simp
  · rcases m with _ | k
    · rw [coeff_fibPolyInnLastColSeries, fibPolyominoesLastCol_one_self, Finset.sum_singleton,
        polyominoInn_bargraphCells_singleton, pow_zero, map_add, PowerSeries.coeff_one_X, map_sum]
      have hzero : (∑ i ∈ Finset.Icc 1 p,
          PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (Polynomial.X ^ (i - 1)) *
            fibPolyInnLastColSeries K p i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          coeff_fibPolyInnLastColSeries, fibPolyominoesLastCol_zero, Finset.sum_empty, mul_zero]
      rw [hzero, add_zero]
    · have hk : 1 ≤ k + 1 := by omega
      rw [map_add, PowerSeries.coeff_X, ite_eq_right (by omega : k + 2 ≠ 1), zero_add, map_sum,
        coeff_fibPolyInnLastColSeries, ← Finset.sum_coe_sort (fibPolyominoesLastCol p (k + 2) p),
        ← (Equiv.sum_comp (fibPolyLastColCase2Equiv hp hk).symm
          (fun P ↦ (Polynomial.X : Polynomial K) ^ polyominoInn P.1)), Fintype.sum_sigma]
      have hcongr :
          (∑ j : Finset.Icc 1 p, ∑ Q : fibPolyominoesLastCol p (k + 1) j.1,
            (Polynomial.X : Polynomial K) ^
              polyominoInn (((fibPolyLastColCase2Equiv hp hk).symm ⟨j, Q⟩).1)) =
          ∑ j : Finset.Icc 1 p,
            PowerSeries.coeff (k + 2) (PowerSeries.X * PowerSeries.C (Polynomial.X ^ (j.1 - 1)) *
              fibPolyInnLastColSeries K p j.1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          coeff_fibPolyInnLastColSeries, Finset.mul_sum,
          ← Finset.sum_coe_sort (fibPolyominoesLastCol p (k + 1) j.1)]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [polyominoInn_fibPolyLastColCase2_symm hp hk j Q, pow_add, mul_comm]
      rw [hcongr, Finset.univ_eq_attach]
      exact Finset.sum_attach (Finset.Icc 1 p)
        (fun i ↦ PowerSeries.coeff (k + 2)
          (PowerSeries.X * PowerSeries.C (Polynomial.X ^ (i - 1)) *
            fibPolyInnLastColSeries K p i))

/-- Iterated last-column relation in `(Polynomial K)⟦X⟧` (`1 ≤ i ≤ p`):
$G_{p,i}(x; q) = x^{p-i} q^{\mathrm{innNumExp}(p,i)} G_{p,p}(x; q)$. -/
theorem fibPolyInnLastColSeries_eq_pow_mul_last (K : Type*) [CommSemiring K] {p i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) :
    fibPolyInnLastColSeries K p i =
      PowerSeries.X ^ (p - i) * PowerSeries.C (Polynomial.X ^ innNumExp p i) *
        fibPolyInnLastColSeries K p p := by
  have aux : ∀ d j, 1 ≤ j → j ≤ p → j + d = p →
      fibPolyInnLastColSeries K p j =
        PowerSeries.X ^ (p - j) * PowerSeries.C (Polynomial.X ^ innNumExp p j) *
          fibPolyInnLastColSeries K p p := by
    intro d
    induction d with
    | zero =>
      intro j _ _ hd
      have hjp : j = p := by omega
      subst hjp
      simp
    | succ d ih =>
      intro j hj1 hjp hd
      have hp : 1 ≤ p := by omega
      have hlt : j < p := by omega
      have hjp1 : j ≤ p - 1 := by omega
      rw [fibPolyInnLastColSeries_case1 K hp hj1 hjp1, ih (j + 1) (by omega) hlt (by omega)]
      have hpow_x : p - j = 1 + (p - (j + 1)) := by omega
      have hpow_q : innNumExp p j = (j - 1) + innNumExp p (j + 1) :=
        (innNumExp_succ_add_sub_one hj1 hlt).symm
      rw [hpow_x, hpow_q, pow_add, pow_one, pow_add, map_mul]
      ring
  exact aux (p - i) i hi1 hip (by omega)

/-- System equation (1) in `MvPowerSeries (Fin 2) K` (`1 ≤ p`):
$G_p(x; q) = 1 + \sum_{i=1}^p G_{p,i}(x; q)$. -/
theorem fibPolyInnMvSeries_eq_one_add_sum (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnMvSeries K p =
      1 + ∑ i ∈ Finset.Icc 1 p, fibPolyInnLastColMvSeries K p i := by
  have h := congrArg (polyPowerSeriesToMv K) (fibPolyInnSeries_eq_one_add_sum K hp)
  simpa only [polyPowerSeriesToMv_fibPolyInnSeries, map_add, map_one, map_sum,
    polyPowerSeriesToMv_fibPolyInnLastColSeries] using h

/-- System equation (2) in `MvPowerSeries (Fin 2) K` (`1 ≤ p`, `1 ≤ i ≤ p - 1`):
$G_{p,i}(x; q) = x q^{i-1} G_{p,i+1}(x; q)$. -/
theorem fibPolyInnLastColMvSeries_case1 (K : Type*) [CommSemiring K] {p i : ℕ} (hp : 1 ≤ p)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    fibPolyInnLastColMvSeries K p i =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (i - 1) *
        fibPolyInnLastColMvSeries K p (i + 1) := by
  have h := congrArg (polyPowerSeriesToMv K) (fibPolyInnLastColSeries_case1 K hp hi1 hip)
  simpa only [polyPowerSeriesToMv_fibPolyInnLastColSeries, map_mul, polyPowerSeriesToMv_X,
    polyPowerSeriesToMv_C_X_pow] using h

/-- System equation (3) in `MvPowerSeries (Fin 2) K` (`1 ≤ p`):
$G_{p,p}(x; q) = x + \sum_{i=1}^p x q^{i-1} G_{p,i}(x; q)$. -/
theorem fibPolyInnLastColMvSeries_case2 (K : Type*) [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnLastColMvSeries K p p =
      MvPowerSeries.X 0 +
        ∑ i ∈ Finset.Icc 1 p,
          MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (i - 1) *
            fibPolyInnLastColMvSeries K p i := by
  have h := congrArg (polyPowerSeriesToMv K) (fibPolyInnLastColSeries_case2 K hp)
  simpa only [polyPowerSeriesToMv_fibPolyInnLastColSeries, map_add, map_sum, map_mul,
    polyPowerSeriesToMv_X, polyPowerSeriesToMv_C_X_pow] using h

/-- Iterated last-column relation in `MvPowerSeries (Fin 2) K` (`1 ≤ i ≤ p`):
$G_{p,i}(x; q) = x^{p-i} q^{\mathrm{innNumExp}(p,i)} G_{p,p}(x; q)$. -/
theorem fibPolyInnLastColMvSeries_eq_pow_mul_last (K : Type*) [CommSemiring K] {p i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) :
    fibPolyInnLastColMvSeries K p i =
      MvPowerSeries.X 0 ^ (p - i) * MvPowerSeries.X 1 ^ innNumExp p i *
        fibPolyInnLastColMvSeries K p p := by
  have h := congrArg (polyPowerSeriesToMv K) (fibPolyInnLastColSeries_eq_pow_mul_last K hi1 hip)
  rw [polyPowerSeriesToMv_fibPolyInnLastColSeries, map_mul, map_mul, map_pow,
    polyPowerSeriesToMv_X, polyPowerSeriesToMv_C_X_pow,
    polyPowerSeriesToMv_fibPolyInnLastColSeries] at h
  exact h

/-- Numerator sum $\sum_{i=1}^p x^{p - i + 1} q^{\mathrm{innNumExp}(p, i)}$ in
`(Polynomial K)⟦X⟧`. -/
noncomputable def innNumSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    PowerSeries (Polynomial K) :=
  ∑ i ∈ Finset.Icc 1 p, PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innNumExp p i)

/-- Definitional unfolding of `innNumSeries`. -/
lemma innNumSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    innNumSeries K p =
      ∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innNumExp p i) :=
  rfl

/-- Denominator series $1 - \sum_{i=1}^p x^{p - i + 1} q^{\mathrm{innDenExp}(p, i)}$ in
`(Polynomial K)⟦X⟧`. -/
noncomputable def innDenSeries (K : Type*) [CommRing K] (p : ℕ) :
    PowerSeries (Polynomial K) :=
  1 - ∑ i ∈ Finset.Icc 1 p,
    PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innDenExp p i)

/-- Definitional unfolding of `innDenSeries`. -/
lemma innDenSeries_def (K : Type*) [CommRing K] (p : ℕ) :
    innDenSeries K p =
      1 - ∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innDenExp p i) :=
  rfl

/-- Numerator sum $\sum_{i=1}^p x^{p - i + 1} q^{\mathrm{innNumExp}(p, i)}$ in
`MvPowerSeries (Fin 2) K`. -/
noncomputable def innMvNum (K : Type*) [CommRing K] (p : ℕ) : MvPowerSeries (Fin 2) K :=
  ∑ i ∈ Finset.Icc 1 p, MvPowerSeries.X 0 ^ (p - i + 1) * MvPowerSeries.X 1 ^ innNumExp p i

/-- Definitional unfolding of `innMvNum`. -/
lemma innMvNum_def (K : Type*) [CommRing K] (p : ℕ) :
    innMvNum K p =
      ∑ i ∈ Finset.Icc 1 p,
        MvPowerSeries.X 0 ^ (p - i + 1) * MvPowerSeries.X 1 ^ innNumExp p i :=
  rfl

/-- Denominator series $1 - \sum_{i=1}^p x^{p - i + 1} q^{\mathrm{innDenExp}(p, i)}$ in
`MvPowerSeries (Fin 2) K`. -/
noncomputable def innMvDen (K : Type*) [CommRing K] (p : ℕ) : MvPowerSeries (Fin 2) K :=
  1 - ∑ i ∈ Finset.Icc 1 p, MvPowerSeries.X 0 ^ (p - i + 1) * MvPowerSeries.X 1 ^ innDenExp p i

/-- Definitional unfolding of `innMvDen`. -/
lemma innMvDen_def (K : Type*) [CommRing K] (p : ℕ) :
    innMvDen K p =
      1 - ∑ i ∈ Finset.Icc 1 p,
        MvPowerSeries.X 0 ^ (p - i + 1) * MvPowerSeries.X 1 ^ innDenExp p i :=
  rfl

/-- `polyPowerSeriesToMv` maps `innNumSeries K p` to `innMvNum K p`. -/
@[simp]
lemma polyPowerSeriesToMv_innNumSeries (K : Type*) [CommRing K] (p : ℕ) :
    polyPowerSeriesToMv K (innNumSeries K p) = innMvNum K p := by
  rw [innNumSeries_def, innMvNum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, polyPowerSeriesToMv_X, polyPowerSeriesToMv_C_X_pow]

/-- `polyPowerSeriesToMv` maps `innDenSeries K p` to `innMvDen K p`. -/
@[simp]
lemma polyPowerSeriesToMv_innDenSeries (K : Type*) [CommRing K] (p : ℕ) :
    polyPowerSeriesToMv K (innDenSeries K p) = innMvDen K p := by
  rw [innDenSeries_def, innMvDen_def, map_sub, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, polyPowerSeriesToMv_X, polyPowerSeriesToMv_C_X_pow]

/-- The constant coefficient of `innMvDen K p` equals `1`. -/
@[simp]
lemma constantCoeff_innMvDen (K : Type*) [CommRing K] (p : ℕ) :
    MvPowerSeries.constantCoeff (innMvDen K p) = 1 := by
  rw [innMvDen_def, map_sub, map_one, map_sum, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero _), zero_mul]

/-- Invertibility guard: the constant coefficient of `innMvDen K p` is nonzero in any
nontrivial commutative ring. -/
lemma innMvDen_constantCoeff_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (p : ℕ) :
    MvPowerSeries.constantCoeff (innMvDen K p) ≠ 0 := by
  rw [constantCoeff_innMvDen]
  exact one_ne_zero

/-- Cross-multiplied last-column identity in `(Polynomial K)⟦X⟧` (`1 ≤ p`):
$G_{p,p}(x; q) \cdot D_p(x; q) = x$. -/
lemma fibPolyInnLastColSeries_last_mul_innDenSeries (K : Type*) [CommRing K] {p : ℕ}
    (hp : 1 ≤ p) :
    fibPolyInnLastColSeries K p p * innDenSeries K p = PowerSeries.X := by
  have hcase2 := fibPolyInnLastColSeries_case2 K hp
  have hsum :
      (∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X * PowerSeries.C (Polynomial.X ^ (i - 1)) *
          fibPolyInnLastColSeries K p i) =
      (∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innDenExp p i)) *
        fibPolyInnLastColSeries K p p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_icc := Finset.mem_Icc.mp hi
    rw [fibPolyInnLastColSeries_eq_pow_mul_last K hi_icc.1 hi_icc.2,
      innDenExp_eq_add hi_icc.1 hi_icc.2, add_comm (innNumExp p i) (i - 1),
      pow_add, pow_add, pow_one, map_mul]
    ring
  rw [hsum] at hcase2
  rw [innDenSeries_def]
  calc fibPolyInnLastColSeries K p p *
        (1 - ∑ i ∈ Finset.Icc 1 p,
          PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innDenExp p i))
      = fibPolyInnLastColSeries K p p -
          (∑ i ∈ Finset.Icc 1 p,
            PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ innDenExp p i)) *
            fibPolyInnLastColSeries K p p := by ring
    _ = PowerSeries.X := by nth_rw 1 [hcase2]; ring

/-- Cross-multiplied generating-function identity in `(Polynomial K)⟦X⟧` (`1 ≤ p`):
$G_p(x; q) \cdot D_p(x; q) = D_p(x; q) + N_p(x; q)$. -/
theorem fibPolyInnSeries_mul_innDenSeries (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnSeries K p * innDenSeries K p = innDenSeries K p + innNumSeries K p := by
  have hG := fibPolyInnSeries_eq_one_add_sum K hp
  have hsum :
      (∑ i ∈ Finset.Icc 1 p, fibPolyInnLastColSeries K p i) =
      (∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X ^ (p - i) * PowerSeries.C (Polynomial.X ^ innNumExp p i)) *
        fibPolyInnLastColSeries K p p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_icc := Finset.mem_Icc.mp hi
    exact fibPolyInnLastColSeries_eq_pow_mul_last K hi_icc.1 hi_icc.2
  have hnum :
      (∑ i ∈ Finset.Icc 1 p,
        PowerSeries.X ^ (p - i) * PowerSeries.C (Polynomial.X ^ innNumExp p i)) *
        PowerSeries.X = innNumSeries K p := by
    rw [Finset.sum_mul, innNumSeries_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hG, hsum, add_mul, one_mul, mul_assoc, fibPolyInnLastColSeries_last_mul_innDenSeries K hp,
    hnum]

/-- Cross-multiplied bivariate identity in `MvPowerSeries (Fin 2) K` (`1 ≤ p`):
$G_p(x; q) \cdot D_p(x; q) = D_p(x; q) + N_p(x; q)$. -/
theorem fibPolyInnMvSeries_mul_innMvDen (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnMvSeries K p * innMvDen K p = innMvDen K p + innMvNum K p := by
  have h := congrArg (polyPowerSeriesToMv K) (fibPolyInnSeries_mul_innDenSeries K hp)
  simpa only [map_mul, map_add, polyPowerSeriesToMv_fibPolyInnSeries,
    polyPowerSeriesToMv_innDenSeries, polyPowerSeriesToMv_innNumSeries] using h

/-- Rational formula for the bivariate inner-point generating function $G_p(x; q)$ (`1 ≤ p`,
`[Field K]`):
$G_p(x; q) = 1 + \frac{\sum_{i=1}^p x^{p-i+1} q^{\mathrm{innNumExp}(p, i)}}
{1 - \sum_{i=1}^p x^{p-i+1} q^{\mathrm{innDenExp}(p, i)}}$. -/
theorem fibPolyInnMvSeries_eq_rat (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    fibPolyInnMvSeries K p = 1 + innMvNum K p * (innMvDen K p)⁻¹ := by
  have hnz := innMvDen_constantCoeff_ne_zero K p
  have hfrac : fibPolyInnMvSeries K p = (innMvDen K p + innMvNum K p) * (innMvDen K p)⁻¹ :=
    (MvPowerSeries.eq_mul_inv_iff_mul_eq hnz).mpr (fibPolyInnMvSeries_mul_innMvDen K hp)
  rw [hfrac, add_mul, MvPowerSeries.mul_inv_cancel _ hnz]

private lemma fibPolyInnMvSeries_eq_rat_of_eq (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p)
    {num den : MvPowerSeries (Fin 2) K}
    (hden : innMvDen K p = den) (hnum : innMvDen K p + innMvNum K p = num) :
    fibPolyInnMvSeries K p = num * den⁻¹ := by
  have hnz : MvPowerSeries.constantCoeff den ≠ 0 := by
    rw [← hden]; exact innMvDen_constantCoeff_ne_zero K p
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq hnz, ← hden, ← hnum]
  exact fibPolyInnMvSeries_mul_innMvDen K hp

/-- Explicit rational specialization for $p = 2$:
$G_2(x; q) = \frac{1 + x(1 - q)}{1 - x(q + x)}$. -/
theorem fibPolyInnMvSeries_two_eq_rat (K : Type*) [Field K] :
    let x : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0
    let q : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1
    fibPolyInnMvSeries K 2 = (1 + x * (1 - q)) * (1 - x * (q + x))⁻¹ := by
  intro x q
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hn1 : innNumExp 2 1 = 0 := by decide
  have hn2 : innNumExp 2 2 = 0 := by decide
  have hd1 : innDenExp 2 1 = 0 := by decide
  have hd2 : innDenExp 2 2 = 1 := by decide
  have hden : innMvDen K 2 = 1 - x * (q + x) := by
    rw [innMvDen_def, hIcc, Finset.sum_pair (by decide), hd1, hd2]
    change 1 - (x ^ (2 - 1 + 1) * q ^ 0 + x ^ (2 - 2 + 1) * q ^ 1) = 1 - x * (q + x)
    ring
  have hnum : innMvDen K 2 + innMvNum K 2 = 1 + x * (1 - q) := by
    rw [innMvNum_def, hIcc, Finset.sum_pair (by decide), hn1, hn2, hden]
    change (1 - x * (q + x)) + (x ^ (2 - 1 + 1) * q ^ 0 + x ^ (2 - 2 + 1) * q ^ 0) =
      1 + x * (1 - q)
    ring
  exact fibPolyInnMvSeries_eq_rat_of_eq K (by omega) hden hnum

/-- Explicit rational specialization for $p = 3$:
$G_3(x; q) = \frac{1 + (1 - q^2) x + (1 - q) q x^2}{1 - q x^3 - q^2 x(1 + x)}$. -/
theorem fibPolyInnMvSeries_three_eq_rat (K : Type*) [Field K] :
    let x : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0
    let q : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1
    fibPolyInnMvSeries K 3 =
      (1 + (1 - q ^ 2) * x + (1 - q) * q * x ^ 2) *
        (1 - q * x ^ 3 - q ^ 2 * x * (1 + x))⁻¹ := by
  intro x q
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hn1 : innNumExp 3 1 = 1 := by decide
  have hn2 : innNumExp 3 2 = 1 := by decide
  have hn3 : innNumExp 3 3 = 0 := by decide
  have hd1 : innDenExp 3 1 = 1 := by decide
  have hd2 : innDenExp 3 2 = 2 := by decide
  have hd3 : innDenExp 3 3 = 2 := by decide
  have hden : innMvDen K 3 = 1 - q * x ^ 3 - q ^ 2 * x * (1 + x) := by
    rw [innMvDen_def, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hd1, hd2, hd3]
    change 1 - (x ^ (3 - 1 + 1) * q ^ 1 + (x ^ (3 - 2 + 1) * q ^ 2 +
        x ^ (3 - 3 + 1) * q ^ 2)) = 1 - q * x ^ 3 - q ^ 2 * x * (1 + x)
    ring
  have hnum : innMvDen K 3 + innMvNum K 3 = 1 + (1 - q ^ 2) * x + (1 - q) * q * x ^ 2 := by
    rw [innMvNum_def, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hn1, hn2, hn3, hden]
    change (1 - q * x ^ 3 - q ^ 2 * x * (1 + x)) +
        (x ^ (3 - 1 + 1) * q ^ 1 + (x ^ (3 - 2 + 1) * q ^ 1 + x ^ (3 - 3 + 1) * q ^ 0)) =
      1 + (1 - q ^ 2) * x + (1 - q) * q * x ^ 2
    ring
  exact fibPolyInnMvSeries_eq_rat_of_eq K (by omega) hden hnum

/-- Explicit rational specialization for $p = 4$:
$G_4(x; q) = \frac{1 + (1 - q^3) x + q^2(1 - q^2) x^2 + (1 - q) q^3 x^3}
{1 - q^4 x^2(1 + x) - q^3(x + x^4)}$. -/
theorem fibPolyInnMvSeries_four_eq_rat (K : Type*) [Field K] :
    let x : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0
    let q : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1
    fibPolyInnMvSeries K 4 =
      (1 + (1 - q ^ 3) * x + q ^ 2 * (1 - q ^ 2) * x ^ 2 + (1 - q) * q ^ 3 * x ^ 3) *
        (1 - q ^ 4 * x ^ 2 * (1 + x) - q ^ 3 * (x + x ^ 4))⁻¹ := by
  intro x q
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hn1 : innNumExp 4 1 = 3 := by decide
  have hn2 : innNumExp 4 2 = 3 := by decide
  have hn3 : innNumExp 4 3 = 2 := by decide
  have hn4 : innNumExp 4 4 = 0 := by decide
  have hd1 : innDenExp 4 1 = 3 := by decide
  have hd2 : innDenExp 4 2 = 4 := by decide
  have hd3 : innDenExp 4 3 = 4 := by decide
  have hd4 : innDenExp 4 4 = 3 := by decide
  have hden : innMvDen K 4 = 1 - q ^ 4 * x ^ 2 * (1 + x) - q ^ 3 * (x + x ^ 4) := by
    rw [innMvDen_def, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hd1, hd2, hd3, hd4]
    change 1 - (x ^ (4 - 1 + 1) * q ^ 3 + (x ^ (4 - 2 + 1) * q ^ 4 +
        (x ^ (4 - 3 + 1) * q ^ 4 + x ^ (4 - 4 + 1) * q ^ 3))) =
      1 - q ^ 4 * x ^ 2 * (1 + x) - q ^ 3 * (x + x ^ 4)
    ring
  have hnum : innMvDen K 4 + innMvNum K 4 =
      1 + (1 - q ^ 3) * x + q ^ 2 * (1 - q ^ 2) * x ^ 2 + (1 - q) * q ^ 3 * x ^ 3 := by
    rw [innMvNum_def, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hn1, hn2, hn3, hn4, hden]
    change (1 - q ^ 4 * x ^ 2 * (1 + x) - q ^ 3 * (x + x ^ 4)) +
        (x ^ (4 - 1 + 1) * q ^ 3 + (x ^ (4 - 2 + 1) * q ^ 3 +
          (x ^ (4 - 3 + 1) * q ^ 2 + x ^ (4 - 4 + 1) * q ^ 0))) =
      1 + (1 - q ^ 3) * x + q ^ 2 * (1 - q ^ 2) * x ^ 2 + (1 - q) * q ^ 3 * x ^ 3
    ring
  exact fibPolyInnMvSeries_eq_rat_of_eq K (by omega) hden hnum

private lemma fibWordsOfLen_four_three_eq :
    fibWordsOfLen 4 3 = {[4, 3, 2], [4, 3, 4], [4, 4, 3], [4, 4, 4]} := by
  ext u
  simp only [mem_fibWordsOfLen, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hlen⟩
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hrest : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hrest
      have ha : a = 4 := (isFibWord_cons_iff.mp hu).1
      subst ha
      have hch := (isFibWord_cons_iff.mp hu).2
      have h1 := (List.isChain_cons_cons.mp hch).1
      have h2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      rcases h1 with ⟨_, _⟩ | ⟨_, _, rfl | rfl⟩
      · omega
      · rcases h2 with ⟨_, _⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
      · rcases h2 with ⟨_, _⟩ | ⟨_, _, rfl | rfl⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Explicit verification of the $x^3$ coefficient of $G_4(x; q)$:
$[x^3]\, G_4(x; q) = q^3 + q^4 + q^5 + q^6$. -/
theorem coeff_three_fibPolyInnSeries_four (K : Type*) [CommSemiring K] :
    PowerSeries.coeff 3 (fibPolyInnSeries K 4) =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [coeff_fibPolyInnSeries, fibPolyominoesOfLen_def,
    Finset.sum_image (injOn_bargraphCells_fibWordsOfLen (by omega) 3),
    fibWordsOfLen_four_three_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),
    show polyominoInn (bargraphCells [4, 3, 2]) = 3 by rw [polyominoInn_bargraphCells]; decide,
    show polyominoInn (bargraphCells [4, 3, 4]) = 4 by rw [polyominoInn_bargraphCells]; decide,
    show polyominoInn (bargraphCells [4, 4, 3]) = 5 by rw [polyominoInn_bargraphCells]; decide,
    show polyominoInn (bargraphCells [4, 4, 4]) = 6 by rw [polyominoInn_bargraphCells]; decide]
  ring

end SystemAndRationalForm

section TotalInnerPointsAndPick

/-- Univariate formal power series $I_p(x) = \sum_{n \ge 0} i_p(n) x^n$ enumerating the total
number of inner points across all length-$n$ $p$-Fibonacci polyominoes. -/
noncomputable def totalInnSeries (K : Type*) [CommSemiring K] (p : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (totalInn p n : K)

/-- Definitional unfolding of `totalInnSeries`. -/
lemma totalInnSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    totalInnSeries K p = PowerSeries.mk fun n ↦ (totalInn p n : K) := rfl

/-- Coefficient formula for `totalInnSeries`. -/
@[simp]
lemma coeff_totalInnSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (totalInnSeries K p) = (totalInn p n : K) :=
  PowerSeries.coeff_mk n _

private noncomputable def qDeriv (K : Type*) [CommSemiring K]
    (f : PowerSeries (Polynomial K)) : PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n f)

private lemma coeff_qDeriv (K : Type*) [CommSemiring K]
    (f : PowerSeries (Polynomial K)) (n : ℕ) :
    PowerSeries.coeff n (qDeriv K f) = Polynomial.derivative (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk n _

private lemma qDeriv_add (K : Type*) [CommSemiring K] (f g : PowerSeries (Polynomial K)) :
    qDeriv K (f + g) = qDeriv K f + qDeriv K g := by
  apply PowerSeries.ext; intro n; simp [coeff_qDeriv]

private lemma qDeriv_sum (K : Type*) [CommSemiring K] {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (Polynomial K)) :
    qDeriv K (∑ i ∈ s, f i) = ∑ i ∈ s, qDeriv K (f i) := by
  apply PowerSeries.ext; intro n; simp [coeff_qDeriv]

private lemma qDeriv_sub (K : Type*) [CommRing K] (f g : PowerSeries (Polynomial K)) :
    qDeriv K (f - g) = qDeriv K f - qDeriv K g := by
  apply PowerSeries.ext; intro n; simp [coeff_qDeriv]

private lemma qDeriv_mul (K : Type*) [CommSemiring K] (f g : PowerSeries (Polynomial K)) :
    qDeriv K (f * g) = qDeriv K f * g + f * qDeriv K g := by
  apply PowerSeries.ext; intro n
  simp only [coeff_qDeriv, PowerSeries.coeff_mul, map_add, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

private lemma qDeriv_X_pow (K : Type*) [CommSemiring K] (m : ℕ) :
    qDeriv K (PowerSeries.X ^ m) = 0 := by
  apply PowerSeries.ext; intro n
  rw [coeff_qDeriv, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma qDeriv_C_X_pow (K : Type*) [CommSemiring K] (k : ℕ) :
    qDeriv K (PowerSeries.C (Polynomial.X ^ k)) =
      PowerSeries.C (Polynomial.C (k : K) * Polynomial.X ^ (k - 1)) := by
  apply PowerSeries.ext; intro n
  rw [coeff_qDeriv, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · exact Polynomial.derivative_X_pow (R := K) k
  · simp

/-- Derivative specialization identity:
$I_p(x) = \left.\frac{\partial G_p(x; q)}{\partial q}\right|_{q=1}$. -/
theorem totalInnSeries_eq_pderiv_eval_one (K : Type*) [CommSemiring K] (p : ℕ) :
    totalInnSeries K p =
      PowerSeries.map (Polynomial.evalRingHom 1)
        (PowerSeries.mk fun n ↦
          Polynomial.derivative (PowerSeries.coeff n (fibPolyInnSeries K p))) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_totalInnSeries, totalInn_def, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom, coeff_fibPolyInnSeries, Polynomial.derivative_sum,
    Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X_pow, one_pow, mul_one]

/-- Coefficientwise compatibility between `MvPowerSeries.pderiv 1 (fibPolyInnMvSeries K p)` and
differentiating `fibPolyInnSeries K p` with respect to `q`. -/
theorem coeff_pderiv_fibPolyInnMvSeries (K : Type*) [CommSemiring K] (p n m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m)
        (MvPowerSeries.pderiv 1 (fibPolyInnMvSeries K p)) =
      (Polynomial.derivative (PowerSeries.coeff n (fibPolyInnSeries K p))).coeff m := by
  rw [MvPowerSeries.coeff_pderiv, Polynomial.coeff_derivative]
  have hsingle : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) 1 = m := by simp
  have hadd :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) +
        Finsupp.single (1 : Fin 2) 1 =
      Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) (m + 1) := by
    rw [add_assoc, ← Finsupp.single_add]
  rw [hsingle, hadd, coeff_fibPolyInnMvSeries_eq_coeff_coeff]
  have hd0 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) (m + 1)) 0 = n := by simp
  have hd1 :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) (m + 1)) 1 = m + 1 := by
    simp
  rw [hd0, hd1]

/-- Compatibility of `polyPowerSeriesToMv` with the $q$-partial derivative on
`fibPolyInnSeries K p` and `MvPowerSeries.pderiv 1 (fibPolyInnMvSeries K p)`. -/
theorem polyPowerSeriesToMv_pderiv_fibPolyInnSeries (K : Type*) [CommSemiring K] (p : ℕ) :
    polyPowerSeriesToMv K
        (PowerSeries.mk fun n ↦
          Polynomial.derivative (PowerSeries.coeff n (fibPolyInnSeries K p))) =
      MvPowerSeries.pderiv 1 (fibPolyInnMvSeries K p) := by
  apply MvPowerSeries.ext
  intro d
  have hd : d = Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) :=
    fin_two_finsupp_eq_iff.mpr ⟨by simp, by simp⟩
  rw [coeff_polyPowerSeriesToMv, PowerSeries.coeff_mk, ← coeff_pderiv_fibPolyInnMvSeries K p]
  congr 2
  exact hd.symm

private lemma Icc_one_succ (p : ℕ) :
    Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma succ_notMem_Icc_one (p : ℕ) : p + 1 ∉ Finset.Icc 1 p := by
  simp only [Finset.mem_Icc, not_and, not_le]; omega

private lemma one_sub_X_mul_sum_X_pow (K : Type*) [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) * (∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) =
      PowerSeries.X - PowerSeries.X ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Icc_one_succ, Finset.sum_insert (succ_notMem_Icc_one p), mul_add, ih,
      pow_succ (PowerSeries.X : PowerSeries K) (p + 1)]
    ring

private lemma one_sub_X_mul_sum_mul_X_pow (K : Type*) [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) *
        (∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j) =
      (∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) -
        (p : PowerSeries K) * PowerSeries.X ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Icc_one_succ, Finset.sum_insert (succ_notMem_Icc_one p),
      Finset.sum_insert (succ_notMem_Icc_one p), mul_add, ih]
    push_cast
    rw [pow_succ (PowerSeries.X : PowerSeries K) (p + 1)]
    ring

private lemma one_sub_X_mul_sum_sq_mul_X_pow (K : Type*) [CommRing K] (p : ℕ) :
    (1 - (PowerSeries.X : PowerSeries K)) *
        (∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) ^ 2 * PowerSeries.X ^ j) =
      2 * (∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j) -
        (∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) -
        (p : PowerSeries K) ^ 2 * PowerSeries.X ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Icc_one_succ, Finset.sum_insert (succ_notMem_Icc_one p),
      Finset.sum_insert (succ_notMem_Icc_one p),
      Finset.sum_insert (succ_notMem_Icc_one p), mul_add, ih]
    push_cast
    rw [pow_succ (PowerSeries.X : PowerSeries K) (p + 1)]
    ring

private lemma sum_Icc_reindex_rev {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.Icc 1 p, f i) = ∑ j ∈ Finset.Icc 1 p, f (p + 1 - j) :=
  Finset.sum_nbij' (fun i ↦ p + 1 - i) (fun j ↦ p + 1 - j)
    (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
    (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
    (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi; congr 1; omega)

private lemma evalOneSeries_sum_exp (K : Type*) [CommRing K] (p : ℕ) (e : ℕ → ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1)
        (∑ i ∈ Finset.Icc 1 p,
          PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ e i)) =
      ∑ j ∈ Finset.Icc 1 p, (PowerSeries.X : PowerSeries K) ^ j := by
  rw [map_sum, sum_Icc_reindex_rev p]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  rw [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_X_pow, one_pow, map_one, mul_one,
    show p - (p + 1 - j) + 1 = j by omega]

private lemma evalDeriv_sum_exp (K : Type*) [CommRing K] (p : ℕ) (e : ℕ → ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1)
        (qDeriv K (∑ i ∈ Finset.Icc 1 p,
          PowerSeries.X ^ (p - i + 1) * PowerSeries.C (Polynomial.X ^ e i))) =
      ∑ j ∈ Finset.Icc 1 p, (e (p + 1 - j) : PowerSeries K) * PowerSeries.X ^ j := by
  rw [qDeriv_sum, map_sum, sum_Icc_reindex_rev p]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  rw [qDeriv_mul, qDeriv_X_pow, zero_mul, zero_add, qDeriv_C_X_pow, map_mul, map_pow,
    PowerSeries.map_X, PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X_pow, one_pow, mul_one, map_natCast,
    show p - (p + 1 - j) + 1 = j by omega, mul_comm]

private lemma two_mul_evalDeriv_innNumSeries (K : Type*) [CommRing K] (p : ℕ) :
    2 * PowerSeries.map (Polynomial.evalRingHom 1) (qDeriv K (innNumSeries K p)) =
      -(∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) ^ 2 * PowerSeries.X ^ j) +
        (2 * (p : PowerSeries K) - 1) *
          (∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j) -
        (2 * (p : PowerSeries K) - 2) * (∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) := by
  rw [innNumSeries_def, evalDeriv_sum_exp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  have hz : 2 * (innNumExp p (p + 1 - j) : ℤ) =
      -(j : ℤ) ^ 2 + (2 * (p : ℤ) - 1) * j - (2 * (p : ℤ) - 2) := by
    have h2 := two_mul_innNumExp_int (p := p) (i := p + 1 - j) (by omega) (by omega)
    have hcast : ((p + 1 - j : ℕ) : ℤ) = (p : ℤ) + 1 - j := by omega
    rw [hcast] at h2
    linarith [show ((p : ℤ) - ((p : ℤ) + 1 - j)) * ((p : ℤ) + ((p : ℤ) + 1 - j) - 3) =
        -(j : ℤ) ^ 2 + (2 * (p : ℤ) - 1) * j - (2 * (p : ℤ) - 2) by ring]
  have hcastPS := congrArg (Int.castRingHom (PowerSeries K)) hz
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_natCast, map_ofNat, map_one]
    at hcastPS
  calc 2 * ((innNumExp p (p + 1 - j) : PowerSeries K) * PowerSeries.X ^ j)
      = (2 * (innNumExp p (p + 1 - j) : PowerSeries K)) * PowerSeries.X ^ j := by ring
    _ = (-(j : PowerSeries K) ^ 2 + (2 * (p : PowerSeries K) - 1) * (j : PowerSeries K) -
          (2 * (p : PowerSeries K) - 2)) * PowerSeries.X ^ j := by rw [hcastPS]
    _ = _ := by ring

private lemma neg_two_mul_evalDeriv_innDenSeries (K : Type*) [CommRing K] (p : ℕ) :
    -(2 * PowerSeries.map (Polynomial.evalRingHom 1) (qDeriv K (innDenSeries K p))) =
      -(∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) ^ 2 * PowerSeries.X ^ j) +
        (2 * (p : PowerSeries K) - 3) *
          (∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * PowerSeries.X ^ j) +
        2 * (∑ j ∈ Finset.Icc 1 p, PowerSeries.X ^ j) := by
  have hq1 : qDeriv K (1 : PowerSeries (Polynomial K)) = 0 := by
    apply PowerSeries.ext; intro n; rw [coeff_qDeriv, PowerSeries.coeff_one]; split_ifs <;> simp
  rw [innDenSeries_def, qDeriv_sub, hq1, zero_sub, map_neg, evalDeriv_sum_exp, mul_neg, neg_neg,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  have hz : 2 * (innDenExp p (p + 1 - j) : ℤ) =
      -(j : ℤ) ^ 2 + (2 * (p : ℤ) - 3) * j + 2 := by
    have h2 := two_mul_innDenExp_int (p := p) (i := p + 1 - j) (by omega) (by omega)
    have hcast : ((p + 1 - j : ℕ) : ℤ) = (p : ℤ) + 1 - j := by omega
    rw [hcast] at h2
    linarith [show ((p : ℤ) - ((p : ℤ) + 1 - j)) * ((p : ℤ) + ((p : ℤ) + 1 - j) - 3) +
        2 * (((p : ℤ) + 1 - j) - 1) =
        -(j : ℤ) ^ 2 + (2 * (p : ℤ) - 3) * j + 2 by ring]
  have hcastPS := congrArg (Int.castRingHom (PowerSeries K)) hz
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_natCast, map_ofNat]
    at hcastPS
  calc 2 * ((innDenExp p (p + 1 - j) : PowerSeries K) * PowerSeries.X ^ j)
      = (2 * (innDenExp p (p + 1 - j) : PowerSeries K)) * PowerSeries.X ^ j := by ring
    _ = (-(j : PowerSeries K) ^ 2 + (2 * (p : PowerSeries K) - 3) * (j : PowerSeries K) + 2) *
          PowerSeries.X ^ j := by rw [hcastPS]
    _ = _ := by ring

/-- Constant-term invertibility guard for the denominator of $I_p(x)$:
the constant coefficient of `2 * (-1 + X) * (1 - 2 * X + X ^ (p + 1)) ^ 2` equals `-2`. -/
@[simp]
lemma constantCoeff_totalInnDen (K : Type*) [CommRing K] (p : ℕ) :
    PowerSeries.constantCoeff
        (2 * (-1 + (PowerSeries.X : PowerSeries K)) *
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2) = -2 := by
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_ofNat, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero p)]
  ring

/-- Non-vanishing constant-term guard for the denominator of $I_p(x)$ over a characteristic-zero
field. -/
lemma totalInnDen_constantCoeff_ne_zero (K : Type*) [Field K] [CharZero K] (p : ℕ) :
    PowerSeries.constantCoeff
        (2 * (-1 + (PowerSeries.X : PowerSeries K)) *
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2) ≠ 0 := by
  rw [constantCoeff_totalInnDen K p]
  norm_num

/-- Cross-multiplied generating-function identity for total inner points (`1 ≤ p`, `[CommRing K]`):
$2(-1 + x)(1 - 2x + x^{p+1})^2 I_p(x) = x(\cdots)$. -/
theorem two_mul_totalInnDen_mul_totalInnSeries (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    2 * (-1 + (PowerSeries.X : PowerSeries K)) *
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2 * totalInnSeries K p =
      PowerSeries.X *
        (PowerSeries.C (6 - 4 * (p : K)) * PowerSeries.X -
          PowerSeries.C (2 - 4 * (p : K)) * PowerSeries.X ^ 2 -
          PowerSeries.C ((3 - (p : K)) * (p : K)) * PowerSeries.X ^ p -
          PowerSeries.C (2 * (2 - (p : K)) ^ 2) * PowerSeries.X ^ (p + 1) +
          PowerSeries.C (2 - 5 * (p : K) + (p : K) ^ 2) * PowerSeries.X ^ (p + 2) +
          2 * PowerSeries.X ^ (2 * p + 1)) := by
  set X : PowerSeries K := PowerSeries.X
  set Ap : PowerSeries K := ∑ j ∈ Finset.Icc 1 p, X ^ j
  set Bp : PowerSeries K := ∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) * X ^ j
  set Cp : PowerSeries K := ∑ j ∈ Finset.Icc 1 p, (j : PowerSeries K) ^ 2 * X ^ j
  set ev : PowerSeries (Polynomial K) →+* PowerSeries K :=
    PowerSeries.map (Polynomial.evalRingHom 1)
  have hGD : fibPolyInnSeries K p * innDenSeries K p = innDenSeries K p + innNumSeries K p :=
    fibPolyInnSeries_mul_innDenSeries K hp
  have hevN : ev (innNumSeries K p) = Ap := evalOneSeries_sum_exp K p _
  have hevD : ev (innDenSeries K p) = 1 - Ap := by
    rw [innDenSeries_def, map_sub, map_one, evalOneSeries_sum_exp]
  have hevGD : ev (fibPolyInnSeries K p) * (1 - Ap) = 1 := by
    have h := congrArg ev hGD
    rw [map_mul, map_add, hevN, hevD] at h
    simpa [sub_add_cancel] using h
  have hI : totalInnSeries K p = ev (qDeriv K (fibPolyInnSeries K p)) :=
    totalInnSeries_eq_pderiv_eval_one K p
  have hderiv_mul :
      ev (fibPolyInnSeries K p) * ev (qDeriv K (innDenSeries K p)) +
        (1 - Ap) * totalInnSeries K p =
      ev (qDeriv K (innDenSeries K p)) + ev (qDeriv K (innNumSeries K p)) := by
    have hq := congrArg (fun f ↦ ev (qDeriv K f)) hGD
    rw [qDeriv_mul, qDeriv_add, map_add, map_mul, map_mul, map_add, hevD, ← hI] at hq
    rw [mul_comm (totalInnSeries K p), add_comm ((1 - Ap) * totalInnSeries K p)] at hq
    exact hq
  have hsq :
      2 * (1 - Ap) ^ 2 * totalInnSeries K p =
        (1 - Ap) * (2 * ev (qDeriv K (innNumSeries K p))) +
          Ap * (-(2 * ev (qDeriv K (innDenSeries K p)))) := by
    calc 2 * (1 - Ap) ^ 2 * totalInnSeries K p
        = 2 * (1 - Ap) * (ev (fibPolyInnSeries K p) * ev (qDeriv K (innDenSeries K p)) +
            (1 - Ap) * totalInnSeries K p) -
            2 * (ev (fibPolyInnSeries K p) * (1 - Ap)) * ev (qDeriv K (innDenSeries K p)) := by
          ring
      _ = 2 * (1 - Ap) * (ev (qDeriv K (innDenSeries K p)) +
            ev (qDeriv K (innNumSeries K p))) -
            2 * 1 * ev (qDeriv K (innDenSeries K p)) := by rw [hderiv_mul, hevGD]
      _ = (1 - Ap) * (2 * ev (qDeriv K (innNumSeries K p))) +
            Ap * (-(2 * ev (qDeriv K (innDenSeries K p)))) := by ring
  rw [two_mul_evalDeriv_innNumSeries, neg_two_mul_evalDeriv_innDenSeries] at hsq
  have hA : (1 - X) * Ap = X - X ^ (p + 1) := one_sub_X_mul_sum_X_pow K p
  have hB : (1 - X) * Bp = Ap - (p : PowerSeries K) * X ^ (p + 1) :=
    one_sub_X_mul_sum_mul_X_pow K p
  have hC : (1 - X) * Cp = 2 * Bp - Ap - (p : PowerSeries K) ^ 2 * X ^ (p + 1) :=
    one_sub_X_mul_sum_sq_mul_X_pow K p
  have hden_factor : 1 - 2 * X + X ^ (p + 1) = (1 - X) * (1 - Ap) := by
    calc 1 - 2 * X + X ^ (p + 1) = 1 - X - (X - X ^ (p + 1)) := by ring
      _ = 1 - X - (1 - X) * Ap := by rw [hA]
      _ = (1 - X) * (1 - Ap) := by ring
  have hB2 :
      (1 - X) ^ 2 * Bp = (X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1) := by
    calc (1 - X) ^ 2 * Bp = (1 - X) * ((1 - X) * Bp) := by ring
      _ = (1 - X) * (Ap - (p : PowerSeries K) * X ^ (p + 1)) := by rw [hB]
      _ = (1 - X) * Ap - (p : PowerSeries K) * (1 - X) * X ^ (p + 1) := by ring
      _ = (X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1) := by rw [hA]
  have hC3 :
      (1 - X) ^ 3 * Cp =
        2 * ((X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1)) -
          (1 - X) * (X - X ^ (p + 1)) - (p : PowerSeries K) ^ 2 * (1 - X) ^ 2 * X ^ (p + 1) := by
    calc (1 - X) ^ 3 * Cp = (1 - X) ^ 2 * ((1 - X) * Cp) := by ring
      _ = (1 - X) ^ 2 * (2 * Bp - Ap - (p : PowerSeries K) ^ 2 * X ^ (p + 1)) := by rw [hC]
      _ = 2 * ((1 - X) ^ 2 * Bp) - (1 - X) * ((1 - X) * Ap) -
            (p : PowerSeries K) ^ 2 * (1 - X) ^ 2 * X ^ (p + 1) := by ring
      _ = _ := by rw [hB2, hA]
  have hX2p : X * X ^ (2 * p + 1) = X ^ (p + 1) * X ^ (p + 1) := by
    rw [← pow_succ', ← pow_add, show p + 1 + (p + 1) = 2 * p + 1 + 1 by omega]
  have hXp : X * X ^ p = X ^ (p + 1) := by rw [← pow_succ']
  have hXp1 : X * X ^ (p + 1) = X ^ (p + 1) * X := mul_comm X _
  have hXp2 : X * X ^ (p + 2) = X ^ (p + 1) * X ^ 2 := by
    rw [← pow_succ', ← pow_add]
  have hC_cast :
      PowerSeries.C (6 - 4 * (p : K)) * X -
        PowerSeries.C (2 - 4 * (p : K)) * X ^ 2 -
        PowerSeries.C ((3 - (p : K)) * (p : K)) * X ^ p -
        PowerSeries.C (2 * (2 - (p : K)) ^ 2) * X ^ (p + 1) +
        PowerSeries.C (2 - 5 * (p : K) + (p : K) ^ 2) * X ^ (p + 2) +
        2 * X ^ (2 * p + 1) =
      (6 - 4 * (p : PowerSeries K)) * X -
        (2 - 4 * (p : PowerSeries K)) * X ^ 2 -
        ((3 - (p : PowerSeries K)) * (p : PowerSeries K)) * X ^ p -
        (2 * (2 - (p : PowerSeries K)) ^ 2) * X ^ (p + 1) +
        (2 - 5 * (p : PowerSeries K) + (p : PowerSeries K) ^ 2) * X ^ (p + 2) +
        2 * X ^ (2 * p + 1) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_natCast]
  rw [hC_cast, hden_factor]
  calc 2 * (-1 + X) * ((1 - X) * (1 - Ap)) ^ 2 * totalInnSeries K p
      = (-1 + X) * (1 - X) ^ 2 * (2 * (1 - Ap) ^ 2 * totalInnSeries K p) := by ring
    _ = (-1 + X) * (1 - X) ^ 2 *
          ((1 - Ap) * (-Cp + (2 * (p : PowerSeries K) - 1) * Bp -
              (2 * (p : PowerSeries K) - 2) * Ap) +
            Ap * (-Cp + (2 * (p : PowerSeries K) - 3) * Bp + 2 * Ap)) := by rw [hsq]
    _ = (1 - X) ^ 3 * Cp -
          (2 * (p : PowerSeries K) - 1) * (1 - X) * ((1 - X) ^ 2 * Bp) +
          (2 * (p : PowerSeries K) - 2) * (1 - X) ^ 2 * ((1 - X) * Ap) -
          ((1 - X) * Ap) * (2 * (p : PowerSeries K) * (1 - X) * ((1 - X) * Ap) -
            2 * ((1 - X) ^ 2 * Bp)) := by ring
    _ = 2 * ((X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1)) -
          (1 - X) * (X - X ^ (p + 1)) - (p : PowerSeries K) ^ 2 * (1 - X) ^ 2 * X ^ (p + 1) -
          (2 * (p : PowerSeries K) - 1) * (1 - X) *
            ((X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1)) +
          (2 * (p : PowerSeries K) - 2) * (1 - X) ^ 2 * (X - X ^ (p + 1)) -
          (X - X ^ (p + 1)) *
            (2 * (p : PowerSeries K) * (1 - X) * (X - X ^ (p + 1)) -
              2 * ((X - X ^ (p + 1)) - (p : PowerSeries K) * (1 - X) * X ^ (p + 1))) := by
        rw [hC3, hB2, hA]
    _ = X * ((6 - 4 * (p : PowerSeries K)) * X - (2 - 4 * (p : PowerSeries K)) * X ^ 2) -
          ((3 - (p : PowerSeries K)) * (p : PowerSeries K)) * (X * X ^ p) -
          (2 * (2 - (p : PowerSeries K)) ^ 2) * (X * X ^ (p + 1)) +
          (2 - 5 * (p : PowerSeries K) + (p : PowerSeries K) ^ 2) * (X * X ^ (p + 2)) +
          2 * (X * X ^ (2 * p + 1)) := by
        rw [hXp, hXp1, hXp2, hX2p]
        ring
    _ = X *
          ((6 - 4 * (p : PowerSeries K)) * X -
            (2 - 4 * (p : PowerSeries K)) * X ^ 2 -
            ((3 - (p : PowerSeries K)) * (p : PowerSeries K)) * X ^ p -
            (2 * (2 - (p : PowerSeries K)) ^ 2) * X ^ (p + 1) +
            (2 - 5 * (p : PowerSeries K) + (p : PowerSeries K) ^ 2) * X ^ (p + 2) +
            2 * X ^ (2 * p + 1)) := by ring

/-- Exact rational expression for the total inner-points generating function $I_p(x)$ (`1 ≤ p`,
over `[Field K] [CharZero K]`):
$I_p(x) = \frac{x((6 - 4p)x - (2 - 4p)x^2 - (3 - p)p x^p - 2(2 - p)^2 x^{p+1} +
(2 - 5p + p^2)x^{p+2} + 2 x^{2p+1})}{2(-1 + x)(1 - 2x + x^{p+1})^2}$. -/
theorem totalInnSeries_eq_rat (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p) :
    totalInnSeries K p =
      (PowerSeries.X *
        (PowerSeries.C (6 - 4 * (p : K)) * PowerSeries.X -
          PowerSeries.C (2 - 4 * (p : K)) * PowerSeries.X ^ 2 -
          PowerSeries.C ((3 - (p : K)) * (p : K)) * PowerSeries.X ^ p -
          PowerSeries.C (2 * (2 - (p : K)) ^ 2) * PowerSeries.X ^ (p + 1) +
          PowerSeries.C (2 - 5 * (p : K) + (p : K) ^ 2) * PowerSeries.X ^ (p + 2) +
          2 * PowerSeries.X ^ (2 * p + 1))) *
        (2 * (-1 + (PowerSeries.X : PowerSeries K)) *
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1)) ^ 2)⁻¹ := by
  have hnz := totalInnDen_constantCoeff_ne_zero K p
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hnz, mul_comm (totalInnSeries K p)]
  exact two_mul_totalInnDen_mul_totalInnSeries K hp

/-- Formal power series $\sum_{n \ge 1} F_{p, n+1} x^n$ of shifted $p$-generalized Fibonacci
numbers. -/
noncomputable def genFibSuccSeries (K : Type*) [CommSemiring K] (p : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (genFibNat p (n + 1) : K)

/-- Definitional unfolding of `genFibSuccSeries`. -/
lemma genFibSuccSeries_def (K : Type*) [CommSemiring K] (p : ℕ) :
    genFibSuccSeries K p = PowerSeries.mk fun n ↦ if n = 0 then 0 else (genFibNat p (n + 1) : K) :=
  rfl

/-- Coefficient formula for `genFibSuccSeries`. -/
@[simp]
lemma coeff_genFibSuccSeries (K : Type*) [CommSemiring K] (p n : ℕ) :
    PowerSeries.coeff n (genFibSuccSeries K p) =
      if n = 0 then 0 else (genFibNat p (n + 1) : K) :=
  PowerSeries.coeff_mk n _

/-- Generating-function Pick–Fibonacci identity (`1 ≤ p`, `[CommRing K]`):
$A_p(x) + \sum_{n \ge 1} F_{p, n+1} x^n = I_p(x) + S_p(x)$. -/
theorem totalAreaSeries_add_genFibSuccSeries_eq (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) :
    PowerSeries.mk (fun n ↦ (totalArea p n : K)) + genFibSuccSeries K p =
      totalInnSeries K p + PowerSeries.mk (fun n ↦ (totalSper p n : K)) := by
  apply PowerSeries.ext
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_mk,
      coeff_genFibSuccSeries, coeff_totalInnSeries, totalArea_zero, totalInn_zero,
      totalSper_zero, Nat.cast_zero, add_zero]
    simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    simp only [map_add, PowerSeries.coeff_mk, coeff_genFibSuccSeries, ite_eq_right hn0,
      coeff_totalInnSeries]
    have hK := congrArg (Nat.cast (R := K)) (totalArea_add_genFibNat_eq hp hn)
    simpa only [Nat.cast_add] using hK

/-- Rational expression for the shifted $p$-generalized Fibonacci series (`1 ≤ p`, `[Field K]`):
$\sum_{n \ge 1} F_{p, n+1} x^n = \frac{x(1 - x^p)}{1 - 2x + x^{p+1}}$. -/
theorem genFibSuccSeries_eq_rat (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    genFibSuccSeries K p =
      (PowerSeries.X * (1 - PowerSeries.X ^ p)) *
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ (p + 1))⁻¹ := by
  set X : PowerSeries K := PowerSeries.X
  set Ap : PowerSeries K := ∑ j ∈ Finset.Icc 1 p, X ^ j
  set ev : PowerSeries (Polynomial K) →+* PowerSeries K :=
    PowerSeries.map (Polynomial.evalRingHom 1)
  have hevN : ev (innNumSeries K p) = Ap := evalOneSeries_sum_exp K p _
  have hevD : ev (innDenSeries K p) = 1 - Ap := by
    rw [innDenSeries_def, map_sub, map_one, evalOneSeries_sum_exp]
  have hevGD : ev (fibPolyInnSeries K p) * (1 - Ap) = 1 := by
    have h := congrArg ev (fibPolyInnSeries_mul_innDenSeries K hp)
    rw [map_mul, map_add, hevN, hevD] at h
    simpa [sub_add_cancel] using h
  have hev_sub : ev (fibPolyInnSeries K p) - 1 = genFibSuccSeries K p := by
    apply PowerSeries.ext
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [map_sub, PowerSeries.coeff_map, coeff_fibPolyInnSeries, fibPolyominoesOfLen_zero,
        Finset.sum_singleton, polyominoInn_empty, pow_zero, map_one, PowerSeries.coeff_zero_one,
        sub_self, coeff_genFibSuccSeries, ite_eq_left rfl]
    · simp only [map_sub, PowerSeries.coeff_map, coeff_fibPolyInnSeries, Polynomial.coe_evalRingHom,
        Polynomial.eval_finsetSum, Polynomial.eval_X_pow, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one, PowerSeries.coeff_one, ite_eq_right hn0, sub_zero, coeff_genFibSuccSeries,
        card_fibPolyominoesOfLen_eq_genFibNat hp n, ev]
  have hA : (1 - X) * Ap = X - X ^ (p + 1) := one_sub_X_mul_sum_X_pow K p
  have hden_factor : 1 - 2 * X + X ^ (p + 1) = (1 - X) * (1 - Ap) := by
    calc 1 - 2 * X + X ^ (p + 1) = 1 - X - (X - X ^ (p + 1)) := by ring
      _ = 1 - X - (1 - X) * Ap := by rw [hA]
      _ = (1 - X) * (1 - Ap) := by ring
  have hmul : genFibSuccSeries K p * (1 - 2 * X + X ^ (p + 1)) = X * (1 - X ^ p) := by
    calc genFibSuccSeries K p * (1 - 2 * X + X ^ (p + 1))
        = (ev (fibPolyInnSeries K p) - 1) * ((1 - X) * (1 - Ap)) := by rw [hev_sub, hden_factor]
      _ = (1 - X) * (ev (fibPolyInnSeries K p) * (1 - Ap) - (1 - Ap)) := by ring
      _ = (1 - X) * (1 - (1 - Ap)) := by rw [hevGD]
      _ = (1 - X) * Ap := by ring
      _ = X - X ^ (p + 1) := hA
      _ = X * (1 - X ^ p) := by rw [pow_succ']; ring
  have hnz : PowerSeries.constantCoeff (1 - 2 * X + X ^ (p + 1)) ≠ 0 := by
    simp only [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero, zero_pow (Nat.succ_ne_zero p), add_zero, ne_eq, one_ne_zero,
      not_false_eq_true, X]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hnz).mpr hmul

end TotalInnerPointsAndPick

end Papers.arxiv_2411_17812
