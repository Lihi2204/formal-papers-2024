module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Solving Functional Equations Dear to W.T. Tutte using the Naive (yet fullly rigorous!) Guess
   And Check Method", arXiv:2403.07009, https://arxiv.org/abs/2403.07009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Order
public import PaperLib.RingTheory.PowerSeries.DFinite
public import Papers.arxiv_2403_07009.GeneralApproach

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.DFinite.Order

/-!
# Algebraic and Holonomic Zero-Certificates for Step 3 and P-Recursiveness

This module proves the algebraic and holonomic zero-certificate theorems for Step 3 of Ekhad and
Zeilberger's guess-and-check method (`arXiv:2403.07009v1`, Section "Our General Approach"),
together with P-recurrence extraction from univariate algebraic equations.

## Main declarations

* `Papers.«arxiv-2403.07009».eq_zero_of_algebraic_of_coeff_le_eq_zero`,
  `Papers.«arxiv-2403.07009».eq_zero_of_algebraic_const_coeff_ne_zero`,
  `Papers.«arxiv-2403.07009».exists_threshold_algebraic_eq_zero`,
  `Papers.«arxiv-2403.07009».isBivFESolution_of_algebraic_certificate`,
  `Papers.«arxiv-2403.07009».exists_bivPoly3_evalBivFE_eq_zero`: algebraic zero-certificates and
  uniform algebraic closure showing that any nontrivial algebraic relation yields a candidate-free
  initial-coefficient vanishing threshold.
* `Papers.«arxiv-2403.07009».indicialPoly`,
  `Papers.«arxiv-2403.07009».indicialPoly_ne_zero`,
  `Papers.«arxiv-2403.07009».coeff_ode_eq_eval_indicialPoly`,
  `Papers.«arxiv-2403.07009».ode_ne_zero_of_indicialPoly_eval_ne_zero`,
  `Papers.«arxiv-2403.07009».exists_threshold_ode_eq_zero`: indicial polynomial (using
  `PowerSeries.order`) and linear-ODE zero-certificate over an integral domain of char zero.
* `Papers.«arxiv-2403.07009».isDFinite_bivToIterLaurent_evalBivFE`,
  `Papers.«arxiv-2403.07009».exists_uniform_pderiv_zero_ode_of_bivPoly3`,
  `Papers.«arxiv-2403.07009».exists_threshold_holonomic_certificate`,
  `Papers.«arxiv-2403.07009».exists_threshold_holonomic_certificate_of_bivPoly3`: uniform linear
  ODE and holonomic verification certificates showing that if `ψ(x, y)` and `ψ(x, 0)` satisfy
  nonzero polynomial equations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`, then
  `Q(ψ(x, y), ψ(x, 0), x, y)` satisfies a uniform linear ODE and vanishes once finitely many
  initial `x`-coefficients (depending only on `Q`, `P₂`, `P₁`) vanish.
* `Papers.«arxiv-2403.07009».isDFinite_of_evalUnivarPoly2_eq_zero`,
  `Papers.«arxiv-2403.07009».pRecursive_of_evalUnivarPoly2_eq_zero`: D-finiteness and
  P-recurrence extraction for algebraic univariate formal power series.

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Section
  "Our General Approach" (Step 3 algebraic ansatz, holonomic ansatz, and P-recurrence extraction).

## Formalization notes

* Step 3 (`main.tex:124-135`) requires checking finitely many initial coefficients of
  `Q(ψ, ψ(x, 0), x, y)` (in addition to `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`), since `P₂ = 0`
  alone can admit spurious branches, as shown in `Papers.«arxiv-2403.07009».ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2403_07009

open scoped Polynomial PowerSeries LaurentSeries

/-! ### Part 1: Algebraic zero-certificate -/

section AlgebraicCertificate

private theorem finSuccEquiv_C' (R : Type*) [CommRing R] (n : ℕ) (c : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simpa [MvPolynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv R n).commutes c

private theorem coeff_pow_eq_zero_of_forall_lt_eq_zero {S : Type*} [CommRing S]
    {E : PowerSeries S} {k : ℕ} (hk : ∀ m < k, PowerSeries.coeff m E = 0) :
    ∀ j m : ℕ, m < j * k → PowerSeries.coeff m (E ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro m hm; omega
  | succ j ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    by_cases hu : uv.1 < j * k
    · rw [ih uv.1 hu, zero_mul]
    · have hv : uv.2 < k := by rw [Nat.succ_mul] at hm; omega
      rw [hk uv.2 hv, mul_zero]

private theorem coeff_mul_pow_eq_zero_of_lt {S : Type*} [CommRing S]
    (A E : PowerSeries S) {v k : ℕ} (hv : ∀ u < v, PowerSeries.coeff u A = 0)
    (hk : ∀ m < k, PowerSeries.coeff m E = 0)
    {j m : ℕ} (hm : m < v + j * k) : PowerSeries.coeff m (A * E ^ j) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  by_cases hu : uv.1 < v
  · rw [hv uv.1 hu, zero_mul]
  · rw [coeff_pow_eq_zero_of_forall_lt_eq_zero hk j uv.2 (by omega), mul_zero]

private theorem coeff_mul_pow_add_eq {S : Type*} [CommRing S]
    (A E : PowerSeries S) {v k : ℕ} (hv : ∀ u < v, PowerSeries.coeff u A = 0)
    (hk : ∀ m < k, PowerSeries.coeff m E = 0) (j : ℕ) :
    PowerSeries.coeff (v + j * k) (A * E ^ j) =
      PowerSeries.coeff v A * (PowerSeries.coeff k E) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : A * E ^ (j + 1) = (A * E ^ j) * E := by ring
    rw [hmul, PowerSeries.coeff_mul, pow_succ]
    have hmem : (v + j * k, k) ∈ Finset.HasAntidiagonal.antidiagonal (v + (j + 1) * k) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)
    rw [Finset.sum_eq_single (v + j * k, k)]
    · dsimp only; rw [ih]; ring
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases hb : b < k
      · dsimp only; rw [hk b hb, mul_zero]
      · have ha : a < v + j * k := by
          have hab_ne : a ≠ v + j * k ∨ b ≠ k := by
            by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          rw [Nat.succ_mul] at hab
          omega
        dsimp only; rw [coeff_mul_pow_eq_zero_of_lt A E hv hk ha, zero_mul]
    · intro hnot; exact absurd hmem hnot

/-- **Algebraic zero-certificate (explicit order bound).** Over an integral domain `S`, if
`∑ j ≤ m, A j * E ^ j = 0`, `j₀ ≤ m` is the smallest index with `A j₀ ≠ 0`, `A j₀` has `X`-order
`v`, and `PowerSeries.coeff n E = 0` for all `n ≤ v`, then `E = 0`. -/
theorem eq_zero_of_algebraic_of_coeff_le_eq_zero {S : Type*} [CommRing S] [IsDomain S]
    {m j₀ v : ℕ} (hj₀ : j₀ ≤ m) {A : ℕ → PowerSeries S} {E : PowerSeries S}
    (halg : ∑ j ∈ Finset.range (m + 1), A j * E ^ j = 0)
    (hmin : ∀ j < j₀, A j = 0)
    (hv_ne : PowerSeries.coeff v (A j₀) ≠ 0)
    (hv_lt : ∀ u < v, PowerSeries.coeff u (A j₀) = 0)
    (hE : ∀ n ≤ v, PowerSeries.coeff n E = 0) : E = 0 := by
  classical
  by_contra hE0
  have hex : ∃ k : ℕ, PowerSeries.coeff k E ≠ 0 := by
    by_contra h; push Not at h; exact hE0 (PowerSeries.ext h)
  let k : ℕ := Nat.find hex
  have hk_ne : PowerSeries.coeff k E ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ n < k, PowerSeries.coeff n E = 0 := fun n hn ↦ not_not.mp (Nat.find_min hex hn)
  have hk_gt : v < k := by by_contra hle; exact hk_ne (hE k (not_lt.mp hle))
  have hj₀_mem : j₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀)
  have hcoeff := congrArg (PowerSeries.coeff (v + j₀ * k)) halg
  rw [map_zero, map_sum, ← Finset.add_sum_erase _ _ hj₀_mem] at hcoeff
  have hrest : ∑ j ∈ (Finset.range (m + 1)).erase j₀,
      PowerSeries.coeff (v + j₀ * k) (A j * E ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · rw [hmin j hlt, zero_mul, map_zero]
    · exact absurd rfl (Finset.mem_erase.mp hj).1
    · refine coeff_mul_pow_eq_zero_of_lt (A j) E (fun _ hu ↦ absurd hu (Nat.not_lt_zero _))
        hk_lt ?_
      have h1 : (j₀ + 1) * k ≤ j * k := Nat.mul_le_mul_right k hgt
      rw [Nat.succ_mul] at h1
      omega
  rw [hrest, add_zero, coeff_mul_pow_add_eq (A j₀) E hv_lt hk_lt j₀] at hcoeff
  exact mul_ne_zero hv_ne (pow_ne_zero j₀ hk_ne) hcoeff

/-- **Algebraic zero-certificate (`j₀ = 0` specialization).** When the constant-in-`E` term
`A 0` is nonzero of `X`-order `v`, vanishing of `E` up to degree `v` implies `E = 0`. -/
theorem eq_zero_of_algebraic_const_coeff_ne_zero {S : Type*} [CommRing S] [IsDomain S]
    {m v : ℕ} {A : ℕ → PowerSeries S} {E : PowerSeries S}
    (halg : ∑ j ∈ Finset.range (m + 1), A j * E ^ j = 0)
    (hv_ne : PowerSeries.coeff v (A 0) ≠ 0)
    (hv_lt : ∀ u < v, PowerSeries.coeff u (A 0) = 0)
    (hE : ∀ n ≤ v, PowerSeries.coeff n E = 0) : E = 0 :=
  eq_zero_of_algebraic_of_coeff_le_eq_zero (Nat.zero_le m) halg
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) hv_ne hv_lt hE

/-- **Algebraic zero-certificate (existential threshold).** Over an integral domain `S`, any
nontrivial algebraic relation `∑ j ≤ m, A j * E ^ j = 0` (`∃ j₀ ≤ m, A j₀ ≠ 0`) admits a finite
cutoff `N₀` (depending solely on `(m, A)`) such that vanishing of `PowerSeries.coeff n E` for
`n < N₀` implies `E = 0` for every solution `E : PowerSeries S`. -/
theorem exists_threshold_algebraic_eq_zero {S : Type*} [CommRing S] [IsDomain S]
    {m : ℕ} {A : ℕ → PowerSeries S}
    (hne : ∃ j₀ ≤ m, A j₀ ≠ 0) :
    ∃ N₀ : ℕ, ∀ E : PowerSeries S,
      (∑ j ∈ Finset.range (m + 1), A j * E ^ j = 0) →
      (∀ n < N₀, PowerSeries.coeff n E = 0) → E = 0 := by
  classical
  let j₀ : ℕ := Nat.find hne
  obtain ⟨hj₀_le, hj₀_ne⟩ := Nat.find_spec hne
  have hmin : ∀ j < j₀, A j = 0 := by
    intro j hj; by_contra hj_ne; exact Nat.find_min hne hj ⟨le_trans hj.le hj₀_le, hj_ne⟩
  have hex_v : ∃ v : ℕ, PowerSeries.coeff v (A j₀) ≠ 0 := by
    by_contra h; push Not at h; exact hj₀_ne (PowerSeries.ext h)
  let v : ℕ := Nat.find hex_v
  refine ⟨v + 1, fun E halg hE ↦ eq_zero_of_algebraic_of_coeff_le_eq_zero hj₀_le halg hmin
    (Nat.find_spec hex_v) (fun u hu ↦ not_not.mp (Nat.find_min hex_v hu)) fun n hn ↦
    hE n (Nat.lt_succ_iff.mpr hn)⟩

private theorem aeval_X_finTwo_eq_coe {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1] p =
      (p : MvPowerSeries (Fin 2) K) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

/-- **Bivariate algebraic zero-certificate.** Given a nonzero 3-variable polynomial
`P₄(E, x, y)` and a functional equation `Q`, there exists a finite cutoff `N₀ : ℕ` (depending
solely on `P₄`) such that for every `ψ` with `P₄(evalBivFE Q ψ, x, y) = 0`, vanishing of
`xCoeff (evalBivFE Q ψ) n` for `n < N₀` implies `IsBivFESolution Q ψ`. -/
theorem isBivFESolution_of_algebraic_certificate {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K) {P₄ : MvPolynomial (Fin 3) K} (hP₄ : P₄ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₄ (evalBivFE Q ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) → IsBivFESolution Q ψ := by
  classical
  let R₄ : Polynomial (MvPolynomial (Fin 2) K) := MvPolynomial.finSuccEquiv K 2 P₄
  have hR₄_ne : R₄ ≠ 0 := fun h0 ↦
    hP₄ ((MvPolynomial.finSuccEquiv K 2).injective (by simp [R₄, h0]))
  let evalXY : MvPolynomial (Fin 2) K →+* PowerSeries (PowerSeries K) :=
    (bivEquivIter K).toRingEquiv.toRingHom.comp
      (MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1]).toRingHom
  have hevalXY_inj : Function.Injective evalXY := by
    intro p q hpq
    have hpq' := (bivEquivIter K).injective hpq
    change MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1] p =
      MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1] q at hpq'
    rw [aeval_X_finTwo_eq_coe, aeval_X_finTwo_eq_coe] at hpq'
    exact MvPolynomial.coe_inj.mp hpq'
  let m : ℕ := R₄.support.sup id
  let A : ℕ → PowerSeries (PowerSeries K) := fun j ↦ evalXY (R₄.coeff j)
  have hR₄_sum : R₄ =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (R₄.coeff j) * Polynomial.X ^ j := by
    calc
      R₄ = R₄.sum fun j c ↦ Polynomial.C c * Polynomial.X ^ j :=
        (Polynomial.sum_C_mul_X_pow_eq R₄).symm
      _ = ∑ j ∈ R₄.support, Polynomial.C (R₄.coeff j) * Polynomial.X ^ j := rfl
      _ = ∑ j ∈ Finset.range (m + 1), Polynomial.C (R₄.coeff j) * Polynomial.X ^ j := by
        refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))) fun j _ hj ↦ ?_
        rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul]
  have hhom : ∀ (E_biv : MvPowerSeries (Fin 2) K) (p : MvPolynomial (Fin 3) K),
      bivEquivIter K (evalBivPoly3 p E_biv) =
        Polynomial.aeval (bivEquivIter K E_biv) ((MvPolynomial.finSuccEquiv K 2 p).map evalXY) := by
    intro E_biv p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [finSuccEquiv_C']
      simp [evalBivPoly3_def, evalXY, MvPowerSeries.algebraMap_apply]
    | add p q ihp ihq =>
      simp only [evalBivPoly3_def, map_add, Polynomial.map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [evalBivPoly3_def, map_mul, Polynomial.map_mul] at ih ⊢
      rw [ih]
      congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp
      · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [evalXY]
      · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [evalXY]
  obtain ⟨j₀, hj₀_supp⟩ := R₄.support_nonempty.mpr hR₄_ne
  have hj₀_le : j₀ ≤ m := Finset.le_sup (f := id) hj₀_supp
  have hj₀_ne : A j₀ ≠ 0 := fun h0 ↦
    Polynomial.mem_support_iff.mp hj₀_supp (hevalXY_inj (by simpa [A] using h0))
  obtain ⟨N₀, hN₀⟩ := exists_threshold_algebraic_eq_zero (A := A) ⟨j₀, hj₀_le, hj₀_ne⟩
  refine ⟨N₀, fun ψ hcert hcoeff ↦ ?_⟩
  let E_biv : MvPowerSeries (Fin 2) K := evalBivFE Q ψ
  let E : PowerSeries (PowerSeries K) := bivEquivIter K E_biv
  have halg : ∑ j ∈ Finset.range (m + 1), A j * E ^ j = 0 := by
    have hzero := congrArg (bivEquivIter K) hcert
    rw [map_zero, hhom E_biv P₄] at hzero
    change Polynomial.aeval E (R₄.map evalXY) = 0 at hzero
    rw [hR₄_sum, Polynomial.map_sum] at hzero
    simpa [A, Polynomial.aeval_C, Polynomial.aeval_X, PowerSeries.algebraMap_apply'] using hzero
  rw [isBivFESolution_def]
  exact (bivEquivIter K).injective
    (by rw [map_zero]; exact hN₀ E halg fun n hn ↦ by rw [← xCoeff_def]; exact hcoeff n hn)

open scoped TensorProduct in
/-- **Algebraic closure for Step 3 (uniform annihilator).** For any 4-variable polynomial `Q` and
nonzero polynomial equations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`, there exists a single
nonzero 3-variable polynomial `P₄(E, x, y)` depending only on `(Q, P₂, P₁)` such that
`P₄(Q(ψ(x, y), ψ(x, 0), x, y), x, y) = 0` for every pair `(P₂, P₁)`-solution `ψ`. -/
theorem exists_bivPoly3_evalBivFE_eq_zero {K : Type*} [Field K] (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0) :
    ∃ P₄ : MvPolynomial (Fin 3) K, P₄ ≠ 0 ∧
      ∀ ψ : MvPowerSeries (Fin 2) K,
        evalBivPoly3 P₂ ψ = 0 →
        evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
        evalBivPoly3 P₄ (evalBivFE Q ψ) = 0 := by
  classical
  let R₂ := MvPolynomial (Fin 2) K
  let F := FractionRing R₂
  let toR₂ : MvPolynomial (Fin 1) K →+* R₂ :=
    (MvPolynomial.rename fun _ : Fin 1 ↦ (0 : Fin 2)).toRingHom
  have htoR₂_inj : Function.Injective toR₂ :=
    MvPolynomial.rename_injective (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let f₂ : F[X] := (MvPolynomial.finSuccEquiv K 2 P₂).map (algebraMap R₂ F)
  let f₁ : F[X] := (MvPolynomial.finSuccEquiv K 1 P₁).map ((algebraMap R₂ F).comp toR₂)
  have hf₂ : f₂ ≠ 0 := fun h0 ↦
    hP₂ ((MvPolynomial.finSuccEquiv K 2).injective (Polynomial.map_injective (algebraMap R₂ F)
      (IsFractionRing.injective R₂ F) (by simpa [f₂] using h0)))
  have hf₁ : f₁ ≠ 0 := fun h0 ↦
    hP₁ ((MvPolynomial.finSuccEquiv K 1).injective (Polynomial.map_injective
      ((algebraMap R₂ F).comp toR₂) ((IsFractionRing.injective R₂ F).comp htoR₂_inj)
      (by simpa [f₁] using h0)))
  let A₂ := AdjoinRoot f₂
  let A₁ := AdjoinRoot f₁
  let A := A₂ ⊗[F] A₁
  let toA_R₂ : R₂ →+* A := (algebraMap F A).comp (algebraMap R₂ F)
  let toA_K : K →+* A := toA_R₂.comp MvPolynomial.C
  let z0 : A := (AdjoinRoot.root f₂) ⊗ₜ[F] 1
  let w0 : A := 1 ⊗ₜ[F] (AdjoinRoot.root f₁)
  let q0 : A :=
    MvPolynomial.eval₂ toA_K ![z0, w0, toA_R₂ (MvPolynomial.X 0), toA_R₂ (MvPolynomial.X 1)] Q
  have : Module.Finite F A := Module.Finite.of_basis
    ((AdjoinRoot.powerBasis hf₂).basis.tensorProduct (AdjoinRoot.powerBasis hf₁).basis)
  have : IsDomain (MvPowerSeries (Fin 2) K) := (bivEquivIter K).injective.isDomain
  let M := FractionRing (MvPowerSeries (Fin 2) K)
  let toM_B : MvPowerSeries (Fin 2) K →+* M := algebraMap (MvPowerSeries (Fin 2) K) M
  let toM_R₂ : R₂ →+* M := toM_B.comp MvPolynomial.coeToMvPowerSeries.ringHom
  have htoM_R₂_inj : Function.Injective toM_R₂ := fun p q h ↦
    MvPolynomial.coe_inj.mp ((IsFractionRing.injective (MvPowerSeries (Fin 2) K) M) h)
  let toM_F : F →+* M := IsFractionRing.lift htoM_R₂_inj
  let : Algebra F M := toM_F.toAlgebra
  have htoM_F_R₂ : ∀ p : R₂, algebraMap F M (algebraMap R₂ F p) = toM_R₂ p :=
    fun p ↦ IsFractionRing.lift_algebraMap htoM_R₂_inj p
  have hcoe_C : ∀ c : K, MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C c : R₂) =
      MvPowerSeries.C c := fun c ↦ by
    change ((MvPolynomial.C c : R₂) : MvPowerSeries (Fin 2) K) = _; simp
  have hcoe_X : ∀ i : Fin 2, MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : R₂) =
      MvPowerSeries.X i := fun i ↦ by
    change ((MvPolynomial.X i : R₂) : MvPowerSeries (Fin 2) K) = _; simp
  have hhom₂ : ∀ (ψ : MvPowerSeries (Fin 2) K) (p : MvPolynomial (Fin 3) K),
      ((MvPolynomial.finSuccEquiv K 2 p).map (algebraMap R₂ F)).eval₂ (algebraMap F M) (toM_B ψ) =
        toM_B (evalBivPoly3 p ψ) := by
    intro ψ p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_C', Polynomial.map_C, Polynomial.eval₂_C, htoM_F_R₂]
      simp [toM_R₂, evalBivPoly3_def, MvPowerSeries.algebraMap_apply, hcoe_C]
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, evalBivPoly3_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, evalBivPoly3_def] at ih ⊢
      rw [ih]; congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp
      · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [htoM_F_R₂, toM_R₂, hcoe_X]
      · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [htoM_F_R₂, toM_R₂, hcoe_X]
  have hhom₁ : ∀ (ψ : MvPowerSeries (Fin 2) K) (p : MvPolynomial (Fin 2) K),
      ((MvPolynomial.finSuccEquiv K 1 p).map ((algebraMap R₂ F).comp toR₂)).eval₂
          (algebraMap F M) (toM_B (bivEvalYZero K ψ)) =
        toM_B ((evalUnivarPoly2 p (bivToUnivarYZero K ψ)).toMvPowerSeries 0) := by
    intro ψ p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_C', Polynomial.map_C, Polynomial.eval₂_C]
      change algebraMap F M (algebraMap R₂ F (toR₂ (MvPolynomial.C c))) = _
      rw [htoM_F_R₂]
      simp [toM_R₂, toR₂, evalUnivarPoly2_def, hcoe_C]
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add,
        evalUnivarPoly2_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, evalUnivarPoly2_def] at ih ⊢
      rw [ih]; congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp [bivEvalYZero_def]
      · rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ,
          Polynomial.map_C, Polynomial.eval₂_C]
        change algebraMap F M (algebraMap R₂ F (toR₂ (MvPolynomial.X 0))) = _
        rw [htoM_F_R₂]
        simp [toM_R₂, toR₂, hcoe_X, PowerSeries.toMvPowerSeries_X]
  let mkHom : ∀ (ψ : MvPowerSeries (Fin 2) K), evalBivPoly3 P₂ ψ = 0 →
      evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
      { Φ : A →ₐ[F] M // Φ q0 = toM_B (evalBivFE Q ψ) } := by
    intro ψ hψ hg
    have hf₂_eval : f₂.eval₂ (algebraMap F M) (toM_B ψ) = 0 := by
      dsimp only [f₂]; rw [hhom₂ ψ P₂, hψ, map_zero]
    have hf₁_eval : f₁.eval₂ (algebraMap F M) (toM_B (bivEvalYZero K ψ)) = 0 := by
      dsimp only [f₁]; rw [hhom₁ ψ P₁, hg, map_zero, map_zero]
    let Φ₂ : A₂ →ₐ[F] M := AdjoinRoot.liftAlgHom f₂ (Algebra.ofId F M) (toM_B ψ) hf₂_eval
    let Φ₁ : A₁ →ₐ[F] M :=
      AdjoinRoot.liftAlgHom f₁ (Algebra.ofId F M) (toM_B (bivEvalYZero K ψ)) hf₁_eval
    let Φ : A →ₐ[F] M := Algebra.TensorProduct.lift Φ₂ Φ₁ fun _ _ ↦ Commute.all _ _
    refine ⟨Φ, ?_⟩
    have hΦ_R₂ : ∀ p : R₂, Φ (toA_R₂ p) = toM_R₂ p := fun p ↦ by
      dsimp only [toA_R₂]
      change Φ (algebraMap F A (algebraMap R₂ F p)) = _
      rw [Φ.commutes, htoM_F_R₂]
    have hΦ_K : ∀ c : K, Φ (toA_K c) = toM_B (MvPowerSeries.C c) := fun c ↦ by
      dsimp only [toA_K]; rw [RingHom.comp_apply, hΦ_R₂]
      simp [toM_R₂, hcoe_C]
    have hΦ_z : Φ z0 = toM_B ψ := by
      dsimp only [z0, Φ]
      rw [Algebra.TensorProduct.lift_tmul Φ₂ Φ₁ (fun _ _ ↦ Commute.all _ _), map_one, mul_one]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have hΦ_w : Φ w0 = toM_B (bivEvalYZero K ψ) := by
      dsimp only [w0, Φ]
      rw [Algebra.TensorProduct.lift_tmul Φ₂ Φ₁ (fun _ _ ↦ Commute.all _ _), map_one, one_mul]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    dsimp only [q0]
    induction Q using MvPolynomial.induction_on with
    | C c => simp [evalBivFE_C, hΦ_K]
    | add q₁ q₂ ih₁ ih₂ => simp [evalBivFE_add, ih₁, ih₂]
    | mul_X q i ih =>
      simp only [evalBivFE_mul, MvPolynomial.eval₂_mul, map_mul, ih]
      congr 1
      fin_cases i <;> dsimp
      · simp [evalBivFE_X_zero, hΦ_z]
      · simp [evalBivFE_X_one, hΦ_w]
      · simp [evalBivFE_X_two, hΦ_R₂, toM_R₂, hcoe_X]
      · simp [evalBivFE_X_three, hΦ_R₂, toM_R₂, hcoe_X]
  by_cases hA : Nontrivial A
  · have hint : IsIntegral F q0 := IsIntegral.of_finite F q0
    let H : F[X] := minpoly F q0
    have hH_ne : H ≠ 0 := (minpoly.monic hint).ne_zero
    have hH_eval : Polynomial.aeval q0 H = 0 := minpoly.aeval F q0
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R₂) H.support H.coeff
    choose c hc using fun j : H.support ↦ hb j.1 j.2
    let coeffR : ℕ → R₂ := fun j ↦ if hj : j ∈ H.support then c ⟨j, hj⟩ else 0
    let Q_poly : Polynomial R₂ := ∑ j ∈ H.support, Polynomial.monomial j (coeffR j)
    let P₄ : MvPolynomial (Fin 3) K := (MvPolynomial.finSuccEquiv K 2).symm Q_poly
    have hQ_map : Q_poly.map (algebraMap R₂ F) = Polynomial.C (algebraMap R₂ F (b : R₂)) * H := by
      rw [Polynomial.map_sum]
      conv_rhs => rw [H.as_sum_support_C_mul_X_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.map_monomial, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
      congr 1
      simp only [coeffR, dite_eq_left hj, hc ⟨j, hj⟩, Algebra.smul_def]
    have hP₄_ne : P₄ ≠ 0 := by
      intro h0
      have hQ0 : Q_poly = 0 := by
        simpa [P₄] using congrArg (MvPolynomial.finSuccEquiv K 2) h0
      rw [hQ0, Polynomial.map_zero] at hQ_map
      have hb_ne : Polynomial.C (algebraMap R₂ F (b : R₂)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (((IsFractionRing.injective R₂ F).ne_iff' (map_zero _)).mpr
          (nonZeroDivisors.ne_zero b.2))
      exact (mul_ne_zero hb_ne hH_ne) hQ_map.symm
    refine ⟨P₄, hP₄_ne, fun ψ hψ hg ↦ ?_⟩
    obtain ⟨Φ, hΦq⟩ := mkHom ψ hψ hg
    have hΦ_eval : Polynomial.aeval (toM_B (evalBivFE Q ψ)) H = 0 := by
      rw [← hΦq, Polynomial.aeval_algHom_apply, hH_eval, map_zero]
    have hP₄_map : toM_B (evalBivPoly3 P₄ (evalBivFE Q ψ)) = 0 := by
      rw [← hhom₂ (evalBivFE Q ψ) P₄]
      simp only [P₄, AlgEquiv.apply_symm_apply, hQ_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change _ * Polynomial.aeval (toM_B (evalBivFE Q ψ)) H = 0
      rw [hΦ_eval, mul_zero]
    exact (IsFractionRing.injective (MvPowerSeries (Fin 2) K) M) (hP₄_map.trans (map_zero _).symm)
  · refine ⟨1, one_ne_zero, fun ψ hψ hg ↦ ?_⟩
    obtain ⟨Φ, _⟩ := mkHom ψ hψ hg
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    have h10 : (1 : A) = 0 := Subsingleton.elim _ _
    have hM10 : (1 : M) = 0 := by simpa using congrArg Φ h10
    exact absurd hM10 one_ne_zero

end AlgebraicCertificate

/-! ### Part 2: Holonomic / linear ODE zero-certificate -/

section ODECertificate

private theorem coeff_descPochhammer_of_lt {S : Type*} [CommRing S] {i j : ℕ} (hij : i < j) :
    (descPochhammer S i).coeff j = 0 := by
  induction i generalizing j with
  | zero =>
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    simp [Polynomial.coeff_one]
  | succ i ih =>
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      ← map_natCast Polynomial.C i, Polynomial.coeff_mul_C, ih (by omega), ih (by omega),
      zero_mul, sub_zero]

private theorem coeff_descPochhammer_self {S : Type*} [CommRing S] (i : ℕ) :
    (descPochhammer S i).coeff i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      ← map_natCast Polynomial.C i, Polynomial.coeff_mul_C, ih,
      coeff_descPochhammer_of_lt (Nat.lt_succ_self i), zero_mul, sub_zero]

/-- The indicial polynomial attached to a linear differential operator `∑ i ≤ r, a i * (d⁄dX)^[i]`
with formal power series coefficients `a i : PowerSeries S`, computed via `PowerSeries.order`. -/
noncomputable def indicialPoly {S : Type*} [CommRing S] {r : ℕ}
    (a : Fin (r + 1) → PowerSeries S) : Polynomial S := by
  classical
  let s : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ a i ≠ 0
  by_cases hs : s.Nonempty
  · let m₀ : ℕ := s.inf' hs fun i ↦ (a i).order.toNat + (r - (i : ℕ))
    exact ∑ i ∈ s,
      if (a i).order.toNat + (r - (i : ℕ)) = m₀ then
        Polynomial.C (PowerSeries.coeff (a i).order.toNat (a i)) * descPochhammer S i
      else 0
  · exact 0

/-- The indicial polynomial of a linear differential operator with nonzero leading coefficient
`a (Fin.last r) ≠ 0` is a nonzero polynomial. -/
theorem indicialPoly_ne_zero {S : Type*} [CommRing S] {r : ℕ}
    {a : Fin (r + 1) → PowerSeries S} (ha : a (Fin.last r) ≠ 0) :
    indicialPoly a ≠ 0 := by
  classical
  let s : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hlast_mem : Fin.last r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hs : s.Nonempty := ⟨Fin.last r, hlast_mem⟩
  let m₀ : ℕ := s.inf' hs fun i ↦ (a i).order.toNat + (r - (i : ℕ))
  let s₀ : Finset (Fin (r + 1)) := s.filter fun i ↦ (a i).order.toNat + (r - (i : ℕ)) = m₀
  have hs₀ : s₀.Nonempty := by
    obtain ⟨i, hi, him⟩ :=
      Finset.exists_mem_eq_inf' hs fun i ↦ (a i).order.toNat + (r - (i : ℕ))
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩
  let i₀ : Fin (r + 1) := s₀.max' hs₀
  have hi₀_mem : i₀ ∈ s₀ := Finset.max'_mem s₀ hs₀
  have hi₀_ne : a i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀_mem).1).2
  intro h0
  have hcoeff := congrArg (fun p : Polynomial S ↦ p.coeff (i₀ : ℕ)) h0
  rw [Polynomial.coeff_zero, indicialPoly, dite_eq_left hs, ← Finset.sum_filter] at hcoeff
  change (∑ i ∈ s₀,
      Polynomial.C (PowerSeries.coeff (a i).order.toNat (a i)) * descPochhammer S i).coeff
    (i₀ : ℕ) = 0 at hcoeff
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hcoeff
  · rw [Polynomial.coeff_C_mul, coeff_descPochhammer_self, mul_one] at hcoeff
    exact PowerSeries.coeff_order hi₀_ne hcoeff
  · intro i hi hine
    have hle : i ≤ i₀ := Finset.le_max' s₀ i hi
    have hlt : (i : ℕ) < (i₀ : ℕ) := lt_of_le_of_ne hle (Fin.val_ne_of_ne hine)
    rw [Polynomial.coeff_C_mul, coeff_descPochhammer_of_lt hlt, mul_zero]
  · intro hnot; exact absurd hi₀_mem hnot

/-- Leading-order coefficient identity for `∑ i, a i * (d⁄dX)^[i] E` when `E.order.toNat ≥ r`. -/
theorem coeff_ode_eq_eval_indicialPoly {S : Type*} [CommRing S] {r : ℕ}
    {a : Fin (r + 1) → PowerSeries S} (ha : a (Fin.last r) ≠ 0)
    {E : PowerSeries S} (hk : r ≤ E.order.toNat) :
    ∃ m₀ : ℕ,
      PowerSeries.coeff (E.order.toNat - r + m₀) (∑ i, a i * (d⁄dX)^[i] E) =
        (indicialPoly a).eval (E.order.toNat : S) * PowerSeries.coeff E.order.toNat E := by
  classical
  let k : ℕ := E.order.toNat
  let s : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hlast_mem : Fin.last r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hs : s.Nonempty := ⟨Fin.last r, hlast_mem⟩
  let m₀ : ℕ := s.inf' hs fun i ↦ (a i).order.toNat + (r - (i : ℕ))
  refine ⟨m₀, ?_⟩
  have hmin_le : ∀ i ∈ s, m₀ ≤ (a i).order.toNat + (r - (i : ℕ)) := fun i hi ↦
    Finset.inf'_le (fun i ↦ (a i).order.toNat + (r - (i : ℕ))) hi
  have hderiv_lt : ∀ (i : ℕ) (m : ℕ), m + i < k →
      PowerSeries.coeff m ((d⁄dX)^[i] E) = 0 := by
    intro i m hm
    rw [PowerSeries.coeff_iterate_derivative_eq_descFactorial,
      PowerSeries.coeff_of_lt_order_toNat (m + i) hm, mul_zero]
  have hterm : ∀ i : Fin (r + 1),
      PowerSeries.coeff (k - r + m₀) (a i * (d⁄dX)^[i] E) =
        (if (a i).order.toNat + (r - (i : ℕ)) = m₀ ∧ a i ≠ 0 then
          PowerSeries.coeff (a i).order.toNat (a i) * (k.descFactorial i : S)
        else 0) * PowerSeries.coeff k E := by
    intro i
    have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    by_cases hai : a i = 0
    · simp [hai]
    · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
      have hle : m₀ ≤ (a i).order.toNat + (r - (i : ℕ)) := hmin_le i his
      by_cases heq : (a i).order.toNat + (r - (i : ℕ)) = m₀
      · rw [ite_eq_left ⟨heq, hai⟩, PowerSeries.coeff_mul]
        have hM : k - r + m₀ = (a i).order.toNat + (k - (i : ℕ)) := by omega
        have hmem : ((a i).order.toNat, k - (i : ℕ)) ∈
            Finset.HasAntidiagonal.antidiagonal (k - r + m₀) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr hM.symm
        rw [Finset.sum_eq_single ((a i).order.toNat, k - (i : ℕ))]
        · dsimp only
          rw [PowerSeries.coeff_iterate_derivative_eq_descFactorial,
            Nat.sub_add_cancel (le_trans hir hk)]
          ring
        · rintro ⟨u, m⟩ hum hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hum
          by_cases hu : u < (a i).order.toNat
          · dsimp only; rw [PowerSeries.coeff_of_lt_order_toNat u hu, zero_mul]
          · have hm : m + (i : ℕ) < k := by
              have hum_ne : u ≠ (a i).order.toNat ∨ m ≠ k - (i : ℕ) := by
                by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
              omega
            dsimp only; rw [hderiv_lt i m hm, mul_zero]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right (fun h ↦ heq h.1), zero_mul, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨u, m⟩ hum ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hum
        by_cases hu : u < (a i).order.toNat
        · rw [PowerSeries.coeff_of_lt_order_toNat u hu, zero_mul]
        · have hm : m + (i : ℕ) < k := by omega
          rw [hderiv_lt i m hm, mul_zero]
  rw [map_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
  congr 1
  rw [indicialPoly, dite_eq_left hs, Polynomial.eval_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if (a i).order.toNat + (r - (i : ℕ)) = m₀ ∧ a i ≠ 0 then
      PowerSeries.coeff (a i).order.toNat (a i) * (k.descFactorial i : S) else 0) =
    if a i ≠ 0 then Polynomial.eval (k : S)
      (if (a i).order.toNat + (r - (i : ℕ)) = m₀ then
        Polynomial.C (PowerSeries.coeff (a i).order.toNat (a i)) * descPochhammer S i
      else 0) else 0
  by_cases ha0 : a i = 0
  · simp [ha0]
  · by_cases hm : (a i).order.toNat + (r - (i : ℕ)) = m₀ <;>
      simp [ha0, hm, descPochhammer_eval_eq_descFactorial]

/-- If `E ≠ 0` has `X`-order `E.order.toNat ≥ r` and
`(indicialPoly a).eval (E.order.toNat : S) ≠ 0`, then `∑ i, a i * (d⁄dX)^[i] E ≠ 0`. -/
theorem ode_ne_zero_of_indicialPoly_eval_ne_zero {S : Type*} [CommRing S] [IsDomain S] {r : ℕ}
    {a : Fin (r + 1) → PowerSeries S} (ha : a (Fin.last r) ≠ 0)
    {E : PowerSeries S} (hE : E ≠ 0) (hk : r ≤ E.order.toNat)
    (heval : (indicialPoly a).eval (E.order.toNat : S) ≠ 0) :
    ∑ i, a i * (d⁄dX)^[i] E ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := coeff_ode_eq_eval_indicialPoly ha hk
  intro hsum0
  rw [hsum0, map_zero] at hm₀
  exact mul_ne_zero heval (PowerSeries.coeff_order hE) hm₀.symm

/-- **Holonomic / linear ODE zero-certificate.** Over an integral domain `S` of characteristic
zero, every linear differential operator `∑ i ≤ r, a i * (d⁄dX)^[i]` with `a (Fin.last r) ≠ 0`
admits a finite cutoff `N₀ : ℕ` such that any solution `E` with `coeff n E = 0` for all `n < N₀`
vanishes identically (`E = 0`). -/
theorem exists_threshold_ode_eq_zero {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (r : ℕ) (a : Fin (r + 1) → PowerSeries S) (ha : a (Fin.last r) ≠ 0) :
    ∃ N₀ : ℕ, ∀ E : PowerSeries S,
      (∑ i, a i * (d⁄dX)^[i] E = 0) → (∀ n < N₀, PowerSeries.coeff n E = 0) → E = 0 := by
  classical
  have hind_ne : indicialPoly a ≠ 0 := indicialPoly_ne_zero ha
  let badNats : Finset ℕ :=
    (indicialPoly a).roots.toFinset.preimage Nat.cast Nat.cast_injective.injOn
  let N₀ : ℕ := max r (badNats.sup id + 1)
  refine ⟨N₀, fun E hode hinit ↦ ?_⟩
  by_contra hE0
  have hk_ge : N₀ ≤ E.order.toNat := by
    by_contra hlt; exact PowerSeries.coeff_order hE0 (hinit E.order.toNat (not_le.mp hlt))
  have hk_r : r ≤ E.order.toNat := le_trans (le_max_left _ _) hk_ge
  have hk_not_mem : E.order.toNat ∉ badNats := by
    intro hmem
    have h1 : E.order.toNat ≤ badNats.sup id := Finset.le_sup (f := id) hmem
    have h2 : badNats.sup id + 1 ≤ N₀ := le_max_right _ _
    omega
  have heval_ne : (indicialPoly a).eval (E.order.toNat : S) ≠ 0 := by
    intro hroot
    have hmem_roots : (E.order.toNat : S) ∈ (indicialPoly a).roots :=
      (Polynomial.mem_roots hind_ne).mpr hroot
    exact hk_not_mem (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr hmem_roots))
  exact ode_ne_zero_of_indicialPoly_eval_ne_zero ha hE0 hk_r heval_ne hode

end ODECertificate

/-! ### Part 3: Holonomic certificate for algebraic bivariate candidates -/

section HolonomicCertificate

private noncomputable def bivToIterLaurent (K : Type*) [Field K] :
    MvPowerSeries (Fin 2) K →+* PowerSeries (LaurentSeries K) :=
  (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).comp (bivEquivIter K).toRingEquiv.toRingHom

private theorem bivToIterLaurent_injective (K : Type*) [Field K] :
    Function.Injective (bivToIterLaurent K) :=
  (PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
    HahnSeries.ofPowerSeries_injective).comp (bivEquivIter K).injective

private theorem bivEquivIter_bivEvalYZero (K : Type*) [Field K]
    (ψ : MvPowerSeries (Fin 2) K) :
    bivEquivIter K (bivEvalYZero K ψ) =
      PowerSeries.map PowerSeries.C (bivToUnivarYZero K ψ) := by
  ext n m
  rw [coeff_coeff_bivEquivIter, coeff_bivEvalYZero, PowerSeries.coeff_map, PowerSeries.coeff_C,
    coeff_bivToUnivarYZero]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]

private theorem bivToIterLaurent_bivEvalYZero (K : Type*) [Field K]
    (ψ : MvPowerSeries (Fin 2) K) :
    bivToIterLaurent K (bivEvalYZero K ψ) =
      PowerSeries.map ((HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C)
        (bivToUnivarYZero K ψ) := by
  refine PowerSeries.ext fun n ↦ ?_
  change PowerSeries.coeff n
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivEquivIter K (bivEvalYZero K ψ))) = _
  simp only [bivEquivIter_bivEvalYZero, PowerSeries.coeff_map, RingHom.comp_apply]

private theorem isDFinite_bivToIterLaurent_of_bivPoly3 {K : Type*} [Field K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) :
    PowerSeries.IsDFinite (LaurentSeries K) (bivToIterLaurent K ψ) := by
  let ι : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  let baseHom : K →+* (LaurentSeries K)[X] := Polynomial.C.comp (ι.comp PowerSeries.C)
  let evalXY : MvPolynomial (Fin 2) K →+* (LaurentSeries K)[X] :=
    MvPolynomial.eval₂Hom baseHom ![Polynomial.X, Polynomial.C (ι PowerSeries.X)]
  have hevalXY_coeff : ∀ (p : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ),
      ((evalXY p).coeff (d 0)).coeff ((d 1 : ℕ) : ℤ) = p.coeff d := by
    intro p d
    induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      have hmon : evalXY (MvPolynomial.monomial e c) =
          Polynomial.monomial (e 0) (ι (PowerSeries.C c * PowerSeries.X ^ (e 1))) := by
        simp only [evalXY, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, baseHom,
          RingHom.comp_apply, Finsupp.prod_pow, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_mul, map_pow]
        rw [← Polynomial.C_pow, mul_left_comm, ← Polynomial.C_mul, mul_comm,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, Polynomial.coeff_monomial, Finsupp.single_apply, MvPolynomial.coeff_monomial]
      by_cases h0 : e 0 = d 0
      · rw [ite_eq_left h0, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul_X_pow]
        by_cases h1 : e 1 = d 1
        · have hed : e = d := by ext k; fin_cases k <;> simp [h0, h1]
          rw [ite_eq_left h1.symm, ite_eq_left hed]
        · have hed : e ≠ d := fun h ↦ h1 (by rw [h])
          rw [ite_eq_right (Ne.symm h1), ite_eq_right hed]
      · have hed : e ≠ d := fun h ↦ h0 (by rw [h])
        rw [ite_eq_right h0, ite_eq_right hed]
        rfl
    | add p q ihp ihq =>
      rw [map_add, Polynomial.coeff_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ihp, ihq]
  have hevalXY_inj : Function.Injective evalXY := by
    intro p q hpq; ext d; rw [← hevalXY_coeff p d, ← hevalXY_coeff q d, hpq]
  let Q₂ : Polynomial (LaurentSeries K)[X] := (MvPolynomial.finSuccEquiv K 2 P₂).map evalXY
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have hR0 : MvPolynomial.finSuccEquiv K 2 P₂ = 0 :=
      Polynomial.map_injective evalXY hevalXY_inj (by simpa [Q₂] using h0)
    exact hP₂ ((MvPolynomial.finSuccEquiv K 2).injective (by simpa using hR0))
  have hhom : ∀ p : MvPolynomial (Fin 3) K,
      Polynomial.aeval (bivToIterLaurent K ψ) ((MvPolynomial.finSuccEquiv K 2 p).map evalXY) =
        bivToIterLaurent K (evalBivPoly3 p ψ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_C']
      simp [evalXY, baseHom, ι, bivToIterLaurent, evalBivPoly3_def, MvPowerSeries.algebraMap_apply,
        PowerSeries.algebraMap_apply']
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, evalBivPoly3_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, evalBivPoly3_def] at ih ⊢
      rw [ih]
      congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp [bivToIterLaurent]
      · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [evalXY, bivToIterLaurent, PowerSeries.algebraMap_apply']
      · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [evalXY, ι, bivToIterLaurent, PowerSeries.algebraMap_apply']
  have haeval : Polynomial.aeval (bivToIterLaurent K ψ) Q₂ = 0 := by rw [hhom P₂, hψ, map_zero]
  exact PowerSeries.isDFinite_of_isAlgebraic ⟨Q₂, hQ₂_ne, haeval⟩

private theorem isDFinite_bivToIterLaurent_bivEvalYZero {K : Type*} [Field K]
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hg : evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0) :
    PowerSeries.IsDFinite (LaurentSeries K) (bivToIterLaurent K (bivEvalYZero K ψ)) := by
  let φ : K →+* LaurentSeries K := (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C
  have hφ_inj : Function.Injective φ :=
    HahnSeries.ofPowerSeries_injective.comp PowerSeries.C_injective
  let evalX : MvPolynomial (Fin 1) K →+* (LaurentSeries K)[X] :=
    (Polynomial.mapRingHom φ).comp (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
  have hevalX_inj : Function.Injective evalX :=
    (Polynomial.map_injective φ hφ_inj).comp (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective
  let Q₁ : Polynomial (LaurentSeries K)[X] := (MvPolynomial.finSuccEquiv K 1 P₁).map evalX
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have hR0 : MvPolynomial.finSuccEquiv K 1 P₁ = 0 :=
      Polynomial.map_injective evalX hevalX_inj (by simpa [Q₁] using h0)
    exact hP₁ ((MvPolynomial.finSuccEquiv K 1).injective (by simpa using hR0))
  have hhom : ∀ p : MvPolynomial (Fin 2) K,
      Polynomial.aeval (bivToIterLaurent K (bivEvalYZero K ψ))
          ((MvPolynomial.finSuccEquiv K 1 p).map evalX) =
        PowerSeries.map φ (evalUnivarPoly2 p (bivToUnivarYZero K ψ)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_C']
      simp [evalX, φ, evalUnivarPoly2_def, MvPolynomial.uniqueAlgEquiv_apply,
        PowerSeries.algebraMap_apply']
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, evalUnivarPoly2_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, evalUnivarPoly2_def] at ih ⊢
      rw [ih]
      congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp [bivToIterLaurent_bivEvalYZero, φ]
      · rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [evalX, MvPolynomial.uniqueAlgEquiv_apply, PowerSeries.algebraMap_apply']
  have haeval : Polynomial.aeval (bivToIterLaurent K (bivEvalYZero K ψ)) Q₁ = 0 := by
    rw [hhom P₁, hg, map_zero]
  exact PowerSeries.isDFinite_of_isAlgebraic ⟨Q₁, hQ₁_ne, haeval⟩

/-- If `ψ(x, y)` and `ψ(x, 0)` satisfy nonzero polynomial relations `P₂(ψ(x, y), x, y) = 0` and
`P₁(ψ(x, 0), x) = 0`, then for every 4-variable polynomial `Q`, the series
`Q(ψ(x, y), ψ(x, 0), x, y)` is D-finite over `LaurentSeries K`. -/
theorem isDFinite_bivToIterLaurent_evalBivFE {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K}
    (hψ : evalBivPoly3 P₂ ψ = 0)
    (hg : evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0) :
    PowerSeries.IsDFinite (LaurentSeries K)
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivEquivIter K (evalBivFE Q ψ))) := by
  change PowerSeries.IsDFinite (LaurentSeries K) (bivToIterLaurent K (evalBivFE Q ψ))
  have hf₀ : PowerSeries.IsDFinite (LaurentSeries K) (bivToIterLaurent K ψ) :=
    isDFinite_bivToIterLaurent_of_bivPoly3 hP₂ hψ
  have hf₁ : PowerSeries.IsDFinite (LaurentSeries K) (bivToIterLaurent K (bivEvalYZero K ψ)) :=
    isDFinite_bivToIterLaurent_bivEvalYZero hP₁ hg
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hC : bivToIterLaurent K (evalBivFE (MvPolynomial.C a) ψ) =
        ((Polynomial.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a)) :
          (LaurentSeries K)[X]) : PowerSeries (LaurentSeries K)) := by
      simp [bivToIterLaurent]
    rw [hC]
    exact PowerSeries.isDFinite_polynomial (LaurentSeries K) _
  | add Q₁ Q₂ ih₁ ih₂ => rw [evalBivFE_add, map_add]; exact ih₁.add ih₂
  | mul_X Q i ih =>
    rw [evalBivFE_mul, map_mul]
    refine ih.mul ?_
    fin_cases i <;> dsimp
    · simpa using hf₀
    · simpa using hf₁
    · have hX : bivToIterLaurent K (evalBivFE (MvPolynomial.X 2) ψ) =
          ((Polynomial.X : (LaurentSeries K)[X]) : PowerSeries (LaurentSeries K)) := by
        simp [bivToIterLaurent]
      rw [hX]
      exact PowerSeries.isDFinite_polynomial (LaurentSeries K) Polynomial.X
    · have hY : bivToIterLaurent K (evalBivFE (MvPolynomial.X 3) ψ) =
          ((Polynomial.C (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) :
            (LaurentSeries K)[X]) : PowerSeries (LaurentSeries K)) := by
        simp [bivToIterLaurent]
      rw [hY]
      exact PowerSeries.isDFinite_polynomial (LaurentSeries K) _

private theorem bivEquivIter_pderiv_zero {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    bivEquivIter R (MvPowerSeries.pderiv 0 ψ) = d⁄dX (bivEquivIter R ψ) := by
  ext n m
  rw [coeff_coeff_bivEquivIter, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative]
  have h1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m) + Finsupp.single 0 1 =
      Finsupp.single 0 (n + 1) + Finsupp.single 1 m := by
    ext k; fin_cases k <;> simp
  have h2 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) 0 = n := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  rw [h1, h2, ← coeff_coeff_bivEquivIter, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by push_cast; ring,
    mul_comm _ (((n + 1 : ℕ) : R)), ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,
    mul_comm (((n + 1 : ℕ) : PowerSeries R)) _]
  push_cast
  rfl

private theorem bivToIterLaurent_pderiv_zero {K : Type*} [Field K]
    (ψ : MvPowerSeries (Fin 2) K) :
    bivToIterLaurent K (MvPowerSeries.pderiv 0 ψ) = d⁄dX (bivToIterLaurent K ψ) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.pderiv 0 ψ)) =
    d⁄dX (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivEquivIter K ψ))
  rw [bivEquivIter_pderiv_zero, PowerSeries.derivative_map]

private theorem bivToIterLaurent_iterate_pderiv_zero {K : Type*} [Field K]
    (ψ : MvPowerSeries (Fin 2) K) (i : ℕ) :
    bivToIterLaurent K ((MvPowerSeries.pderiv 0)^[i] ψ) = (d⁄dX)^[i] (bivToIterLaurent K ψ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      bivToIterLaurent_pderiv_zero, ih]

private noncomputable def bivPolyEquivIter (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃+* (K[X])[X] :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

private theorem bivPolyEquivIter_C {K : Type*} [Field K] (c : K) :
    bivPolyEquivIter K (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C c)) = _
  rw [finSuccEquiv_C']; simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem bivPolyEquivIter_X_zero {K : Type*} [Field K] :
    bivPolyEquivIter K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private theorem bivPolyEquivIter_X_one {K : Type*} [Field K] :
    bivPolyEquivIter K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 1)) = _
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private noncomputable def evalXYRat (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K →+* (RatFunc K)[X] :=
  (Polynomial.mapRingHom (algebraMap K[X] (RatFunc K))).comp (bivPolyEquivIter K).toRingHom

private theorem evalXYRat_injective (K : Type*) [Field K] :
    Function.Injective (evalXYRat K) :=
  (Polynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))).comp
    (bivPolyEquivIter K).injective

private theorem bivToIterLaurent_C {K : Type*} [Field K] (c : K) :
    bivToIterLaurent K (MvPowerSeries.C c) = PowerSeries.C (HahnSeries.C c) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.C c)) = _
  rw [bivEquivIter_C, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]

private theorem bivToIterLaurent_X_zero {K : Type*} [Field K] :
    bivToIterLaurent K (MvPowerSeries.X 0) = PowerSeries.X := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.X 0)) = _
  rw [bivEquivIter_X_zero, PowerSeries.map_X]

private theorem bivToIterLaurent_X_one {K : Type*} [Field K] :
    bivToIterLaurent K (MvPowerSeries.X 1) =
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.X 1)) = _
  rw [bivEquivIter_X_one, PowerSeries.map_C]

private theorem algebraMap_evalXYRat {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K) :
    algebraMap (RatFunc K)[X] (PowerSeries (LaurentSeries K)) (evalXYRat K p) =
      bivToIterLaurent K (p : MvPowerSeries (Fin 2) K) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [evalXYRat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bivPolyEquivIter_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C, MvPolynomial.coe_C,
      bivToIterLaurent_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K),
      Polynomial.algebraMap_hahnSeries_apply ℤ, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  | add p q ihp ihq => simp only [map_add, MvPolynomial.coe_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.coe_mul] at ih ⊢; rw [ih]; congr 1
    fin_cases i <;> dsimp
    · simp [evalXYRat, bivPolyEquivIter_X_zero, PowerSeries.algebraMap_apply',
        bivToIterLaurent_X_zero]
    · rw [evalXYRat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        bivPolyEquivIter_X_one, Polynomial.coe_mapRingHom, Polynomial.map_C,
        PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C, MvPolynomial.coe_X,
        bivToIterLaurent_X_one, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K),
        Polynomial.algebraMap_hahnSeries_apply ℤ, Polynomial.coe_X]

private theorem aeval_bivToIterLaurent_of_bivPoly3 {K : Type*} [Field K]
    (p : MvPolynomial (Fin 3) K) (ψ : MvPowerSeries (Fin 2) K) :
    Polynomial.aeval (bivToIterLaurent K ψ)
        ((MvPolynomial.finSuccEquiv K 2 p).map (evalXYRat K)) =
      bivToIterLaurent K (evalBivPoly3 p ψ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [finSuccEquiv_C', Polynomial.map_C, Polynomial.aeval_C, algebraMap_evalXYRat,
      MvPolynomial.coe_C, evalBivPoly3_def, MvPolynomial.aeval_C]
    rfl
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.map_add, evalBivPoly3_def] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.map_mul, evalBivPoly3_def] at ih ⊢; rw [ih]; congr 1
    fin_cases i <;> dsimp
    · rw [MvPolynomial.finSuccEquiv_X_zero]; simp [bivToIterLaurent]
    · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [algebraMap_evalXYRat]
    · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [algebraMap_evalXYRat]

private theorem clear_ratFunc_poly_denoms {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (p : ι → (RatFunc K)[X]) :
    ∃ (D : K[X]) (q : ι → (K[X])[X]), D ≠ 0 ∧
      ∀ i ∈ s, (q i).map (algebraMap K[X] (RatFunc K)) =
        Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i := by
  classical
  let S : Finset (Σ _ : ι, ℕ) := s.sigma fun i ↦ (p i).support
  let denomOf : (Σ _ : ι, ℕ) → K[X] := fun x ↦ ((p x.1).coeff x.2).denom
  let D : K[X] := ∏ x ∈ S, denomOf x
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ RatFunc.denom_ne_zero _
  let q : ι → (K[X])[X] := fun i ↦
    ∑ j ∈ (p i).support, Polynomial.monomial j
      ((∏ y ∈ S.erase ⟨i, j⟩, denomOf y) * ((p i).coeff j).num)
  refine ⟨D, q, hD_ne, fun i hi ↦ ?_⟩
  have hmul : Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i =
      ∑ j ∈ (p i).support, Polynomial.monomial j
        (algebraMap K[X] (RatFunc K) D * (p i).coeff j) := by
    conv_lhs => rw [(p i).as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmul, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.map_monomial]
  congr 1
  have hij : (⟨i, j⟩ : Σ _ : ι, ℕ) ∈ S := Finset.mem_sigma.mpr ⟨hi, hj⟩
  have hD_fac : D = (∏ y ∈ S.erase ⟨i, j⟩, denomOf y) * denomOf ⟨i, j⟩ := by
    rw [mul_comm, Finset.mul_prod_erase S denomOf hij]
  have hden_ne : algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) ≠ 0 :=
    ((IsFractionRing.injective K[X] (RatFunc K)).ne_iff' (map_zero _)).mpr
      (RatFunc.denom_ne_zero _)
  rw [map_mul, hD_fac, map_mul, mul_assoc]
  congr 1
  calc
    algebraMap K[X] (RatFunc K) ((p i).coeff j).num
      = algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) *
          (algebraMap K[X] (RatFunc K) ((p i).coeff j).num /
            algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩)) := (mul_div_cancel₀ _ hden_ne).symm
    _ = algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) * (p i).coeff j := by
        rw [RatFunc.num_div_denom]

private noncomputable def stepDerivOp {k : Type*} [CommRing k] {r : ℕ}
    (a : Fin (r + 1) → k[X]) : Fin (r + 2) → k[X] :=
  Fin.snoc (fun i ↦ (a i).derivative) 0 + Fin.cons (α := fun _ ↦ k[X]) 0 a

private theorem stepDerivOp_last {k : Type*} [CommRing k] {r : ℕ}
    (a : Fin (r + 1) → k[X]) :
    stepDerivOp a (Fin.last (r + 1)) = a (Fin.last r) := by
  dsimp only [stepDerivOp, Pi.add_apply]
  rw [Fin.snoc_last (α := fun _ ↦ k[X]), show Fin.last (r + 1) = (Fin.last r).succ from rfl,
    Fin.cons_succ, zero_add]

private theorem evalDerivOp_stepDerivOp {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {r : ℕ} (a : Fin (r + 1) → k[X]) (u : L⟦X⟧) :
    ∑ j : Fin (r + 2), stepDerivOp a j • (d⁄dX)^[j] u =
      d⁄dX (∑ i : Fin (r + 1), a i • (d⁄dX)^[i] u) := by
  let step0 : Fin (r + 2) → k[X] := Fin.snoc (fun i ↦ (a i).derivative) 0
  let step1 : Fin (r + 2) → k[X] := Fin.cons (α := fun _ ↦ k[X]) 0 a
  have hsplit : ∑ j : Fin (r + 2), stepDerivOp a j • (d⁄dX)^[j] u =
      (∑ j : Fin (r + 2), step0 j • (d⁄dX)^[j] u) +
      (∑ j : Fin (r + 2), step1 j • (d⁄dX)^[j] u) := by
    simp_rw [stepDerivOp, Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
  have h1 : ∑ j : Fin (r + 2), step0 j • (d⁄dX)^[j] u =
      ∑ i : Fin (r + 1), (a i).derivative • (d⁄dX)^[i] u := by
    dsimp only [step0]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, zero_smul, add_zero]
  have h2 : ∑ j : Fin (r + 2), step1 j • (d⁄dX)^[j] u =
      ∑ i : Fin (r + 1), a i • d⁄dX ((d⁄dX)^[i] u) := by
    dsimp only [step1]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, Fin.val_succ,
      Function.iterate_succ_apply']
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (PowerSeries.derivative_polynomial_smul (a i) ((d⁄dX)^[i] u)).symm

private noncomputable def iterStepDerivOp {k : Type*} [CommRing k] {r : ℕ} :
    ∀ j : ℕ, (Fin (r + 1) → k[X]) → (Fin (r + j + 1) → k[X])
  | 0, a => a
  | j + 1, a => stepDerivOp (iterStepDerivOp j a)

private theorem iterStepDerivOp_last {k : Type*} [CommRing k] {r : ℕ}
    (j : ℕ) (a : Fin (r + 1) → k[X]) :
    iterStepDerivOp j a (Fin.last (r + j)) = a (Fin.last r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change stepDerivOp (iterStepDerivOp j a) (Fin.last (r + j + 1)) = _
    rw [stepDerivOp_last, ih]

private theorem evalDerivOp_iterStepDerivOp {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {r : ℕ} (j : ℕ) (a : Fin (r + 1) → k[X]) (u : L⟦X⟧) :
    ∑ l : Fin (r + j + 1), iterStepDerivOp j a l • (d⁄dX)^[l] u =
      (d⁄dX)^[j] (∑ i : Fin (r + 1), a i • (d⁄dX)^[i] u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact evalDerivOp_stepDerivOp (iterStepDerivOp j a) u

private noncomputable def compDerivOp {k : Type*} [CommRing k] {r s : ℕ}
    (b : Fin (s + 1) → k[X]) (a : Fin (r + 1) → k[X]) : Fin (r + s + 1) → k[X] :=
  fun l ↦ ∑ j : Fin (s + 1),
    b j * (if h : (l : ℕ) ≤ r + (j : ℕ) then iterStepDerivOp j a ⟨l, Nat.lt_succ_of_le h⟩ else 0)

private theorem compDerivOp_last {k : Type*} [CommRing k] {r s : ℕ}
    (b : Fin (s + 1) → k[X]) (a : Fin (r + 1) → k[X]) :
    compDerivOp b a (Fin.last (r + s)) = b (Fin.last s) * a (Fin.last r) := by
  dsimp only [compDerivOp]
  rw [Finset.sum_eq_single (Fin.last s)]
  · simp only [Fin.val_last, le_rfl, ↓reduceDIte]
    change b (Fin.last s) * iterStepDerivOp s a (Fin.last (r + s)) = _
    rw [iterStepDerivOp_last]
  · intro j _ hj
    have hj_lt : (j : ℕ) < s := Fin.val_lt_last hj
    rw [dite_eq_right (by simp; omega), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem evalDerivOp_compDerivOp {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {r s : ℕ} (b : Fin (s + 1) → k[X]) (a : Fin (r + 1) → k[X]) (u : L⟦X⟧) :
    ∑ l : Fin (r + s + 1), compDerivOp b a l • (d⁄dX)^[l] u =
      ∑ j : Fin (s + 1), b j • (d⁄dX)^[j] (∑ i : Fin (r + 1), a i • (d⁄dX)^[i] u) := by
  simp_rw [compDerivOp, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.smul_sum, ← evalDerivOp_iterStepDerivOp (j : ℕ) a u]
  congr 1
  let padOp : ℕ → k[X] := fun l ↦
    if h : l ≤ r + (j : ℕ) then iterStepDerivOp j a ⟨l, Nat.lt_succ_of_le h⟩ else 0
  have h1 : ∑ l : Fin (r + s + 1), (if h : (l : ℕ) ≤ r + (j : ℕ) then
        iterStepDerivOp j a ⟨l, Nat.lt_succ_of_le h⟩ else 0) • (d⁄dX)^[l] u =
      ∑ l : Fin (r + s + 1), padOp (l : ℕ) • (d⁄dX)^[(l : ℕ)] u := rfl
  have h2 : ∑ l : Fin (r + (j : ℕ) + 1), iterStepDerivOp j a l • (d⁄dX)^[l] u =
      ∑ l : Fin (r + (j : ℕ) + 1), padOp (l : ℕ) • (d⁄dX)^[(l : ℕ)] u :=
    Finset.sum_congr rfl fun l _ ↦ by
      have hl : (l : ℕ) ≤ r + (j : ℕ) := Nat.lt_succ_iff.mp l.isLt
      simp [padOp, hl]
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun l ↦ padOp l • (d⁄dX)^[l] u) (r + s + 1),
    Fin.sum_univ_eq_sum_range (fun l ↦ padOp l • (d⁄dX)^[l] u) (r + (j : ℕ) + 1)]
  have hsub : Finset.range (r + (j : ℕ) + 1) ⊆ Finset.range (r + s + 1) := by
    have hj_le : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    exact Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  intro l _ hl
  have hl_gt : ¬ l ≤ r + (j : ℕ) := fun h ↦ hl (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  simp [padOp, hl_gt]

private theorem exists_common_ode_finset {k L : Type*} [Field k] [Field L] [Algebra k L]
    (S : Finset L⟦X⟧) (hS : ∀ f ∈ S, PowerSeries.IsDFinite k f) :
    ∃ (r : ℕ) (a : Fin (r + 1) → k[X]), a (Fin.last r) ≠ 0 ∧
      ∀ f ∈ S, ∑ i, a i • (d⁄dX)^[i] f = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨0, ![1], by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert f S hf_not ih =>
    have hS' : ∀ g ∈ S, PowerSeries.IsDFinite k g := fun g hg ↦
      hS g (Finset.mem_insert_of_mem hg)
    obtain ⟨r₁, a₁, ha₁, hS_ode⟩ := ih hS'
    have hf_df : PowerSeries.IsDFinite k f := hS f (Finset.mem_insert_self f S)
    let g : L⟦X⟧ := ∑ i : Fin (r₁ + 1), a₁ i • (d⁄dX)^[i] f
    have hg_df : PowerSeries.IsDFinite k g := by
      refine Finset.sum_induction (fun i ↦ a₁ i • (d⁄dX)^[i] f)
        (fun x ↦ PowerSeries.IsDFinite k x) (fun _ _ hx hy ↦ hx.add hy)
        (PowerSeries.isDFinite_zero (k := k) (K := L)) fun i _ ↦ ?_
      rw [Algebra.smul_def]
      exact (PowerSeries.isDFinite_algebraMap (a₁ i)).mul (hf_df.iterate_derivative i)
    obtain ⟨r₂, a₂, ha₂, hg_ode⟩ := PowerSeries.isDFinite_def.mp hg_df
    refine ⟨r₁ + r₂, compDerivOp a₂ a₁, ?_, fun h hh ↦ ?_⟩
    · rw [compDerivOp_last]; exact mul_ne_zero ha₂ ha₁
    · rw [evalDerivOp_compDerivOp]
      rcases Finset.mem_insert.mp hh with rfl | hhS
      · exact hg_ode
      · simp only [hS_ode h hhS, Function.iterate_fixed (map_zero d⁄dX), smul_zero,
          Finset.sum_const_zero]

/-- **Uniform bivariate `x`-ODE for algebraic power series.** Given any nonzero 3-variable
polynomial `P₄(E, x, y)`, there exists a single nontrivial linear differential operator in `∂_x`
with coefficients in `MvPolynomial (Fin 2) K` annihilating *every* bivariate power series `E`
solving `P₄(E, x, y) = 0`. -/
theorem exists_uniform_pderiv_zero_ode_of_bivPoly3 {K : Type*} [Field K]
    {P₄ : MvPolynomial (Fin 3) K} (hP₄ : P₄ ≠ 0) :
    ∃ (r : ℕ) (a : Fin (r + 1) → MvPolynomial (Fin 2) K), a (Fin.last r) ≠ 0 ∧
      ∀ E : MvPowerSeries (Fin 2) K, evalBivPoly3 P₄ E = 0 →
        ∑ i, (a i : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 0)^[i] E = 0 := by
  classical
  let R₄ : Polynomial (RatFunc K)[X] := (MvPolynomial.finSuccEquiv K 2 P₄).map (evalXYRat K)
  have hR₄_ne : R₄ ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.finSuccEquiv K 2 P₄ = 0 :=
      Polynomial.map_injective (evalXYRat K) (evalXYRat_injective K) (by simpa [R₄] using h0)
    exact hP₄ ((MvPolynomial.finSuccEquiv K 2).injective (by simpa using h1))
  let ι_alg : (RatFunc K)[X] →+* PowerSeries (LaurentSeries K) :=
    algebraMap (RatFunc K)[X] (PowerSeries (LaurentSeries K))
  have hι_inj : Function.Injective ι_alg := by
    intro p q hpq
    have hcoeff : p.map (algebraMap (RatFunc K) (LaurentSeries K)) =
        q.map (algebraMap (RatFunc K) (LaurentSeries K)) := by
      apply Polynomial.coe_injective (LaurentSeries K)
      simpa [ι_alg, PowerSeries.algebraMap_apply'] using hpq
    exact Polynomial.map_injective (algebraMap (RatFunc K) (LaurentSeries K))
      (RingHom.injective _) hcoeff
  let Q₄ : Polynomial (PowerSeries (LaurentSeries K)) := R₄.map ι_alg
  have hQ₄_ne : Q₄ ≠ 0 := by
    intro h0
    exact hR₄_ne (Polynomial.map_injective ι_alg hι_inj (by simpa [Q₄] using h0))
  let S : Finset (PowerSeries (LaurentSeries K)) := Q₄.roots.toFinset
  have hS_df : ∀ f ∈ S, PowerSeries.IsDFinite (RatFunc K) f := by
    intro f hf
    have hroot : Q₄.IsRoot f := (Polynomial.mem_roots hQ₄_ne).mp (Multiset.mem_toFinset.mp hf)
    have haeval : Polynomial.aeval f R₄ = 0 := by
      change R₄.eval₂ ι_alg f = 0
      rw [Polynomial.eval₂_eq_eval_map]
      exact hroot
    exact PowerSeries.isDFinite_of_isAlgebraic ⟨R₄, hR₄_ne, haeval⟩
  obtain ⟨r, p, hp_last, hode⟩ := exists_common_ode_finset S hS_df
  obtain ⟨D, q, hD_ne, hq⟩ := clear_ratFunc_poly_denoms (Finset.univ : Finset (Fin (r + 1))) p
  let a : Fin (r + 1) → MvPolynomial (Fin 2) K := fun i ↦ (bivPolyEquivIter K).symm (q i)
  have ha_last : a (Fin.last r) ≠ 0 := by
    intro h0
    have hq0 : q (Fin.last r) = 0 := by simpa [a] using congrArg (bivPolyEquivIter K) h0
    have hmul0 := hq (Fin.last r) (Finset.mem_univ _)
    rw [hq0, Polynomial.map_zero] at hmul0
    have hCD : Polynomial.C (algebraMap K[X] (RatFunc K) D) ≠ 0 :=
      Polynomial.C_ne_zero.mpr
        (((IsFractionRing.injective K[X] (RatFunc K)).ne_iff' (map_zero _)).mpr hD_ne)
    exact (mul_ne_zero hCD hp_last) hmul0.symm
  refine ⟨r, a, ha_last, fun E hE ↦ ?_⟩
  have hE_mem : bivToIterLaurent K E ∈ S := by
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₄_ne).mpr ?_)
    change (R₄.map ι_alg).eval (bivToIterLaurent K E) = 0
    rw [Polynomial.eval_map]
    change Polynomial.aeval (bivToIterLaurent K E) R₄ = 0
    rw [aeval_bivToIterLaurent_of_bivPoly3, hE, map_zero]
  have hE_ode := hode (bivToIterLaurent K E) hE_mem
  apply bivToIterLaurent_injective K
  rw [map_zero, map_sum]
  have hterm : ∀ i : Fin (r + 1),
      bivToIterLaurent K ((a i : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 0)^[i] E) =
        Polynomial.C (algebraMap K[X] (RatFunc K) D) •
          (p i • (d⁄dX)^[i] (bivToIterLaurent K E)) := fun i ↦ by
    rw [map_mul, bivToIterLaurent_iterate_pderiv_zero, ← algebraMap_evalXYRat]
    have hev : evalXYRat K (a i) = Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i := by
      simpa [evalXYRat, Polynomial.coe_mapRingHom, a] using hq i (Finset.mem_univ i)
    rw [hev, ← Algebra.smul_def, mul_smul]
  simp_rw [hterm, ← Finset.smul_sum, hE_ode, smul_zero]

private theorem charZero_laurentSeries (K : Type*) [Field K] [CharZero K] :
    CharZero (LaurentSeries K) :=
  charZero_of_inj_zero fun n hn ↦ by
    rw [← map_natCast (HahnSeries.C : K →+* LaurentSeries K) n,
      ← map_zero (HahnSeries.C : K →+* LaurentSeries K)] at hn
    exact Nat.cast_eq_zero.mp (HahnSeries.C_injective hn)

/-- **Holonomic verification certificate (Step 3).** Over a field `K` of characteristic zero, for
any functional equation `Q` and nonzero polynomial relations `P₂(ψ(x, y), x, y) = 0` (`P₂ ≠ 0`)
and `P₁(ψ(x, 0), x) = 0` (`P₁ ≠ 0`), there exists a uniform finite cutoff `N₀ : ℕ` (depending
solely on `(Q, P₂, P₁)`) such that for every `(P₂, P₁)`-solution `ψ`, vanishing of
`xCoeff (evalBivFE Q ψ) n` for `n < N₀` implies `IsBivFESolution Q ψ`. -/
theorem exists_threshold_holonomic_certificate {K : Type*} [Field K] [CharZero K]
    (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₂ ψ = 0 →
      evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) → IsBivFESolution Q ψ := by
  obtain ⟨P₄, hP₄, hP₄_eval⟩ := exists_bivPoly3_evalBivFE_eq_zero Q hP₂ hP₁
  obtain ⟨r, a_poly, ha_poly, hode_poly⟩ := exists_uniform_pderiv_zero_ode_of_bivPoly3 hP₄
  let a : Fin (r + 1) → PowerSeries (LaurentSeries K) :=
    fun i ↦ bivToIterLaurent K (a_poly i : MvPowerSeries (Fin 2) K)
  have ha : a (Fin.last r) ≠ 0 := fun h0 ↦ by
    have hcoe : (a_poly (Fin.last r) : MvPowerSeries (Fin 2) K) = 0 :=
      bivToIterLaurent_injective K (h0.trans (map_zero _).symm)
    exact ha_poly (MvPolynomial.coe_inj.mp hcoe)
  have : CharZero (LaurentSeries K) := charZero_laurentSeries K
  obtain ⟨N₀, hN₀⟩ := exists_threshold_ode_eq_zero r a ha
  refine ⟨N₀, fun ψ hψ hg hcoeff ↦ ?_⟩
  have hE_ode : ∑ i, a i * (d⁄dX)^[i] (bivToIterLaurent K (evalBivFE Q ψ)) = 0 := by
    have h0 := congrArg (bivToIterLaurent K) (hode_poly (evalBivFE Q ψ) (hP₄_eval ψ hψ hg))
    rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    rw [map_mul, bivToIterLaurent_iterate_pderiv_zero]
  have hE0 : bivToIterLaurent K (evalBivFE Q ψ) = 0 := by
    refine hN₀ _ hE_ode fun n hn ↦ ?_
    change PowerSeries.coeff n
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivEquivIter K (evalBivFE Q ψ))) = 0
    rw [PowerSeries.coeff_map, ← xCoeff_def, hcoeff n hn, map_zero]
  rw [isBivFESolution_def]
  exact bivToIterLaurent_injective K (hE0.trans (map_zero _).symm)

/-- **Holonomic verification certificate specialized to a single bivariate algebraic equation.**
If `P₂(g, x, 0)` is a nonzero polynomial in `(g, x)`, there exists a uniform cutoff `N₀ : ℕ`
(depending solely on `(Q, P₂)`) such that for any `ψ` satisfying `P₂(ψ(x, y), x, y) = 0`,
vanishing of `xCoeff (evalBivFE Q ψ) n` for `n < N₀` implies `IsBivFESolution Q ψ`. -/
theorem exists_threshold_holonomic_certificate_of_bivPoly3 {K : Type*} [Field K] [CharZero K]
    (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K}
    (hP₂_y0 : MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K)] P₂ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₂ ψ = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) → IsBivFESolution Q ψ := by
  have hP₂ : P₂ ≠ 0 := fun h0 ↦ hP₂_y0 (by simp [h0])
  let P₁ : MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K)] P₂
  have hhom : ∀ (ψ : MvPowerSeries (Fin 2) K) (p : MvPolynomial (Fin 3) K),
      evalUnivarPoly2 (MvPolynomial.aeval
          ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K)] p)
          (bivToUnivarYZero K ψ) =
        bivToUnivarYZero K (evalBivPoly3 p ψ) := by
    intro ψ p
    induction p using MvPolynomial.induction_on with
    | C c => simp [evalUnivarPoly2_def, evalBivPoly3_def, MvPowerSeries.algebraMap_apply]
    | add p q ihp ihq =>
      simp only [map_add, evalUnivarPoly2_def, evalBivPoly3_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, evalUnivarPoly2_def, evalBivPoly3_def] at ih ⊢
      rw [ih]
      congr 1
      fin_cases i <;> dsimp <;> simp
  obtain ⟨N₀, hN₀⟩ := exists_threshold_holonomic_certificate Q hP₂ hP₂_y0
  refine ⟨N₀, fun ψ hψ hcoeff ↦ hN₀ ψ hψ ?_ hcoeff⟩
  rw [hhom ψ P₂, hψ, map_zero]

end HolonomicCertificate

/-! ### Part 4: P-recursiveness of algebraic univariate power series -/

section PRecursive

/-- Every univariate power series `g : PowerSeries K` satisfying a nonzero polynomial equation
`P₁(g(x), x) = 0` with coefficients in a subfield `k ⊆ K` is D-finite over `k`. -/
theorem isDFinite_of_evalUnivarPoly2_eq_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P₁ : MvPolynomial (Fin 2) k} (hP₁ : P₁ ≠ 0) {g : PowerSeries K}
    (hg : evalUnivarPoly2 (P₁.map (algebraMap k K)) g = 0) :
    PowerSeries.IsDFinite k g := by
  let Q₁ : Polynomial k[X] :=
    (MvPolynomial.finSuccEquiv k 1 P₁).map
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toRingHom
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have hR0 : MvPolynomial.finSuccEquiv k 1 P₁ = 0 :=
      Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective
        (by simpa [Q₁] using h0)
    exact hP₁ ((MvPolynomial.finSuccEquiv k 1).injective (by simpa using hR0))
  have hhom : ∀ P : MvPolynomial (Fin 2) k,
      Polynomial.aeval g ((MvPolynomial.finSuccEquiv k 1 P).map
          (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toRingHom) =
        evalUnivarPoly2 (P.map (algebraMap k K)) g := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_C']
      simp [evalUnivarPoly2_def, MvPolynomial.uniqueAlgEquiv_apply, PowerSeries.algebraMap_apply']
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, evalUnivarPoly2_def] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, Polynomial.map_mul, evalUnivarPoly2_def] at ih ⊢
      rw [ih]
      congr 1
      fin_cases i <;> dsimp
      · rw [MvPolynomial.finSuccEquiv_X_zero]; simp
      · rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [MvPolynomial.uniqueAlgEquiv_apply, PowerSeries.algebraMap_apply']
  have haeval : Polynomial.aeval g Q₁ = 0 := by rw [hhom P₁, hg]
  exact PowerSeries.isDFinite_of_isAlgebraic ⟨Q₁, hQ₁_ne, haeval⟩

/-- **P-recursiveness of algebraic univariate power series.** Over any field extension `k → K`, if
`g : PowerSeries K` satisfies a nonzero polynomial equation `P₁(g(x), x) = 0` over `k`, then `g`
is D-finite over `k` and its coefficients satisfy a nontrivial linear recurrence with polynomial
coefficients in `k[X]`. -/
theorem pRecursive_of_evalUnivarPoly2_eq_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P₁ : MvPolynomial (Fin 2) k} (hP₁ : P₁ ≠ 0) {g : PowerSeries K}
    (hg : evalUnivarPoly2 (P₁.map (algebraMap k K)) g = 0) :
    PowerSeries.IsDFinite k g ∧
      ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ, ∑ i, (q i).eval (n : k) • PowerSeries.coeff (n + i) g = 0 :=
  have hdf := isDFinite_of_evalUnivarPoly2_eq_zero hP₁ hg
  ⟨hdf, PowerSeries.isDFinite_iff_pRecursive.mp hdf⟩

end PRecursive

end Papers.arxiv_2403_07009
