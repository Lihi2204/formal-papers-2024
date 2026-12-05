module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Complete Exponential Bell Polynomials and Eulerian Polynomials

This module formalizes the complete exponential Bell polynomials $Y_m(u_1, \dots, u_m)$ and the
Eulerian polynomials $A_m(x)$ with their Euler differential operator identity, power series
expansions, and exponential generating function from `arXiv:2405.01877`.

## Main declarations

- `completeBellPoly`, `bellMultiIndices`, `completeBellPoly_eq_sum_ordBellPoly`,
  `completeBellPoly_eq_sum_bellMultiIndices`, `iteratedDeriv_const_mul_exp`: complete exponential
  Bell polynomials, bridge to `ordBellPoly` and the partition-sum formula, and the iterated
  derivative of $c_0 e^{f(t)}$.
- `eulerianPoly`, `eulerDeriv`, `eulerDeriv_iterate_div_one_sub`, `hasSum_pow_mul_pow_eq_div`,
  `hasSum_pow_mul_pow_succ_eq_mul_div`, `iteratedDeriv_eulerianGenFun_zero`: Eulerian polynomials
  $A_m(x)$, the Euler operator identity $D^m(x / (1 - x)) = x A_m(x) / (1 - x)^{m + 1}$,
  convergent power-series expansions on $\lVert x \rVert < 1$, and the exponential generating
  function $(1 - x) e^t / (e^{x t} - x e^t)$.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{define Bell polynomial}`: `completeBellPoly`, `bellMultiIndices`,
  `completeBellPoly_eq_sum_bellMultiIndices`, `completeBellPoly_three`.
- `\label{Eulerian polynomial relation}` and generating series: `eulerianPoly`, `eulerDeriv`,
  `eulerDeriv_iterate_div_one_sub`, `hasSum_pow_mul_pow_eq_div`,
  `hasSum_pow_mul_pow_succ_eq_mul_div`, `iteratedDeriv_eulerianGenFun_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology
open scoped Nat Polynomial

/-! ### Complete exponential Bell polynomials -/

section CompleteBellPoly

/-- The $m$-th complete exponential Bell polynomial $Y_m(u_1, \dots, u_m)$ over a commutative
semiring $R$, defined recursively by $Y_0(u) = 1$ and
$Y_{m + 1}(u) = \sum_{k = 0}^m \binom{m}{k} u_{k + 1} Y_{m - k}(u)$. -/
def completeBellPoly {R : Type*} [CommSemiring R] : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | m + 1, u =>
    ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * u (k + 1) * completeBellPoly (m - k) u

/-- Base case $Y_0(u) = 1$. -/
@[simp, grind =]
theorem completeBellPoly_zero {R : Type*} [CommSemiring R] (u : ℕ → R) :
    completeBellPoly 0 u = 1 := by
  simp [completeBellPoly]

/-- Recursive identity $Y_{m + 1}(u) = \sum_{k = 0}^m \binom{m}{k} u_{k + 1} Y_{m - k}(u)$. -/
theorem completeBellPoly_succ {R : Type*} [CommSemiring R] (m : ℕ) (u : ℕ → R) :
    completeBellPoly (m + 1) u =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * u (k + 1) * completeBellPoly (m - k) u := by
  rw [completeBellPoly]

/-- Evaluation $Y_1(u) = u_1$. -/
@[simp, grind =]
theorem completeBellPoly_one {R : Type*} [CommSemiring R] (u : ℕ → R) :
    completeBellPoly 1 u = u 1 := by
  simp [completeBellPoly_succ]

/-- Evaluation $Y_2(u) = u_1^2 + u_2$. -/
theorem completeBellPoly_two {R : Type*} [CommSemiring R] (u : ℕ → R) :
    completeBellPoly 2 u = u 1 ^ 2 + u 2 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_two]

/-- Support congruence: $Y_m(u)$ depends only on $u_1, \dots, u_m$. -/
theorem completeBellPoly_congr {R : Type*} [CommSemiring R] :
    ∀ {m : ℕ} {u v : ℕ → R}, (∀ j, 1 ≤ j → j ≤ m → u j = v j) →
      completeBellPoly m u = completeBellPoly m v
  | 0, u, v, _ => by simp
  | m + 1, u, v, h => by
    rw [completeBellPoly_succ, completeBellPoly_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [h (k + 1) (Nat.succ_pos k) (Nat.succ_le_succ hkm),
      completeBellPoly_congr fun j hj1 hj2 ↦ h j hj1 (by omega)]

/-- Ring homomorphisms commute with `completeBellPoly`. -/
theorem map_completeBellPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    ∀ (m : ℕ) (u : ℕ → R), f (completeBellPoly m u) = completeBellPoly m (fun j ↦ f (u j))
  | 0, u => by simp
  | m + 1, u => by
    rw [completeBellPoly_succ, completeBellPoly_succ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_natCast, map_completeBellPoly f (m - k) u]

private lemma ordBellPoly_weight_recurrence {R : Type*} [Field R] [CharZero R]
    (m : ℕ) (x : ℕ → R) :
    ((m + 1 : ℕ) : R) * ∑ k ∈ Finset.range (m + 2),
        (1 / (k.factorial : R)) * ordBellPoly (m + 1) k x =
      ∑ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : R) * x (j + 1) *
          ∑ r ∈ Finset.range (m - j + 1), (1 / (r.factorial : R)) * ordBellPoly (m - j) r x := by
  let f : PowerSeries R := PowerSeries.mk fun n ↦ if n = 0 then 0 else x n
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hfx : ∀ n k, PowerSeries.coeff n (f ^ k) = ordBellPoly n k x := fun n k ↦ by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
    exact ordBellPoly_congr fun j hj1 _ ↦ by simp [f, show j ≠ 0 by omega]
  have hstep : ∀ k : ℕ, ((m + 1 : ℕ) : R) * ordBellPoly (m + 1) (k + 1) x =
      ((k + 1 : ℕ) : R) * ∑ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : R) * x (j + 1) * ordBellPoly (m - j) k x := by
    intro k
    have hcoeff : PowerSeries.coeff m (PowerSeries.derivative (f ^ (k + 1))) =
        ((k + 1 : ℕ) : R) * PowerSeries.coeff m (PowerSeries.derivative f * f ^ k) := by
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul, map_nsmul,
        nsmul_eq_mul, mul_comm (f ^ k) (PowerSeries.derivative f)]
    rw [PowerSeries.coeff_derivative, hfx (m + 1) (k + 1)] at hcoeff
    have hcoeff' : ((m + 1 : ℕ) : R) * ordBellPoly (m + 1) (k + 1) x =
        ((k + 1 : ℕ) : R) * PowerSeries.coeff m (PowerSeries.derivative f * f ^ k) := by
      rw [← hcoeff]
      simp [Nat.cast_add, Nat.cast_one, mul_comm]
    rw [hcoeff', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr (M := R) rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, hfx (m - j) k]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_range_succ']
  simp only [ordBellPoly_succ_zero, mul_zero, add_zero, Finset.mul_sum]
  have hLHS :
      ∑ k ∈ Finset.range (m + 1),
          ((m + 1 : ℕ) : R) * ((1 / ((k + 1).factorial : R)) * ordBellPoly (m + 1) (k + 1) x) =
        ∑ k ∈ Finset.range (m + 1),
          (1 / (k.factorial : R)) *
            ∑ j ∈ Finset.range (m + 1),
              ((j + 1 : ℕ) : R) * x (j + 1) * ordBellPoly (m - j) k x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc
      ((m + 1 : ℕ) : R) * ((1 / ((k + 1).factorial : R)) * ordBellPoly (m + 1) (k + 1) x)
        = (1 / ((k + 1).factorial : R)) * (((m + 1 : ℕ) : R) * ordBellPoly (m + 1) (k + 1) x) := by
          ring
      _ = (1 / ((k + 1).factorial : R)) * (((k + 1 : ℕ) : R) *
            ∑ j ∈ Finset.range (m + 1),
              ((j + 1 : ℕ) : R) * x (j + 1) * ordBellPoly (m - j) k x) := by rw [hstep k]
      _ = (1 / (k.factorial : R)) *
            ∑ j ∈ Finset.range (m + 1),
              ((j + 1 : ℕ) : R) * x (j + 1) * ordBellPoly (m - j) k x := by
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hk, hkf]
  rw [hLHS]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrhs :
      ∑ k ∈ Finset.range (m - j + 1),
          ((j + 1 : ℕ) : R) * x (j + 1) * ((1 / (k.factorial : R)) * ordBellPoly (m - j) k x) =
        ∑ k ∈ Finset.range (m + 1),
          (1 / (k.factorial : R)) * (((j + 1 : ℕ) : R) * x (j + 1) * ordBellPoly (m - j) k x) := by
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero, mul_zero]
    · intro k _; ring
  rw [hrhs]

/-- Bridge between `completeBellPoly` and `ordBellPoly` over a characteristic-zero field:
$Y_m(u) = m! \sum_{k = 0}^m \frac{1}{k!} \widehat{B}_{m, k}(u_j / j!)$. -/
theorem completeBellPoly_eq_sum_ordBellPoly {R : Type*} [Field R] [CharZero R]
    (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u =
      (m.factorial : R) *
        ∑ k ∈ Finset.range (m + 1),
          (1 / (k.factorial : R)) * ordBellPoly m k (fun j ↦ u j / (j.factorial : R)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      have hrec := ordBellPoly_weight_recurrence m (fun j ↦ u j / (j.factorial : R))
      change ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * u (k + 1) * completeBellPoly (m - k) u =
        ((m + 1 : ℕ) : R) * ((m.factorial : R) *
          ∑ k ∈ Finset.range (m + 2),
            (1 / (k.factorial : R)) * ordBellPoly (m + 1) k (fun j ↦ u j / (j.factorial : R)))
      rw [mul_left_comm ((m + 1 : ℕ) : R) (m.factorial : R), hrec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (m - k) (by omega)]
      have hkf : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmkf : ((m - k).factorial : R) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hk1 : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hchoose : (m.choose k : R) =
          (m.factorial : R) / ((k.factorial : R) * ((m - k).factorial : R)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hkm
        have hcast : (m.choose k : R) * ((k.factorial : R) * ((m - k).factorial : R)) =
            (m.factorial : R) := by
          rw [← mul_assoc]
          exact_mod_cast hnat
        exact eq_div_of_mul_eq (mul_ne_zero hkf hmkf) hcast
      rw [hchoose, Nat.factorial_succ k, Nat.cast_mul]
      field_simp [hkf, hmkf, hk1]

/-- Finite index set of partition multiplicity tuples $(k_1, \dots, k_m) \in \{0, \dots, m\}^m$
satisfying $\sum_{i = 1}^m i \, k_i = m$. -/
def bellMultiIndices (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter
    fun k ↦ ∑ i : Fin m, (i.1 + 1) * k i = m

private lemma card_tuples_with_multiplicity (m k : ℕ) (a : Fin m → ℕ)
    (ha_sum : ∑ i : Fin m, a i = k) (ha_wt : ∑ i : Fin m, (i.1 + 1) * a i = m) :
    (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter
        (fun c ↦ ∑ j : Fin k, c j = m)).filter
      (fun c ↦ ∀ i : Fin m, (Finset.univ.filter fun j : Fin k ↦ c j = i.1 + 1).card = a i)).card
      = Nat.multinomial Finset.univ a := by
  let S : Finset (Fin k → Fin m) :=
    Finset.univ.filter fun g ↦ ∀ i : Fin m, (Finset.univ.filter fun j : Fin k ↦ g j = i).card = a i
  have hcard_eq :
      (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter
          (fun c ↦ ∑ j : Fin k, c j = m)).filter
        (fun c ↦ ∀ i : Fin m,
          (Finset.univ.filter fun j : Fin k ↦ c j = i.1 + 1).card = a i)).card = S.card := by
    refine Finset.card_bij (fun c hc ↦ fun j : Fin k ↦
        ⟨c j - 1, by
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
          have hcj := hc.1.1 j; omega⟩) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      rw [← hc.2 i]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have hcj := hc.1.1 j
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc₁ hc₂
      funext j
      have hj := congr_arg Fin.val (congr_fun heq j)
      simp only at hj
      have h1 := hc₁.1.1 j
      have h2 := hc₂.1.1 j
      omega
    · intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun j ↦ (g j).1 + 1, ?_, funext fun j ↦ Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨⟨fun j ↦ ⟨Nat.succ_pos _, (g j).2⟩, ?_⟩, ?_⟩
      · calc
          ∑ j : Fin k, ((g j).1 + 1)
            = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ g j = i), ((g j).1 + 1) := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
                (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)]
          _ = ∑ i : Fin m, ∑ _j ∈ Finset.univ.filter (fun j : Fin k ↦ g j = i), (i.1 + 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
              rw [(Finset.mem_filter.mp hj).2]
          _ = ∑ i : Fin m, (i.1 + 1) * a i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_const, smul_eq_mul, hg i, mul_comm]
          _ = m := ha_wt
      · intro i
        simpa [Fin.ext_iff] using hg i
  rw [hcard_eq]
  clear hcard_eq ha_wt
  have hS_card : ∀ (k : ℕ) (s : Finset (Fin m)) (a : Fin m → ℕ),
      (∑ i ∈ s, a i = k) →
      ((Finset.univ.filter fun g : Fin k → Fin m ↦
        (∀ j, g j ∈ s) ∧
        ∀ i ∈ s, (Finset.univ.filter fun j : Fin k ↦ g j = i).card = a i).card) =
        Nat.multinomial s a := by
    intro k s
    induction s using Finset.induction_on generalizing k with
    | empty =>
      intro a ha
      simp only [Finset.sum_empty] at ha
      subst ha
      simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Nat.multinomial_empty]
      have huniv : (Finset.univ.filter fun g : Fin 0 → Fin m ↦ ∀ j : Fin 0, False) =
          Finset.univ := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro j; exact Fin.elim0 j
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | insert x s hx ih =>
      intro a ha
      rw [Finset.sum_insert hx] at ha
      rw [Nat.multinomial_insert hx, ha]
      set r : ℕ := ∑ i ∈ s, a i
      let P : Finset (Finset (Fin k)) := Finset.powersetCard (a x) Finset.univ
      let T (A : Finset (Fin k)) : Finset (Fin k → Fin m) :=
        Finset.univ.filter fun g ↦
          (∀ j, g j ∈ insert x s) ∧
          (Finset.univ.filter fun j ↦ g j = x) = A ∧
          ∀ i ∈ s, (Finset.univ.filter fun j ↦ g j = i).card = a i
      have hdecomp :
          (Finset.univ.filter fun g : Fin k → Fin m ↦
            (∀ j, g j ∈ insert x s) ∧
            ∀ i ∈ insert x s, (Finset.univ.filter fun j ↦ g j = i).card = a i).card =
          ∑ A ∈ P, (T A).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext g
          simp only [P, T, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.mem_filter, Finset.mem_univ, Finset.forall_mem_insert]
          constructor
          · rintro ⟨hg1, hgx, hgs⟩
            exact ⟨Finset.univ.filter fun j ↦ g j = x, hgx, hg1, rfl, hgs⟩
          · rintro ⟨A, hA, hg1, hgx, hgs⟩
            exact ⟨hg1, hgx.symm ▸ hA, hgs⟩
        · intro A _ B _ hAB
          rw [Function.onFun, Finset.disjoint_left]
          intro g hgA hgB
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hgA hgB
          exact hAB (hgA.2.1.symm.trans hgB.2.1)
      rw [hdecomp]
      have hTcard : ∀ A ∈ P, (T A).card = Nat.multinomial s a := by
        intro A hA
        rw [Finset.mem_powersetCard] at hA
        have hcomp_card : Aᶜ.card = r := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        let e : Fin r ≃ {j : Fin k // j ∈ Aᶜ} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])).symm
        rw [← ih r a rfl]
        refine Finset.card_bij (fun g _ ↦ fun j : Fin r ↦ g (e j).1) ?_ ?_ ?_
        · intro g hg
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
          · have hmem := hg.1 (e j).1
            rw [Finset.mem_insert] at hmem
            rcases hmem with hgx | hgs
            · exfalso
              have hmem_filt : (e j).1 ∈ Finset.univ.filter (fun u : Fin k ↦ g u = x) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩
              rw [hg.2.1] at hmem_filt
              exact (Finset.mem_compl.mp (e j).2) hmem_filt
            · exact hgs
          · rw [← hg.2.2 i hi]
            refine Finset.card_bij (fun j _ ↦ (e j).1) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have hyA : y ∈ Aᶜ := by
                rw [Finset.mem_compl, ← hg.2.1]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                intro hyx; exact hx (hyx ▸ hy ▸ hi)
              exact ⟨e.symm ⟨y, hyA⟩, by simp [hy], by simp⟩
        · intro g₁ hg₁ g₂ hg₂ heq
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
          funext j
          by_cases hj : j ∈ A
          · have h1 : g₁ j = x := by
              have : j ∈ Finset.univ.filter fun u ↦ g₁ u = x := hg₁.2.1.symm ▸ hj
              exact (Finset.mem_filter.mp this).2
            have h2 : g₂ j = x := by
              have : j ∈ Finset.univ.filter fun u ↦ g₂ u = x := hg₂.2.1.symm ▸ hj
              exact (Finset.mem_filter.mp this).2
            rw [h1, h2]
          · have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
            have h := congr_fun heq (e.symm ⟨j, hjc⟩)
            simpa using h
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          let g : Fin k → Fin m := fun j ↦
            if hj : j ∈ A then x else h (e.symm ⟨j, Finset.mem_compl.mpr hj⟩)
          refine ⟨g, ?_, ?_⟩
          · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun j ↦ ?_, ?_, fun i hi ↦ ?_⟩
            · dsimp [g]; split_ifs
              · exact Finset.mem_insert_self x s
              · exact Finset.mem_insert_of_mem (hh.1 _)
            · ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
              split_ifs with hj
              · simp [hj]
              · simp only [hj, iff_false]
                intro hEq; exact hx (hEq ▸ hh.1 _)
            · rw [← hh.2 i hi]
              refine Finset.card_bij (fun j hj ↦ e.symm ⟨j, ?_⟩) ?_ ?_ ?_
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj
                rw [Finset.mem_compl]
                intro hjA
                simp only [hjA, ↓reduceDIte] at hj
                exact hx (hj ▸ hi)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj ⊢
                have hjA : j ∉ A := by
                  intro hA; simp only [hA, ↓reduceDIte] at hj; exact hx (hj ▸ hi)
                simpa [hjA] using hj
              · intro j₁ _ j₂ _ heq
                have := congr_arg (fun t ↦ (e t).1) heq
                simpa using this
              · intro r' hr'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
                have heA : (e r').1 ∉ A := Finset.mem_compl.mp (e r').2
                refine ⟨(e r').1, ?_, by simp⟩
                simp [g, heA, hr']
          · funext r'
            have heA : (e r').1 ∉ A := Finset.mem_compl.mp (e r').2
            simp [g, heA]
      rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfinal := hS_card k Finset.univ a ha_sum
  simpa [S] using hfinal

/-- Partition-sum representation of `completeBellPoly` over a characteristic-zero field:
$$Y_m(u_1, \dots, u_m) =
\sum_{\sum_{i = 1}^m i k_i = m} \frac{m!}{k_1! \cdots k_m!}
\prod_{i = 1}^m \left(\frac{u_i}{i!}\right)^{k_i}.$$ -/
theorem completeBellPoly_eq_sum_bellMultiIndices {R : Type*} [Field R] [CharZero R]
    (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u =
      ∑ k ∈ bellMultiIndices m,
        (m.factorial : R) / (∏ i : Fin m, ((k i).factorial : R)) *
          ∏ i : Fin m, (u (i.1 + 1) / ((i.1 + 1).factorial : R)) ^ (k i) := by
  rw [completeBellPoly_eq_sum_ordBellPoly, Finset.mul_sum]
  let x : ℕ → R := fun j ↦ u j / (j.factorial : R)
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (m.factorial : R) * ((1 / (r.factorial : R)) * ordBellPoly m r x) =
        ∑ a ∈ (bellMultiIndices m).filter (fun a ↦ ∑ i : Fin m, a i = r),
          (m.factorial : R) / (∏ i : Fin m, ((a i).factorial : R)) *
            ∏ i : Fin m, (x (i.1 + 1)) ^ (a i) := by
    intro r _
    rw [ordBellPoly_eq_sum_tuples]
    let C : Finset (Fin r → ℕ) :=
      (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 m).filter (fun c ↦ ∑ j : Fin r, c j = m)
    let mult : (Fin r → ℕ) → (Fin m → ℕ) :=
      fun c i ↦ (Finset.univ.filter fun j : Fin r ↦ c j = i.1 + 1).card
    have hmaps : ∀ c ∈ C, mult c ∈ (bellMultiIndices m).filter (fun a ↦ ∑ i : Fin m, a i = r) := by
      intro c hc
      simp only [C, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
      let idx (j : Fin r) : Fin m := ⟨c j - 1, by have := hc.1 j; omega⟩
      have hidx : ∀ (j : Fin r) (i : Fin m), idx j = i ↔ c j = i.1 + 1 := fun j i ↦ by
        simp only [idx, Fin.ext_iff]
        have := hc.1 j
        omega
      have hsum_mult : ∑ i : Fin m, mult c i = r := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := idx) (s := (Finset.univ : Finset (Fin r)))
          (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        rw [hpart]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [mult]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx]
      have hwt_mult : ∑ i : Fin m, (i.1 + 1) * mult c i = m := by
        calc
          ∑ i : Fin m, (i.1 + 1) * mult c i
            = ∑ i : Fin m, ∑ _j ∈ Finset.univ.filter (fun j : Fin r ↦ c j = i.1 + 1), (i.1 + 1) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ c j = i.1 + 1), c j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
                (Finset.mem_filter.mp hj).2.symm
          _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ idx j = i), c j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx]
          _ = ∑ j : Fin r, c j := by
              simpa using Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r)))
                (t := (Finset.univ : Finset (Fin m))) (g := idx)
                (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ c j)
          _ = m := hc.2
      simp only [bellMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨⟨fun i ↦ ?_, hwt_mult⟩, hsum_mult⟩
      have hle : (i.1 + 1) * mult c i ≤ ∑ l : Fin m, (l.1 + 1) * mult c l :=
        Finset.single_le_sum (f := fun l : Fin m ↦ (l.1 + 1) * mult c l)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hle2 : mult c i ≤ (i.1 + 1) * mult c i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
      omega
    have hprod_eq : ∀ c ∈ C, ∏ j : Fin r, x (c j) = ∏ i : Fin m, x (i.1 + 1) ^ mult c i := by
      intro c hc
      simp only [C, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
      let idx (j : Fin r) : Fin m := ⟨c j - 1, by have := hc.1 j; omega⟩
      have hidx : ∀ (j : Fin r) (i : Fin m), idx j = i ↔ c j = i.1 + 1 := fun j i ↦ by
        simp only [idx, Fin.ext_iff]
        have := hc.1 j
        omega
      have hfib : ∏ j : Fin r, x (c j) =
          ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ idx j = i), x (c j) :=
        (Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r)))
          (t := (Finset.univ : Finset (Fin m))) (g := idx)
          (fun _ _ ↦ Finset.mem_univ _) (fun j : Fin r ↦ x (c j))).symm
      rw [hfib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hfilt : Finset.univ.filter (fun j : Fin r ↦ idx j = i) =
          Finset.univ.filter (fun j : Fin r ↦ c j = i.1 + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx]
      rw [hfilt]
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ c j = i.1 + 1), x (c j)
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin r ↦ c j = i.1 + 1), x (i.1 + 1) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        _ = x (i.1 + 1) ^ mult c i := Finset.prod_const _
    have hfiber : ∑ c ∈ C, ∏ j : Fin r, x (c j) =
        ∑ a ∈ (bellMultiIndices m).filter (fun a ↦ ∑ i : Fin m, a i = r),
          (Nat.multinomial Finset.univ a : R) * ∏ i : Fin m, x (i.1 + 1) ^ a i := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [bellMultiIndices, Finset.mem_filter] at ha
      have hinner : ∑ c ∈ C.filter (fun c ↦ mult c = a), ∏ j : Fin r, x (c j) =
          ∑ _c ∈ C.filter (fun c ↦ mult c = a), ∏ i : Fin m, x (i.1 + 1) ^ a i := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_filter] at hc
        rw [hprod_eq c hc.1, hc.2]
      rw [hinner, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : C.filter (fun c ↦ mult c = a) =
          C.filter (fun c ↦ ∀ i : Fin m,
            (Finset.univ.filter fun j : Fin r ↦ c j = i.1 + 1).card = a i) := by
        ext c; simp [funext_iff, mult]
      rw [hfilt, card_tuples_with_multiplicity m r a ha.2 ha.1.2]
    rw [hfiber, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_filter] at ha
    have hspec : (∏ i : Fin m, ((a i).factorial : R)) * (Nat.multinomial Finset.univ a : R) =
        (r.factorial : R) := by
      have hnat := Nat.multinomial_spec Finset.univ a
      rw [ha.2] at hnat
      exact_mod_cast hnat
    have hrf : (r.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hpf : (∏ i : Fin m, ((a i).factorial : R)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i))
    have hmult_eq : (Nat.multinomial Finset.univ a : R) =
        (r.factorial : R) / (∏ i : Fin m, ((a i).factorial : R)) :=
      eq_div_of_mul_eq hpf (by rw [mul_comm, hspec])
    rw [hmult_eq]
    field_simp [hrf, hpf]
  rw [Finset.sum_congr rfl hterm]
  have hmaps_sum : ∀ a ∈ bellMultiIndices m, (∑ i : Fin m, a i) ∈ Finset.range (m + 1) := by
    intro a ha
    rw [bellMultiIndices, Finset.mem_filter] at ha
    rw [Finset.mem_range]
    have hle : ∑ i : Fin m, a i ≤ ∑ i : Fin m, (i.1 + 1) * a i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
    omega
  exact Finset.sum_fiberwise_of_maps_to hmaps_sum _

/-- Analytic iterated-derivative Bell formula: if `f : ℂ → ℂ` is smooth at `x`
(`ContDiffAt ℂ ⊤ f x`), then for every `m : ℕ` and constant `c₀ : ℂ`,
$$\frac{d^m}{dt^m}\bigl(c_0 e^{f(t)}\bigr)\Big|_{t = x} =
c_0 e^{f(x)} Y_m\bigl(f'(x), f''(x), \dots, f^{(m)}(x)\bigr).$$ -/
theorem iteratedDeriv_const_mul_exp {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ ⊤ f x)
    (c₀ : ℂ) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c₀ * Complex.exp (f t)) x =
      c₀ * Complex.exp (f x) * completeBellPoly m (fun j ↦ iteratedDeriv j f x) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (n := ⊤) le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
      have hV_cd : ContDiffOn ℂ ⊤ f V := hU_cd.mono hVU
      have hcd_f : ContDiffAt ℂ ⊤ f x := hV_cd.contDiffAt (hV_open.mem_nhds hxV)
      have hcd_df : ContDiffAt ℂ m (deriv f) x := by
        have hcd_m : ContDiffAt ℂ (m + 1 : ℕ) f x := hcd_f.of_le (by simp)
        exact hcd_m.derivWithin (by simp)
      have hcd_exp : ContDiffAt ℂ m (fun t ↦ c₀ * Complex.exp (f t)) x :=
        ((contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp x hcd_f)).of_le (by simp))
      have hderiv_eq : deriv (fun t ↦ c₀ * Complex.exp (f t)) =ᶠ[𝓝 x]
          fun t ↦ deriv f t * (c₀ * Complex.exp (f t)) := by
        filter_upwards [hV_open.mem_nhds hxV] with z hz
        have hfz : DifferentiableAt ℂ f z :=
          (hV_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by simp)
        have hd : HasDerivAt (fun t ↦ c₀ * Complex.exp (f t))
            (c₀ * (Complex.exp (f z) * deriv f z)) z :=
          ((Complex.hasDerivAt_exp (f z)).comp z hfz.hasDerivAt).const_mul c₀
        rw [hd.deriv]; ring
      rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq m,
        iteratedDeriv_fun_mul hcd_df hcd_exp, completeBellPoly_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← iteratedDeriv_succ', ih (m - k) (by omega)]
      ring

end CompleteBellPoly

/-! ### Eulerian polynomials, Euler operator identity, and generating series -/

section EulerianPolynomials

/-- The Eulerian polynomial $A_m(x) \in R[X]$ of the paper: $A_0(x) = 1$ and
$A_{m + 1}(x) = p_{m + 1}(x)$ (`Polynomial.hirzebruchEulerianPoly R (m + 1)`). -/
noncomputable def eulerianPoly (R : Type*) [Semiring R] : ℕ → R[X]
  | 0 => 1
  | m + 1 => Polynomial.hirzebruchEulerianPoly R (m + 1)

/-- At $m = 0$, $A_0(x) = 1$. -/
@[simp, grind =]
theorem eulerianPoly_zero (R : Type*) [Semiring R] : eulerianPoly R 0 = 1 := by
  simp [eulerianPoly]

/-- For every $m \in \mathbb{N}$, $A_{m + 1}(x) = p_{m + 1}(x)$. -/
theorem eulerianPoly_succ_eq_hirzebruch (R : Type*) [Semiring R] (m : ℕ) :
    eulerianPoly R (m + 1) = Polynomial.hirzebruchEulerianPoly R (m + 1) := by
  rw [eulerianPoly]

/-- At $m = 1$, $A_1(x) = 1$. -/
@[simp, grind =]
theorem eulerianPoly_one (R : Type*) [Semiring R] : eulerianPoly R 1 = 1 :=
  Polynomial.hirzebruchEulerianPoly_one R

/-- At $m = 2$, $A_2(x) = X + 1$. -/
theorem eulerianPoly_two (R : Type*) [Semiring R] : eulerianPoly R 2 = Polynomial.X + 1 :=
  Polynomial.hirzebruchEulerianPoly_two R

/-- Differential recurrence for `eulerianPoly` over any ring $R$: for every $m \in \mathbb{N}$,
$A_{m + 1}(X) = (1 + m X) A_m(X) + X (1 - X) A_m'(X)$. -/
theorem eulerianPoly_succ (R : Type*) [Ring R] (m : ℕ) :
    eulerianPoly R (m + 1) =
      (1 + Polynomial.C (m : R) * Polynomial.X) * eulerianPoly R m +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (eulerianPoly R m) := by
  cases m with
  | zero => simp
  | succ m => exact Polynomial.hirzebruchEulerianPoly_succ R (Nat.succ_pos m)

/-- The Euler differential operator $(D f)(x) = x f'(x)$ on $\mathbb{C}$. -/
noncomputable def eulerDeriv (f : ℂ → ℂ) (x : ℂ) : ℂ := x * deriv f x

/-- Definitional formula `(eulerDeriv f) x = x * deriv f x`. -/
theorem eulerDeriv_def (f : ℂ → ℂ) (x : ℂ) : eulerDeriv f x = x * deriv f x := rfl

/-- **Euler differential operator identity**: for every $m \in \mathbb{N}$ and every $x \ne 1$,
$$D^m\!\left(\frac{x}{1 - x}\right) = \frac{x A_m(x)}{(1 - x)^{m + 1}}.$$ -/
theorem eulerDeriv_iterate_div_one_sub (m : ℕ) {x : ℂ} (hx : x ≠ 1) :
    (eulerDeriv^[m] (fun w : ℂ ↦ w / (1 - w))) x =
      x * (eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', eulerDeriv_def]
    have hopen : IsOpen ({w : ℂ | w ≠ 1}) := isOpen_ne
    have hcongr : eulerDeriv^[m] (fun w : ℂ ↦ w / (1 - w)) =ᶠ[𝓝 x]
        fun w : ℂ ↦ w * (eulerianPoly ℂ m).eval w / (1 - w) ^ (m + 1) := by
      filter_upwards [hopen.mem_nhds hx] with w hw
      exact ih hw
    rw [hcongr.deriv_eq]
    have h1x : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hden_ne : (1 - x) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h1x
    have hnum : HasDerivAt (fun w : ℂ ↦ w * (eulerianPoly ℂ m).eval w)
        (1 * (eulerianPoly ℂ m).eval x + x * (eulerianPoly ℂ m).derivative.eval x) x :=
      (hasDerivAt_id x).mul ((eulerianPoly ℂ m).hasDerivAt x)
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - x) ^ m * (-1)) x := by
      have h1 := ((hasDerivAt_id x).const_sub (1 : ℂ))
      have h2 := (hasDerivAt_pow (m + 1) (1 - x)).comp x h1
      refine h2.congr_deriv ?_
      simp
    have hquot : HasDerivAt (fun w : ℂ ↦ w * (eulerianPoly ℂ m).eval w / (1 - w) ^ (m + 1)) _ x :=
      hnum.div hden hden_ne
    rw [hquot.deriv]
    have hrec := congr_arg (Polynomial.eval x) (eulerianPoly_succ ℂ m)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hrec
    rw [hrec]
    field_simp [h1x]
    push_cast
    ring

private lemma hasDerivAt_tsum_pow_mul_pow (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' j : ℕ, ((j + 1 : ℂ) ^ m) * w ^ (j + 1))
      (∑' j : ℕ, ((j + 1 : ℂ) ^ (m + 1)) * x ^ j) x := by
  let r : ℝ := (‖x‖ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hx_mem : x ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith [norm_nonneg x]
  let g : ℕ → ℂ → ℂ := fun j w ↦ ((j + 1 : ℂ) ^ m) * w ^ (j + 1)
  let g' : ℕ → ℂ → ℂ := fun j w ↦ ((j + 1 : ℂ) ^ (m + 1)) * w ^ j
  let u : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ (m + 1)) * r ^ j
  have hu : Summable u := by
    have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr_pos.le] using hr_lt
    have hbase : Summable fun j : ℕ ↦ (j : ℝ) ^ (m + 1) * r ^ j :=
      summable_pow_mul_geometric_of_norm_lt_one (m + 1) hnorm
    have hshift : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (m + 1)) * r ^ (j + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
    refine (hshift.mul_right r⁻¹).congr fun j ↦ ?_
    dsimp [u]
    calc ((j + 1 : ℝ) ^ (m + 1) * r ^ (j + 1)) * r⁻¹
        = (j + 1 : ℝ) ^ (m + 1) * (r ^ j * (r * r⁻¹)) := by rw [pow_succ]; ring
      _ = (j + 1 : ℝ) ^ (m + 1) * r ^ j := by rw [mul_inv_cancel₀ hr_pos.ne', mul_one]
  have hg : ∀ j w, w ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g j) (g' j w) w := by
    intro j w _
    have hd := ((hasDerivAt_pow (j + 1) w).const_mul ((j + 1 : ℂ) ^ m))
    refine hd.congr_deriv ?_
    dsimp [g']; push_cast; rw [pow_succ]; ring
  have hg' : ∀ j w, w ∈ Metric.ball (0 : ℂ) r → ‖g' j w‖ ≤ u j := by
    intro j w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp [g', u]
    rw [norm_mul, norm_pow, norm_pow, show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le j) (by positivity)
  have hg0 : Summable fun j : ℕ ↦ g j 0 := by simp [g]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hx_mem

private lemma summable_pow_mul_pow (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun j : ℕ ↦ ((j + 1 : ℂ) ^ m) * x ^ j := by
  have hnorm : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ m) * ‖x‖ ^ j := by
    have hbase : Summable fun j : ℕ ↦ (j : ℝ) ^ m * ‖x‖ ^ j :=
      summable_pow_mul_geometric_of_norm_lt_one m (by simpa using hx)
    have hshift : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ m) * ‖x‖ ^ (j + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
    by_cases hx0 : x = 0
    · subst hx0
      refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
      rw [Finset.mem_singleton] at hj; rw [norm_zero, zero_pow hj, mul_zero]
    · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      refine (hshift.mul_right ‖x‖⁻¹).congr fun j ↦ ?_
      calc ((j + 1 : ℝ) ^ m * ‖x‖ ^ (j + 1)) * ‖x‖⁻¹
          = (j + 1 : ℝ) ^ m * (‖x‖ ^ j * (‖x‖ * ‖x‖⁻¹)) := by rw [pow_succ]; ring
        _ = (j + 1 : ℝ) ^ m * ‖x‖ ^ j := by rw [mul_inv_cancel₀ hxn, mul_one]
  refine hnorm.of_norm_bounded fun j ↦ ?_
  rw [norm_mul, norm_pow, norm_pow, show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Shifted Eulerian power series identity: for every $m \in \mathbb{N}$ and $\lVert x \rVert < 1$,
$$\sum_{j = 0}^\infty (j + 1)^m x^{j + 1} = \frac{x A_m(x)}{(1 - x)^{m + 1}}.$$ -/
theorem hasSum_pow_mul_pow_succ_eq_mul_div (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℂ) ^ m) * x ^ (j + 1))
      (x * (eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1)) := by
  have hsum : ∀ n : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
      (∑' j : ℕ, ((j + 1 : ℂ) ^ n) * w ^ (j + 1)) =
        (eulerDeriv^[n] (fun z : ℂ ↦ z / (1 - z))) w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hgeom := (hasSum_geometric_of_norm_lt_one hw).mul_left w
      have heq : (fun j : ℕ ↦ ((j + 1 : ℂ) ^ 0) * w ^ (j + 1)) = fun j : ℕ ↦ w * w ^ j := by
        funext j; simp [pow_succ']
      rw [heq, hgeom.tsum_eq]
      simp [div_eq_mul_inv]
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', eulerDeriv_def]
      have hball : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hcongr : (eulerDeriv^[n] (fun z : ℂ ↦ z / (1 - z))) =ᶠ[𝓝 w]
          fun z : ℂ ↦ ∑' j : ℕ, ((j + 1 : ℂ) ^ n) * z ^ (j + 1) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
        exact (ih z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).symm
      rw [hcongr.deriv_eq, (hasDerivAt_tsum_pow_mul_pow n hw).deriv, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [pow_succ']; ring
  have hx1 : x ≠ 1 := fun h ↦ by simp [h] at hx
  have hs : Summable fun j : ℕ ↦ ((j + 1 : ℂ) ^ m) * x ^ (j + 1) := by
    refine ((summable_pow_mul_pow m hx).mul_left x).congr fun j ↦ ?_
    rw [pow_succ']; ring
  have htsum : (∑' j : ℕ, ((j + 1 : ℂ) ^ m) * x ^ (j + 1)) =
      x * (eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1) := by
    rw [hsum m x hx, eulerDeriv_iterate_div_one_sub m hx1]
  exact htsum ▸ hs.hasSum

/-- Eulerian power series identity: for every $m \in \mathbb{N}$ and $\lVert x \rVert < 1$,
$$\sum_{j = 0}^\infty (j + 1)^m x^j = \frac{A_m(x)}{(1 - x)^{m + 1}}.$$ -/
theorem hasSum_pow_mul_pow_eq_div (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℂ) ^ m) * x ^ j)
      ((eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have heval : (eulerianPoly ℂ m).eval 0 = 1 := by
      cases m with
      | zero => simp
      | succ m => exact Polynomial.eval_zero_hirzebruchEulerianPoly ℂ (Nat.succ_pos m)
    rw [heval]
    have h0 : HasSum (fun j : ℕ ↦ if j = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    refine (by simpa using h0 : HasSum (fun j : ℕ ↦ if j = 0 then (1 : ℂ) else 0)
      (1 / (1 - 0) ^ (m + 1))).congr_fun fun j ↦ ?_
    cases j <;> simp
  · have h := (hasSum_pow_mul_pow_succ_eq_mul_div m hx).mul_left x⁻¹
    have hval : x⁻¹ * (x * (eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1)) =
        (eulerianPoly ℂ m).eval x / (1 - x) ^ (m + 1) := by
      field_simp [hx0]
    rw [hval] at h
    refine h.congr_fun fun j ↦ ?_
    rw [pow_succ']; field_simp [hx0]

/-- Termwise iterated complex differentiation of a locally uniformly bounded holomorphic series. -/
theorem iteratedDeriv_tsum_of_summable_norm {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF_diff : ∀ i : ι, DifferentiableOn ℂ (F i) U) :
    ∀ (m : ℕ),
      (∀ n : ℕ, n ≤ m → ∃ u : ι → ℝ, Summable u ∧
        ∀ i : ι, ∀ w ∈ U, ‖iteratedDeriv n (F i) w‖ ≤ u i) →
      ∀ z ∈ U,
        HasSum (fun i : ι ↦ iteratedDeriv m (F i) z)
          (iteratedDeriv m (fun w : ℂ ↦ ∑' i : ι, F i w) z)
  | 0, hbound, z, hz => by
    obtain ⟨u, hu, hle⟩ := hbound 0 le_rfl
    have hs : Summable fun i : ι ↦ F i z :=
      hu.of_norm_bounded fun i ↦ by simpa using hle i z hz
    simpa using hs.hasSum
  | m + 1, hbound, z, hz => by
    have ih := iteratedDeriv_tsum_of_summable_norm hU hF_diff m
      (fun n hn ↦ hbound n (Nat.le_succ_of_le hn))
    obtain ⟨u_m, hu_m, hle_m⟩ := hbound m (Nat.le_succ m)
    obtain ⟨u_succ, hu_succ, hle_succ⟩ := hbound (m + 1) le_rfl
    have hdiff_m : ∀ i : ι, DifferentiableOn ℂ (iteratedDeriv m (F i)) U := by
      intro i
      have hcd : ContDiffOn ℂ ⊤ (F i) U :=
        ((hF_diff i).analyticOnNhd hU).contDiffOn hU.uniqueDiffOn
      intro w hw
      have hcd_w : ContDiffAt ℂ ⊤ (F i) w := hcd.contDiffAt (hU.mem_nhds hw)
      have hfd : DifferentiableAt ℂ (iteratedFDeriv ℂ m (F i)) w :=
        hcd_w.differentiableAt_iteratedFDeriv (by simp)
      have hfun : iteratedDeriv m (F i) = fun z : ℂ ↦ iteratedFDeriv ℂ m (F i) z (fun _ ↦ 1) :=
        funext fun z ↦ iteratedDeriv_eq_iteratedFDeriv
      rw [hfun]
      have hfd' : DifferentiableAt ℂ (iteratedFDeriv ℂ m (F i)) w := hfd
      have hclm : DifferentiableAt ℂ
          (fun z : ℂ ↦ iteratedFDeriv ℂ m (F i) z (fun _ : Fin m ↦ (1 : ℂ))) w :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m ↦ ℂ) ℂ
          (fun _ ↦ (1 : ℂ))).differentiableAt.comp w hfd'
      exact hclm.differentiableWithinAt
    have hhs := Complex.hasSum_deriv_of_summable_norm hu_m hdiff_m hU hle_m hz
    have heq_on : Set.EqOn (iteratedDeriv m (fun w : ℂ ↦ ∑' i : ι, F i w))
        (fun w : ℂ ↦ ∑' i : ι, iteratedDeriv m (F i) w) U := by
      intro w hw
      exact (ih w hw).tsum_eq.symm
    have hev : iteratedDeriv m (fun w : ℂ ↦ ∑' i : ι, F i w) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ∑' i : ι, iteratedDeriv m (F i) w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact heq_on hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    refine hhs.congr_fun fun i ↦ ?_
    rw [← iteratedDeriv_succ]

/-- Iterated derivative of $z \mapsto a e^{b z}$ on $\mathbb{C}$. -/
theorem iteratedDeriv_const_mul_exp_linear (a b : ℂ) (n : ℕ) (w : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ a * Complex.exp (b * z)) w =
      a * b ^ n * Complex.exp (b * w) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul Complex.contDiff_exp,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  ring

private lemma eulerian_genFun_eq_on_ball {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ r > (0 : ℝ), ‖x‖ * Real.exp (r * ‖1 - x‖) < 1 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r,
        (1 - x) * Complex.exp t / (Complex.exp (x * t) - x * Complex.exp t) =
          (1 - x) * ∑' j : ℕ, x ^ j * Complex.exp ((j + 1 : ℂ) * (1 - x) * t) := by
  let ρ : ℝ := (1 + ‖x‖) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg x]
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have h1x_pos : 0 < ‖1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have : ‖x‖ = 1 := by rw [← h, norm_one]
    linarith)
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ : ∃ r₁ > (0 : ℝ), ‖x‖ * Real.exp (r₁ * ‖1 - x‖) < 1 := by
    by_cases hx0 : ‖x‖ = 0
    · exact ⟨1, one_pos, by rw [hx0, zero_mul]; exact zero_lt_one⟩
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hlog_pos : 0 < Real.log (ρ / ‖x‖) := Real.log_pos (by
        rw [one_lt_div hx_pos]; dsimp [ρ]; linarith)
      refine ⟨Real.log (ρ / ‖x‖) / ‖1 - x‖, div_pos hlog_pos h1x_pos, ?_⟩
      rw [div_mul_cancel₀ _ h1x_pos.ne', Real.exp_log (div_pos hρ_pos hx_pos),
        mul_div_cancel₀ ρ hx_pos.ne']
      exact hρ_lt
  have hcont_zero : ContinuousAt (fun t : ℂ ↦ Complex.exp (x * t) - x * Complex.exp t) 0 :=
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul Complex.continuous_exp)).continuousAt
  have h1x_ne : Complex.exp (x * 0) - x * Complex.exp 0 ≠ 0 := by
    simpa using sub_ne_zero.mpr fun h ↦ by
      have : ‖x‖ = 1 := by rw [← h, norm_one]
      linarith
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℂ), Complex.exp (x * t) - x * Complex.exp t ≠ 0 :=
    hcont_zero.eventually (isOpen_ne.mem_nhds h1x_ne)
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let r : ℝ := min r₁ r₂
  refine ⟨r, lt_min hr₁_pos hr₂_pos, ?_, fun t ht ↦ ?_⟩
  · have hle : r * ‖1 - x‖ ≤ r₁ * ‖1 - x‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg x)).trans_lt hr₁_lt
  · have ht1 : t ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) ht
    have ht2 : t ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball (min_le_right _ _) ht
    have hnorm_xe : ‖x * Complex.exp ((1 - x) * t)‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at ht1
      rw [norm_mul, Complex.norm_exp]
      have hre : ((1 - x) * t).re ≤ r₁ * ‖1 - x‖ := by
        calc ((1 - x) * t).re ≤ ‖(1 - x) * t‖ := Complex.re_le_norm _
          _ = ‖1 - x‖ * ‖t‖ := norm_mul _ _
          _ ≤ ‖1 - x‖ * r₁ := mul_le_mul_of_nonneg_left ht1.le (norm_nonneg _)
          _ = r₁ * ‖1 - x‖ := mul_comm _ _
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg x)).trans_lt hr₁_lt
    have hgeom : (∑' j : ℕ, x ^ j * Complex.exp ((j + 1 : ℂ) * (1 - x) * t)) =
        Complex.exp ((1 - x) * t) / (1 - x * Complex.exp ((1 - x) * t)) := by
      have hg := (hasSum_geometric_of_norm_lt_one hnorm_xe).mul_left (Complex.exp ((1 - x) * t))
      have hcongr : HasSum (fun j : ℕ ↦ x ^ j * Complex.exp ((j + 1 : ℂ) * (1 - x) * t))
          (Complex.exp ((1 - x) * t) / (1 - x * Complex.exp ((1 - x) * t))) := by
        rw [div_eq_mul_inv]
        refine hg.congr_fun fun j ↦ ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp_eq : Complex.exp ((1 - x) * t) * (x ^ j * Complex.exp (↑j * ((1 - x) * t))) =
            x ^ j * Complex.exp (((j : ℂ) + 1) * (1 - x) * t) := by
          rw [mul_left_comm, ← Complex.exp_add]
          congr 2; ring
        exact (by simpa [Nat.cast_add, Nat.cast_one] using hexp_eq.symm)
      exact hcongr.tsum_eq
    rw [hgeom, mul_div_assoc']
    have h1 : 1 - x * Complex.exp ((1 - x) * t) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := hnorm_xe; rw [← h, norm_one] at this; exact lt_irrefl 1 this
    have h2 : Complex.exp (x * t) - x * Complex.exp t ≠ 0 := hr₂_ne t ht2
    rw [div_eq_div_iff h2 h1]
    have hexp_mul : Complex.exp (x * t) * Complex.exp ((1 - x) * t) = Complex.exp t := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (1 - x) * Complex.exp t * (1 - x * Complex.exp ((1 - x) * t))
        = (1 - x) * Complex.exp t - (1 - x) * x * Complex.exp t * Complex.exp ((1 - x) * t) := by
          ring
      _ = (1 - x) * (Complex.exp (x * t) * Complex.exp ((1 - x) * t)) -
            (1 - x) * x * Complex.exp t * Complex.exp ((1 - x) * t) := by rw [hexp_mul]
      _ = (1 - x) * Complex.exp ((1 - x) * t) * (Complex.exp (x * t) - x * Complex.exp t) := by
          ring

/-- **Exponential generating function of `eulerianPoly`**: for every $m \in \mathbb{N}$ and
every $x \in \mathbb{C}$ with $\lVert x \rVert < 1$,
$$\left.\frac{d^m}{dt^m}\left(\frac{(1 - x) e^t}{e^{x t} - x e^t}\right)\right|_{t = 0}
= A_m(x).$$ -/
theorem iteratedDeriv_eulerianGenFun_zero (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    iteratedDeriv m
        (fun t : ℂ ↦ (1 - x) * Complex.exp t / (Complex.exp (x * t) - x * Complex.exp t)) 0 =
      (eulerianPoly ℂ m).eval x := by
  obtain ⟨r, hr_pos, hr_lt, hball⟩ := eulerian_genFun_eq_on_ball hx
  let F : ℕ → ℂ → ℂ := fun j w ↦ x ^ j * Complex.exp ((j + 1 : ℂ) * (1 - x) * w)
  have hF_diff : ∀ j : ℕ, DifferentiableOn ℂ (F j) (Metric.ball (0 : ℂ) r) := fun j ↦
    ((Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul differentiable_id)).const_mul _).differentiableOn
  have hbound : ∀ n : ℕ, n ≤ m → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv n (F j) w‖ ≤ u j := by
    intro n _
    let ρ : ℝ := ‖x‖ * Real.exp (r * ‖1 - x‖)
    let u : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ n * ‖1 - x‖ ^ n * Real.exp (r * ‖1 - x‖)) * ρ ^ j
    have hρ_norm : ‖ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hr_lt
    have hu : Summable u := by
      have hs := summable_pow_mul_geometric_of_norm_lt_one n hρ_norm
      have hshift : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ n) * ρ ^ (j + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
      by_cases hρ0 : ρ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
        rw [Finset.mem_singleton] at hj
        simp [u, hρ0, zero_pow hj]
      · refine ((hshift.mul_right ρ⁻¹).mul_right (‖1 - x‖ ^ n * Real.exp (r * ‖1 - x‖))).congr
          fun j ↦ ?_
        dsimp [u]
        calc (j + 1 : ℝ) ^ n * ρ ^ (j + 1) * ρ⁻¹ * (‖1 - x‖ ^ n * Real.exp (r * ‖1 - x‖))
            = (j + 1 : ℝ) ^ n * (ρ ^ j * (ρ * ρ⁻¹)) * (‖1 - x‖ ^ n * Real.exp (r * ‖1 - x‖)) := by
              rw [pow_succ]; ring
          _ = ((j + 1 : ℝ) ^ n * ‖1 - x‖ ^ n * Real.exp (r * ‖1 - x‖)) * ρ ^ j := by
              rw [mul_inv_cancel₀ hρ0, mul_one]; ring
    refine ⟨u, hu, fun j w hw ↦ ?_⟩
    have hderiv_F : iteratedDeriv n (F j) w =
        x ^ j * ((j + 1 : ℂ) * (1 - x)) ^ n * Complex.exp ((j + 1 : ℂ) * (1 - x) * w) := by
      have hfun : F j = fun z : ℂ ↦ x ^ j * Complex.exp (((j + 1 : ℂ) * (1 - x)) * z) := by
        funext z; simp [F, mul_assoc]
      rw [hfun, iteratedDeriv_const_mul_exp_linear]
    have hexp_le : Real.exp (((j + 1 : ℂ) * (1 - x) * w).re) ≤
        Real.exp ((j + 1 : ℝ) * (r * ‖1 - x‖)) := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      refine Real.exp_le_exp.mpr ?_
      calc ((j + 1 : ℂ) * (1 - x) * w).re
          ≤ ‖(j + 1 : ℂ) * (1 - x) * w‖ := Complex.re_le_norm _
        _ = (j + 1 : ℝ) * ‖1 - x‖ * ‖w‖ := by
            rw [norm_mul, norm_mul, show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (j + 1 : ℝ) * ‖1 - x‖ * r := by gcongr
        _ = (j + 1 : ℝ) * (r * ‖1 - x‖) := by ring
    have hexp_split : Real.exp ((j + 1 : ℝ) * (r * ‖1 - x‖)) =
        Real.exp (r * ‖1 - x‖) * (Real.exp (r * ‖1 - x‖)) ^ j := by
      rw [add_mul, one_mul, Real.exp_add, ← Real.exp_nat_mul, mul_comm (j : ℝ), mul_comm]
    have hnorm_F : ‖iteratedDeriv n (F j) w‖ =
        ‖x‖ ^ j * ((j + 1 : ℝ) ^ n * ‖1 - x‖ ^ n) *
          Real.exp (((j + 1 : ℂ) * (1 - x) * w).re) := by
      rw [hderiv_F, norm_mul, norm_mul, norm_pow, mul_pow, norm_mul, norm_pow, norm_pow,
        show ((j + 1 : ℂ)) = ((j + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_exp, mul_assoc, mul_assoc]
    have hexp_mul_le : ‖x‖ ^ j * ((j + 1 : ℝ) ^ n * ‖1 - x‖ ^ n) *
          Real.exp (((j + 1 : ℂ) * (1 - x) * w).re) ≤
        ‖x‖ ^ j * ((j + 1 : ℝ) ^ n * ‖1 - x‖ ^ n) *
          (Real.exp (r * ‖1 - x‖) * (Real.exp (r * ‖1 - x‖)) ^ j) := by
      rw [← hexp_split]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    rw [hnorm_F]
    refine hexp_mul_le.trans_eq ?_
    dsimp [u, ρ]; rw [mul_pow]; ring
  have hsum_deriv := iteratedDeriv_tsum_of_summable_norm Metric.isOpen_ball hF_diff m hbound 0
    (Metric.mem_ball_self hr_pos)
  have hev :
      (fun t : ℂ ↦ (1 - x) * Complex.exp t / (Complex.exp (x * t) - x * Complex.exp t)) =ᶠ[𝓝 0]
      fun t : ℂ ↦ (1 - x) * ∑' j : ℕ, F j t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with t ht
    exact hball t ht
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]
  have htsum_0 : iteratedDeriv m (fun w : ℂ ↦ ∑' j : ℕ, F j w) 0 =
      ∑' j : ℕ, x ^ j * ((j + 1 : ℂ) * (1 - x)) ^ m := by
    rw [← hsum_deriv.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hfun : F j = fun z : ℂ ↦ x ^ j * Complex.exp (((j + 1 : ℂ) * (1 - x)) * z) := by
      funext z; simp [F, mul_assoc]
    rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_zero, Complex.exp_zero, mul_one]
  rw [htsum_0]
  have hseries := (hasSum_pow_mul_pow_eq_div m hx).tsum_eq
  have hfactor : (∑' j : ℕ, x ^ j * ((j + 1 : ℂ) * (1 - x)) ^ m) =
      (1 - x) ^ m * ∑' j : ℕ, ((j + 1 : ℂ) ^ m) * x ^ j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [mul_pow]; ring
  rw [hfactor, hseries]
  have h1x : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖x‖ = 1 := by rw [← h, norm_one]
    linarith
  rw [pow_succ']
  field_simp [h1x]

end EulerianPolynomials

/-- Concrete evaluation $Y_3(u) = u_1^3 + 3 u_1 u_2 + u_3$. -/
theorem completeBellPoly_three {R : Type*} [CommSemiring R] (u : ℕ → R) :
    completeBellPoly 3 u = u 1 ^ 3 + 3 * u 1 * u 2 + u 3 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, completeBellPoly_two,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, completeBellPoly_one, Nat.choose_self,
    completeBellPoly_zero, mul_one]
  ring

end Papers.arxiv_2405_01877
