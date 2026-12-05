module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2402_14613.BivariateCriteria

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_14613.Factorization

/-!
# Algorithmic Verification of Conjugate Cancellation

Subsection 3.3 of Kölsch, Krompholz, and Kyureghyan (`arXiv:2402.14613v1`): Horner evaluation,
binary square-and-multiply, subfield-generation verification in `AdjoinRoot f` with worst-case and
average-case complexity bounds, and random bivariate $\phi$-product sampling with acceptance
probability at least $1/4$.

## Main declarations
- `hornerEval`, `hornerEval_eq_sum`, `polyHornerEval`, `polyHornerEval_eq_aeval`, `sqMulPow`,
  `sqMulPow_eq_pow`, `sqMulMuls`, `sqMulMuls_le`
- `verifyFieldExtension`, `verifyFieldExtension_eq_true_iff`,
  `card_primeFactors_le_log`, `verifyPrecomputeMuls`, `verifyPrecomputeCost`,
  `verifyPrecomputeCost_le`, `verifyLoopIterations`, `verifyLoopHornerSteps`, `verifyLoopCost`,
  `verifyLoopIterations_le`, `verifyLoopCost_le`, `card_degreeLT_le_two_mul_primitive`,
  `card_degreeLT_le_two_mul_verifyFieldExtension`, `sum_verifyLoopIterations_le`,
  `avg_verifyLoopIterations_le_two`, `avg_verifyLoopCost_le`
- `acceptsBivariateMatrix`, `acceptsBivariateMatrix_eq_true_iff`,
  `irreducible_composedProduct_of_acceptsBivariateMatrix`,
  `card_matrix_le_four_mul_acceptsBivariateMatrix`,
  `prob_acceptsBivariateMatrix_ge_one_fourth`

## Source correspondence
- `conjugate-cancellation.tex:606–676`.

## Formalization Notes
None in this module.
-/

public section
open scoped IntermediateField Matrix Polynomial Polynomial.Bivariate
namespace Papers.arxiv_2402_14613

/-! ### 1. Horner Evaluation and Binary Square-and-Multiply -/

section Primitives

/-- Horner's scheme evaluating $\sum_{i < \mathrm{length}} c_i x^i$ from a coefficient list. -/
def hornerEval {R : Type*} [CommSemiring R] (coeffs : List R) (x : R) : R :=
  coeffs.foldr (fun c acc ↦ c + x * acc) 0

/-- `hornerEval coeffs x` equals $\sum_{i < \mathrm{length}} \mathrm{coeffs}[i] \cdot x^i$. -/
theorem hornerEval_eq_sum {R : Type*} [CommSemiring R] (coeffs : List R) (x : R) :
    hornerEval coeffs x = ∑ i : Fin coeffs.length, coeffs[i] * x ^ (i : ℕ) := by
  induction coeffs with
  | nil => simp [hornerEval]
  | cons c cs ih =>
    simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    change c + x * hornerEval cs x =
      (c :: cs)[0] * x ^ 0 + ∑ i : Fin cs.length, cs[i] * x ^ (i.1 + 1)
    rw [ih, Finset.mul_sum]; simp only [List.getElem_cons_zero, pow_zero, mul_one]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring

private lemma hornerEval_ofFn {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → R) (x : R) :
    hornerEval (List.ofFn g) x = ∑ i : Fin n, g i * x ^ (i : ℕ) := by
  induction n with
  | zero => simp [hornerEval]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change g 0 + x * hornerEval (List.ofFn fun i : Fin n ↦ g i.succ) x = _
    rw [ih, Finset.mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Horner evaluation of a univariate polynomial `u : F[X]` at `x : R`. -/
noncomputable def polyHornerEval {F R : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    (u : F[X]) (x : R) : R :=
  hornerEval (List.ofFn fun i : Fin (u.natDegree + 1) ↦ algebraMap F R (u.coeff (i : ℕ))) x

/-- `polyHornerEval u x` equals `Polynomial.aeval x u`. -/
theorem polyHornerEval_eq_aeval {F R : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    (u : F[X]) (x : R) : polyHornerEval u x = Polynomial.aeval x u := by
  rw [polyHornerEval, hornerEval_ofFn,
    Fin.sum_univ_eq_sum_range (fun j ↦ algebraMap F R (u.coeff j) * x ^ j)]
  conv_rhs => rw [Polynomial.as_sum_range' u (u.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.aeval_monomial]

/-- Binary square-and-multiply exponentiation $x^e$ in any monoid. -/
def sqMulPow {R : Type*} [Monoid R] (x : R) (e : ℕ) : R :=
  if _ : e ≤ 1 then if e = 0 then 1 else x
  else
    let h := sqMulPow x (e / 2)
    if e % 2 = 0 then h * h else x * (h * h)
termination_by e
decreasing_by omega

/-- Correctness of `sqMulPow`: `sqMulPow x e = x ^ e`. -/
theorem sqMulPow_eq_pow {R : Type*} [Monoid R] (x : R) (e : ℕ) : sqMulPow x e = x ^ e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [sqMulPow]; split_ifs with hle h0 he
    · subst h0; simp
    · have : e = 1 := by omega
      subst this; simp
    · dsimp only; rw [ih (e / 2) (by omega), ← pow_add, show e / 2 + e / 2 = e by omega]
    · dsimp only
      rw [ih (e / 2) (by omega), ← pow_add, ← pow_succ', show e / 2 + e / 2 + 1 = e by omega]

/-- Number of monoid multiplications performed by `sqMulPow x e`. -/
def sqMulMuls (e : ℕ) : ℕ :=
  if _ : e ≤ 1 then 0
  else
    let m := sqMulMuls (e / 2)
    if e % 2 = 0 then m + 1 else m + 2
termination_by e
decreasing_by omega

/-- Upper bound on square-and-multiply multiplication count: `sqMulMuls e ≤ 2 * Nat.log 2 e`. -/
theorem sqMulMuls_le (e : ℕ) : sqMulMuls e ≤ 2 * Nat.log 2 e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [sqMulMuls]; split_ifs with hle he
    · exact Nat.zero_le _
    · dsimp only; have := ih (e / 2) (by omega)
      have := Nat.log_of_one_lt_of_le (b := 2) (n := e) (by decide) (by omega); omega
    · dsimp only; have := ih (e / 2) (by omega)
      have := Nat.log_of_one_lt_of_le (b := 2) (n := e) (by decide) (by omega); omega

end Primitives

/-! ### 2. Subfield-Generation Verification (Algorithm 1 and Proposition 3.8) -/

section AlgorithmOne

private noncomputable def verifyFieldExtensionStep {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) : Finset ℕ → List F[X] → Bool
  | M, [] => decide (M = ∅)
  | M, u :: us =>
    if M = ∅ then true
    else
      let uξ := AdjoinRoot.mk f u
      let M' := M.filter (fun p ↦ polyHornerEval u (ξPowers p) = uξ)
      if M' = ∅ then true else verifyFieldExtensionStep f ξPowers M' us

private lemma verifyFieldExtensionStep_eq_true_iff {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) (M : Finset ℕ) (us : List F[X]) :
    verifyFieldExtensionStep f ξPowers M us = true ↔
      ∀ p ∈ M, ∃ u ∈ us, polyHornerEval u (ξPowers p) ≠ AdjoinRoot.mk f u := by
  induction us generalizing M with
  | nil => simp [verifyFieldExtensionStep, Finset.eq_empty_iff_forall_notMem]
  | cons u us ih =>
    rw [verifyFieldExtensionStep]
    by_cases hM : M = ∅
    · simp [hM]
    · simp only [hM, ↓reduceIte]
      set M' := M.filter (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u)
      by_cases hM' : M' = ∅
      · simp only [hM', ↓reduceIte, true_iff]
        intro p hp
        refine ⟨u, List.mem_cons_self, fun heq ↦ ?_⟩
        have hmem : p ∈ M' := Finset.mem_filter.mpr ⟨hp, heq⟩
        rw [hM'] at hmem
        exact Finset.notMem_empty p hmem
      · simp only [hM', ↓reduceIte, ih M']
        constructor
        · intro h p hp
          by_cases heq : polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u
          · obtain ⟨v, hv, hvne⟩ := h p (Finset.mem_filter.mpr ⟨hp, heq⟩)
            exact ⟨v, List.mem_cons_of_mem u hv, hvne⟩
          · exact ⟨u, List.mem_cons_self, heq⟩
        · intro h p hp
          obtain ⟨hpM, hpeq⟩ := Finset.mem_filter.mp hp
          obtain ⟨v, hv, hvne⟩ := h p hpM
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact False.elim (hvne hpeq)
          · exact ⟨v, hv', hvne⟩

/-- **Algorithm 1**: verify whether
`F(u₁(α), ..., uᵣ(α)) = F_{q^m}` by computing `ξ^{q^{m/p}}` in `AdjoinRoot f` via square-and-
multiply for each prime `p ∣ m` and filtering out `p` once `u_s(ξ^{q^{m/p}}) ≠ u_s(ξ)` via Horner
evaluation. -/
noncomputable def verifyFieldExtension {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (u : Fin r → F[X]) : Bool :=
  let m := f.natDegree
  let ξPowers : ℕ → AdjoinRoot f := fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (m / p))
  verifyFieldExtensionStep f ξPowers m.primeFactors (List.ofFn u)

private lemma mem_primitiveElements_of_aeval_eq_zero {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ}
    {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = m)
    {α : K} (hα : Polynomial.aeval α f = 0) : α ∈ primitiveElements F K m := by
  have hmin : minpoly F α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon).symm
  exact (mem_primitiveElements_iff_natDegree_minpoly m α).mpr (by rw [hmin, hf_deg])

/-- Correctness of Algorithm 1: for monic irreducible
`f : F[X]` of degree `m > 0` with root `α : K`, `verifyFieldExtension f u = true` iff
`F(u₁(α), ..., uᵣ(α)) = frobeniusPow F K m`. -/
theorem verifyFieldExtension_eq_true_iff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m r : ℕ} (hm : 0 < m)
    {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = m)
    {α : K} (hα : Polynomial.aeval α f = 0) (u : Fin r → F[X]) :
    verifyFieldExtension f u = true ↔
      IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
        IntermediateField.frobeniusPow F K m := by
  have _ : Fact (Irreducible f) := ⟨hf_irr⟩
  have hα_prim := mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα
  have hα_mem : α ∈ IntermediateField.frobeniusPow F K m := (mem_primitiveElements.mp hα_prim).1
  have hz_mem : ∀ s : Fin r, Polynomial.aeval α (u s) ∈ IntermediateField.frobeniusPow F K m :=
    fun s ↦
      (Polynomial.aeval_algHom_apply (IntermediateField.frobeniusPow F K m).val
        (⟨α, hα_mem⟩ : IntermediateField.frobeniusPow F K m) (u s)).symm ▸
        (Polynomial.aeval (⟨α, hα_mem⟩ : IntermediateField.frobeniusPow F K m) (u s)).2
  let φ : AdjoinRoot f →+* K := AdjoinRoot.lift (algebraMap F K) α (by rwa [← Polynomial.aeval_def])
  have hφ_eval : ∀ (v : F[X]) (e : ℕ),
      φ (polyHornerEval v (sqMulPow (AdjoinRoot.root f) e)) = Polynomial.aeval (α ^ e) v := by
    intro v e
    rw [polyHornerEval_eq_aeval, sqMulPow_eq_pow, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hcomp : φ.comp (algebraMap F (AdjoinRoot f)) = algebraMap F K := RingHom.ext fun c ↦ by
      rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    rw [hcomp, map_pow, AdjoinRoot.lift_root, Polynomial.aeval_def]
  have hφ_mk : ∀ v : F[X], φ (AdjoinRoot.mk f v) = Polynomial.aeval α v := fun v ↦ by
    rw [AdjoinRoot.lift_mk, Polynomial.aeval_def]
  rw [verifyFieldExtension, hf_deg, verifyFieldExtensionStep_eq_true_iff,
    adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hm hz_mem]
  simp only [Nat.mem_primeFactors, List.mem_ofFn, exists_exists_eq_and]
  have haev_pow : ∀ p : ℕ, ∀ s : Fin r,
      Polynomial.aeval (α ^ Nat.card F ^ (m / p)) (u s) =
        (Polynomial.aeval α (u s)) ^ Nat.card F ^ (m / p) := fun p s ↦ by
    let _ : Fintype F := Fintype.ofFinite F
    simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card] using
      Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F K ^ (m / p)) α (u s)
  refine ⟨fun h p hp hpm ↦ ?_, fun h p ⟨hp, hpm, _⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h p ⟨hp, hpm, hm.ne'⟩
    refine ⟨s, fun heq ↦ hs (φ.injective ?_)⟩; rw [hφ_eval, hφ_mk, haev_pow, heq]
  · obtain ⟨s, hs⟩ := h p hp hpm
    refine ⟨s, fun heq ↦ hs ?_⟩; have h1 := congrArg φ heq; rwa [hφ_eval, hφ_mk, haev_pow] at h1

/-- For `0 < m`, the number of distinct prime factors of `m` is at most `Nat.log 2 m`. -/
theorem card_primeFactors_le_log {m : ℕ} (hm : 0 < m) : m.primeFactors.card ≤ Nat.log 2 m := by
  refine Nat.le_log_of_pow_le (by decide) ?_
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- Number of multiplications in `AdjoinRoot f` performed during Step 2 precomputation of
Algorithm 1. -/
def verifyPrecomputeMuls (q m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, sqMulMuls (q ^ (m / p))

/-- Number of base-field operations in Step 2 precomputation of Algorithm 1 when one
multiplication in `AdjoinRoot f` costs `mulCostR` base-field operations. -/
def verifyPrecomputeCost (q m mulCostR : ℕ) : ℕ :=
  verifyPrecomputeMuls q m * mulCostR

/-- **Proposition 3.8(1)**: Step 2 precomputation costs at most
`2 * m * Nat.log 2 m * Nat.log 2 q * mulCostR` operations in $\mathbb{F}_q$. -/
theorem verifyPrecomputeCost_le {q m mulCostR : ℕ} (hq : 2 ≤ q) (hm : 0 < m) :
    verifyPrecomputeCost q m mulCostR ≤ 2 * m * Nat.log 2 m * Nat.log 2 q * mulCostR := by
  have hlogq : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by simpa using hq)
  have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hterm : ∀ p ∈ m.primeFactors, sqMulMuls (q ^ (m / p)) ≤ 2 * m * Nat.log 2 q := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpow_lt : q ^ (m / p) < 2 ^ ((Nat.log 2 q + 1) * (m / p)) := by
      rw [mul_comm, pow_mul']
      exact Nat.pow_lt_pow_left hq_lt (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors
        hp)) (by omega)).ne'
    have hlog_pow : Nat.log 2 (q ^ (m / p)) ≤ (Nat.log 2 q + 1) * (m / p) := by
      have hlt := Nat.log_lt_of_lt_pow (by positivity)
        (hpow_lt.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
      omega
    have hmul : (Nat.log 2 q + 1) * (m / p) ≤ m * Nat.log 2 q := by
      calc (Nat.log 2 q + 1) * (m / p) ≤ (2 * Nat.log 2 q) * (m / 2) :=
            Nat.mul_le_mul (by omega) (Nat.div_le_div_left hp2 (by decide))
        _ = (2 * (m / 2)) * Nat.log 2 q := by ring
        _ ≤ m * Nat.log 2 q := Nat.mul_le_mul_right _ (Nat.mul_div_le m 2)
    have hmul2 := Nat.mul_le_mul_left 2 (hlog_pow.trans hmul)
    rw [← mul_assoc] at hmul2; exact (sqMulMuls_le _).trans hmul2
  have hmuls : verifyPrecomputeMuls q m ≤ 2 * m * Nat.log 2 m * Nat.log 2 q := by
    calc verifyPrecomputeMuls q m
        ≤ ∑ _p ∈ m.primeFactors, 2 * m * Nat.log 2 q := Finset.sum_le_sum hterm
      _ = m.primeFactors.card * (2 * m * Nat.log 2 q) := by simp
      _ ≤ Nat.log 2 m * (2 * m * Nat.log 2 q) :=
          Nat.mul_le_mul_right _ (card_primeFactors_le_log hm)
      _ = 2 * m * Nat.log 2 m * Nat.log 2 q := by ring
  exact Nat.mul_le_mul_right mulCostR hmuls

private noncomputable def verifyFieldExtensionIters {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) : Finset ℕ → List F[X] → ℕ
  | _, [] => 0
  | M, u :: us =>
    if M = ∅ then 0
    else
      let uξ := AdjoinRoot.mk f u
      let M' := M.filter (fun p ↦ polyHornerEval u (ξPowers p) = uξ)
      1 + if M' = ∅ then 0 else verifyFieldExtensionIters f ξPowers M' us

private noncomputable def verifyFieldExtensionHornerSteps {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) : Finset ℕ → List F[X] → ℕ
  | _, [] => 0
  | M, u :: us =>
    if M = ∅ then 0
    else
      let uξ := AdjoinRoot.mk f u
      let M' := M.filter (fun p ↦ polyHornerEval u (ξPowers p) = uξ)
      M.card * (u.natDegree + 1) +
        if M' = ∅ then 0 else verifyFieldExtensionHornerSteps f ξPowers M' us

/-- Number of loop iterations executed by Algorithm 1 on inputs `(f, u)`. -/
noncomputable def verifyLoopIterations {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (u : Fin r → F[X]) : ℕ :=
  let m := f.natDegree
  let ξPowers : ℕ → AdjoinRoot f := fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (m / p))
  verifyFieldExtensionIters f ξPowers m.primeFactors (List.ofFn u)

/-- Total number of Horner steps in `AdjoinRoot f` executed by the loop of Algorithm 1 on
`(f, u)`. -/
noncomputable def verifyLoopHornerSteps {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (u : Fin r → F[X]) : ℕ :=
  let m := f.natDegree
  let ξPowers : ℕ → AdjoinRoot f := fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (m / p))
  verifyFieldExtensionHornerSteps f ξPowers m.primeFactors (List.ofFn u)

/-- Base-field operation count of the loop in Algorithm 1 when each Horner step costs `stepCostR`
base-field operations. -/
noncomputable def verifyLoopCost {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (u : Fin r → F[X]) (stepCostR : ℕ) : ℕ :=
  verifyLoopHornerSteps f u * stepCostR

private lemma verifyFieldExtensionIters_le_length {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) (M : Finset ℕ) (us : List F[X]) :
    verifyFieldExtensionIters f ξPowers M us ≤ us.length := by
  induction us generalizing M with
  | nil => simp [verifyFieldExtensionIters]
  | cons u us ih =>
    rw [verifyFieldExtensionIters, List.length_cons]
    by_cases hM : M = ∅
    · simp [hM]
    · simp only [hM, ↓reduceIte]
      split_ifs
      · omega
      · have := ih (M.filter fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u)
        omega

private lemma verifyFieldExtensionIters_mono {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) {M₁ M₂ : Finset ℕ} (hsub : M₁ ⊆ M₂)
    (us : List F[X]) :
    verifyFieldExtensionIters f ξPowers M₁ us ≤ verifyFieldExtensionIters f ξPowers M₂ us := by
  induction us generalizing M₁ M₂ with
  | nil => simp [verifyFieldExtensionIters]
  | cons u us ih =>
    rw [verifyFieldExtensionIters, verifyFieldExtensionIters]
    by_cases h1 : M₁ = ∅
    · simp [h1]
    · have h2 : M₂ ≠ ∅ := fun h2e ↦ h1 (Finset.subset_empty.mp (h2e ▸ hsub))
      simp only [h1, ↓reduceIte, h2]
      have hsub' := Finset.filter_subset_filter
        (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u) hsub
      by_cases h1' : M₁.filter (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u) = ∅ <;>
        by_cases h2' : M₂.filter (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u) = ∅
      · simp [h1', h2']
      · simp [h1', h2']
      · exact False.elim (h1' (Finset.subset_empty.mp (h2' ▸ hsub')))
      · simp only [h1', ↓reduceIte, h2']; exact Nat.add_le_add_left (ih hsub') 1

private lemma verifyFieldExtensionHornerSteps_le_mul {F : Type*} [CommRing F]
    (f : F[X]) (ξPowers : ℕ → AdjoinRoot f) {m : ℕ} (M₀ M : Finset ℕ) (hsub : M ⊆ M₀)
    (us : List F[X]) (hus : ∀ u ∈ us, u.natDegree < m) :
    verifyFieldExtensionHornerSteps f ξPowers M us ≤
      verifyFieldExtensionIters f ξPowers M us * (M₀.card * m) := by
  induction us generalizing M with
  | nil => simp [verifyFieldExtensionHornerSteps, verifyFieldExtensionIters]
  | cons u us ih =>
    rw [verifyFieldExtensionHornerSteps, verifyFieldExtensionIters]
    by_cases hM : M = ∅
    · simp [hM]
    · simp only [hM, ↓reduceIte]
      have hcard_le : M.card * (u.natDegree + 1) ≤ M₀.card * m :=
        Nat.mul_le_mul (Finset.card_le_card hsub) (Nat.succ_le_of_lt (hus u List.mem_cons_self))
      set M' := M.filter (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u)
      split_ifs with hM'
      · simpa using hcard_le
      · have hih := ih M' ((Finset.filter_subset _ _).trans hsub)
          (fun v hv ↦ hus v (List.mem_cons_of_mem u hv))
        calc M.card * (u.natDegree + 1) + verifyFieldExtensionHornerSteps f ξPowers M' us
            ≤ M₀.card * m + verifyFieldExtensionIters f ξPowers M' us * (M₀.card * m) :=
              Nat.add_le_add hcard_le hih
          _ = (1 + verifyFieldExtensionIters f ξPowers M' us) * (M₀.card * m) := by ring

/-- Worst-case iteration bound for Algorithm 1: `verifyLoopIterations f u ≤ r`. -/
theorem verifyLoopIterations_le {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (u : Fin r → F[X]) :
    verifyLoopIterations f u ≤ r := by
  simpa [verifyLoopIterations] using verifyFieldExtensionIters_le_length f _ _ (List.ofFn u)

private lemma verifyLoopHornerSteps_le_iters {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (hm : 0 < f.natDegree) (u : Fin r → F[X])
    (hu : ∀ s : Fin r, (u s).natDegree < f.natDegree) :
    verifyLoopHornerSteps f u ≤
      verifyLoopIterations f u * (f.natDegree * Nat.log 2 f.natDegree) := by
  have h1 := verifyFieldExtensionHornerSteps_le_mul f
    (fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (f.natDegree / p)))
    f.natDegree.primeFactors f.natDegree.primeFactors Finset.Subset.rfl (List.ofFn u)
    (fun v hv ↦ by obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hv; exact hu s)
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  rw [mul_comm f.natDegree (Nat.log 2 f.natDegree)]
  exact Nat.mul_le_mul_right _ (card_primeFactors_le_log hm)

/-- **Proposition 3.8(2)**: the for-loop in Algorithm 1 performs at most
`r * m * Nat.log 2 m * stepCostR` base-field operations (`m = f.natDegree`). -/
theorem verifyLoopCost_le {F : Type*} [Field F]
    {r : ℕ} (f : F[X]) (hm : 0 < f.natDegree) (u : Fin r → F[X])
    (hu : ∀ s : Fin r, (u s).natDegree < f.natDegree) (stepCostR : ℕ) :
    verifyLoopCost f u stepCostR ≤
      r * f.natDegree * Nat.log 2 f.natDegree * stepCostR := by
  have hsteps := (verifyLoopHornerSteps_le_iters f hm u hu).trans
    (Nat.mul_le_mul_right _ (verifyLoopIterations_le f u))
  simpa [verifyLoopCost, mul_assoc] using Nat.mul_le_mul_right stepCostR hsteps

private lemma natDegree_lt_of_degreeLT {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {p : F[X]} (hp : p ∈ Polynomial.degreeLT F m) : p.natDegree < m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hm
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)

private noncomputable def degreeLTEquivFrobeniusPow {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    Polynomial.degreeLT F m ≃ ↥(IntermediateField.frobeniusPow F K m) := by
  classical
  let E := IntermediateField.frobeniusPow F K m
  have hα_mem : α ∈ E := (mem_primitiveElements.mp hα).1
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  have hfinE : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Polynomial.degreeLT F m) :=
    Fintype.ofEquiv (Fin m → F) (Polynomial.degreeLTEquiv F m).toEquiv.symm
  let φ : Polynomial.degreeLT F m →ₗ[F] E :=
    { toFun := fun u ↦ ⟨Polynomial.aeval α (u : F[X]),
        (Polynomial.aeval_algHom_apply E.val (⟨α, hα_mem⟩ : E) (u : F[X])).symm ▸
          (Polynomial.aeval (⟨α, hα_mem⟩ : E) (u : F[X])).2⟩
      map_add' := fun u v ↦ Subtype.ext (by simp)
      map_smul' := fun c u ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦ by
    by_contra hu0
    have hu_poly : (u : F[X]) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have haev : Polynomial.aeval α (u : F[X]) = 0 := congrArg Subtype.val hu
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F α haev) hu_poly
    have hlt := natDegree_lt_of_degreeLT hm u.2
    have hmin := (mem_primitiveElements_iff_natDegree_minpoly m α).mp hα
    omega
  have hcard_D : Fintype.card (Polynomial.degreeLT F m) = Fintype.card F ^ m := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv F m).toEquiv, Fintype.card_fun,
      Fintype.card_fin]
  have hcard_E : Fintype.card E = Fintype.card F ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), finrank_frobeniusPow_eq hm]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, hcard_D.trans hcard_E.symm⟩)

/-- **Rabin's Bound (`[Rabin 1980, Lemma 2]`)**: among polynomials `u : Polynomial.degreeLT F m`
(`0 < m`), at least half satisfy `Polynomial.aeval α (u : F[X]) ∈ primitiveElements F K m`. -/
theorem card_degreeLT_le_two_mul_primitive {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    Nat.card F ^ m ≤
      2 * Nat.card {u : Polynomial.degreeLT F m //
        Polynomial.aeval α (u : F[X]) ∈ primitiveElements F K m} := by
  let E := IntermediateField.frobeniusPow F K m
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  have hfinE : Finite E := Module.finite_of_finite F
  have hbound := FiniteField.natCard_pow_le_two_mul_primitive F E
  rw [finrank_frobeniusPow_eq hm] at hbound
  refine hbound.trans (Nat.mul_le_mul_left 2 (le_of_eq (Nat.card_congr ?_)))
  let eqv := degreeLTEquivFrobeniusPow hm hα
  have htop : (⊤ : IntermediateField F E).map E.val = E := by
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  refine
    { toFun := fun x ↦ ⟨eqv.symm x.1, ?_⟩
      invFun := fun u ↦ ⟨eqv u.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (eqv.apply_symm_apply x.1)
      right_inv := fun u ↦ Subtype.ext (eqv.symm_apply_apply u.1) }
  · have hval : Polynomial.aeval α ((eqv.symm x.1 : Polynomial.degreeLT F m) : F[X]) =
        (x.1 : K) := congrArg Subtype.val (eqv.apply_symm_apply x.1)
    rw [hval]
    have hmap := congrArg (IntermediateField.map E.val) x.2
    rw [IntermediateField.adjoin_map, htop] at hmap
    exact mem_primitiveElements.mpr ⟨x.1.2, by simpa using hmap⟩
  · have hadj : IntermediateField.adjoin F {(eqv u.1 : K)} = E := (mem_primitiveElements.mp u.2).2
    apply IntermediateField.map_injective E.val
    simpa [IntermediateField.adjoin_map, htop] using hadj

private lemma verifyFieldExtension_singleton_eq_true_iff {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = m)
    {α : K} (hα : Polynomial.aeval α f = 0) (u : F[X]) :
    verifyFieldExtension f ![u] = true ↔
      Polynomial.aeval α u ∈ primitiveElements F K m := by
  rw [verifyFieldExtension_eq_true_iff hm hf_mon hf_irr hf_deg hα,
    mem_primitiveElements_iff_adjoin_eq]
  have hrng : (Set.range fun s : Fin 1 ↦ Polynomial.aeval α (![u] s)) =
      {Polynomial.aeval α u} := by
    ext x; simp
  rw [hrng]

private lemma exists_root_of_monic_deg_pos {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] {d : ℕ} (hd : 0 < d) {p : F[X]} (hp_mon : p.Monic) (hp_deg : p.natDegree = d) :
    ∃ r : K, (p.map (algebraMap F K)).IsRoot r ∧ Polynomial.aeval r p = 0 := by
  have hne : (p.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap F K).injective,
      Polynomial.degree_eq_natDegree hp_mon.ne_zero, hp_deg]; exact_mod_cast hd.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hne
  exact ⟨r, hr, by rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr⟩

/-- **Rabin's Bound for Algorithm 1**: at least half of all polynomials in
`Polynomial.degreeLT F m` cause `verifyFieldExtension f ![u]` to accept in a single iteration. -/
theorem card_degreeLT_le_two_mul_verifyFieldExtension {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) :
    Nat.card F ^ m ≤
      2 * Nat.card {u : Polynomial.degreeLT F m // verifyFieldExtension f ![u.1] = true} := by
  obtain ⟨α, _, hα⟩ := exists_root_of_monic_deg_pos (K := AlgebraicClosure F) hm hf_mon hf_deg
  have hα_prim := mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα
  refine (card_degreeLT_le_two_mul_primitive hm hα_prim).trans_eq (congrArg (2 * ·)
    (Nat.card_congr
      { toFun := fun u ↦ ⟨u.1, (verifyFieldExtension_singleton_eq_true_iff hm hf_mon hf_irr
          hf_deg hα u.1).mpr u.2⟩
        invFun := fun u ↦ ⟨u.1, (verifyFieldExtension_singleton_eq_true_iff hm hf_mon hf_irr
          hf_deg hα u.1).mp u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }))

private lemma verifyFieldExtensionIters_le_one_of_singleton_true {F : Type*} [Field F]
    {f : F[X]} {u : F[X]} (hu : verifyFieldExtension f ![u] = true) (us : List F[X]) :
    verifyFieldExtensionIters f
      (fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (f.natDegree / p)))
      f.natDegree.primeFactors (u :: us) ≤ 1 := by
  set ξPowers : ℕ → AdjoinRoot f :=
    fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (f.natDegree / p))
  rw [verifyFieldExtensionIters]
  by_cases hM : f.natDegree.primeFactors = ∅
  · simp [hM]
  · simp only [hM, ↓reduceIte]
    have hstep : verifyFieldExtensionStep f ξPowers f.natDegree.primeFactors [u] = true := by
      simpa [verifyFieldExtension] using hu
    rw [verifyFieldExtensionStep_eq_true_iff] at hstep
    have hM' : f.natDegree.primeFactors.filter
        (fun p ↦ polyHornerEval u (ξPowers p) = AdjoinRoot.mk f u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp
      obtain ⟨v, hv, hvne⟩ := hstep p hp
      rw [List.mem_singleton] at hv; rwa [hv] at hvne
    simp [hM']

/-- **Proposition 3.8(3), sum bound**: summed over all `r`-tuples of polynomials of degree `< m`,
`∑ u, verifyLoopIterations f u ≤ 2 * (Nat.card F ^ m) ^ r`. -/
theorem sum_verifyLoopIterations_le {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) [Fintype (Polynomial.degreeLT F m)] (r : ℕ) :
    ∑ u : Fin r → Polynomial.degreeLT F m, verifyLoopIterations f (fun s ↦ (u s : F[X])) ≤
      2 * (Nat.card F ^ m) ^ r := by
  classical
  let D := Polynomial.degreeLT F m
  let iterFn : ∀ k : ℕ, (Fin k → D) → ℕ :=
    fun k u ↦ verifyLoopIterations f (fun s ↦ (u s : F[X]))
  have hcardD : Fintype.card D = Nat.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Polynomial.degreeLTEquiv F m).toEquiv,
      Nat.card_fun, Nat.card_fin]
  have hrabin := card_degreeLT_le_two_mul_verifyFieldExtension hm hf_mon hf_irr hf_deg
  let good : Finset D := Finset.univ.filter fun u : D ↦ verifyFieldExtension f ![u.1] = true
  have hgood_card : Nat.card F ^ m ≤ 2 * good.card := by
    have hcongr : Nat.card {u : D // verifyFieldExtension f ![u.1] = true} = good.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hcongr ▸ hrabin
  have hbad_card : 2 * (Finset.univ \ good).card ≤ Fintype.card D := by
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    rw [Finset.card_univ] at hsplit; rw [hcardD] at hsplit ⊢; omega
  let ξPowers : ℕ → AdjoinRoot f :=
    fun p ↦ sqMulPow (AdjoinRoot.root f) (Nat.card F ^ (f.natDegree / p))
  induction r with
  | zero => simp [verifyLoopIterations, verifyFieldExtensionIters]
  | succ r ih =>
    have hsplit : ∑ u : Fin (r + 1) → D, iterFn (r + 1) u =
        ∑ u₀ : D, ∑ u' : Fin r → D, verifyFieldExtensionIters f ξPowers f.natDegree.primeFactors
          ((u₀ : F[X]) :: List.ofFn fun s : Fin r ↦ (u' s : F[X])) := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ D))]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp [iterFn, verifyLoopIterations, ξPowers, List.ofFn_succ, Fin.consEquiv_apply]
    have hterm : ∀ u₀ : D, ∀ u' : Fin r → D,
        verifyFieldExtensionIters f ξPowers f.natDegree.primeFactors
          ((u₀ : F[X]) :: List.ofFn fun s : Fin r ↦ (u' s : F[X])) ≤
          1 + if u₀ ∈ good then 0 else iterFn r u' := fun u₀ u' ↦ by
      by_cases hu₀ : u₀ ∈ good
      · simp only [hu₀, ↓reduceIte, add_zero]
        exact verifyFieldExtensionIters_le_one_of_singleton_true (Finset.mem_filter.mp hu₀).2 _
      · simp only [hu₀, ↓reduceIte]; rw [verifyFieldExtensionIters]
        by_cases hM : f.natDegree.primeFactors = ∅
        · simp [hM]
        · simp only [hM, ↓reduceIte]; split_ifs
          · exact Nat.le_add_right 1 _
          · exact Nat.add_le_add_left
              (verifyFieldExtensionIters_mono f ξPowers (Finset.filter_subset _ _) _) 1
    have htail_sum :
        ∑ u₀ : D, ∑ u' : Fin r → D, (if u₀ ∈ good then 0 else iterFn r u') =
          (Finset.univ \ good).card * ∑ u' : Fin r → D, iterFn r u' := by
      have h0 : ∑ u₀ ∈ good, ∑ u' : Fin r → D, (if u₀ ∈ good then 0 else iterFn r u') = 0 :=
        Finset.sum_eq_zero fun u₀ hu₀ ↦ by simp [hu₀]
      rw [← Finset.sum_sdiff (Finset.subset_univ good), h0, add_zero]
      calc ∑ u₀ ∈ Finset.univ \ good, ∑ u' : Fin r → D, (if u₀ ∈ good then 0 else iterFn r u')
          = ∑ u₀ ∈ Finset.univ \ good, ∑ u' : Fin r → D, iterFn r u' :=
            Finset.sum_congr rfl fun u₀ hu₀ ↦ Finset.sum_congr rfl fun u' _ ↦ by
              simp [(Finset.mem_sdiff.mp hu₀).2]
        _ = (Finset.univ \ good).card * ∑ u' : Fin r → D, iterFn r u' := by simp [smul_eq_mul]
    rw [hsplit]
    calc ∑ u₀ : D, ∑ u' : Fin r → D, verifyFieldExtensionIters f ξPowers f.natDegree.primeFactors
          ((u₀ : F[X]) :: List.ofFn fun s : Fin r ↦ (u' s : F[X]))
        ≤ ∑ u₀ : D, ∑ u' : Fin r → D, (1 + if u₀ ∈ good then 0 else iterFn r u') :=
          Finset.sum_le_sum fun u₀ _ ↦ Finset.sum_le_sum fun u' _ ↦ hterm u₀ u'
      _ = Fintype.card D * Fintype.card D ^ r +
            (Finset.univ \ good).card * ∑ u' : Fin r → D, iterFn r u' := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, smul_eq_mul, mul_one, htail_sum]
      _ ≤ Fintype.card D * Fintype.card D ^ r +
            (Finset.univ \ good).card * (2 * (Nat.card F ^ m) ^ r) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ = (Nat.card F ^ m) ^ (r + 1) + (2 * (Finset.univ \ good).card) * (Nat.card F ^ m) ^ r := by
          rw [hcardD]; ring
      _ ≤ (Nat.card F ^ m) ^ (r + 1) + Nat.card F ^ m * (Nat.card F ^ m) ^ r := by
          rw [hcardD] at hbad_card; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbad_card) _
      _ = 2 * (Nat.card F ^ m) ^ (r + 1) := by ring

/-- **Proposition 3.8(3), average iteration bound**: the uniform average of
`verifyLoopIterations` over `Fin r → Polynomial.degreeLT F m` is at most `2`. -/
theorem avg_verifyLoopIterations_le_two {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) [Fintype (Polynomial.degreeLT F m)] (r : ℕ) :
    (∑ u : Fin r → Polynomial.degreeLT F m, (verifyLoopIterations f (fun s ↦ (u s : F[X])) : ℚ)) /
      ((Nat.card F ^ m : ℚ) ^ r) ≤ 2 := by
  have hpos : (0 : ℚ) < (Nat.card F ^ m : ℚ) ^ r := by have := Finite.card_pos (α := F); positivity
  rw [div_le_iff₀ hpos]; exact_mod_cast sum_verifyLoopIterations_le hm hf_mon hf_irr hf_deg r

/-- **Proposition 3.8(3), average operation count**: the uniform average of `verifyLoopCost` over
`Fin r → Polynomial.degreeLT F m` is at most `2 * (m * Nat.log 2 m * stepCostR)`. -/
theorem avg_verifyLoopCost_le {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) [Fintype (Polynomial.degreeLT F m)] (r stepCostR : ℕ) :
    (∑ u : Fin r → Polynomial.degreeLT F m,
        (verifyLoopCost f (fun s ↦ (u s : F[X])) stepCostR : ℚ)) /
      ((Nat.card F ^ m : ℚ) ^ r) ≤
      2 * ((m * Nat.log 2 m * stepCostR : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) < (Nat.card F ^ m : ℚ) ^ r := by have := Finite.card_pos (α := F); positivity
  rw [div_le_iff₀ hpos]
  have hterm : ∀ u : Fin r → Polynomial.degreeLT F m,
      verifyLoopCost f (fun s ↦ (u s : F[X])) stepCostR ≤
        verifyLoopIterations f (fun s ↦ (u s : F[X])) * (m * Nat.log 2 m * stepCostR) := by
    intro u; rw [verifyLoopCost, ← mul_assoc]; refine Nat.mul_le_mul_right stepCostR ?_
    simpa [hf_deg] using verifyLoopHornerSteps_le_iters f (hf_deg ▸ hm) (fun s ↦ (u s : F[X]))
      fun s ↦ natDegree_lt_of_degreeLT (hf_deg ▸ hm) (hf_deg ▸ (u s).2)
  have hsum : (∑ u : Fin r → Polynomial.degreeLT F m,
      verifyLoopCost f (fun s ↦ (u s : F[X])) stepCostR) ≤
      (2 * (m * Nat.log 2 m * stepCostR)) * (Nat.card F ^ m) ^ r := by
    calc ∑ u : Fin r → Polynomial.degreeLT F m, verifyLoopCost f (fun s ↦ (u s : F[X])) stepCostR
        ≤ ∑ u : Fin r → Polynomial.degreeLT F m,
            verifyLoopIterations f (fun s ↦ (u s : F[X])) * (m * Nat.log 2 m * stepCostR) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (∑ u : Fin r → Polynomial.degreeLT F m,
            verifyLoopIterations f (fun s ↦ (u s : F[X]))) * (m * Nat.log 2 m * stepCostR) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * (Nat.card F ^ m) ^ r) * (m * Nat.log 2 m * stepCostR) :=
          Nat.mul_le_mul_right _ (sum_verifyLoopIterations_le hm hf_mon hf_irr hf_deg r)
      _ = (2 * (m * Nat.log 2 m * stepCostR)) * (Nat.card F ^ m) ^ r := by ring
  exact_mod_cast hsum

end AlgorithmOne

/-! ### 3. Random Bivariate $\phi$-Product Sampling (Algorithm 2) -/

section AlgorithmTwo

/-- Acceptance test inside **Algorithm 2**: run
`verifyFieldExtension` on `f` with the column polynomials `colPoly C` and on `g` with the row
polynomials `rowPoly C`. -/
noncomputable def acceptsBivariateMatrix {F : Type*} [Field F]
    {m n : ℕ} (f g : F[X]) (C : Matrix (Fin m) (Fin n) F) : Bool :=
  verifyFieldExtension f (colPoly C) && verifyFieldExtension g (rowPoly C)

/-- Correctness of Algorithm 2's test: for monic irreducible `f, g` of coprime degrees `m, n > 0`
with roots `α, β : K`, `acceptsBivariateMatrix f g C = true` iff
`SatisfiesConjugateCancellationFor F K (phiOp F K (bivariateFromMatrix C)) m n α β`. -/
theorem acceptsBivariateMatrix_eq_true_iff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {f g : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg : g.natDegree = n) {α β : K} (hα : Polynomial.aeval α f = 0)
    (hβ : Polynomial.aeval β g = 0) (C : Matrix (Fin m) (Fin n) F) :
    acceptsBivariateMatrix f g C = true ↔
      SatisfiesConjugateCancellationFor F K (phiOp F K (bivariateFromMatrix C)) m n α β := by
  have hα_prim := mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα
  have hβ_prim := mem_primitiveElements_of_aeval_eq_zero hg_mon hg_irr hg_deg hβ
  rw [acceptsBivariateMatrix, Bool.and_eq_true,
    verifyFieldExtension_eq_true_iff hm hf_mon hf_irr hf_deg hα,
    verifyFieldExtension_eq_true_iff hn hg_mon hg_irr hg_deg hβ,
    satisfiesConjugateCancellationFor_bivariateFromMatrix_iff hm hn hcop C hα_prim hβ_prim]

/-- Any matrix `C` accepted by `acceptsBivariateMatrix f g` yields an irreducible composed product
`composedProduct F K (phiOp F K (bivariateFromMatrix C)) f g` when `Nat.Coprime m n`. -/
theorem irreducible_composedProduct_of_acceptsBivariateMatrix {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : Nat.Coprime m n) {f g : F[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = m) (hg_mon : g.Monic)
    (hg_irr : Irreducible g) (hg_deg : g.natDegree = n) {C : Matrix (Fin m) (Fin n) F}
    (hacc : acceptsBivariateMatrix f g C = true) :
    Irreducible (composedProduct F K (phiOp F K (bivariateFromMatrix C)) f g) := by
  obtain ⟨α, hα_root, hα⟩ := exists_root_of_monic_deg_pos (K := K) hm hf_mon hf_deg
  obtain ⟨β, hβ_root, hβ⟩ := exists_root_of_monic_deg_pos (K := K) hn hg_mon hg_deg
  have hcc := (acceptsBivariateMatrix_eq_true_iff hm hn hcop hf_mon hf_irr hf_deg hg_mon hg_irr
    hg_deg hα hβ C).mp hacc
  have hα_sl := mem_primitiveSlice.mpr
    ⟨Set.mem_univ α, mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα⟩
  have hβ_sl := mem_primitiveSlice.mpr
    ⟨Set.mem_univ β, mem_primitiveElements_of_aeval_eq_zero hg_mon hg_irr hg_deg hβ⟩
  have hdiam := isDiamondProduct_phiOp F K Set.univ Set.univ (bivariateFromMatrix C)
  have hop_prim := (satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
    (isFrobeniusInvariant_univ F K) (isFrobeniusInvariant_univ F K) hdiam hm hn hcop
    hα_sl hβ_sl).mp hcc
  have hα_mem := (Polynomial.mem_roots (Polynomial.map_ne_zero hf_irr.ne_zero)).mpr hα_root
  have hβ_mem := (Polynomial.mem_roots (Polynomial.map_ne_zero hg_irr.ne_zero)).mpr hβ_root
  have hmin_α : minpoly F α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon).symm
  have hmin_β : minpoly F β = g := (minpoly.eq_of_irreducible_of_monic hg_irr hβ hg_mon).symm
  set op := phiOp F K (bivariateFromMatrix C)
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α β)).isIntegral
  have hmin_dvd := ((irreducible_dvd_composedProduct_minpoly_iff
    (isFrobeniusInvariant_univ F K) (isFrobeniusInvariant_univ F K) hdiam hm hn hα_sl hβ_sl
    (minpoly.monic hint)).mpr ⟨0, Nat.gcd_pos_of_pos_left n hm, by simp [op]⟩).2
  have hdeg_comp : (composedProduct F K op (minpoly F α) (minpoly F β)).natDegree = m * n := by
    rw [natDegree_composedProduct hdiam (IsAlgClosed.splits _) (IsAlgClosed.splits _)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _), hmin_α, hmin_β, hf_deg, hg_deg]
  have hcomp_eq : composedProduct F K op f g = minpoly F (op α β) := by
    rw [composedProduct_eq_composedProduct_minpoly_of_irreducible _ hf_irr hg_irr hα_mem hβ_mem]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_composedProduct F K op _ _) hmin_dvd
      (by rw [hdeg_comp, (mem_primitiveElements_iff_natDegree_minpoly (m * n) _).mp hop_prim])
  rw [hcomp_eq]; exact minpoly.irreducible hint

private lemma aeval_add_C_mem_primitiveElements_iff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] {d : ℕ} {α : K} (p : F[X]) (c : F) :
    Polynomial.aeval α (p + Polynomial.C c) ∈ primitiveElements F K d ↔
      Polynomial.aeval α p ∈ primitiveElements F K d := by
  have heq : Polynomial.aeval α (p + Polynomial.C c) =
      Polynomial.aeval α p + algebraMap F K c := by simp
  rw [heq, mem_primitiveElements_iff_adjoin_eq, mem_primitiveElements_iff_adjoin_eq]
  have hadj : IntermediateField.adjoin F {Polynomial.aeval α p + algebraMap F K c} =
      IntermediateField.adjoin F {Polynomial.aeval α p} := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    · exact add_mem (IntermediateField.mem_adjoin_simple_self F _)
        (IntermediateField.algebraMap_mem _ c)
    · have hsub : (Polynomial.aeval α p + algebraMap F K c) - algebraMap F K c ∈
          IntermediateField.adjoin F {Polynomial.aeval α p + algebraMap F K c} :=
        sub_mem (IntermediateField.mem_adjoin_simple_self F _)
          (IntermediateField.algebraMap_mem _ c)
      simpa using hsub
  rw [hadj]

private lemma coeff_tailPoly_sum {F : Type*} [Field F] (k : ℕ) (t : Fin k → F) (d : ℕ) :
    (∑ i : Fin k, Polynomial.C (t i) * Polynomial.X ^ ((i : ℕ) + 1)).coeff d =
      match d with
      | 0 => 0
      | d' + 1 => if hd : d' < k then t ⟨d', hd⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  cases d with
  | zero => simp [Polynomial.coeff_X_pow]
  | succ d' =>
    dsimp only; split_ifs with hd
    · rw [Finset.sum_eq_single ⟨d', hd⟩]
      · simp
      · intro i _ hi; have hne : d' ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [Polynomial.coeff_X_pow, hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : d' ≠ (i : ℕ) := by omega
      simp [Polynomial.coeff_X_pow, hne]

private lemma card_tail_le_two_mul_good {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {k : ℕ}
    {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = k + 1)
    {α : K} (hα : Polynomial.aeval α f = 0) :
    let tailPoly : (Fin k → F) → F[X] :=
      fun t ↦ ∑ i : Fin k, Polynomial.C (t i) * Polynomial.X ^ ((i : ℕ) + 1)
    Nat.card F ^ k ≤
      2 * Nat.card {t : Fin k → F // Polynomial.aeval α (tailPoly t) ∈
        primitiveElements F K (k + 1)} := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro tailPoly
  have hrabin := card_degreeLT_le_two_mul_primitive (Nat.add_one_pos k)
    (mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα)
  let e : Polynomial.degreeLT F (k + 1) ≃ F × (Fin k → F) :=
    (Polynomial.degreeLTEquiv F (k + 1)).toEquiv.trans (Fin.consEquiv (fun _ ↦ F)).symm
  have he_poly : ∀ u : Polynomial.degreeLT F (k + 1),
      (u : F[X]) = Polynomial.C (e u).1 + tailPoly (e u).2 := fun u ↦ by
    ext d
    rw [Polynomial.coeff_add, Polynomial.coeff_C, coeff_tailPoly_sum]
    cases d with
    | zero => simp [e, Fin.consEquiv_symm_apply]; rfl
    | succ d' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      split_ifs with hd
      · simp [e, Fin.consEquiv_symm_apply]; rfl
      · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp u.2)
          (d' + 1) (by omega)
  have hcard_eq :
      Nat.card {u : Polynomial.degreeLT F (k + 1) //
          Polynomial.aeval α (u : F[X]) ∈ primitiveElements F K (k + 1)} =
        Nat.card F * Nat.card {t : Fin k → F //
          Polynomial.aeval α (tailPoly t) ∈ primitiveElements F K (k + 1)} := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun u ↦ ⟨(e u.1).1, ⟨(e u.1).2, by
          have hu : Polynomial.aeval α (tailPoly (e u.1).2 + Polynomial.C (e u.1).1) ∈
              primitiveElements F K (k + 1) := by
            rw [add_comm (tailPoly _), ← he_poly u.1]; exact u.2
          exact (aeval_add_C_mem_primitiveElements_iff _ _).mp hu⟩⟩
        invFun := fun p ↦ ⟨e.symm (p.1, p.2.1), by
          have h1 := e.apply_symm_apply (p.1, p.2.1)
          have hp := (aeval_add_C_mem_primitiveElements_iff (tailPoly p.2.1) p.1).mpr p.2.2
          have hpoly : (e.symm (p.1, p.2.1) : F[X]) = tailPoly p.2.1 + Polynomial.C p.1 := by
            rw [he_poly, h1, add_comm]
          rwa [hpoly]⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun ⟨a, ⟨c, hc⟩⟩ ↦ by simp [e.apply_symm_apply] }
  rw [hcard_eq, pow_succ', mul_left_comm] at hrabin
  exact Nat.le_of_mul_le_mul_left hrabin Finite.card_pos

private lemma colPoly_zero_eq_tail_add_C {F : Type*} [Field F] {m' n' : ℕ}
    (M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) F) :
    colPoly M 0 =
      (∑ i : Fin m', Polynomial.C (M i.succ 0) * Polynomial.X ^ ((i : ℕ) + 1)) +
        Polynomial.C (M 0 0) := by
  ext d
  rw [Polynomial.coeff_add, coeff_tailPoly_sum, Polynomial.coeff_C]
  by_cases hd : d < m' + 1
  · rw [coeff_colPoly M 0 ⟨d, hd⟩]
    cases d with
    | zero => simp
    | succ d' => simp [show d' < m' by omega]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_colPoly_lt (Nat.add_one_pos m') M 0).trans_le (Nat.le_of_not_lt hd))]
    cases d with
    | zero => omega
    | succ d' => simp [show ¬ d' < m' by omega]

private lemma adjoin_range_eq_frobeniusPow_of_mem_zero {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] {d : ℕ} {α : K} (hα : α ∈ IntermediateField.frobeniusPow F K d)
    {ι : Type*} {i₀ : ι} {w : ι → F[X]}
    (hprim : Polynomial.aeval α (w i₀) ∈ primitiveElements F K d) :
    IntermediateField.adjoin F (Set.range fun s : ι ↦ Polynomial.aeval α (w s)) =
      IntermediateField.frobeniusPow F K d := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun s ↦ ?_)) ?_
  · exact (Polynomial.aeval_algHom_apply (IntermediateField.frobeniusPow F K d).val
      (⟨α, hα⟩ : IntermediateField.frobeniusPow F K d) (w s)).symm ▸
      (Polynomial.aeval (⟨α, hα⟩ : IntermediateField.frobeniusPow F K d) (w s)).2
  · rw [← (mem_primitiveElements.mp hprim).2, IntermediateField.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin F _ ⟨i₀, rfl⟩

/-- **Algorithm 2 Acceptance Probability Lower Bound**: among all matrices
`C : Matrix (Fin m) (Fin n) F` (`m, n > 0`), at least `1 / 4` are accepted by
`acceptsBivariateMatrix f g`. -/
theorem card_matrix_le_four_mul_acceptsBivariateMatrix {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {f g : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg : g.natDegree = n) :
    Nat.card (Matrix (Fin m) (Fin n) F) ≤
      4 * Nat.card {C : Matrix (Fin m) (Fin n) F // acceptsBivariateMatrix f g C = true} := by
  classical
  cases m with
  | zero => exact False.elim (lt_irrefl 0 hm)
  | succ m' =>
    cases n with
    | zero => exact False.elim (lt_irrefl 0 hn)
    | succ n' =>
      let K := AlgebraicClosure F
      obtain ⟨α, _, hα⟩ := exists_root_of_monic_deg_pos (K := K) (Nat.add_one_pos m') hf_mon hf_deg
      obtain ⟨β, _, hβ⟩ := exists_root_of_monic_deg_pos (K := K) (Nat.add_one_pos n') hg_mon hg_deg
      have hα_mem := (mem_primitiveElements.mp
        (mem_primitiveElements_of_aeval_eq_zero hf_mon hf_irr hf_deg hα)).1
      have hβ_mem := (mem_primitiveElements.mp
        (mem_primitiveElements_of_aeval_eq_zero hg_mon hg_irr hg_deg hβ)).1
      let tailCol : (Fin m' → F) → F[X] :=
        fun t ↦ ∑ i : Fin m', Polynomial.C (t i) * Polynomial.X ^ ((i : ℕ) + 1)
      let tailRow : (Fin n' → F) → F[X] :=
        fun t ↦ ∑ j : Fin n', Polynomial.C (t j) * Polynomial.X ^ ((j : ℕ) + 1)
      let GoodCol := {c : Fin m' → F //
        Polynomial.aeval α (tailCol c) ∈ primitiveElements F K (m' + 1)}
      let GoodRow := {r : Fin n' → F //
        Polynomial.aeval β (tailRow r) ∈ primitiveElements F K (n' + 1)}
      have hcol_bound : Nat.card F ^ m' ≤ 2 * Nat.card GoodCol :=
        card_tail_le_two_mul_good hf_mon hf_irr hf_deg hα
      have hrow_bound : Nat.card F ^ n' ≤ 2 * Nat.card GoodRow :=
        card_tail_le_two_mul_good hg_mon hg_irr hg_deg hβ
      let matEquiv : Matrix (Fin (m' + 1)) (Fin (n' + 1)) F ≃
          F × (Fin m' → F) × (Fin n' → F) × (Fin m' × Fin n' → F) :=
        { toFun := fun C ↦
            (C 0 0, fun i ↦ C i.succ 0, fun j ↦ C 0 j.succ, fun p ↦ C p.1.succ p.2.succ)
          invFun := fun t ↦ Matrix.of fun i j ↦
            Fin.cases (Fin.cases t.1 t.2.2.1 j)
              (fun i' ↦ Fin.cases (t.2.1 i') (fun j' ↦ t.2.2.2 (i', j')) j) i
          left_inv := fun C ↦ Matrix.ext fun i j ↦ by
            cases i using Fin.cases <;> cases j using Fin.cases <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
      let injMap : F × GoodCol × GoodRow × (Fin m' × Fin n' → F) →
          {C : Matrix (Fin (m' + 1)) (Fin (n' + 1)) F // acceptsBivariateMatrix f g C = true} :=
        fun ⟨a, c, r, rest⟩ ↦
          ⟨matEquiv.symm (a, c.1, r.1, rest), by
            set M := matEquiv.symm (a, c.1, r.1, rest)
            have hc0 : colPoly M 0 = tailCol c.1 + Polynomial.C a := by
              simpa [M, matEquiv, tailCol] using colPoly_zero_eq_tail_add_C M
            have hr0 : rowPoly M 0 = tailRow r.1 + Polynomial.C a := by
              rw [rowPoly_eq_colPoly_transpose]
              simpa [M, matEquiv, tailRow, Matrix.transpose_apply] using
                colPoly_zero_eq_tail_add_C Mᵀ
            rw [acceptsBivariateMatrix, Bool.and_eq_true,
              verifyFieldExtension_eq_true_iff (Nat.add_one_pos m') hf_mon hf_irr hf_deg hα,
              verifyFieldExtension_eq_true_iff (Nat.add_one_pos n') hg_mon hg_irr hg_deg hβ]
            refine ⟨adjoin_range_eq_frobeniusPow_of_mem_zero hα_mem (i₀ := 0) ?_,
              adjoin_range_eq_frobeniusPow_of_mem_zero hβ_mem (i₀ := 0) ?_⟩
            · rw [hc0]; exact (aeval_add_C_mem_primitiveElements_iff _ _).mpr c.2
            · rw [hr0]; exact (aeval_add_C_mem_primitiveElements_iff _ _).mpr r.2⟩
      have hinj : Function.Injective injMap := fun ⟨a₁, c₁, r₁, rest₁⟩ ⟨a₂, c₂, r₂, rest₂⟩ h ↦ by
        have hm := matEquiv.symm.injective (congrArg Subtype.val h)
        rcases Prod.ext_iff.mp hm with ⟨rfl, hm2⟩; rcases Prod.ext_iff.mp hm2 with ⟨hc, hm3⟩
        rcases Prod.ext_iff.mp hm3 with ⟨hr, rfl⟩; simp only [Subtype.ext hc, Subtype.ext hr]
      have hcard_le : Nat.card F * Nat.card GoodCol * Nat.card GoodRow * Nat.card F ^ (m' * n') ≤
          Nat.card {C : Matrix (Fin (m' + 1)) (Fin (n' + 1)) F //
            acceptsBivariateMatrix f g C = true} := by
        have hdom : Nat.card (F × GoodCol × GoodRow × (Fin m' × Fin n' → F)) =
            Nat.card F * Nat.card GoodCol * Nat.card GoodRow * Nat.card F ^ (m' * n') := by
          rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_prod,
            Nat.card_fin, Nat.card_fin]; ring
        exact hdom ▸ Nat.card_le_card_of_injective injMap hinj
      have hmat_card : Nat.card (Matrix (Fin (m' + 1)) (Fin (n' + 1)) F) =
          Nat.card F ^ ((m' + 1) * (n' + 1)) := by
        change Nat.card (Fin (m' + 1) → Fin (n' + 1) → F) = _
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm (n' + 1)]
      rw [hmat_card]
      calc Nat.card F ^ ((m' + 1) * (n' + 1))
          = Nat.card F * Nat.card F ^ m' * Nat.card F ^ n' * Nat.card F ^ (m' * n') := by
            rw [show (m' + 1) * (n' + 1) = 1 + m' + n' + m' * n' by ring,
              pow_add, pow_add, pow_add, pow_one]
        _ ≤ Nat.card F * (2 * Nat.card GoodCol) * (2 * Nat.card GoodRow) *
            Nat.card F ^ (m' * n') :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcol_bound) hrow_bound)
        _ = 4 * (Nat.card F * Nat.card GoodCol * Nat.card GoodRow * Nat.card F ^ (m' * n')) := by
            ring
        _ ≤ 4 * Nat.card {C : Matrix (Fin (m' + 1)) (Fin (n' + 1)) F //
              acceptsBivariateMatrix f g C = true} := Nat.mul_le_mul_left 4 hcard_le

/-- Rational acceptance probability form: at least `1 / 4` of all `m × n` matrices over `F` are
accepted by `acceptsBivariateMatrix f g`. -/
theorem prob_acceptsBivariateMatrix_ge_one_fourth {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {f g : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = m) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg : g.natDegree = n) :
    (1 : ℚ) / 4 ≤
      (Nat.card {C : Matrix (Fin m) (Fin n) F // acceptsBivariateMatrix f g C = true} : ℚ) /
        (Nat.card (Matrix (Fin m) (Fin n) F) : ℚ) := by
  have hpos : (0 : ℚ) < (Nat.card (Matrix (Fin m) (Fin n) F) : ℚ) :=
    Nat.cast_pos.mpr Nat.card_pos
  rw [div_le_div_iff₀ (by decide : (0 : ℚ) < 4) hpos, one_mul, mul_comm _ 4]
  exact_mod_cast card_matrix_le_four_mul_acceptsBivariateMatrix hm hn hf_mon hf_irr hf_deg hg_mon
    hg_irr hg_deg

end AlgorithmTwo

end Papers.arxiv_2402_14613
