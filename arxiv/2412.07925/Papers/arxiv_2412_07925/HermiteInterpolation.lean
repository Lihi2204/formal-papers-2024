module

/- Source paper attribution (adapted work):
   Adapted from: Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms of
   exponential polynomials", arXiv:2412.07925 (v1, 2024-12-10), https://arxiv.org/abs/2412.07925.
   Copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical and Generalized Hermite-Type Interpolation

This module formalizes the classical Hermite interpolation polynomials and Peano kernel from
Section 1, together with the generalized Hermite-type interpolation framework, nonvanishing
Wronskian condition, standard bases, and polynomial examples from Section 3 of Ali and Páles,
"Hermite-type interpolation in terms of exponential polynomials" (`arXiv:2412.07925v1`).

## Main declarations

* Interpolational systems and order: `HermiteInterp.IsHermiteInterpSystem` (`_def`, `_iff`),
  `HermiteInterp.interpOrder` (`_def`, `le_interpOrder`, `le_interpOrder_of_lt`,
  `interpOrder_lt`), `HermiteInterp.hermiteIndexEquiv` (`_def`, `_symm_apply`).
* Classical Hermite basis polynomials and interpolants: `HermiteInterp.classicalHermiteAux`
  (`_def`, `_eval`, `_eval_ne_zero`, `eqOn_classicalHermiteAux_inv`),
  `HermiteInterp.classicalHermitePoly` (`_def`, `_eval_ne`, `natDegree_classicalHermitePoly_le`,
  `iteratedDeriv_classicalHermitePoly`), `HermiteInterp.classicalHermiteInterpolant` (`_def`,
  `natDegree_classicalHermiteInterpolant_le`, `iteratedDeriv_classicalHermiteInterpolant`,
  `_unique`, `existsUnique_classicalHermiteInterpolant`, `eq_sum_classicalHermitePoly`).
* Subinterval partition and Peano/Green kernel: `HermiteInterp.interpSubintervalIndex` (`_def`,
  `_le`, `lt_interpSubintervalIndex_iff`, `_le_iff`), `HermiteInterp.interpSubinterval` (`_def`,
  `mem_interpSubinterval_iff`, `existsUnique_mem_interpSubinterval`, `_subset`),
  `HermiteInterp.peanoHermiteKernel` (`_def`, `peanoHermiteKernel_eq_sum_indicator`).
* Generalized Hermite Wronskian, Lemmas 1 and 2, and standard bases:
  `HermiteInterp.hermiteWronskianMatrix` (`_def`, `_apply`), `HermiteInterp.hermiteWronskian`
  (`_def`, `det_equiv_eq_sign_mul_hermiteWronskian`, `hermiteWronskian_ne_zero_iff_of_equiv`),
  `HermiteInterp.IsStandardHermiteBase` (`_def`, `_iff`, `.linearIndependent`, `.span_eq`,
  `.eq_sum`), `HermiteInterp.lem_1`, `HermiteInterp.lem_2`,
  `HermiteInterp.classicalHermitePoly_isStandardHermiteBase`.
* Polynomial standard-base examples: `HermiteInterp.lagrangeHermiteBase` (`_def`, `_apply`),
  `HermiteInterp.exa_3`, `HermiteInterp.exa_3_linearIndependent`, `HermiteInterp.exa_3_span_eq`,
  `HermiteInterp.taylorHermiteBase` (`_def`, `_apply`), `HermiteInterp.exa_4`,
  `HermiteInterp.exa_4_linearIndependent`, `HermiteInterp.exa_4_span_eq`,
  `HermiteInterp.finrank_constCoeffSolSpaceOn_diffOrder`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2412.07925v1`):
  - Section 1 (`\cH_{\ell,n}(I)`, `\mathcal{O}(\mathbf{a}, \mathbf{n})`, `\eqref{EGHI0}`,
    `\eqref{EHab}`, subintervals $I_0,\dots,I_\ell$, Peano kernel $G(x,t)$, lines 111–176).
  - Section 3 (`\cH_{\ell,n}(I)`, `\mathcal{O}(\mathbf{a}, \mathbf{n})`, `\eqref{EGHI}`,
    `\Lem{1}` with `\eqref{ENDC}`/`\eqref{ESE}`, `\Lem{2}` with `\eqref{Echi}`/`\eqref{Eom}`,
    standard base, `\Exa{3}` with `\eqref{E3SB}`, `\Exa{4}` with `\eqref{E4SB}`, lines 312–446).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Nat Topology

namespace Papers.arxiv_2412_07925.HermiteInterp

/-! ### 1. Interpolational Systems and Order -/

section Systems

/-- An **interpolational system** `(a, m)` of `ℓ` strictly increasing nodes in `I ⊆ ℝ` with
positive multiplicities `m i ≥ 1` summing to dimension `n ≥ 1`. -/
def IsHermiteInterpSystem (I : Set ℝ) {ℓ : ℕ} (n : ℕ) (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) : Prop :=
  1 ≤ ℓ ∧ 1 ≤ n ∧ StrictMono a ∧ (∀ i, a i ∈ I) ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n

theorem isHermiteInterpSystem_def (I : Set ℝ) {ℓ : ℕ} (n : ℕ) (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) :
    IsHermiteInterpSystem I n a m =
      (1 ≤ ℓ ∧ 1 ≤ n ∧ StrictMono a ∧ (∀ i, a i ∈ I) ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n) := rfl

@[simp, grind =]
theorem isHermiteInterpSystem_iff (I : Set ℝ) {ℓ : ℕ} (n : ℕ) (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) :
    IsHermiteInterpSystem I n a m ↔
      1 ≤ ℓ ∧ 1 ≤ n ∧ StrictMono a ∧ (∀ i, a i ∈ I) ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = n := Iff.rfl

section SystemAccessors
variable {I : Set ℝ} {ℓ n : ℕ} {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ}

theorem IsHermiteInterpSystem.one_le_nodes (hs : IsHermiteInterpSystem I n a m) : 1 ≤ ℓ := hs.1
theorem IsHermiteInterpSystem.one_le_dim (hs : IsHermiteInterpSystem I n a m) : 1 ≤ n := hs.2.1
theorem IsHermiteInterpSystem.strictMono (hs : IsHermiteInterpSystem I n a m) : StrictMono a :=
  hs.2.2.1
theorem IsHermiteInterpSystem.injective (hs : IsHermiteInterpSystem I n a m) :
    Function.Injective a := hs.strictMono.injective
theorem IsHermiteInterpSystem.mem (hs : IsHermiteInterpSystem I n a m) (i : Fin ℓ) : a i ∈ I :=
  hs.2.2.2.1 i
theorem IsHermiteInterpSystem.one_le_mult (hs : IsHermiteInterpSystem I n a m) (i : Fin ℓ) :
    1 ≤ m i := hs.2.2.2.2.1 i
theorem IsHermiteInterpSystem.sum_eq (hs : IsHermiteInterpSystem I n a m) : ∑ i, m i = n :=
  hs.2.2.2.2.2

/-- Singleton characterization: a single node `a` of multiplicity `n` forms an interpolational
system in `I` iff `1 ≤ n` and `a ∈ I`. -/
theorem isHermiteInterpSystem_singleton_iff (I : Set ℝ) (n : ℕ) (a : ℝ) :
    IsHermiteInterpSystem (ℓ := 1) I n (fun _ ↦ a) (fun _ ↦ n) ↔
      1 ≤ n ∧ a ∈ I :=
  ⟨fun hs ↦ ⟨hs.one_le_dim, hs.mem 0⟩, fun ⟨hn, ha⟩ ↦
    ⟨le_rfl, hn, fun i j hij ↦ absurd hij (by omega), fun _ ↦ ha, fun _ ↦ hn, by simp⟩⟩
end SystemAccessors

/-- The **order** of an interpolational system with multiplicities `m : Fin ℓ → ℕ` (`1 ≤ ℓ`),
defined as `max (m 0, ..., m (ℓ - 1)) - 1`. -/
def interpOrder {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin ℓ → ℕ) : ℕ :=
  (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) m) - 1

theorem interpOrder_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin ℓ → ℕ) :
    interpOrder hℓ m = (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) m) - 1 := rfl

/-- Each multiplicity minus one is at most the interpolation order. -/
theorem le_interpOrder {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin ℓ → ℕ) (i : Fin ℓ) :
    m i - 1 ≤ interpOrder hℓ m := Nat.sub_le_sub_right (Finset.le_sup' m (Finset.mem_univ i)) 1

/-- Any derivative order `j < m i` is at most the interpolation order. -/
theorem le_interpOrder_of_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin ℓ → ℕ) {i : Fin ℓ} {j : ℕ}
    (hj : j < m i) : j ≤ interpOrder hℓ m := (Nat.le_sub_one_of_lt hj).trans (le_interpOrder hℓ m i)

/-- If at least one multiplicity is positive, `interpOrder hℓ m < ∑ i, m i`. -/
theorem interpOrder_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin ℓ → ℕ) (hpos : ∃ i, 1 ≤ m i) :
    interpOrder hℓ m < ∑ i, m i := by
  obtain ⟨i, hi⟩ := hpos
  have h1 : 1 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) m :=
    hi.trans (Finset.le_sup' m (Finset.mem_univ i))
  have h2 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) m ≤ ∑ k, m k :=
    Finset.sup'_le _ _ fun k _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  rw [interpOrder_def]; omega

/-- For an interpolational system of dimension `n`, `interpOrder hs.one_le_nodes m < n`. -/
theorem IsHermiteInterpSystem.interpOrder_lt {I : Set ℝ} {ℓ n : ℕ} {a : Fin ℓ → ℝ}
    {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m) : interpOrder hs.one_le_nodes m < n :=
  (HermiteInterp.interpOrder_lt hs.one_le_nodes m
    ⟨⟨0, hs.one_le_nodes⟩, hs.one_le_mult _⟩).trans_eq hs.sum_eq

/-- For an interpolational system, `j < m i` implies `j ≤ interpOrder hs.one_le_nodes m`. -/
theorem IsHermiteInterpSystem.le_interpOrder_of_lt {I : Set ℝ} {ℓ n : ℕ} {a : Fin ℓ → ℝ}
    {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m) {i : Fin ℓ} {j : ℕ} (hj : j < m i) :
    j ≤ interpOrder hs.one_le_nodes m := HermiteInterp.le_interpOrder_of_lt hs.one_le_nodes m hj

/-- Canonical lexicographic equivalence between `Fin n` and `(i : Fin ℓ) × Fin (m i)` when
`∑ i, m i = n`. -/
def hermiteIndexEquiv {ℓ n : ℕ} (m : Fin ℓ → ℕ) (hm : ∑ i, m i = n) :
    Fin n ≃ Σ i : Fin ℓ, Fin (m i) := (finSigmaFinEquiv.trans (finCongr hm)).symm

theorem hermiteIndexEquiv_def {ℓ n : ℕ} (m : Fin ℓ → ℕ) (hm : ∑ i, m i = n) :
    hermiteIndexEquiv m hm = (finSigmaFinEquiv.trans (finCongr hm)).symm := rfl

@[simp]
theorem hermiteIndexEquiv_symm_apply {ℓ n : ℕ} (m : Fin ℓ → ℕ) (hm : ∑ i, m i = n)
    (p : Σ i : Fin ℓ, Fin (m i)) :
    ((hermiteIndexEquiv m hm).symm p : ℕ) = (finSigmaFinEquiv p : ℕ) := by
  simp [hermiteIndexEquiv_def]

end Systems

/-! ### 2. Classical Hermite Basic Polynomials -/

section ClassicalHermite

private lemma iteratedDeriv_eval_poly (p : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ p.eval x) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show iteratedDeriv k (fun x ↦ p.eval x) = fun x ↦ (Polynomial.derivative^[k] p).eval x from
        funext ih, Polynomial.deriv]

private lemma contDiffAt_eval_poly (p : Polynomial ℝ) (n : ℕ) (t : ℝ) :
    ContDiffAt ℝ n (fun x : ℝ ↦ p.eval x) t := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial m a => simp only [Polynomial.eval_monomial]; fun_prop

private lemma iteratedDeriv_sub_const_pow (c : ℝ) (M r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ (x - c) ^ M) c = if r = M then (M ! : ℝ) else 0 := by
  rw [congrFun (iteratedDeriv_comp_sub_const r (fun x : ℝ ↦ x ^ M) c) c, sub_self,
    iteratedDeriv_fun_pow_zero]; split_ifs <;> simp

private lemma iteratedDeriv_sub_pow_mul_eval (c : ℝ) (M : ℕ) (S : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ (x - c) ^ M * S.eval x) c =
      if j < M then 0
      else (j.choose M : ℝ) * (M ! : ℝ) * iteratedDeriv (j - M) (fun x ↦ S.eval x) c := by
  have h1 : ContDiffAt ℝ j (fun x : ℝ ↦ (x - c) ^ M) c := by fun_prop
  change iteratedDeriv j ((fun x : ℝ ↦ (x - c) ^ M) * (fun x : ℝ ↦ S.eval x)) c = _
  rw [iteratedDeriv_mul h1 (contDiffAt_eval_poly S j c)]; simp_rw [iteratedDeriv_sub_const_pow]
  split_ifs with hjM
  · exact Finset.sum_eq_zero fun r hr ↦ by simp [show r ≠ M by rw [Finset.mem_range] at hr; omega]
  · rw [Finset.sum_eq_single_of_mem M (Finset.mem_range.mpr (by omega))] <;> simp +contextual

/-- The auxiliary nodal product `∏ i ≠ α, (X - a i) ^ m i`, equal to `ω(x) / (x - a α) ^ m α`
away from `a α` and smooth and nonzero at `a α` when the nodes are distinct. -/
noncomputable def classicalHermiteAux {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) :
    Polynomial ℝ :=
  ∏ i ∈ Finset.univ.erase α, (Polynomial.X - Polynomial.C (a i)) ^ m i

theorem classicalHermiteAux_def {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) :
    classicalHermiteAux a m α =
      ∏ i ∈ Finset.univ.erase α, (Polynomial.X - Polynomial.C (a i)) ^ m i := rfl

@[simp, grind =]
theorem classicalHermiteAux_eval {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) (x : ℝ) :
    (classicalHermiteAux a m α).eval x = ∏ i ∈ Finset.univ.erase α, (x - a i) ^ m i := by
  rw [classicalHermiteAux_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- When the nodes `a` are injective, `classicalHermiteAux a m α` is nonzero at `a α`. -/
theorem classicalHermiteAux_eval_ne_zero {ℓ : ℕ} {a : Fin ℓ → ℝ} (ha : Function.Injective a)
    (m : Fin ℓ → ℕ) (α : Fin ℓ) : (classicalHermiteAux a m α).eval (a α) ≠ 0 := by
  rw [classicalHermiteAux_eval, Finset.prod_ne_zero_iff]
  exact fun i hi ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (ha h).symm)

theorem natDegree_classicalHermiteAux {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) :
    (classicalHermiteAux a m α).natDegree = ∑ i ∈ Finset.univ.erase α, m i := by
  rw [classicalHermiteAux_def, Polynomial.natDegree_prod_of_monic]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.natDegree_pow]
  · exact fun i _ ↦ (Polynomial.monic_X_sub_C (a i)).pow (m i)

/-- Away from `a α`, the removable-singularity quotient `(t - a α) ^ m α / ∏ i, (t - a i) ^ m i`
coincides with `((classicalHermiteAux a m α).eval t)⁻¹`. -/
theorem eqOn_classicalHermiteAux_inv {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) :
    Set.EqOn (fun t ↦ (t - a α) ^ m α / ∏ i : Fin ℓ, (t - a i) ^ m i)
      (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) {t | t ≠ a α} := by
  intro t ht
  rw [Set.mem_ofPred_eq] at ht; dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (t - a i) ^ m i) (Finset.mem_univ α),
    ← classicalHermiteAux_eval]
  have hpow : (t - a α) ^ m α ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr ht)
  by_cases hQ : (classicalHermiteAux a m α).eval t = 0 <;> [simp [hQ]; field_simp]

/-- The **classical Hermite basic polynomial** `H_{α,β}` associated with nodes `a` and
multiplicities `m`. -/
noncomputable def classicalHermitePoly {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ)
    (β : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m α - β),
    Polynomial.C ((β ! * k ! : ℝ)⁻¹ *
      iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
      (Polynomial.X - Polynomial.C (a α)) ^ (β + k) * classicalHermiteAux a m α

theorem classicalHermitePoly_def {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ) (β : ℕ) :
    classicalHermitePoly a m α β =
      ∑ k ∈ Finset.range (m α - β),
        Polynomial.C ((β ! * k ! : ℝ)⁻¹ *
          iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
          (Polynomial.X - Polynomial.C (a α)) ^ (β + k) * classicalHermiteAux a m α := rfl

/-- Evaluation formula for `classicalHermitePoly a m α β` at `x ≠ a α` for `β < m α`, matching
the classical rational-product expression away from `a α`. -/
theorem classicalHermitePoly_eval_ne {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ)
    {β : ℕ} (hβ : β < m α) {x : ℝ} (hx : x ≠ a α) :
    (classicalHermitePoly a m α β).eval x =
      ∑ k ∈ Finset.range (m α - β),
        (∏ i : Fin ℓ, (x - a i) ^ m i) / ((β ! * k ! : ℝ) * (x - a α) ^ (m α - β - k)) *
          iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α) := by
  rw [classicalHermitePoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have hprod : ∏ i : Fin ℓ, (x - a i) ^ m i =
      (x - a α) ^ m α * (classicalHermiteAux a m α).eval x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (x - a i) ^ m i) (Finset.mem_univ α),
      classicalHermiteAux_eval]
  have hpow : (x - a α) ^ m α = (x - a α) ^ (m α - β - k) * (x - a α) ^ (β + k) := by
    rw [← pow_add, show (m α - β - k) + (β + k) = m α by omega]
  have hx0 : (x - a α) ^ (m α - β - k) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
  have hfac : (β ! * k ! : ℝ) ≠ 0 := by positivity
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X]; rw [hprod, hpow]; field_simp

/-- Degree upper bound `(classicalHermitePoly a m α β).natDegree ≤ n - 1` when `∑ i, m i = n`. -/
theorem natDegree_classicalHermitePoly_le {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (α : Fin ℓ) (β : ℕ) : (classicalHermitePoly a m α β).natDegree ≤ n - 1 := by
  rw [classicalHermitePoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have hdeg_c : (Polynomial.C ((β ! * k ! : ℝ)⁻¹ *
      iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
      (Polynomial.X - Polynomial.C (a α)) ^ (β + k)).natDegree ≤ β + k :=
    (Polynomial.natDegree_C_mul_le _ _).trans <| by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_erase : m α + ∑ i ∈ Finset.univ.erase α, m i = n := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ α), hm]
  refine (Polynomial.natDegree_mul_le).trans ?_; rw [natDegree_classicalHermiteAux]; omega

private lemma classicalHermitePoly_eq_factor {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (α : Fin ℓ)
    (β : ℕ) :
    classicalHermitePoly a m α β =
      Polynomial.C ((β ! : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (a α)) ^ β *
        ((∑ k ∈ Finset.range (m α - β),
          Polynomial.C ((k ! : ℝ)⁻¹ *
            iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
            (Polynomial.X - Polynomial.C (a α)) ^ k) * classicalHermiteAux a m α) := by
  simp only [classicalHermitePoly_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hC : Polynomial.C ((β ! * k ! : ℝ)⁻¹ *
        iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) =
      Polynomial.C (β ! : ℝ)⁻¹ * Polynomial.C ((k ! : ℝ)⁻¹ *
        iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  rw [hC, pow_add]; ring

private lemma iteratedDeriv_taylor_aux_mul_eq {ℓ : ℕ} {a : Fin ℓ → ℝ} (ha : Function.Injective a)
    (m : Fin ℓ → ℕ) (α : Fin ℓ) (K r : ℕ) (hr : r < K) :
    iteratedDeriv r
      (fun x ↦ ((∑ k ∈ Finset.range K,
        Polynomial.C ((k ! : ℝ)⁻¹ *
          iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
          (Polynomial.X - Polynomial.C (a α)) ^ k) *
        classicalHermiteAux a m α).eval x) (a α) = if r = 0 then 1 else 0 := by
  let Q := classicalHermiteAux a m α; let g : ℝ → ℝ := fun t ↦ (Q.eval t)⁻¹
  let T : Polynomial ℝ := ∑ k ∈ Finset.range K,
    Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDeriv k g (a α)) * (Polynomial.X - Polynomial.C (a α)) ^ k
  have hT_deriv : ∀ s < K, iteratedDeriv s (fun x ↦ T.eval x) (a α) = iteratedDeriv s g (a α) := by
    intro s hs
    rw [show (fun x ↦ T.eval x) = ∑ k ∈ Finset.range K, fun x : ℝ ↦
        ((k ! : ℝ)⁻¹ * iteratedDeriv k g (a α)) * (x - a α) ^ k from by
      ext x; simp [T, Polynomial.eval_finsetSum], iteratedDeriv_sum _]
    · simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_const_pow]
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr hs)]
      · have hs0 : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        simp only [↓reduceIte]; field_simp
      · intro k _ hk; simp [Ne.symm hk]
    · exact fun k _ ↦ contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow k)
  have hQ_ne : Q.eval (a α) ≠ 0 := classicalHermiteAux_eval_ne_zero ha m α
  have hQ_cd : ∀ s : ℕ, ContDiffAt ℝ s (fun x : ℝ ↦ Q.eval x) (a α) :=
    fun s ↦ contDiffAt_eval_poly Q s (a α)
  have hprod_ev : (fun x ↦ g x * Q.eval x) =ᶠ[𝓝 (a α)] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(hQ_cd 0).continuousAt.eventually_ne hQ_ne] with x hx; exact inv_mul_cancel₀ hx
  rw [show (fun x ↦ (T * Q).eval x) = (fun x ↦ T.eval x) * (fun x ↦ Q.eval x) from by
    ext x; simp, iteratedDeriv_mul (contDiffAt_eval_poly T r (a α)) (hQ_cd r)]
  have hsum_eq :
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * iteratedDeriv s (fun x ↦ T.eval x) (a α) *
          iteratedDeriv (r - s) (fun x ↦ Q.eval x) (a α) =
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * iteratedDeriv s g (a α) *
          iteratedDeriv (r - s) (fun x ↦ Q.eval x) (a α) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hT_deriv s (by rw [Finset.mem_range] at hs; omega)]
  have hmul : iteratedDeriv r (fun x ↦ g x * Q.eval x) (a α) =
      ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * iteratedDeriv s g (a α) *
        iteratedDeriv (r - s) (fun x ↦ Q.eval x) (a α) :=
    iteratedDeriv_mul ((hQ_cd r).inv hQ_ne) (hQ_cd r)
  rw [hsum_eq, ← hmul, hprod_ev.iteratedDeriv_eq r, iteratedDeriv_const]

/-- **Kronecker delta property** for `classicalHermitePoly`: when `a` is injective and `β < m α`,
the `j`-th derivative of `H_{α,β}` at `a i` (for `j < m i`) equals `1` if `i = α ∧ j = β` and
`0` otherwise. -/
theorem iteratedDeriv_classicalHermitePoly {ℓ : ℕ} {a : Fin ℓ → ℝ} (ha : Function.Injective a)
    (m : Fin ℓ → ℕ) {α : Fin ℓ} {β : ℕ} (hβ : β < m α) (i : Fin ℓ) {j : ℕ} (hj : j < m i) :
    iteratedDeriv j (fun x ↦ (classicalHermitePoly a m α β).eval x) (a i) =
      if i = α ∧ j = β then 1 else 0 := by
  by_cases hi : i = α
  · subst hi; simp only [true_and]; rw [classicalHermitePoly_eq_factor]
    let S := (∑ k ∈ Finset.range (m i - β), Polynomial.C ((k ! : ℝ)⁻¹ *
        iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m i).eval t)⁻¹) (a i)) *
        (Polynomial.X - Polynomial.C (a i)) ^ k) * classicalHermiteAux a m i
    have hfun : (fun x ↦ (Polynomial.C ((β ! : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (a i)) ^ β *
        S).eval x) = fun x ↦ (β ! : ℝ)⁻¹ * ((x - a i) ^ β * S.eval x) := by
      ext x; simp [mul_assoc]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_mul_eval]
    by_cases hjβ : j < β
    · simp [hjβ, hjβ.ne]
    · simp only [hjβ, ↓reduceIte]
      rw [iteratedDeriv_taylor_aux_mul_eq ha m i (m i - β) (j - β) (by omega)]
      by_cases hjb : j = β
      · subst hjb; have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        simp only [tsub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]; field_simp
      · simp [hjb, show j - β ≠ 0 by omega]
  · simp only [hi, false_and, ↓reduceIte]
    let Q₀ := ∏ r ∈ (Finset.univ.erase α).erase i, (Polynomial.X - Polynomial.C (a r)) ^ m r
    have hQ : classicalHermiteAux a m α = (Polynomial.X - Polynomial.C (a i)) ^ m i * Q₀ := by
      rw [classicalHermiteAux_def, ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    let R := ∑ k ∈ Finset.range (m α - β), Polynomial.C ((β ! * k ! : ℝ)⁻¹ *
        iteratedDeriv k (fun t ↦ ((classicalHermiteAux a m α).eval t)⁻¹) (a α)) *
        (Polynomial.X - Polynomial.C (a α)) ^ (β + k)
    have hpoly : classicalHermitePoly a m α β = (Polynomial.X - Polynomial.C (a i)) ^ m i *
        (R * Q₀) := by rw [classicalHermitePoly_def, ← Finset.sum_mul]; nth_rw 2 [hQ]; ring
    have hfun : (fun x ↦ (classicalHermitePoly a m α β).eval x) =
        fun x ↦ (x - a i) ^ m i * (R * Q₀).eval x := by ext x; rw [hpoly]; simp
    rw [hfun, iteratedDeriv_sub_pow_mul_eval]; simp [hj]

/-- The **classical Hermite interpolating polynomial** of a function `f : ℝ → ℝ` for nodes `a` and
multiplicities `m`. -/
noncomputable def classicalHermiteInterpolant {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (f : ℝ → ℝ) : Polynomial ℝ :=
  ∑ α : Fin ℓ, ∑ β : Fin (m α),
    Polynomial.C (iteratedDeriv β.1 f (a α)) * classicalHermitePoly a m α β.1

theorem classicalHermiteInterpolant_def {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (f : ℝ → ℝ) :
    classicalHermiteInterpolant a m f = ∑ α : Fin ℓ, ∑ β : Fin (m α),
      Polynomial.C (iteratedDeriv β.1 f (a α)) * classicalHermitePoly a m α β.1 := rfl

/-- Degree bound `(classicalHermiteInterpolant a m f).natDegree ≤ n - 1` when `∑ i, m i = n`. -/
theorem natDegree_classicalHermiteInterpolant_le {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (f : ℝ → ℝ) : (classicalHermiteInterpolant a m f).natDegree ≤ n - 1 := by
  rw [classicalHermiteInterpolant_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α _ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_classicalHermitePoly_le a m hm α β.1)

/-- The classical Hermite interpolant matches all derivatives `f^{(j)}(a_i)` for `j < m i`
whenever the nodes `a` are injective. -/
theorem iteratedDeriv_classicalHermiteInterpolant {ℓ : ℕ} {a : Fin ℓ → ℝ}
    (ha : Function.Injective a) (m : Fin ℓ → ℕ) (f : ℝ → ℝ) (i : Fin ℓ) (j : Fin (m i)) :
    iteratedDeriv j.1 (fun x ↦ (classicalHermiteInterpolant a m f).eval x) (a i) =
      iteratedDeriv j.1 f (a i) := by
  have hfun : (fun x ↦ (classicalHermiteInterpolant a m f).eval x) =
      ∑ p : Σ α : Fin ℓ, Fin (m α),
        fun x ↦ iteratedDeriv p.2.1 f (a p.1) * (classicalHermitePoly a m p.1 p.2.1).eval x := by
    ext x; simp_rw [classicalHermiteInterpolant_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_apply]; exact (Fintype.sum_sigma' _).symm
  rw [hfun, iteratedDeriv_sum fun p _ ↦ contDiffAt_const.mul (contDiffAt_eval_poly _ _ _)]
  simp_rw [iteratedDeriv_const_mul_field]
  rw [Finset.sum_eq_single_of_mem ⟨i, j⟩ (Finset.mem_univ _)]
  · simp [iteratedDeriv_classicalHermitePoly ha m j.isLt i j.isLt]
  · intro p _ hp; rw [iteratedDeriv_classicalHermitePoly ha m p.2.isLt i j.isLt]
    have hne : ¬ (i = p.1 ∧ j.1 = p.2.1) := by
      rintro ⟨rfl, hjval⟩; exact hp (Sigma.ext rfl (heq_of_eq (Fin.ext hjval.symm)))
    simp [hne]

private lemma poly_eq_zero_of_iteratedDeriv_eq_zero {ℓ n : ℕ} (hn : 1 ≤ n)
    {a : Fin ℓ → ℝ} (ha : Function.Injective a) {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n)
    {D : Polynomial ℝ} (hdeg : D.natDegree ≤ n - 1)
    (hderiv : ∀ i : Fin ℓ, ∀ j : Fin (m i), iteratedDeriv j.1 (fun x ↦ D.eval x) (a i) = 0) :
    D = 0 := by
  by_contra hD
  have hdvd : ∀ i : Fin ℓ, (Polynomial.X - Polynomial.C (a i)) ^ m i ∣ D := fun i ↦ by
    have hcoeff : ∀ j < m i, (Polynomial.taylor (a i) D).coeff j = 0 := fun j hj ↦ by
      rw [Polynomial.taylor_coeff]
      have hsmul : (j ! • Polynomial.hasseDeriv j D).eval (a i) =
          (Polynomial.derivative^[j] D).eval (a i) := by
        rw [← Polynomial.factorial_smul_hasseDeriv]; rfl
      rw [Polynomial.eval_smul, nsmul_eq_mul, ← iteratedDeriv_eval_poly, hderiv i ⟨j, hj⟩] at hsmul
      exact (mul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    rw [← Polynomial.sum_taylor_eq D (a i), Polynomial.sum]
    refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
    by_contra hlt; exact Polynomial.mem_support_iff.mp hj (hcoeff j (not_le.mp hlt))
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin ℓ))
      fun i k ↦ IsCoprime ((Polynomial.X - Polynomial.C (a i)) ^ m i)
        ((Polynomial.X - Polynomial.C (a k)) ^ m k) := fun i _ k _ hik ↦ by
    have hne : a i - a k ≠ 0 := sub_ne_zero.mpr fun h ↦ hik (ha h)
    refine IsCoprime.pow ⟨-Polynomial.C (a i - a k)⁻¹, Polynomial.C (a i - a k)⁻¹, ?_⟩
    calc -Polynomial.C (a i - a k)⁻¹ * (Polynomial.X - Polynomial.C (a i)) +
          Polynomial.C (a i - a k)⁻¹ * (Polynomial.X - Polynomial.C (a k))
        = Polynomial.C (a i - a k)⁻¹ * (Polynomial.C (a i) - Polynomial.C (a k)) := by ring
      _ = 1 := by rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]
  have hprod_dvd : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (a i)) ^ m i) ∣ D :=
    Finset.prod_dvd_of_coprime hcop fun i _ ↦ hdvd i
  have hdeg_prod : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (a i)) ^ m i).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (a i)).pow _]
    simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hm
  have hle : n ≤ D.natDegree := hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hprod_dvd hD; omega

/-- **Uniqueness of classical Hermite interpolation**: any real polynomial of degree at most `n - 1`
matching `f^{(j)}(a_i)` for all `i : Fin ℓ` and `j < m i` equals
`classicalHermiteInterpolant a m f`. -/
theorem classicalHermiteInterpolant_unique {ℓ n : ℕ} (hn : 1 ≤ n) {a : Fin ℓ → ℝ}
    (ha : Function.Injective a) {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n) (f : ℝ → ℝ)
    {P : Polynomial ℝ} (hdeg : P.natDegree ≤ n - 1)
    (hderiv : ∀ i : Fin ℓ, ∀ j : Fin (m i),
      iteratedDeriv j.1 (fun x ↦ P.eval x) (a i) = iteratedDeriv j.1 f (a i)) :
    P = classicalHermiteInterpolant a m f := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_iteratedDeriv_eq_zero hn ha hm ((Polynomial.natDegree_sub_le _ _).trans
    (max_le hdeg (natDegree_classicalHermiteInterpolant_le a m hm f))) fun i j ↦ ?_
  have hfn : (fun x ↦ (P - classicalHermiteInterpolant a m f).eval x) =
      (fun x ↦ P.eval x) - (fun x ↦ (classicalHermiteInterpolant a m f).eval x) := by ext x; simp
  rw [hfn, iteratedDeriv_sub (contDiffAt_eval_poly P _ _) (contDiffAt_eval_poly _ _ _),
    hderiv i j, iteratedDeriv_classicalHermiteInterpolant ha m f i j, sub_self]

/-- **Existence and uniqueness** of the classical Hermite interpolating polynomial of degree at
most `n - 1`. -/
theorem existsUnique_classicalHermiteInterpolant {ℓ n : ℕ} (hn : 1 ≤ n) {a : Fin ℓ → ℝ}
    (ha : Function.Injective a) {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n) (f : ℝ → ℝ) :
    ∃! P : Polynomial ℝ, P.natDegree ≤ n - 1 ∧ ∀ i : Fin ℓ, ∀ j : Fin (m i),
      iteratedDeriv j.1 (fun x ↦ P.eval x) (a i) = iteratedDeriv j.1 f (a i) :=
  ⟨classicalHermiteInterpolant a m f, ⟨natDegree_classicalHermiteInterpolant_le a m hm f,
    iteratedDeriv_classicalHermiteInterpolant ha m f⟩,
    fun _ ⟨hdeg, hderiv⟩ ↦ classicalHermiteInterpolant_unique hn ha hm f hdeg hderiv⟩

/-- **Reproduction identity**: any polynomial `P : Polynomial ℝ` with `P.natDegree ≤ n - 1` is
recovered identically by its classical Hermite interpolant. -/
theorem eq_sum_classicalHermitePoly {ℓ n : ℕ} (hn : 1 ≤ n) {a : Fin ℓ → ℝ}
    (ha : Function.Injective a) {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ n - 1) :
    P = ∑ α : Fin ℓ, ∑ β : Fin (m α),
      Polynomial.C (iteratedDeriv β.1 (fun x ↦ P.eval x) (a α)) *
        classicalHermitePoly a m α β.1 :=
  classicalHermiteInterpolant_unique hn ha hm (fun x ↦ P.eval x) hdeg (fun _ _ ↦ rfl)

end ClassicalHermite

/-! ### 3. Subinterval Partition and Peano / Green Kernel -/

section PeanoKernel

/-- The subinterval index `r(t) ∈ {0, ..., ℓ}` of a point `t : ℝ` relative to nodes
`a : Fin ℓ → ℝ`, defined as the number of nodes strictly below `t`. -/
noncomputable def interpSubintervalIndex {ℓ : ℕ} (a : Fin ℓ → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ ↦ a i < t).card

theorem interpSubintervalIndex_def {ℓ : ℕ} (a : Fin ℓ → ℝ) (t : ℝ) :
    interpSubintervalIndex a t = (Finset.univ.filter fun i : Fin ℓ ↦ a i < t).card := rfl

theorem interpSubintervalIndex_le {ℓ : ℕ} (a : Fin ℓ → ℝ) (t : ℝ) :
    interpSubintervalIndex a t ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin ℓ)

/-- When `a` is strictly increasing, `(i : ℕ) < interpSubintervalIndex a t ↔ a i < t`. -/
theorem lt_interpSubintervalIndex_iff {ℓ : ℕ} {a : Fin ℓ → ℝ} (ha : StrictMono a)
    (i : Fin ℓ) (t : ℝ) : (i : ℕ) < interpSubintervalIndex a t ↔ a i < t := by
  rw [interpSubintervalIndex_def]; constructor
  · intro hi; by_contra hle
    have hsub : Finset.univ.filter (fun k : Fin ℓ ↦ a k < t) ⊆ Finset.Iio i := fun k hk ↦
      Finset.mem_Iio.mpr (ha.lt_iff_lt.mp ((Finset.mem_filter.mp hk).2.trans_le (not_lt.mp hle)))
    have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin ℓ ↦ a k < t) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (ha.monotone (Finset.mem_Iic.mp hk)).trans_lt hi⟩
    have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega

/-- When `a` is strictly increasing, `interpSubintervalIndex a t ≤ (i : ℕ) ↔ t ≤ a i`. -/
theorem interpSubintervalIndex_le_iff {ℓ : ℕ} {a : Fin ℓ → ℝ} (ha : StrictMono a)
    (i : Fin ℓ) (t : ℝ) : interpSubintervalIndex a t ≤ (i : ℕ) ↔ t ≤ a i := by
  rw [← not_lt, lt_interpSubintervalIndex_iff ha, not_lt]

/-- The subintervals `I_0 = (-∞, a_0] ∩ I`, `I_r = (a_{r-1}, a_r]` (`1 ≤ r < ℓ`), and
`I_ℓ = (a_{ℓ-1}, ∞) ∩ I` partitioning `I`. -/
noncomputable def interpSubinterval (I : Set ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ℝ) (r : ℕ) :
    Set ℝ :=
  if r = 0 then Set.Iic (a ⟨0, hℓ⟩) ∩ I
  else if hr : r < ℓ then Set.Ioc (a ⟨r - 1, by omega⟩) (a ⟨r, hr⟩)
  else if r = ℓ then Set.Ioi (a ⟨ℓ - 1, by omega⟩) ∩ I else ∅

theorem interpSubinterval_def (I : Set ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ℝ) (r : ℕ) :
    interpSubinterval I hℓ a r = if r = 0 then Set.Iic (a ⟨0, hℓ⟩) ∩ I
      else if hr : r < ℓ then Set.Ioc (a ⟨r - 1, by omega⟩) (a ⟨r, hr⟩)
      else if r = ℓ then Set.Ioi (a ⟨ℓ - 1, by omega⟩) ∩ I else ∅ := rfl

/-- For `t ∈ I` and `r ≤ ℓ`, `t ∈ interpSubinterval I hℓ a r ↔ r = interpSubintervalIndex a t`. -/
theorem mem_interpSubinterval_iff {I : Set ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : Fin ℓ → ℝ}
    (ha : StrictMono a) {t : ℝ} (ht : t ∈ I) {r : ℕ} (hr : r ≤ ℓ) :
    t ∈ interpSubinterval I hℓ a r ↔ r = interpSubintervalIndex a t := by
  rw [interpSubinterval_def]
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_Iic, ht, and_true]
    rw [← interpSubintervalIndex_le_iff ha ⟨0, hℓ⟩ t]; simp only [Nat.le_zero, eq_comm]
  · simp only [hr0, ↓reduceIte]
    by_cases hrl : r < ℓ
    · simp only [hrl, ↓reduceDIte, Set.mem_Ioc]
      have h1 := lt_interpSubintervalIndex_iff ha ⟨r - 1, by omega⟩ t
      have h2 := interpSubintervalIndex_le_iff ha ⟨r, hrl⟩ t; dsimp at h1 h2; rw [← h1, ← h2]; omega
    · rw [show r = ℓ by omega]
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ioi, ht, and_true]
      have h1 := lt_interpSubintervalIndex_iff ha ⟨ℓ - 1, by omega⟩ t
      dsimp at h1; have hle := interpSubintervalIndex_le a t; rw [← h1]; omega

/-- Every `t ∈ I` belongs to a unique subinterval `interpSubinterval I hℓ a r.1`. -/
theorem existsUnique_mem_interpSubinterval {I : Set ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : Fin ℓ → ℝ}
    (ha : StrictMono a) {t : ℝ} (ht : t ∈ I) :
    ∃! r : Fin (ℓ + 1), t ∈ interpSubinterval I hℓ a r.1 :=
  ⟨⟨interpSubintervalIndex a t, Nat.lt_succ_of_le (interpSubintervalIndex_le a t)⟩,
    (mem_interpSubinterval_iff hℓ ha ht (interpSubintervalIndex_le a t)).mpr rfl,
    fun r hr ↦ Fin.ext ((mem_interpSubinterval_iff hℓ ha ht (Nat.lt_succ_iff.mp r.isLt)).mp hr)⟩

/-- If `I` is order-connected and contains all nodes `a i`, `interpSubinterval I hℓ a r ⊆ I`. -/
theorem interpSubinterval_subset {I : Set ℝ} (hIc : I.OrdConnected) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → ℝ} (ha : ∀ i, a i ∈ I) (r : ℕ) : interpSubinterval I hℓ a r ⊆ I := by
  rw [interpSubinterval_def]
  split_ifs
  · exact Set.inter_subset_right
  · exact Set.Ioc_subset_Icc_self.trans (hIc.out (ha _) (ha _))
  · exact Set.inter_subset_right
  · exact Set.empty_subset I

/-- The **Peano / Green kernel** `G(x, t)` for classical Hermite interpolation of dimension `n`
relative to nodes `a` and multiplicities `m`. -/
noncomputable def peanoHermiteKernel {ℓ : ℕ} (n : ℕ) (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (x t : ℝ) : ℝ :=
  if t ≤ x then
    ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ (i : ℕ) < interpSubintervalIndex a t),
      ∑ j : Fin (m i), ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
        (classicalHermitePoly a m i j.1).eval x
  else
    - ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ interpSubintervalIndex a t ≤ (i : ℕ)),
      ∑ j : Fin (m i), ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
        (classicalHermitePoly a m i j.1).eval x

theorem peanoHermiteKernel_def {ℓ : ℕ} (n : ℕ) (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ) (x t : ℝ) :
    peanoHermiteKernel n a m x t =
      if t ≤ x then
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ (i : ℕ) < interpSubintervalIndex a t),
          ∑ j : Fin (m i), ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
            (classicalHermitePoly a m i j.1).eval x
      else
        - ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ interpSubintervalIndex a t ≤ (i : ℕ)),
          ∑ j : Fin (m i), ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
            (classicalHermitePoly a m i j.1).eval x := rfl

/-- Indicator-sum decomposition of the Peano/Green kernel `peanoHermiteKernel`: for strictly
increasing nodes `a`, `G(x, t)` equals the sum over `(i, j)` of the signed interval-indicator
contributions linking the classical integral remainder to the endpoint integral form. -/
theorem peanoHermiteKernel_eq_sum_indicator {ℓ : ℕ} (n : ℕ) {a : Fin ℓ → ℝ} (ha : StrictMono a)
    (m : Fin ℓ → ℕ) (x t : ℝ) :
    peanoHermiteKernel n a m x t =
      ∑ i : Fin ℓ, ∑ j : Fin (m i),
        ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
          (classicalHermitePoly a m i j.1).eval x *
          (Set.indicator (Set.Ioc (a i) x) (fun _ ↦ (1 : ℝ)) t -
            Set.indicator (Set.Ioc x (a i)) (fun _ ↦ (1 : ℝ)) t) := by
  let K : Fin ℓ → ℝ := fun i ↦ ∑ j : Fin (m i),
    ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) * (classicalHermitePoly a m i j.1).eval x
  have hsum_K : ∀ i : Fin ℓ, (∑ j : Fin (m i), ((a i - t) ^ (n - j.1 - 1) / ((n - j.1 - 1)! : ℝ)) *
        (classicalHermitePoly a m i j.1).eval x * (Set.indicator (Set.Ioc (a i) x) (fun _ ↦ (1 : ℝ))
          t - Set.indicator (Set.Ioc x (a i)) (fun _ ↦ (1 : ℝ)) t)) =
      K i * (Set.indicator (Set.Ioc (a i) x) (fun _ ↦ (1 : ℝ)) t -
        Set.indicator (Set.Ioc x (a i)) (fun _ ↦ (1 : ℝ)) t) := fun i ↦ (Finset.sum_mul _ _ _).symm
  simp_rw [hsum_K]; rw [peanoHermiteKernel_def]
  by_cases htx : t ≤ x
  · simp only [htx, ↓reduceIte]
    have hterm : ∀ i : Fin ℓ, K i * (Set.indicator (Set.Ioc (a i) x) (fun _ ↦ (1 : ℝ)) t -
          Set.indicator (Set.Ioc x (a i)) (fun _ ↦ (1 : ℝ)) t) =
        if (i : ℕ) < interpSubintervalIndex a t then K i else 0 := fun i ↦ by
      rw [Set.indicator_of_notMem (Set.notMem_Ioc_of_le htx), sub_zero]
      simp only [lt_interpSubintervalIndex_iff ha]
      by_cases hai : a i < t
      · have hmem : t ∈ Set.Ioc (a i) x := ⟨hai, htx⟩; simp [hai, hmem]
      · simp [hai]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
  · simp only [htx, ↓reduceIte]; have hxt : x < t := lt_of_not_ge htx
    have hterm : ∀ i : Fin ℓ, K i * (Set.indicator (Set.Ioc (a i) x) (fun _ ↦ (1 : ℝ)) t -
          Set.indicator (Set.Ioc x (a i)) (fun _ ↦ (1 : ℝ)) t) =
        if interpSubintervalIndex a t ≤ (i : ℕ) then -K i else 0 := fun i ↦ by
      rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ioc (a i) x) ↦ not_le_of_gt hxt h.2), zero_sub]
      simp only [interpSubintervalIndex_le_iff ha]
      by_cases hta : t ≤ a i
      · have hmem : t ∈ Set.Ioc x (a i) := ⟨hxt, hta⟩; simp [hta, hmem]
      · simp [hta]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]; rfl

end PeanoKernel

/-! ### 4. Generalized Hermite Interpolation, Wronskian, and Standard Base -/

section GeneralizedHermite

/-- The **generalized Hermite Wronskian matrix** `W_a^m(u_0, ..., u_{n-1})` whose `(α, β)` entry
is the derivative of `u α` of order `(hermiteIndexEquiv m hm β).2` at
`a (hermiteIndexEquiv m hm β).1`. -/
noncomputable def hermiteWronskianMatrix (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun α β ↦
    ODE.iteratedDerivOn I (hermiteIndexEquiv m hm β).2.1 (u α) (a (hermiteIndexEquiv m hm β).1)

theorem hermiteWronskianMatrix_def (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ)) :
    hermiteWronskianMatrix I a m hm u = Matrix.of fun α β ↦
      ODE.iteratedDerivOn I (hermiteIndexEquiv m hm β).2.1 (u α)
        (a (hermiteIndexEquiv m hm β).1) := rfl

@[simp, grind =]
theorem hermiteWronskianMatrix_apply (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ)) (α β : Fin n) :
    hermiteWronskianMatrix I a m hm u α β =
      ODE.iteratedDerivOn I (hermiteIndexEquiv m hm β).2.1 (u α)
        (a (hermiteIndexEquiv m hm β).1) := rfl

/-- The **generalized Hermite Wronskian determinant** `det (hermiteWronskianMatrix I a m hm u)`. -/
noncomputable def hermiteWronskian (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ)) : ℂ := (hermiteWronskianMatrix I a m hm u).det

theorem hermiteWronskian_def (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ)) :
    hermiteWronskian I a m hm u = (hermiteWronskianMatrix I a m hm u).det := rfl

/-- Reindexing the column order of the Hermite Wronskian matrix by any equivalence
`e : Fin n ≃ Σ i : Fin ℓ, Fin (m i)` multiplies its determinant by a sign `±1`. -/
theorem det_equiv_eq_sign_mul_hermiteWronskian (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ)
    (m : Fin ℓ → ℕ) (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ))
    (e : Fin n ≃ Σ i : Fin ℓ, Fin (m i)) :
    (Matrix.of fun α β ↦ ODE.iteratedDerivOn I (e β).2.1 (u α) (a (e β).1)).det =
      (Equiv.Perm.sign (e.trans (hermiteIndexEquiv m hm).symm) : ℂ) *
        hermiteWronskian I a m hm u := by
  let σ : Equiv.Perm (Fin n) := e.trans (hermiteIndexEquiv m hm).symm
  have hmat : (Matrix.of fun α β ↦ ODE.iteratedDerivOn I (e β).2.1 (u α) (a (e β).1)) =
      (hermiteWronskianMatrix I a m hm u).submatrix id σ := by
    ext α β; rw [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hermiteWronskianMatrix_apply]
    dsimp [σ]; rw [Equiv.apply_symm_apply]
  rw [hmat, Matrix.det_permute', hermiteWronskian_def]

/-- Nonvanishing of the generalized Hermite Wronskian is invariant under any choice of column
enumeration `e : Fin n ≃ Σ i : Fin ℓ, Fin (m i)`. -/
theorem hermiteWronskian_ne_zero_iff_of_equiv (I : Set ℝ) {ℓ n : ℕ} (a : Fin ℓ → ℝ)
    (m : Fin ℓ → ℕ) (hm : ∑ i, m i = n) (u : Fin n → (I → ℂ))
    (e : Fin n ≃ Σ i : Fin ℓ, Fin (m i)) :
    (Matrix.of fun α β ↦ ODE.iteratedDerivOn I (e β).2.1 (u α) (a (e β).1)).det ≠ 0 ↔
      hermiteWronskian I a m hm u ≠ 0 := by
  rw [det_equiv_eq_sign_mul_hermiteWronskian I a m hm u e, mul_ne_zero_iff]
  have hsign : (Equiv.Perm.sign (e.trans (hermiteIndexEquiv m hm).symm) : ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign (e.trans (hermiteIndexEquiv m hm).symm)).ne_zero
  simp [hsign]

private lemma existsUnique_vec_hermiteWronskian {I : Set ℝ} {ℓ n : ℕ} {a : Fin ℓ → ℝ}
    {m : Fin ℓ → ℕ} {hm : ∑ i, m i = n} {u : Fin n → (I → ℂ)}
    (hW : hermiteWronskian I a m hm u ≠ 0) (b : (i : Fin ℓ) → Fin (m i) → ℂ) :
    ∃! μ : Fin n → ℂ, ∀ i : Fin ℓ, ∀ j : Fin (m i),
      b i j = ∑ α : Fin n, μ α * ODE.iteratedDerivOn I j.1 (u α) (a i) := by
  let M := hermiteWronskianMatrix I a m hm u
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hW)
  let e := hermiteIndexEquiv m hm
  let b'' : (Σ i : Fin ℓ, Fin (m i)) → ℂ := fun p ↦ b p.1 p.2
  let b' : Fin n → ℂ := b'' ∘ e
  have hequiv : ∀ μ : Fin n → ℂ, (∀ i : Fin ℓ, ∀ j : Fin (m i),
      b i j = ∑ α : Fin n, μ α * ODE.iteratedDerivOn I j.1 (u α) (a i)) ↔ M.vecMul μ = b' := by
    refine fun μ ↦ ⟨fun h ↦ funext fun β ↦ (h (e β).1 (e β).2).symm, fun h i j ↦ ?_⟩
    have hβ := congrFun h (e.symm ⟨i, j⟩); rw [Matrix.vecMul, dotProduct] at hβ
    have h1 : b' (e.symm ⟨i, j⟩) = b i j := by
      dsimp only [b', Function.comp_apply]; rw [e.apply_symm_apply]
    have h2 : ∀ α, M α (e.symm ⟨i, j⟩) = ODE.iteratedDerivOn I j.1 (u α) (a i) := fun α ↦ by
      let col : (Σ i : Fin ℓ, Fin (m i)) → ℂ := fun p ↦ ODE.iteratedDerivOn I p.2.1 (u α) (a p.1)
      change col (e (e.symm ⟨i, j⟩)) = col ⟨i, j⟩; rw [e.apply_symm_apply]
    simp_rw [h1, h2] at hβ; exact hβ.symm
  obtain ⟨μ, hμ⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hunit b'
  exact ⟨μ, (hequiv μ).mpr hμ, fun ν hν ↦
    Matrix.vecMul_injective_iff_isUnit.mpr hunit (((hequiv ν).mp hν).trans hμ.symm)⟩

private lemma iteratedDerivOn_sum_smul {I : Set ℝ} (hI : IsOpen I) {N : ℕ} {Ω : Submodule ℂ (I → ℂ)}
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I) {ι : Type*} (s : Finset ι) (μ : ι → ℂ)
    (v : ι → (I → ℂ)) (hv : ∀ α ∈ s, v α ∈ Ω) {t : ℝ} (ht : t ∈ I) {j : ℕ} (hj : j ≤ N) :
    ODE.iteratedDerivOn I j (∑ α ∈ s, μ α • v α) t =
      ∑ α ∈ s, μ α * ODE.iteratedDerivOn I j (v α) t := by
  have hcd : ∀ α ∈ s, ContDiffAt ℝ j (ODE.extZero I (μ α • v α)) t := fun α hα ↦ by
    rw [ODE.extZero_smul]
    exact (ODE.contDiffAt_extZero_of_mem_contDiffOnSpace hI (hΩ (hv α hα)) ht hj).const_smul (μ α)
  rw [ODE.iteratedDerivOn_sum I j s hcd]
  exact Finset.sum_congr rfl fun α _ ↦ ODE.iteratedDerivOn_smul I j (μ α) (v α) t

/-- **Lemma 1** of generalized Hermite-type interpolation: under `W_a^m(u) ≠ 0`, for any
spanning family `u` of `Ω` and any `f : ℝ → ℂ`, the linear interpolation system has a unique
solution `μ : Fin n → ℂ`, `∑ α, μ α • u α ∈ Ω` satisfies the interpolation conditions, and
`I.domRestrict f = ∑ α, μ α • u α` whenever `I.domRestrict f ∈ Ω`. -/
theorem lem_1 {I : Set ℝ} (hI : IsOpen I) {ℓ n : ℕ} {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ}
    (hs : IsHermiteInterpSystem I n a m) {Ω : Submodule ℂ (I → ℂ)}
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ (interpOrder hs.one_le_nodes m) I)
    {u : Fin n → (I → ℂ)} (hu_mem : ∀ α, u α ∈ Ω)
    (hu_span : Submodule.span ℂ (Set.range u) = Ω)
    (hW : hermiteWronskian I a m hs.sum_eq u ≠ 0) (f : ℝ → ℂ) :
    (∃! μ : Fin n → ℂ, ∀ i : Fin ℓ, ∀ j : Fin (m i),
      iteratedDeriv j.1 f (a i) = ∑ α : Fin n, μ α * ODE.iteratedDerivOn I j.1 (u α) (a i)) ∧
    (∀ μ : Fin n → ℂ,
      (∀ i : Fin ℓ, ∀ j : Fin (m i),
        iteratedDeriv j.1 f (a i) = ∑ α : Fin n, μ α * ODE.iteratedDerivOn I j.1 (u α) (a i)) →
      ∑ α : Fin n, μ α • u α ∈ Ω ∧ (∀ i : Fin ℓ, ∀ j : Fin (m i),
        iteratedDeriv j.1 f (a i) = ODE.iteratedDerivOn I j.1 (∑ α : Fin n, μ α • u α) (a i)) ∧
        (I.domRestrict f ∈ Ω → I.domRestrict f = ∑ α : Fin n, μ α • u α)) := by
  have hexu := existsUnique_vec_hermiteWronskian hW (fun i j ↦ iteratedDeriv j.1 f (a i))
  refine ⟨hexu, fun μ hμ ↦ ⟨Ω.sum_mem fun α _ ↦ Ω.smul_mem (μ α) (hu_mem α), fun i j ↦ ?_,
    fun hfΩ ↦ ?_⟩⟩
  · rw [hμ i j, iteratedDerivOn_sum_smul hI hΩ Finset.univ μ u (fun α _ ↦ hu_mem α)
      (hs.mem i) (hs.le_interpOrder_of_lt j.isLt)]
  · rw [← hu_span, Submodule.mem_span_range_iff_exists_fun] at hfΩ; obtain ⟨ν, hν⟩ := hfΩ
    have hν_sys : ∀ i : Fin ℓ, ∀ j : Fin (m i), iteratedDeriv j.1 f (a i) =
        ∑ α : Fin n, ν α * ODE.iteratedDerivOn I j.1 (u α) (a i) := fun i j ↦ by
      rw [← ODE.iteratedDerivOn_restrict hI j.1 f (hs.mem i), ← hν, iteratedDerivOn_sum_smul
        hI hΩ Finset.univ ν u (fun α _ ↦ hu_mem α) (hs.mem i) (hs.le_interpOrder_of_lt j.isLt)]
    obtain ⟨μ₀, _, hμ₀⟩ := hexu; rw [← hν, (hμ₀ ν hν_sys).trans (hμ₀ μ hμ).symm]

/-- A family `χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)` is a **standard Hermite base** of `Ω`
with respect to `(a, m)` if every `χ α β ∈ Ω` and `ODE.iteratedDerivOn I j (χ α β) (a i)`
equals the Kronecker delta `if i = α ∧ j = β then 1 else 0`. -/
def IsStandardHermiteBase (I : Set ℝ) {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (Ω : Submodule ℂ (I → ℂ)) (χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)) : Prop :=
  (∀ α β, χ α β ∈ Ω) ∧ ∀ i : Fin ℓ, ∀ j : Fin (m i), ∀ α : Fin ℓ, ∀ β : Fin (m α),
    ODE.iteratedDerivOn I j.1 (χ α β) (a i) = if i = α ∧ j.1 = β.1 then 1 else 0

theorem isStandardHermiteBase_def (I : Set ℝ) {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (Ω : Submodule ℂ (I → ℂ)) (χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)) :
    IsStandardHermiteBase I a m Ω χ = ((∀ α β, χ α β ∈ Ω) ∧
      ∀ i : Fin ℓ, ∀ j : Fin (m i), ∀ α : Fin ℓ, ∀ β : Fin (m α),
        ODE.iteratedDerivOn I j.1 (χ α β) (a i) = if i = α ∧ j.1 = β.1 then 1 else 0) := rfl

@[simp, grind =]
theorem isStandardHermiteBase_iff (I : Set ℝ) {ℓ : ℕ} (a : Fin ℓ → ℝ) (m : Fin ℓ → ℕ)
    (Ω : Submodule ℂ (I → ℂ)) (χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)) :
    IsStandardHermiteBase I a m Ω χ ↔ (∀ α β, χ α β ∈ Ω) ∧
      ∀ i : Fin ℓ, ∀ j : Fin (m i), ∀ α : Fin ℓ, ∀ β : Fin (m α),
        ODE.iteratedDerivOn I j.1 (χ α β) (a i) = if i = α ∧ j.1 = β.1 then 1 else 0 := Iff.rfl

private lemma iteratedDerivOn_sigma_standardBase {I : Set ℝ} (hI : IsOpen I) {ℓ N : ℕ}
    {a : Fin ℓ → ℝ} (ha : ∀ i, a i ∈ I) {m : Fin ℓ → ℕ} (hN : ∀ i, m i - 1 ≤ N)
    {Ω : Submodule ℂ (I → ℂ)} (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I)
    {χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)} (hb : IsStandardHermiteBase I a m Ω χ)
    (c : (Σ α : Fin ℓ, Fin (m α)) → ℂ) (i : Fin ℓ) (j : Fin (m i)) :
    ODE.iteratedDerivOn I j.1 (∑ p : Σ α : Fin ℓ, Fin (m α), c p • χ p.1 p.2) (a i) = c ⟨i, j⟩ := by
  rw [iteratedDerivOn_sum_smul hI hΩ Finset.univ c (fun p ↦ χ p.1 p.2)
    (fun p _ ↦ hb.1 p.1 p.2) (ha i) ((Nat.le_sub_one_of_lt j.isLt).trans (hN i)),
    Finset.sum_eq_single_of_mem ⟨i, j⟩ (Finset.mem_univ _)]
  · simp [hb.2]
  · intro p _ hp; rw [hb.2]
    have hne : ¬ (i = p.1 ∧ j.1 = p.2.1) := by
      rintro ⟨rfl, hjval⟩; exact hp (Sigma.ext rfl (heq_of_eq (Fin.ext hjval.symm)))
    simp [hne]

section StandardBaseProps
variable {I : Set ℝ} {ℓ : ℕ} {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ}
  {Ω : Submodule ℂ (I → ℂ)} {χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ)}

theorem IsStandardHermiteBase.mem (hb : IsStandardHermiteBase I a m Ω χ) (α : Fin ℓ)
    (β : Fin (m α)) : χ α β ∈ Ω := hb.1 α β

theorem IsStandardHermiteBase.iteratedDerivOn_eq (hb : IsStandardHermiteBase I a m Ω χ)
    (i : Fin ℓ) (j : Fin (m i)) (α : Fin ℓ) (β : Fin (m α)) :
    ODE.iteratedDerivOn I j.1 (χ α β) (a i) = if i = α ∧ j.1 = β.1 then 1 else 0 := hb.2 i j α β

/-- A standard Hermite base is `ℂ`-linearly independent whenever `I` is open, all nodes lie in `I`,
and `Ω` consists of sufficiently regular functions on `I`. -/
theorem IsStandardHermiteBase.linearIndependent (hb : IsStandardHermiteBase I a m Ω χ)
    (hI : IsOpen I) (ha : ∀ i, a i ∈ I) {N : ℕ} (hN : ∀ i, m i - 1 ≤ N)
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I) :
    LinearIndependent ℂ (fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]; intro c hc ⟨i, j⟩
  rw [← iteratedDerivOn_sigma_standardBase hI ha hN hΩ hb c i j, hc, ODE.iteratedDerivOn_zero_fun]

/-- A standard Hermite base spans `Ω` whenever `Module.finrank ℂ Ω = n` and `∑ i, m i = n` with
`1 ≤ n`. -/
theorem IsStandardHermiteBase.span_eq (hb : IsStandardHermiteBase I a m Ω χ)
    (hI : IsOpen I) (ha : ∀ i, a i ∈ I) {N : ℕ} (hN : ∀ i, m i - 1 ≤ N)
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I) {n : ℕ} (hn : 1 ≤ n) (hm : ∑ i, m i = n)
    (hdim : Module.finrank ℂ Ω = n) :
    Submodule.span ℂ (Set.range fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) = Ω := by
  let b' : (Σ α : Fin ℓ, Fin (m α)) → Ω := fun p ↦ ⟨χ p.1 p.2, hb.mem p.1 p.2⟩
  have hli : LinearIndependent ℂ b' := (hb.linearIndependent hI ha hN hΩ).of_comp Ω.subtype
  have hcard : Fintype.card (Σ α : Fin ℓ, Fin (m α)) = Module.finrank ℂ Ω := by
    simp [Fintype.card_sigma, hm, hdim]
  have hne : Nonempty (Σ α : Fin ℓ, Fin (m α)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_sigma]; simp_rw [Fintype.card_fin]; omega
  have hmap := congrArg (Submodule.map Ω.subtype) (hli.span_eq_top_of_card_eq_finrank hcard)
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hmap; exact hmap

/-- **Standard-base expansion**: any element `w ∈ Ω` expands uniquely in a spanning standard
Hermite base with coefficients `ODE.iteratedDerivOn I β.1 w (a α)`. -/
theorem IsStandardHermiteBase.eq_sum (hb : IsStandardHermiteBase I a m Ω χ)
    (hI : IsOpen I) (ha : ∀ i, a i ∈ I) {N : ℕ} (hN : ∀ i, m i - 1 ≤ N)
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I)
    (hspan : Submodule.span ℂ (Set.range fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) = Ω)
    {w : I → ℂ} (hw : w ∈ Ω) :
    w = ∑ α : Fin ℓ, ∑ β : Fin (m α), ODE.iteratedDerivOn I β.1 w (a α) • χ α β := by
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, hc⟩ := hw
  rw [← Fintype.sum_sigma']; nth_rw 1 [← hc]
  exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by
    rw [← hc, iteratedDerivOn_sigma_standardBase hI ha hN hΩ hb c i j]

end StandardBaseProps

/-- **Lemma 2** of generalized Hermite-type interpolation: under `W_a^m(u) ≠ 0`, there exists a
unique standard base `χ` of `Ω` with respect to `(a, m)`, forming a `ℂ`-basis of `Ω`, and
yielding the unique interpolant `∑ α β, f^{(β)}(a_α) • χ_{α,β} ∈ Ω` for every `f ∈ C^N(I)`
(reproducing `I.domRestrict f` whenever `I.domRestrict f ∈ Ω`). -/
theorem lem_2 {I : Set ℝ} (hI : IsOpen I) {ℓ n : ℕ} {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ}
    (hs : IsHermiteInterpSystem I n a m) {Ω : Submodule ℂ (I → ℂ)}
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ (interpOrder hs.one_le_nodes m) I)
    {u : Fin n → (I → ℂ)} (hu_mem : ∀ α, u α ∈ Ω) (hu_li : LinearIndependent ℂ u)
    (hu_span : Submodule.span ℂ (Set.range u) = Ω)
    (hW : hermiteWronskian I a m hs.sum_eq u ≠ 0) :
    (∃! χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ), IsStandardHermiteBase I a m Ω χ) ∧
    (∀ χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ), IsStandardHermiteBase I a m Ω χ →
      LinearIndependent ℂ (fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) ∧
      Submodule.span ℂ (Set.range fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 p.2) = Ω ∧
      ∀ {f : ℝ → ℂ}, ContDiffOn ℝ (interpOrder hs.one_le_nodes m) f I →
        let w := ∑ α : Fin ℓ, ∑ β : Fin (m α), iteratedDeriv β.1 f (a α) • χ α β
        w ∈ Ω ∧ (∀ i : Fin ℓ, ∀ j : Fin (m i),
          iteratedDeriv j.1 f (a i) = ODE.iteratedDerivOn I j.1 w (a i)) ∧
          (∀ v ∈ Ω, (∀ i : Fin ℓ, ∀ j : Fin (m i),
            iteratedDeriv j.1 f (a i) = ODE.iteratedDerivOn I j.1 v (a i)) → v = w) ∧
          (I.domRestrict f ∈ Ω → I.domRestrict f = w)) := by
  have hdim : Module.finrank ℂ Ω = n := by
    let u' : Fin n → Ω := fun α ↦ ⟨u α, hu_mem α⟩
    have hcomp : Ω.subtype ∘ u' = u := rfl
    have hspan' : Submodule.span ℂ (Set.range u') = ⊤ := by
      apply Submodule.map_injective_of_injective Ω.subtype_injective
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp, hcomp]; exact hu_span
    rw [Module.finrank_eq_card_basis (Module.Basis.mk ((hcomp ▸ hu_li).of_comp Ω.subtype)
      hspan'.ge), Fintype.card_fin]
  have hN : ∀ i, m i - 1 ≤ interpOrder hs.one_le_nodes m := le_interpOrder hs.one_le_nodes m
  have hχ_ex : ∃! χ : (α : Fin ℓ) → Fin (m α) → (I → ℂ), IsStandardHermiteBase I a m Ω χ := by
    choose μ hμ using fun (α : Fin ℓ) (β : Fin (m α)) ↦ (existsUnique_vec_hermiteWronskian hW
      (fun i j ↦ if i = α ∧ j.1 = β.1 then (1 : ℂ) else 0)).exists
    let χ₀ : (α : Fin ℓ) → Fin (m α) → (I → ℂ) := fun α β ↦ ∑ k : Fin n, μ α β k • u k
    have hχ₀ : IsStandardHermiteBase I a m Ω χ₀ := by
      refine ⟨fun α β ↦ Ω.sum_mem fun k _ ↦ Ω.smul_mem _ (hu_mem k), fun i j α β ↦ ?_⟩
      rw [iteratedDerivOn_sum_smul hI hΩ Finset.univ (μ α β) u (fun k _ ↦ hu_mem k)
        (hs.mem i) (hs.le_interpOrder_of_lt j.isLt)]; exact (hμ α β i j).symm
    refine ⟨χ₀, hχ₀, fun χ₁ hχ₁ ↦ funext fun α ↦ funext fun β ↦ ?_⟩
    have hspan₀ := hχ₀.span_eq hI hs.mem hN hΩ hs.one_le_dim hs.sum_eq hdim
    rw [hχ₀.eq_sum hI hs.mem hN hΩ hspan₀ (hχ₁.mem α β),
      Finset.sum_eq_single_of_mem α (Finset.mem_univ α),
      Finset.sum_eq_single_of_mem β (Finset.mem_univ β)]
    · simp [hχ₁.iteratedDerivOn_eq]
    · intro γ _ hγ; simp [hχ₁.iteratedDerivOn_eq, show γ.1 ≠ β.1 from fun h ↦ hγ (Fin.ext h)]
    · intro γ _ hγ; exact Finset.sum_eq_zero fun δ _ ↦ by
        simp only [hχ₁.iteratedDerivOn_eq, hγ, false_and, ↓reduceIte, zero_smul]
  refine ⟨hχ_ex, fun χ hχ ↦ ⟨hχ.linearIndependent hI hs.mem hN hΩ, ?_, fun {f} _ ↦ ?_⟩⟩
  · exact hχ.span_eq hI hs.mem hN hΩ hs.one_le_dim hs.sum_eq hdim
  · have hspan := hχ.span_eq hI hs.mem hN hΩ hs.one_le_dim hs.sum_eq hdim
    dsimp only; let w := ∑ α : Fin ℓ, ∑ β : Fin (m α), iteratedDeriv β.1 f (a α) • χ α β
    have hw_interp : ∀ i : Fin ℓ, ∀ j : Fin (m i),
        iteratedDeriv j.1 f (a i) = ODE.iteratedDerivOn I j.1 w (a i) := fun i j ↦ by
      rw [show w = ∑ p : Σ α : Fin ℓ, Fin (m α), iteratedDeriv p.2.1 f (a p.1) • χ p.1 p.2 from
        (Fintype.sum_sigma' _).symm, iteratedDerivOn_sigma_standardBase hI hs.mem hN hΩ hχ _ i j]
    have hw_uniq : ∀ v ∈ Ω, (∀ i : Fin ℓ, ∀ j : Fin (m i),
        iteratedDeriv j.1 f (a i) = ODE.iteratedDerivOn I j.1 v (a i)) → v = w := by
      intro v hvΩ hv_interp; rw [hχ.eq_sum hI hs.mem hN hΩ hspan hvΩ]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [← hv_interp α β]
    exact ⟨Ω.sum_mem fun α _ ↦ Ω.sum_mem fun β _ ↦ Ω.smul_mem _ (hχ.mem α β), hw_interp,
      hw_uniq, fun hfΩ ↦ hw_uniq (I.domRestrict f) hfΩ
        (fun i j ↦ (ODE.iteratedDerivOn_restrict hI j.1 f (hs.mem i)).symm)⟩

end GeneralizedHermite

/-! ### 5. Polynomial Kernel Identification and Examples 3 and 4 -/

section Examples

private lemma constCoeffDiffOp_last_one (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ODE.constCoeffDiffOp n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) f t =
      iteratedDeriv n f t := by
  rw [ODE.constCoeffDiffOp_apply, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · simp
  · intro k _ hk; simp [hk]

private lemma iteratedDeriv_ofReal_poly (p : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ ((p.eval s : ℝ) : ℂ)) t =
      (((Polynomial.derivative^[k] p).eval t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show iteratedDeriv k (fun s : ℝ ↦ ((p.eval s : ℝ) : ℂ)) =
        fun s ↦ (((Polynomial.derivative^[k] p).eval s : ℝ) : ℂ) from funext ih]
    exact (((Polynomial.derivative^[k] p).hasDerivAt t).ofReal_comp).deriv

private lemma poly_mem_constCoeffSolSpaceOn {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (hn : 1 ≤ n)
    {p : Polynomial ℝ} (hdeg : p.natDegree ≤ n - 1) :
    I.domRestrict (fun t : ℝ ↦ ((p.eval t : ℝ) : ℂ)) ∈
      ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I := by
  rw [ODE.mem_constCoeffSolSpaceOn_restrict_iff _ _ hI]
  refine ⟨fun t _ ↦ Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_eval_poly p n t),
    fun t _ ↦ ?_⟩
  rw [constCoeffDiffOp_last_one, iteratedDeriv_ofReal_poly, Polynomial.iterate_derivative_eq_zero
    (by omega : p.natDegree < n), Polynomial.eval_zero, Complex.ofReal_zero]

/-- **Bridge from classical Hermite polynomials to standard bases**: for any interpolational
system `(a, m)` of dimension `n`, the classical Hermite basic polynomials `H_{α,β}` restricted to
`I` form the standard base of `ker (f ↦ f^{(n)})` on `I`. -/
theorem classicalHermitePoly_isStandardHermiteBase {I : Set ℝ} (hI : IsOpen I) {ℓ n : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hs : IsHermiteInterpSystem I n a m) :
    IsStandardHermiteBase I a m
      (ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I)
      (fun α β ↦
        I.domRestrict fun t : ℝ ↦ (((classicalHermitePoly a m α β.1).eval t : ℝ) : ℂ)) := by
  refine ⟨fun α β ↦ poly_mem_constCoeffSolSpaceOn hI hs.one_le_dim
    (natDegree_classicalHermitePoly_le a m hs.sum_eq α β.1), fun i j α β ↦ ?_⟩
  rw [ODE.iteratedDerivOn_restrict hI j.1 _ (hs.mem i), iteratedDeriv_ofReal_poly,
    ← iteratedDeriv_eval_poly, iteratedDeriv_classicalHermitePoly hs.injective m β.isLt i j.isLt]
  split_ifs <;> simp

/-- **Lagrange interpolation basis functions** `χ_{i,0}(t) = ∏_{j ≠ i} (t - a_j) / (a_i - a_j)` on
`I ⊆ ℝ`. -/
noncomputable def lagrangeHermiteBase (I : Set ℝ) {n : ℕ} (a : Fin n → ℝ) :
    (i : Fin n) → Fin 1 → (I → ℂ) :=
  fun i _ t ↦ ∏ j ∈ Finset.univ.erase i, (((t.1 - a j : ℝ) : ℂ) / ((a i - a j : ℝ) : ℂ))

theorem lagrangeHermiteBase_def (I : Set ℝ) {n : ℕ} (a : Fin n → ℝ) :
    lagrangeHermiteBase I a = fun i _ t ↦
      ∏ j ∈ Finset.univ.erase i, (((t.1 - a j : ℝ) : ℂ) / ((a i - a j : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem lagrangeHermiteBase_apply (I : Set ℝ) {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (β : Fin 1)
    (t : I) : lagrangeHermiteBase I a i β t =
      ∏ j ∈ Finset.univ.erase i, (((t.1 - a j : ℝ) : ℂ) / ((a i - a j : ℝ) : ℂ)) := rfl

private lemma lagrangeHermiteBase_eq_restrict {I : Set ℝ} {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (β : Fin 1) : lagrangeHermiteBase I a i β =
      I.domRestrict (fun t : ℝ ↦ (((Lagrange.basis Finset.univ a i).eval t : ℝ) : ℂ)) := by
  ext ⟨t, ht⟩
  simp only [lagrangeHermiteBase_apply, Set.domRestrict_apply, Lagrange.basis,
    Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [inv_mul_eq_div, Complex.ofReal_div]

/-- **Example 3** (Lagrange standard base): for distinct nodes `(a_0, ..., a_{n-1})` in an open
set `I`, the Lagrange basis polynomials form a standard base of the kernel of `f ↦ f^{(n)}` on `I`
with respect to `(a, (1, ..., 1))`. -/
theorem exa_3 {I : Set ℝ} (hI : IsOpen I) {n : ℕ} {a : Fin n → ℝ}
    (hs : IsHermiteInterpSystem I n a (fun _ ↦ 1)) :
    IsStandardHermiteBase I a (fun _ ↦ 1)
      (ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I)
      (lagrangeHermiteBase I a) := by
  refine ⟨fun i β ↦ ?_, fun k j i β ↦ ?_⟩
  · rw [lagrangeHermiteBase_eq_restrict]
    exact poly_mem_constCoeffSolSpaceOn hI hs.one_le_dim <| by
      rw [Lagrange.natDegree_basis hs.injective.injOn (Finset.mem_univ i), Finset.card_fin]
  · have hj0 : j.1 = 0 := by simp
    have hβ0 : β.1 = 0 := by simp
    rw [hj0, hβ0, ODE.iteratedDerivOn_zero_mem _ (hs.mem k), lagrangeHermiteBase_eq_restrict,
      Set.domRestrict_apply]
    by_cases hki : k = i
    · subst hki; rw [Lagrange.eval_basis_self hs.injective.injOn (Finset.mem_univ k)]; simp
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k)]; simp [hki]

/-- **Taylor interpolation basis functions** `χ_{0,j}(t) = (t - a)^j / j!` on `I ⊆ ℝ`. -/
noncomputable def taylorHermiteBase (I : Set ℝ) (n : ℕ) (a : ℝ) :
    Fin 1 → Fin n → (I → ℂ) :=
  fun _ j t ↦ (((t.1 - a : ℝ) : ℂ) ^ j.1) / (j.1 ! : ℂ)

theorem taylorHermiteBase_def (I : Set ℝ) (n : ℕ) (a : ℝ) :
    taylorHermiteBase I n a = fun _ j t ↦ (((t.1 - a : ℝ) : ℂ) ^ j.1) / (j.1 ! : ℂ) := rfl

@[simp, grind =]
theorem taylorHermiteBase_apply (I : Set ℝ) (n : ℕ) (a : ℝ) (i : Fin 1) (j : Fin n) (t : I) :
    taylorHermiteBase I n a i j t = (((t.1 - a : ℝ) : ℂ) ^ j.1) / (j.1 ! : ℂ) := rfl

private lemma taylorHermiteBase_eq_restrict (I : Set ℝ) (n : ℕ) (a : ℝ) (i : Fin 1) (j : Fin n) :
    taylorHermiteBase I n a i j = I.domRestrict (fun t : ℝ ↦
      (((Polynomial.C ((j.1 ! : ℝ)⁻¹) * (Polynomial.X - Polynomial.C a) ^ j.1).eval t : ℝ) :
        ℂ)) := by ext ⟨t, ht⟩; simp [div_eq_inv_mul]

/-- **Example 4** (Taylor standard base): for a single node `a ∈ I` of multiplicity `n ≥ 1`, the
Taylor basis polynomials `(t - a)^j / j!` form a standard base of the kernel of `f ↦ f^{(n)}` on
`I` with respect to `(a, n)`. -/
theorem exa_4 {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ I) :
    IsStandardHermiteBase I (fun _ ↦ a) (fun _ ↦ n)
      (ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I)
      (taylorHermiteBase I n a) := by
  refine ⟨fun i j ↦ ?_, fun k l i j ↦ ?_⟩
  · rw [taylorHermiteBase_eq_restrict]
    have hj : j.1 < n := j.isLt
    refine poly_mem_constCoeffSolSpaceOn hI hn ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; omega
  · rw [Fin.eq_zero k, Fin.eq_zero i, taylorHermiteBase_eq_restrict,
      ODE.iteratedDerivOn_restrict hI l.1 _ ha, iteratedDeriv_ofReal_poly,
      ← iteratedDeriv_eval_poly]
    have hfun : (fun x : ℝ ↦ (Polynomial.C ((j.1 ! : ℝ)⁻¹) *
          (Polynomial.X - Polynomial.C a) ^ j.1).eval x) =
        fun x : ℝ ↦ (j.1 ! : ℝ)⁻¹ * (x - a) ^ j.1 := by ext x; simp
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_sub_const_pow]
    by_cases hlj : l.1 = j.1 <;> simp [hlj, Nat.factorial_ne_zero]

private lemma iteratedDeriv_ofReal_sub_pow_div (a : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (((s - a : ℝ) : ℂ) ^ k) / (k ! : ℂ)) t = 1 := by
  have hpoly : (fun s : ℝ ↦ (((s - a : ℝ) : ℂ) ^ k) / (k ! : ℂ)) = fun s : ℝ ↦
      (((Polynomial.C ((k ! : ℝ)⁻¹) * (Polynomial.X - Polynomial.C a) ^ k).eval s : ℝ) : ℂ) := by
    ext s; simp [div_eq_inv_mul]
  have hfun : (fun s : ℝ ↦ (Polynomial.C ((k ! : ℝ)⁻¹) *
      (Polynomial.X - Polynomial.C a) ^ k).eval s) = fun s : ℝ ↦ (k ! : ℝ)⁻¹ * (s - a) ^ k := by
    ext s; simp
  rw [hpoly, iteratedDeriv_ofReal_poly, ← iteratedDeriv_eval_poly, hfun,
    iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_sub_const k (fun s : ℝ ↦ s ^ k) a)
      t, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  simp [Nat.factorial_ne_zero]

private lemma eqOn_taylor_sum_of_iteratedDeriv_eq_zero {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {a : ℝ} (ha : a ∈ I) :
    ∀ (k : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ k f I → (∀ t ∈ I, iteratedDeriv k f t = 0) →
      ∃ c : Fin k → ℂ, ∀ t ∈ I, f t = ∑ j : Fin k, c j * (((t - a : ℝ) : ℂ) ^ j.1) / (j.1 ! : ℂ)
  | 0, f, _, hf0 => ⟨Fin.elim0, fun t ht ↦ by simpa using hf0 t ht⟩
  | k + 1, f, hcd, hf0 => by
    let h := iteratedDeriv k f
    have hh_diff : DifferentiableOn ℝ h I := fun t ht ↦ by
      have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) t :=
        (hcd.contDiffAt (hI.mem_nhds ht)).iteratedFDeriv_right
          (by exact_mod_cast (by omega : 1 + k ≤ k + 1))
      have hh_cd : ContDiffAt ℝ 1 h t := by
        rw [show h = (fun L : ℝ [×k]→L[ℝ] ℂ ↦ L fun _ ↦ 1) ∘ iteratedFDeriv ℝ k f from by
          ext s; dsimp only [h]; rw [iteratedDeriv_eq_iteratedFDeriv]; rfl]
        exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.toContinuousLinearEquiv
          ).toContinuousLinearMap.contDiff.contDiffAt.comp t h1
      exact (hh_cd.differentiableAt one_ne_zero).differentiableWithinAt
    have hh_const : ∀ t ∈ I, iteratedDeriv k f t = h a := fun t ht ↦
      hI.is_const_of_deriv_eq_zero hIc.isPreconnected hh_diff
        (fun s hs ↦ by rw [← iteratedDeriv_succ]; exact hf0 s hs) ht ha
    let ck : ℂ := h a; let g : ℝ → ℂ := fun t ↦ ck * (((t - a : ℝ) : ℂ) ^ k) / (k ! : ℂ)
    have hg_cd : ContDiff ℝ k g := (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_id.sub contDiff_const)).pow k)).div_const _
    have hg_deriv : ∀ t, iteratedDeriv k g t = ck := fun t ↦ by
      rw [show g = fun s : ℝ ↦ ck * ((((s - a : ℝ) : ℂ) ^ k) / (k ! : ℂ)) from by
        ext s; simp [g, mul_div_assoc], iteratedDeriv_const_mul_field,
        iteratedDeriv_ofReal_sub_pow_div, mul_one]
    have hfg_0 : ∀ t ∈ I, iteratedDeriv k (f - g) t = 0 := fun t ht ↦ by
      have hf_at : ContDiffAt ℝ k f t :=
        (hcd.contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ k)
      rw [iteratedDeriv_sub hf_at hg_cd.contDiffAt, hh_const t ht, hg_deriv t, sub_self]
    obtain ⟨c', hc'⟩ := eqOn_taylor_sum_of_iteratedDeriv_eq_zero hI hIc ha k (f - g)
      ((hcd.of_le (by exact_mod_cast Nat.le_succ k)).sub hg_cd.contDiffOn) hfg_0
    refine ⟨Fin.snoc c' ck, fun t ht ↦ ?_⟩
    rw [sub_eq_iff_eq_add.mp (hc' t ht), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last, g]

/-- **Linear independence** of the Taylor basis polynomials on any open set `I` containing `a`. -/
theorem exa_4_linearIndependent {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a ∈ I) :
    LinearIndependent ℂ (fun p : Σ _ : Fin 1, Fin n ↦ taylorHermiteBase I n a p.1 p.2) :=
  (exa_4 hI hn ha).linearIndependent hI (fun _ ↦ ha) (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n _ I)

/-- **Spanning property** of the Taylor basis polynomials on any open interval `I` containing
`a`. -/
theorem exa_4_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ∈ I) :
    Submodule.span ℂ (Set.range fun p : Σ _ : Fin 1, Fin n ↦ taylorHermiteBase I n a p.1 p.2) =
      ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun g hg ↦ ?_
  · rintro _ ⟨⟨i, j⟩, rfl⟩; exact (exa_4 hI hn ha).mem i j
  · have hg_sol := (ODE.mem_constCoeffSolSpaceOn_iff _ _ _ _).mp hg
    obtain ⟨c, hc⟩ := eqOn_taylor_sum_of_iteratedDeriv_eq_zero hI hIc ha n (ODE.extZero I g)
      (hI.contDiffOn_iff.mpr hg_sol.1) fun t ht ↦ by
        rw [← constCoeffDiffOp_last_one]; exact hg_sol.2 t ht
    rw [show g = ∑ j : Fin n, c j • taylorHermiteBase I n a 0 j from by
      ext ⟨t, ht⟩; have hval := hc t ht; rw [ODE.extZero_apply_mem g ht] at hval; rw [hval]
      simp [mul_div_assoc]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, j⟩, rfl⟩)

/-- **Dimension of `ker (f ↦ f^{(n)})`** on any nonempty open interval `I`:
`Module.finrank ℂ (ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then 1 else 0) I) = n`.
-/
theorem finrank_constCoeffSolSpaceOn_diffOrder {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hIc : I.OrdConnected) (n : ℕ) : Module.finrank ℂ
      (ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I) = n := by
  by_cases hn : n = 0
  · subst hn
    have hbot : ODE.constCoeffSolSpaceOn 0 (fun k ↦ if k = Fin.last 0 then (1 : ℂ) else 0) I =
        ⊥ := eq_bot_iff.mpr fun g hg ↦ by
      rw [Submodule.mem_bot]; ext ⟨t, ht⟩
      have h0 := ((ODE.mem_constCoeffSolSpaceOn_iff _ _ _ _).mp hg).2 t ht
      rwa [constCoeffDiffOp_last_one, iteratedDeriv_zero, ODE.extZero_apply_mem g ht] at h0
    rw [hbot, finrank_bot]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn; obtain ⟨a, ha⟩ := hIne
    let Ω := ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I
    let b' : (Σ _ : Fin 1, Fin n) → Ω :=
      fun p ↦ ⟨taylorHermiteBase I n a p.1 p.2, (exa_4 hI hn1 ha).mem p.1 p.2⟩
    have hspan : Submodule.span ℂ (Set.range b') = ⊤ := by
      apply Submodule.map_injective_of_injective Ω.subtype_injective
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      exact exa_4_span_eq hI hIc hn1 ha
    have hb := Module.Basis.mk ((exa_4_linearIndependent hI hn1 ha).of_comp Ω.subtype) hspan.ge
    rw [Module.finrank_eq_card_basis hb, Fintype.card_sigma]; simp

/-- **Linear independence** of the Lagrange basis polynomials from Example 3 on any open set `I`.
-/
theorem exa_3_linearIndependent {I : Set ℝ} (hI : IsOpen I) {n : ℕ} {a : Fin n → ℝ}
    (hs : IsHermiteInterpSystem I n a (fun _ ↦ 1)) :
    LinearIndependent ℂ (fun p : Σ _ : Fin n, Fin 1 ↦ lagrangeHermiteBase I a p.1 p.2) :=
  (exa_3 hI hs).linearIndependent hI hs.mem (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n _ I)

/-- **Spanning property** of the Lagrange basis polynomials from Example 3 on any open interval
`I`. -/
theorem exa_3_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {n : ℕ} {a : Fin n → ℝ}
    (hs : IsHermiteInterpSystem I n a (fun _ ↦ 1)) :
    Submodule.span ℂ (Set.range fun p : Σ _ : Fin n, Fin 1 ↦ lagrangeHermiteBase I a p.1 p.2) =
      ODE.constCoeffSolSpaceOn n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) I :=
  (exa_3 hI hs).span_eq hI hs.mem (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n _ I) hs.one_le_dim hs.sum_eq
    (finrank_constCoeffSolSpaceOn_diffOrder hI ⟨a ⟨0, hs.one_le_nodes⟩, hs.mem _⟩ hIc n)

end Examples

end Papers.arxiv_2412_07925.HermiteInterp
