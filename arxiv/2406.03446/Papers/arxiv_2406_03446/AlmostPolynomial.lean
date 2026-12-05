module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Cristina Maria Pacurar,
   Bessem Samet, "Fixed point results for contractions of polynomial type", arXiv:2406.03446,
   https://arxiv.org/abs/2406.03446, DOI: https://doi.org/10.1515/dema-2025-0098.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03446.PicardPreliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Almost Polynomial Contractions and Repaired Fixed-Point Theory

Formalization of the Section 3 theory of Mohamed Jleli, Cristina Maria Păcurar, and Bessem Samet,
*Fixed point results for contractions of polynomial type*
(`main.tex`, lines 525–651), built on `IsPicardContinuous` and
`IsWeaklyPicardOperator` from `Papers.«arxiv-2406.03446».PicardPreliminaries`, proved under
standard Lean axioms. For the Section 3 errata counterexamples and Examples 3.6–3.7, see
`Papers.«arxiv-2406.03446».AlmostPolynomialExamples`.

## Main declarations

- `IsAlmostPolynomialContractionWith`, `IsAlmostPolynomialContraction`: almost polynomial
  contractions on pseudometric spaces (`\label{def3.1}`).
- `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_mul_add_lt_one`,
  `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_deg_one`,
  `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_zero_base`,
  `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`: sharp repaired Theorem 3.3.
- `IsConstAlmostPolynomialContractionWith`, `IsConstAlmostPolynomialContraction`,
  `IsConstAlmostPolynomialContractionWith.isPicardContinuous`,
  `IsConstAlmostPolynomialContractionWith.isWeaklyPicardOperator`,
  `isConstAlmostPolynomialContractionWith_one_iff`,
  `isWeaklyPicardOperator_of_berinde_almost_contraction`: Proposition 3.4, Corollary 3.5, and
  Berinde recovery remark.

## Source correspondence

- `main.tex`:
  - Definition 3.1 (`\label{def3.1}`, lines 529–535, `\eqref{SPC-B}`):
    `IsAlmostPolynomialContractionWith`, `isAlmostPolynomialContractionWith_def`,
    `isAlmostPolynomialContractionWith_iff`, `IsAlmostPolynomialContraction`,
    `isAlmostPolynomialContraction_def`, `isAlmostPolynomialContraction_iff`,
    `IsAlmostPolynomialContractionWith.isAlmostPolynomialContraction`.
  - Definition 3.2 of weakly Picard operator (`lines 539–545`): `IsWeaklyPicardOperator`,
    `isWeaklyPicardOperator_iff` (`Papers.«arxiv-2406.03446».PicardPreliminaries`).
  - Theorem 3.3 (`\label{T3.3}`, lines 549–603): sharp repaired forms proved in
    `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_mul_add_lt_one`,
    `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_deg_one`,
    `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_zero_base`, and
    `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired`.
  - Proposition 3.4 (`\label{PP}`, lines 607–637, `\eqref{CT-CR3.3}`):
    `IsConstAlmostPolynomialContractionWith`, `isConstAlmostPolynomialContractionWith_def`,
    `isConstAlmostPolynomialContractionWith_iff`, `IsConstAlmostPolynomialContraction`,
    `isConstAlmostPolynomialContraction_def`, `isConstAlmostPolynomialContraction_iff`,
    `IsConstAlmostPolynomialContractionWith.isPicardContinuous`,
    `IsConstAlmostPolynomialContraction.isPicardContinuous`.
  - Corollary 3.5 (`\label{CR3.4}`, lines 641–647):
    `IsConstAlmostPolynomialContractionWith.toIsAlmostPolynomialContractionWith`,
    `IsConstAlmostPolynomialContractionWith.isWeaklyPicardOperator`,
    `IsConstAlmostPolynomialContraction.isWeaklyPicardOperator`.
  - Unnumbered Remark recovering Berinde's Theorem 1.2 (lines 649–651):
    `isConstAlmostPolynomialContractionWith_one_iff`,
    `isWeaklyPicardOperator_of_berinde_almost_contraction`.

## Mathematical notes

In the proof of Theorem 3.3 (`main.tex`, line 572, `\eqref{SSS1}`), substituting
$(x, y) = (z_0, z_1)$ with $z_1 = T z_0$ gives $d(z_1, T z_0) = 0$; for $i = 0$,
$d^0(z_1, T z_0) = 1$ (consistent with lines 347, 717, and 768 of `main.tex`), so the right-hand
$i = 0$ contribution is $\lambda (1 + L_0) a_0(z_0, z_1)$ rather than $\lambda a_0(z_0, z_1)$.
Accordingly, `IsAlmostPolynomialContractionWith.isWeaklyPicardOperator_repaired` proves the sharp
repaired Theorem 3.3 under any of the three conditions $\lambda (1 + L_0) < 1$,
$(j = 1 \wedge \lambda (1 + L_0) \le 1)$, or $a_0 \equiv 0$; Corollary 3.5 ($a_0 \equiv 0$)
remains valid without change. See `Papers.«arxiv-2406.03446».AlmostPolynomialExamples` for
compiling counterexamples refuting the unrepaired claim when $\lambda (1 + L_0) > 1$ and proving
sharpness of $j = 1$ at the critical boundary $\lambda (1 + L_0) = 1$.
-/

public section

namespace Papers.arxiv_2406_03446

open Filter Function Metric Set
open scoped Topology

section Definitions

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *almost polynomial contraction*
with explicit degree $k \ge 1$, contraction factor $\lambda \in (0, 1)$, positive error parameters
$L : \mathrm{Fin}(k + 1) \to (0, \infty)$, and nonnegative coefficient functions
$a : \mathrm{Fin}(k + 1) \to X \to X \to [0, \infty)$ if
$\sum_{i=0}^k a_i(Tx, Ty) d(Tx, Ty)^i \le
\lambda \sum_{i=0}^k a_i(x, y) (d(x, y)^i + L_i d(y, Tx)^i)$ for all $x, y \in X$. -/
def IsAlmostPolynomialContractionWith {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ) (T : X → X) : Prop :=
  1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < L i) ∧ (∀ i x y, 0 ≤ a i x y) ∧
    ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
      lam * ∑ i : Fin (k + 1), a i x y * (dist x y ^ (i : ℕ) + L i * dist y (T x) ^ (i : ℕ))

/-- Explicit unapplied definition of `IsAlmostPolynomialContractionWith`. -/
lemma isAlmostPolynomialContractionWith_def {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ) :
    (IsAlmostPolynomialContractionWith k lam L a : (X → X) → Prop) = fun T ↦
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < L i) ∧ (∀ i x y, 0 ≤ a i x y) ∧
        ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
          lam * ∑ i : Fin (k + 1),
            a i x y * (dist x y ^ (i : ℕ) + L i * dist y (T x) ^ (i : ℕ)) := by
  rfl

/-- Unfolding characterization of `IsAlmostPolynomialContractionWith`. -/
@[grind =] lemma isAlmostPolynomialContractionWith_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    {lam : ℝ} {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X} :
    IsAlmostPolynomialContractionWith k lam L a T ↔
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < L i) ∧ (∀ i x y, 0 ≤ a i x y) ∧
        ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
          lam * ∑ i : Fin (k + 1),
            a i x y * (dist x y ^ (i : ℕ) + L i * dist y (T x) ^ (i : ℕ)) := by rfl

/-- Existential predicate asserting that $T : X \to X$ is an almost polynomial contraction for
some degree $k \ge 1$, factor $\lambda \in (0, 1)$, positive parameters $L_i$, and nonnegative
coefficient mappings $a_i$. -/
def IsAlmostPolynomialContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ),
    IsAlmostPolynomialContractionWith k lam L a T

/-- Explicit unapplied definition of `IsAlmostPolynomialContraction`. -/
lemma isAlmostPolynomialContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsAlmostPolynomialContraction : (X → X) → Prop) = fun T ↦
      ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ),
        IsAlmostPolynomialContractionWith k lam L a T := by
  rfl

/-- Unfolding characterization of `IsAlmostPolynomialContraction`. -/
@[grind =] lemma isAlmostPolynomialContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostPolynomialContraction T ↔
      ∃ (k : ℕ) (lam : ℝ) (L : Fin (k + 1) → ℝ) (a : Fin (k + 1) → X → X → ℝ),
        IsAlmostPolynomialContractionWith k lam L a T := by rfl

/-- Packaging `IsAlmostPolynomialContractionWith` into `IsAlmostPolynomialContraction`. -/
theorem IsAlmostPolynomialContractionWith.isAlmostPolynomialContraction {X : Type*}
    [PseudoMetricSpace X] {k : ℕ} {lam : ℝ} {L : Fin (k + 1) → ℝ}
    {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (h : IsAlmostPolynomialContractionWith k lam L a T) : IsAlmostPolynomialContraction T :=
  ⟨k, lam, L, a, h⟩

end Definitions

section RepairedFixedPointTheorem

private noncomputable def orbitLyapunov {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (a : Fin (k + 1) → X → X → ℝ) (T : X → X) (z₀ : X) (n : ℕ) : ℝ :=
  ∑ i : Fin (k + 1), a i (T^[n] z₀) (T^[n + 1] z₀) * dist (T^[n] z₀) (T^[n + 1] z₀) ^ (i : ℕ)

private lemma orbitLyapunov_eq_base_add {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (a : Fin (k + 1) → X → X → ℝ) (T : X → X) (z₀ : X) (n : ℕ) :
    orbitLyapunov k a T z₀ n = a 0 (T^[n] z₀) (T^[n + 1] z₀) +
      ∑ r : Fin k, a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
        dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ) := by
  simp [orbitLyapunov, Fin.sum_univ_succ]

private lemma orbitLyapunov_nonneg {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (hT : IsAlmostPolynomialContractionWith k lam L a T) (z₀ : X) (n : ℕ) :
    0 ≤ orbitLyapunov k a T z₀ n :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT.2.2.2.2.1 i _ _) (pow_nonneg dist_nonneg _)

private lemma term_le_orbitLyapunov {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (hT : IsAlmostPolynomialContractionWith k lam L a T) {j : Fin (k + 1)} {A : ℝ}
    (ha : ∀ x y, A ≤ a j x y) (z₀ : X) (n : ℕ) :
    A * dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ) ≤ orbitLyapunov k a T z₀ n :=
  (mul_le_mul_of_nonneg_right (ha _ _) (pow_nonneg dist_nonneg _)).trans <|
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hT.2.2.2.2.1 i _ _) (pow_nonneg dist_nonneg _))
      (Finset.mem_univ j)

private lemma orbitLyapunov_succ_le {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (hT : IsAlmostPolynomialContractionWith k lam L a T) (z₀ : X) (n : ℕ) :
    orbitLyapunov k a T z₀ (n + 1) ≤
      lam * (1 + L 0) * a 0 (T^[n] z₀) (T^[n + 1] z₀) +
        lam * ∑ r : Fin k, a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
          dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ) := by
  have hstep := hT.2.2.2.2.2 (T^[n] z₀) (T^[n + 1] z₀)
  rw [(iterate_succ_apply' T n z₀).symm, (iterate_succ_apply' T (n + 1) z₀).symm] at hstep
  refine hstep.trans_eq ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, dist_self,
    zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]
  ring

private lemma cauchySeq_of_orbitLyapunov_decay {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (hT : IsAlmostPolynomialContractionWith k lam L a T) {j : Fin (k + 1)} {A μ : ℝ}
    (hj : 1 ≤ (j : ℕ)) (hA : 0 < A) (ha : ∀ x y, A ≤ a j x y) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (z₀ : X) (hdecay : ∀ n, orbitLyapunov k a T z₀ (n + 1) ≤ μ * orbitLyapunov k a T z₀ n) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  have hj_ne : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj
  let e : ℝ := ((j : ℕ) : ℝ)⁻¹
  have hexp_pos : 0 < e := inv_pos.mpr (by exact_mod_cast hj)
  have hV_pow : ∀ n, orbitLyapunov k a T z₀ n ≤ orbitLyapunov k a T z₀ 0 * μ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      calc orbitLyapunov k a T z₀ (m + 1) ≤ μ * orbitLyapunov k a T z₀ m := hdecay m
        _ ≤ μ * (orbitLyapunov k a T z₀ 0 * μ ^ m) := mul_le_mul_of_nonneg_left ih hμ₀
        _ = orbitLyapunov k a T z₀ 0 * μ ^ (m + 1) := by rw [pow_succ]; ring
  have hC₀ : 0 ≤ orbitLyapunov k a T z₀ 0 / A := div_nonneg (orbitLyapunov_nonneg hT z₀ 0) hA.le
  refine cauchySeq_of_le_geometric (μ ^ e) ((orbitLyapunov k a T z₀ 0 / A) ^ e)
    (Real.rpow_lt_one hμ₀ hμ₁ hexp_pos) fun n ↦ ?_
  have hd_pow : dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ) ≤
      (orbitLyapunov k a T z₀ 0 / A) * μ ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    linarith [term_le_orbitLyapunov hT ha z₀ n, hV_pow n]
  calc dist (T^[n] z₀) (T^[n + 1] z₀)
      = (dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ)) ^ e :=
        (Real.pow_rpow_inv_natCast dist_nonneg hj_ne).symm
    _ ≤ ((orbitLyapunov k a T z₀ 0 / A) * μ ^ n) ^ e :=
        Real.rpow_le_rpow (pow_nonneg dist_nonneg _) hd_pow hexp_pos.le
    _ = (orbitLyapunov k a T z₀ 0 / A) ^ e * (μ ^ n) ^ e := Real.mul_rpow hC₀ (pow_nonneg hμ₀ n)
    _ = (orbitLyapunov k a T z₀ 0 / A) ^ e * (μ ^ e) ^ n := by
        rw [← Real.rpow_natCast (μ ^ e), ← Real.rpow_mul hμ₀, ← Real.rpow_natCast μ,
          ← Real.rpow_mul hμ₀, mul_comm (n : ℝ) e]

private lemma isWeaklyPicardOperator_of_forall_cauchySeq {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hpic : IsPicardContinuous T)
    (hcauchy : ∀ z₀ : X, CauchySeq (fun n ↦ T^[n] z₀)) : IsWeaklyPicardOperator T :=
  IsWeaklyPicardOperator.of_forall_tendsto fun z₀ ↦
    let ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hcauchy z₀)
    ⟨z, hpic.isFixedPt_of_tendsto_iterate hz, hz⟩

namespace IsAlmostPolynomialContractionWith

/-- Subcritical base regime ($\lambda(1 + L_0) < 1$): any Picard-continuous almost polynomial
contraction on a nonempty complete metric space with a uniformly positive coefficient
$a_j \ge A > 0$ for some $j \ge 1$ and $\lambda(1 + L_0) < 1$ is a weakly Picard operator. -/
theorem isWeaklyPicardOperator_of_mul_add_lt_one {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} {lam : ℝ} {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ}
    {T : X → X} (hT : IsAlmostPolynomialContractionWith k lam L a T)
    (hpic : IsPicardContinuous T) {j : Fin (k + 1)} {A : ℝ} (hj : 1 ≤ (j : ℕ)) (hA : 0 < A)
    (ha : ∀ x y, A ≤ a j x y) (hμ : lam * (1 + L 0) < 1) : IsWeaklyPicardOperator T := by
  have hlam : 0 < lam := hT.2.1
  have hL0 : 0 < L 0 := hT.2.2.2.1 0
  refine isWeaklyPicardOperator_of_forall_cauchySeq hpic fun z₀ ↦
    cauchySeq_of_orbitLyapunov_decay hT hj hA ha (by positivity) hμ z₀ fun n ↦ ?_
  have htail_nonneg : 0 ≤ ∑ r : Fin k, a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
      dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hT.2.2.2.2.1 _ _ _) (pow_nonneg dist_nonneg _)
  have hstep := orbitLyapunov_succ_le hT z₀ n
  rw [orbitLyapunov_eq_base_add k a T z₀ n]
  nlinarith [mul_pos hlam hL0]

/-- Critical degree-one regime ($j = 1$ and $\lambda(1 + L_0) \le 1$): any Picard-continuous
almost polynomial contraction on a nonempty complete metric space with $a_1 \ge A > 0$ and
$\lambda(1 + L_0) \le 1$ is a weakly Picard operator via telescoping summability of step
distances. -/
theorem isWeaklyPicardOperator_of_deg_one {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} {lam : ℝ} {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ}
    {T : X → X} (hT : IsAlmostPolynomialContractionWith k lam L a T)
    (hpic : IsPicardContinuous T) {j : Fin (k + 1)} {A : ℝ} (hj1 : (j : ℕ) = 1) (hA : 0 < A)
    (ha : ∀ x y, A ≤ a j x y) (hμ : lam * (1 + L 0) ≤ 1) : IsWeaklyPicardOperator T := by
  refine isWeaklyPicardOperator_of_forall_cauchySeq hpic fun z₀ ↦ ?_
  have hprod_pos : 0 < (1 - lam) * A := mul_pos (sub_pos.mpr hT.2.2.1) hA
  have htele : ∀ n : ℕ, (1 - lam) * A * dist (T^[n] z₀) (T^[n + 1] z₀) ≤
      orbitLyapunov k a T z₀ n - orbitLyapunov k a T z₀ (n + 1) := fun n ↦ by
    obtain ⟨r₀, rfl⟩ : ∃ r₀ : Fin k, j = r₀.succ := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r₀, rfl⟩
      · simp at hj1
      · exact ⟨r₀, rfl⟩
    have hterm_le_tail : A * dist (T^[n] z₀) (T^[n + 1] z₀) ≤
        ∑ r : Fin k, a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
          dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ) := by
      calc A * dist (T^[n] z₀) (T^[n + 1] z₀)
          = A * dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r₀.succ : ℕ) := by rw [hj1, pow_one]
        _ ≤ a r₀.succ (T^[n] z₀) (T^[n + 1] z₀) *
              dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r₀.succ : ℕ) :=
            mul_le_mul_of_nonneg_right (ha _ _) (pow_nonneg dist_nonneg _)
        _ ≤ ∑ r : Fin k, a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
              dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ) :=
            Finset.single_le_sum (f := fun r : Fin k ↦ a r.succ (T^[n] z₀) (T^[n + 1] z₀) *
              dist (T^[n] z₀) (T^[n + 1] z₀) ^ (r.succ : ℕ))
              (fun r _ ↦ mul_nonneg (hT.2.2.2.2.1 _ _ _) (pow_nonneg dist_nonneg _))
              (Finset.mem_univ r₀)
    have hbase_le : lam * (1 + L 0) * a 0 (T^[n] z₀) (T^[n + 1] z₀) ≤
        a 0 (T^[n] z₀) (T^[n + 1] z₀) := by nlinarith [hT.2.2.2.2.1 0 (T^[n] z₀) (T^[n + 1] z₀)]
    nlinarith [orbitLyapunov_succ_le hT z₀ n, orbitLyapunov_eq_base_add k a T z₀ n]
  refine cauchySeq_of_summable_dist (summable_of_sum_range_le (fun _ ↦ dist_nonneg)
    (c := orbitLyapunov k a T z₀ 0 / ((1 - lam) * A)) fun N ↦ ?_)
  rw [le_div_iff₀' hprod_pos, Finset.mul_sum]
  calc ∑ n ∈ Finset.range N, (1 - lam) * A * dist (T^[n] z₀) (T^[n + 1] z₀)
      ≤ ∑ n ∈ Finset.range N, (orbitLyapunov k a T z₀ n - orbitLyapunov k a T z₀ (n + 1)) :=
        Finset.sum_le_sum fun n _ ↦ htele n
    _ = orbitLyapunov k a T z₀ 0 - orbitLyapunov k a T z₀ N := Finset.sum_range_sub' _ N
    _ ≤ orbitLyapunov k a T z₀ 0 := sub_le_self _ (orbitLyapunov_nonneg hT z₀ N)

/-- Vanishing-base regime ($a_0 \equiv 0$): any Picard-continuous almost polynomial contraction on
a nonempty complete metric space with $a_0 \equiv 0$ and a uniformly positive coefficient
$a_j \ge A > 0$ for $j \ge 1$ is a weakly Picard operator, regardless of the size of $L_0$. -/
theorem isWeaklyPicardOperator_of_zero_base {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} {lam : ℝ} {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ}
    {T : X → X} (hT : IsAlmostPolynomialContractionWith k lam L a T)
    (hpic : IsPicardContinuous T) {j : Fin (k + 1)} {A : ℝ} (hj : 1 ≤ (j : ℕ)) (hA : 0 < A)
    (ha : ∀ x y, A ≤ a j x y) (ha0 : ∀ x y, a 0 x y = 0) : IsWeaklyPicardOperator T := by
  refine isWeaklyPicardOperator_of_forall_cauchySeq hpic fun z₀ ↦
    cauchySeq_of_orbitLyapunov_decay hT hj hA ha hT.2.1.le hT.2.2.1 z₀ fun n ↦ ?_
  have hstep := orbitLyapunov_succ_le hT z₀ n
  rw [ha0] at hstep; rw [orbitLyapunov_eq_base_add k a T z₀ n, ha0]; linarith

/-- Sharp repaired fixed-point theorem for almost polynomial contractions: on a nonempty complete
metric space, if $T$ is Picard-continuous, $a_j(x, y) \ge A > 0$ for some $j \ge 1$, and one of
(1) $\lambda(1 + L_0) < 1$, (2) $j = 1$ and $\lambda(1 + L_0) \le 1$, or (3) $a_0 \equiv 0$ holds,
then $T$ is a weakly Picard operator. -/
theorem isWeaklyPicardOperator_repaired {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {k : ℕ} {lam : ℝ} {L : Fin (k + 1) → ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X}
    (hT : IsAlmostPolynomialContractionWith k lam L a T) (hpic : IsPicardContinuous T)
    {j : Fin (k + 1)} {A : ℝ} (hj : 1 ≤ (j : ℕ)) (hA : 0 < A) (ha : ∀ x y, A ≤ a j x y)
    (hrep : lam * (1 + L 0) < 1 ∨ ((j : ℕ) = 1 ∧ lam * (1 + L 0) ≤ 1) ∨ ∀ x y, a 0 x y = 0) :
    IsWeaklyPicardOperator T := by
  rcases hrep with hsub | ⟨hj1, hcrit⟩ | hzero
  · exact hT.isWeaklyPicardOperator_of_mul_add_lt_one hpic hj hA ha hsub
  · exact hT.isWeaklyPicardOperator_of_deg_one hpic hj1 hA ha hcrit
  · exact hT.isWeaklyPicardOperator_of_zero_base hpic hj hA ha hzero

end IsAlmostPolynomialContractionWith

end RepairedFixedPointTheorem

section ConstantCoefficients

/-- Constant-coefficient homogeneous almost polynomial contraction with degree $k \ge 1$,
contraction factor $\lambda \in (0, 1)$, positive weights $a : \mathrm{Fin}\,k \to (0, \infty)$,
and positive error parameters $L : \mathrm{Fin}\,k \to (0, \infty)$ satisfying
$\sum_{i=1}^k a_i d(Tx, Ty)^i \le \lambda \sum_{i=1}^k a_i (d(x, y)^i + L_i d(y, Tx)^i)$. -/
def IsConstAlmostPolynomialContractionWith {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (a L : Fin k → ℝ) (T : X → X) : Prop :=
  1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < L i) ∧
    ∀ x y, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
      lam * ∑ i : Fin k, a i * (dist x y ^ ((i : ℕ) + 1) + L i * dist y (T x) ^ ((i : ℕ) + 1))

/-- Explicit unapplied definition of `IsConstAlmostPolynomialContractionWith`. -/
lemma isConstAlmostPolynomialContractionWith_def {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (lam : ℝ) (a L : Fin k → ℝ) :
    (IsConstAlmostPolynomialContractionWith k lam a L : (X → X) → Prop) = fun T ↦
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < L i) ∧
        ∀ x y, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
          lam * ∑ i : Fin k,
            a i * (dist x y ^ ((i : ℕ) + 1) + L i * dist y (T x) ^ ((i : ℕ) + 1)) := by
  rfl

/-- Unfolding characterization of `IsConstAlmostPolynomialContractionWith`. -/
@[grind =] lemma isConstAlmostPolynomialContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} {lam : ℝ} {a L : Fin k → ℝ} {T : X → X} :
    IsConstAlmostPolynomialContractionWith k lam a L T ↔
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < L i) ∧
        ∀ x y, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
          lam * ∑ i : Fin k,
            a i * (dist x y ^ ((i : ℕ) + 1) + L i * dist y (T x) ^ ((i : ℕ) + 1)) := by rfl

/-- Existential predicate asserting that $T : X \to X$ satisfies
`IsConstAlmostPolynomialContractionWith` for some $k \ge 1$, $\lambda \in (0, 1)$, and positive
sequences $a, L : \mathrm{Fin}\,k \to (0, \infty)$. -/
def IsConstAlmostPolynomialContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (k : ℕ) (lam : ℝ) (a L : Fin k → ℝ), IsConstAlmostPolynomialContractionWith k lam a L T

/-- Explicit unapplied definition of `IsConstAlmostPolynomialContraction`. -/
lemma isConstAlmostPolynomialContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsConstAlmostPolynomialContraction : (X → X) → Prop) = fun T ↦
      ∃ (k : ℕ) (lam : ℝ) (a L : Fin k → ℝ),
        IsConstAlmostPolynomialContractionWith k lam a L T := by
  rfl

/-- Unfolding characterization of `IsConstAlmostPolynomialContraction`. -/
@[grind =] lemma isConstAlmostPolynomialContraction_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → X} : IsConstAlmostPolynomialContraction T ↔
      ∃ (k : ℕ) (lam : ℝ) (a L : Fin k → ℝ),
        IsConstAlmostPolynomialContractionWith k lam a L T := by rfl

namespace IsConstAlmostPolynomialContractionWith

/-- Packaging `IsConstAlmostPolynomialContractionWith` into
`IsConstAlmostPolynomialContraction`. -/
theorem isConstAlmostPolynomialContraction {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {a L : Fin k → ℝ} {T : X → X} (h : IsConstAlmostPolynomialContractionWith k lam a L T) :
    IsConstAlmostPolynomialContraction T := ⟨k, lam, a, L, h⟩

/-- Every constant-coefficient homogeneous almost polynomial contraction on a metric space is
automatically Picard-continuous. -/
theorem isPicardContinuous {X : Type*} [MetricSpace X] {k : ℕ} {lam : ℝ} {a L : Fin k → ℝ}
    {T : X → X} (hT : IsConstAlmostPolynomialContractionWith k lam a L T) :
    IsPicardContinuous T := by
  rw [isPicardContinuous_iff_dist_tendsto_zero]
  intro z u hzu
  let i₀ : Fin k := ⟨0, hT.1⟩
  have ha₀ : 0 < a i₀ := hT.2.2.2.1 i₀
  have hbound : ∀ q : ℕ, dist (T (T^[q] z)) (T u) ≤
      (lam / a i₀) * ∑ i : Fin k, a i *
        (dist (T^[q] z) u ^ ((i : ℕ) + 1) + L i * dist u (T (T^[q] z)) ^ ((i : ℕ) + 1)) :=
      fun q ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀' ha₀]
    calc a i₀ * dist (T (T^[q] z)) (T u)
        = a i₀ * dist (T (T^[q] z)) (T u) ^ ((i₀ : ℕ) + 1) := by simp [i₀]
      _ ≤ ∑ i : Fin k, a i * dist (T (T^[q] z)) (T u) ^ ((i : ℕ) + 1) :=
          Finset.single_le_sum
            (f := fun i : Fin k ↦ a i * dist (T (T^[q] z)) (T u) ^ ((i : ℕ) + 1))
            (fun i _ ↦ mul_nonneg (hT.2.2.2.1 i).le (pow_nonneg dist_nonneg _))
            (Finset.mem_univ i₀)
      _ ≤ lam * ∑ i : Fin k, a i *
            (dist (T^[q] z) u ^ ((i : ℕ) + 1) + L i * dist u (T (T^[q] z)) ^ ((i : ℕ) + 1)) :=
          hT.2.2.2.2.2 (T^[q] z) u
  have hzu_shift : Tendsto (fun q ↦ dist u (T (T^[q] z))) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hzu).congr fun q ↦ by rw [iterate_succ_apply', dist_comm]
  have hsum : ∀ s : Finset (Fin k), Tendsto (fun q ↦ ∑ i ∈ s, a i *
      (dist (T^[q] z) u ^ ((i : ℕ) + 1) + L i * dist u (T (T^[q] z)) ^ ((i : ℕ) + 1)))
      atTop (𝓝 0) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hp1 := hzu.pow ((i : ℕ) + 1)
      have hp2 := hzu_shift.pow ((i : ℕ) + 1)
      rw [zero_pow (Nat.succ_ne_zero i)] at hp1 hp2
      have hterm : Tendsto (fun q ↦ a i *
          (dist (T^[q] z) u ^ ((i : ℕ) + 1) + L i * dist u (T (T^[q] z)) ^ ((i : ℕ) + 1)))
          atTop (𝓝 0) := by simpa using (hp1.add (hp2.const_mul (L i))).const_mul (a i)
      simpa [Finset.sum_insert hi] using hterm.add ih
  have hrhs : Tendsto (fun q ↦ (lam / a i₀) * ∑ i : Fin k, a i *
      (dist (T^[q] z) u ^ ((i : ℕ) + 1) + L i * dist u (T (T^[q] z)) ^ ((i : ℕ) + 1)))
      atTop (𝓝 0) := by simpa using (hsum Finset.univ).const_mul (lam / a i₀)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hrhs

/-- Embedding a constant-coefficient homogeneous almost polynomial contraction into
`IsAlmostPolynomialContractionWith` by setting $a_0 \equiv 0$ and $L_0 = 1$. -/
theorem toIsAlmostPolynomialContractionWith {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
    {a L : Fin k → ℝ} {T : X → X} (hT : IsConstAlmostPolynomialContractionWith k lam a L T) :
    IsAlmostPolynomialContractionWith k lam (Fin.cases 1 L)
      (Fin.cases (fun _ _ ↦ 0) (fun i _ _ ↦ a i)) T :=
  ⟨hT.1, hT.2.1, hT.2.2.1, Fin.forall_fin_succ.mpr ⟨zero_lt_one, hT.2.2.2.2.1⟩,
    Fin.forall_fin_succ.mpr ⟨fun _ _ ↦ le_rfl, fun i _ _ ↦ (hT.2.2.2.1 i).le⟩,
    fun x y ↦ by simpa [Fin.sum_univ_succ] using hT.2.2.2.2.2 x y⟩

/-- Every constant-coefficient homogeneous almost polynomial contraction on a nonempty complete
metric space is a weakly Picard operator. -/
theorem isWeaklyPicardOperator {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {k : ℕ} {lam : ℝ} {a L : Fin k → ℝ} {T : X → X}
    (hT : IsConstAlmostPolynomialContractionWith k lam a L T) : IsWeaklyPicardOperator T :=
  hT.toIsAlmostPolynomialContractionWith.isWeaklyPicardOperator_of_zero_base
    hT.isPicardContinuous (j := ⟨1, Nat.succ_lt_succ hT.1⟩) le_rfl (hT.2.2.2.1 ⟨0, hT.1⟩)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl)

end IsConstAlmostPolynomialContractionWith

namespace IsConstAlmostPolynomialContraction

/-- Every mapping satisfying `IsConstAlmostPolynomialContraction` on a metric space is
Picard-continuous. -/
theorem isPicardContinuous {X : Type*} [MetricSpace X] {T : X → X}
    (hT : IsConstAlmostPolynomialContraction T) : IsPicardContinuous T :=
  let ⟨_, _, _, _, h⟩ := hT; h.isPicardContinuous

/-- Every mapping satisfying `IsConstAlmostPolynomialContraction` on a nonempty complete metric
space is a weakly Picard operator. -/
theorem isWeaklyPicardOperator {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsConstAlmostPolynomialContraction T) : IsWeaklyPicardOperator T :=
  let ⟨_, _, _, _, h⟩ := hT; h.isWeaklyPicardOperator

end IsConstAlmostPolynomialContraction

/-- At degree $k = 1$ with $a_1 = 1$ and $L_1 = \ell / \lambda$ (for $\lambda \in (0, 1)$ and
$\ell > 0$), `IsConstAlmostPolynomialContractionWith` is equivalent to Berinde's almost
contraction inequality $d(Tx, Ty) \le \lambda d(x, y) + \ell d(y, Tx)$. -/
theorem isConstAlmostPolynomialContractionWith_one_iff {X : Type*} [PseudoMetricSpace X]
    {lam l : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hl : 0 < l) {T : X → X} :
    IsConstAlmostPolynomialContractionWith 1 lam (fun _ ↦ 1) (fun _ ↦ l / lam) T ↔
      ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x) := by
  rw [isConstAlmostPolynomialContractionWith_iff]
  constructor
  · rintro ⟨_, _, _, _, _, h⟩ x y
    have hxy := h x y
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, one_mul] at hxy
    have hmul : lam * (dist x y + l / lam * dist y (T x)) =
        lam * dist x y + l * dist y (T x) := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hlam₀.ne']
    linarith
  · intro h
    refine ⟨le_rfl, hlam₀, hlam₁, fun _ ↦ zero_lt_one, fun _ ↦ div_pos hl hlam₀, fun x y ↦ ?_⟩
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, one_mul]
    have hmul : lam * (dist x y + l / lam * dist y (T x)) =
        lam * dist x y + l * dist y (T x) := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hlam₀.ne']
    linarith [h x y]

/-- Recovery of Berinde's almost contraction theorem as the $k = 1$ specialization of
`IsConstAlmostPolynomialContractionWith.isWeaklyPicardOperator`. -/
theorem isWeaklyPicardOperator_of_berinde_almost_contraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {lam l : ℝ} {T : X → X} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hl : 0 < l) (hT : ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x)) :
    IsWeaklyPicardOperator T :=
  ((isConstAlmostPolynomialContractionWith_one_iff hlam₀ hlam₁ hl).mpr hT).isWeaklyPicardOperator

end ConstantCoefficients

end Papers.arxiv_2406_03446
