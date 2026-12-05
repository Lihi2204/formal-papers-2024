module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2406_06707.EvaluationAndLibraries

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Benchmark Dynamical Systems, Library Realizations, and Expressibility Obstructions

Lean 4 formalization of the benchmark ODE systems from Section 5 (*Results*) and Appendix A
(*Insufficient Candidate Libraries*) of Teddy Meissner and Karl Glasner, *Simultaneous model
discovery and state estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06707.vanDerPolField`, `Papers.arxiv_2406_06707.vanDerPolTheta`:
  Van der Pol oscillator, exact $4$-term cubic/sextic library realization, and quadratic-library
  insufficiency (`vanDerPol_cubic_obstruction_four_points`, `vanDerPol_insufficient_library_p2`).
* `Papers.arxiv_2406_06707.lorenzField`, `Papers.arxiv_2406_06707.classicalLorenzField`,
  `Papers.arxiv_2406_06707.lorenzTheta`, `Papers.arxiv_2406_06707.classicalLorenzTheta`:
  compiled and classical Lorenz systems realized with support size $7$ for $p = 3, 4$.
* `Papers.arxiv_2406_06707.lorenz96Field`, `Papers.arxiv_2406_06707.lorenz96Fin5Field`,
  `Papers.arxiv_2406_06707.lorenz96Fin5Theta`: cyclic Lorenz-96 system with constant equilibrium,
  shift equivariance, and $20$-term realization in `monomialExponentsLe 5 2`.
* `Papers.arxiv_2406_06707.colpittsField`, `Papers.arxiv_2406_06707.evalColpittsLibrary`,
  `Papers.arxiv_2406_06707.colpittsTheta`, `Papers.arxiv_2406_06707.colpittsScaledTheta`:
  Colpitts oscillator, exponential-library realization and state-rescaling closure, and polynomial
  impossibility (`colpitts_not_realizable_mvPolynomial`, `colpitts_not_realizable_monomialMatrix`).

## Source correspondence

* , , ,
   (lines 760–790, 1124–1146): `vanDerPolField`,
  `vanDerPolTheta`, `evalMonomialMatrix_vanDerPolTheta`, `vanDerPol_insufficient_library_p2`.
* ,  (lines 841–870): `lorenzField`,
  `classicalLorenzField`, `evalMonomialMatrix_lorenzTheta_p3`, `evalMonomialMatrix_lorenzTheta_p4`.
* ,  (lines 911–943): `lorenz96Field`,
  `lorenz96Field_const`, `lorenz96Field_shift`, `evalMonomialMatrix_lorenz96Fin5Theta`.
* ,  (lines 993–1042): `colpittsField`,
  `evalColpittsLibrary_colpittsTheta`, `rescaleVectorField_colpittsField`,
  `colpitts_not_realizable_mvPolynomial`, `colpitts_not_realizable_monomialMatrix`.

## Formalization Notes

* In `\eqref{Eqn: Lorenz}` (lines 845–847 of `arXiv:2406.06707`), the compiled display writes
  $\dot{y} = x(\rho - z) + y$ and $\dot{z} = xy - \beta y$, whereas Lorenz (1963) has $-y$ and
  $-\beta z$; both `lorenzField` and `classicalLorenzField` are formalized with support count $7$.
* In `\eqref{Colpitts-Library}` (lines 1024–1030 of `arXiv:2406.06707`), the displayed basis has
  $\binom{3 + 2}{2} + 1 = 11$ columns ($33$ linear entries plus $a$; `card_colpitts_library`),
  whereas line 1030 writes $\theta \in \mathbb{R}^{3 \times 12}$ ($37$ parameters).
-/

public section

namespace Papers.arxiv_2406_06707

open scoped Matrix

noncomputable section

/-! ### Internal monomial and sparse-support helpers -/

private lemma eval_monomial_single {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.single i k) (1 : ℝ)) = x i ^ k := by
  rw [MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_single_index (h := fun n e ↦ x n ^ e) (pow_zero _)]

private lemma eval_monomial_add {d : ℕ} (x : Fin d → ℝ) (α β : Fin d →₀ ℕ) :
    MvPolynomial.eval x (MvPolynomial.monomial (α + β) (1 : ℝ)) =
      MvPolynomial.eval x (MvPolynomial.monomial α (1 : ℝ)) *
        MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℝ)) := by
  simp_rw [MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

private lemma single_mem_monomial {d p : ℕ} (i : Fin d) {k : ℕ} (hkp : k ≤ p) :
    Finsupp.single i k ∈ monomialExponentsLe d p := by
  rw [mem_monomialExponentsLe, Finsupp.univ_sum_single_apply]; exact hkp

private lemma add_single_mem_monomial {d p : ℕ} (i j : Fin d) {k l : ℕ} (hle : k + l ≤ p) :
    Finsupp.single i k + Finsupp.single j l ∈ monomialExponentsLe d p := by
  rw [mem_monomialExponentsLe]
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.univ_sum_single_apply]
  exact hle

private lemma single_mem_nonconst {d p : ℕ} (i : Fin d) {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    Finsupp.single i k ∈ nonconstMonomialExponentsLe d p := by
  rw [mem_nonconstMonomialExponentsLe_iff_one_le, Finsupp.univ_sum_single_apply]; exact ⟨hk, hkp⟩

private lemma add_single_mem_nonconst {d p : ℕ} (i j : Fin d) {k l : ℕ}
    (hpos : 1 ≤ k + l) (hle : k + l ≤ p) :
    Finsupp.single i k + Finsupp.single j l ∈ nonconstMonomialExponentsLe d p := by
  rw [mem_nonconstMonomialExponentsLe_iff_one_le]
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.univ_sum_single_apply]
  exact ⟨hpos, hle⟩

private def singleEntry {d : ℕ} {κ : Type*} [DecidableEq κ] (i : Fin d) (k : κ) (c : ℝ) :
    Matrix (Fin d) κ ℝ := Matrix.of fun i' k' ↦ if i' = i ∧ k' = k then c else 0

private lemma card_matrixSupport_sum_singleEntry {n d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : Fin n → Fin d × κ) (hp : Function.Injective p) (w : Fin n → ℝ) (hw : ∀ r, w r ≠ 0) :
    (matrixSupport (∑ r : Fin n, singleEntry (p r).1 (p r).2 (w r))).card = n := by
  let S : Finset (Fin d × κ) := Finset.univ.map ⟨p, hp⟩
  have hsupp : matrixSupport (∑ r : Fin n, singleEntry (p r).1 (p r).2 (w r)) = S := by
    ext ⟨i, k⟩; rw [mem_matrixSupport, Matrix.sum_apply]
    by_cases hmem : (i, k) ∈ S
    · rcases Finset.mem_map.mp hmem with ⟨r, _, hr⟩
      have hi : (p r).1 = i := congrArg Prod.fst hr
      have hk : (p r).2 = k := congrArg Prod.snd hr
      rw [Finset.sum_eq_single r]
      · simp [singleEntry, hi, hk, hw r, hmem]
      · intro s _ hsr; simp only [singleEntry, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨his, hks⟩
        exact absurd (hp (Prod.ext (his.symm.trans hi.symm) (hks.symm.trans hk.symm))) hsr
      · exact fun hnot ↦ absurd (Finset.mem_univ r) hnot
    · simp only [hmem, iff_false, not_not]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [singleEntry, Matrix.of_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩
      exact absurd (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩) hmem
  rw [hsupp, Finset.card_map, Finset.card_fin]

private lemma card_matrixSupport_sum_monomial {n d : ℕ} {L : Finset (Fin d →₀ ℕ)}
    (p : Fin n → Fin d × L) (hp : Function.Injective p) (w : Fin n → ℝ) (hw : ∀ r, w r ≠ 0) :
    (matrixSupport (∑ r : Fin n, monomialCoeff (p r).1 (p r).2 (w r))).card = n := by
  have heq : ∀ r, monomialCoeff (p r).1 (p r).2 (w r) = singleEntry (p r).1 (p r).2 (w r) := by
    intro r; ext i m; simp [singleEntry]
  simp_rw [heq]; exact card_matrixSupport_sum_singleEntry p hp w hw

/-! ### 1. Van der Pol oscillator and Appendix A library insufficiency -/

section VanDerPol

/-- Van der Pol vector field $(\dot{x}_0, \dot{x}_1) = (x_1, \mu (1 - x_0^2) x_1 - x_0)$. -/
def vanDerPolField (μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, μ * (1 - (x 0) ^ 2) * x 1 - x 0]

theorem vanDerPolField_def (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ x = ![x 1, μ * (1 - (x 0) ^ 2) * x 1 - x 0] := by rfl

@[simp] theorem vanDerPolField_apply_zero (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ x 0 = x 1 := by rfl

@[simp] theorem vanDerPolField_apply_one (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ x 1 = μ * (1 - (x 0) ^ 2) * x 1 - x 0 := by rfl

@[simp] theorem vanDerPolField_zero (μ : ℝ) : vanDerPolField μ 0 = 0 := by
  ext i; fin_cases i <;> simp [vanDerPolField]

private def vdpPairs {p : ℕ} (hp : 3 ≤ p) : Fin 4 → Fin 2 × nonconstMonomialExponentsLe 2 p :=
  ![(0, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 1, single_mem_nonconst 0 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 2 + Finsupp.single 1 1, add_single_mem_nonconst 0 1 (by omega) hp⟩)]

private lemma injective_vdpPairs {p : ℕ} (hp : 3 ≤ p) : Function.Injective (vdpPairs hp) := by
  let tag : Fin 2 × nonconstMonomialExponentsLe 2 p → ℕ × ℕ := fun q ↦ (q.1.1, q.2.1 0)
  have htag : ∀ r : Fin 4, tag (vdpPairs hp r) = ![(0, 0), (1, 1), (1, 0), (1, 2)] r := by
    intro r; fin_cases r <;> simp [tag, vdpPairs]
  intro r s hrs
  have h := congrArg tag hrs; rw [htag r, htag s] at h
  fin_cases r <;> fin_cases s <;> first | rfl | cases h

/-- Ground-truth coefficient matrix for `vanDerPolField` in `nonconstMonomialExponentsLe 2 p`
($p \ge 3$). -/
def vanDerPolThetaOfLe {p : ℕ} (hp : 3 ≤ p) (μ : ℝ) :
    Matrix (Fin 2) (nonconstMonomialExponentsLe 2 p) ℝ :=
  ∑ r : Fin 4, monomialCoeff (vdpPairs hp r).1 (vdpPairs hp r).2 (![1, -1, μ, -μ] r)

/-- Ground-truth Van der Pol coefficient matrix in the $18$-parameter cubic library ($p = 3$). -/
def vanDerPolTheta (μ : ℝ) : Matrix (Fin 2) (nonconstMonomialExponentsLe 2 3) ℝ :=
  vanDerPolThetaOfLe le_rfl μ

/-- Exact realization of `vanDerPolField μ` in every degree-$p$ nonconstant library ($p \ge 3$). -/
theorem evalMonomialMatrix_vanDerPolThetaOfLe {p : ℕ} (hp : 3 ≤ p) (μ : ℝ) (x : Fin 2 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 2 p) (vanDerPolThetaOfLe hp μ) x =
      vanDerPolField μ x := by
  ext i; rw [vanDerPolThetaOfLe, evalMonomialMatrix_sum, Fin.sum_univ_four]
  fin_cases i
  · simp [vdpPairs, eval_monomial_add, eval_monomial_single]
  · simp [vdpPairs, eval_monomial_add, eval_monomial_single]; ring

/-- Exact realization of `vanDerPolField μ` in the cubic ($p = 3$, $18$ parameters) and sextic
($p = 6$, $54$ parameters) libraries. -/
theorem evalMonomialMatrix_vanDerPolTheta (μ : ℝ) (x : Fin 2 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 2 3) (vanDerPolTheta μ) x =
      vanDerPolField μ x ∧
    evalMonomialMatrix (nonconstMonomialExponentsLe 2 6) (vanDerPolThetaOfLe (by omega) μ) x =
      vanDerPolField μ x :=
  ⟨evalMonomialMatrix_vanDerPolThetaOfLe le_rfl μ x,
    evalMonomialMatrix_vanDerPolThetaOfLe (by omega) μ x⟩

/-- For $\mu \ne 0$, `vanDerPolThetaOfLe hp μ` has exact active support cardinality $4$. -/
theorem card_matrixSupport_vanDerPolThetaOfLe {p : ℕ} (hp : 3 ≤ p) {μ : ℝ} (hμ : μ ≠ 0) :
    (matrixSupport (vanDerPolThetaOfLe hp μ)).card = 4 :=
  card_matrixSupport_sum_monomial (vdpPairs hp) (injective_vdpPairs hp) ![1, -1, μ, -μ]
    fun r ↦ by fin_cases r <;> simp [hμ]

/-- Exact active-term count $4$ for `vanDerPolTheta μ` when $\mu \ne 0$. -/
theorem card_matrixSupport_vanDerPolTheta {μ : ℝ} (hμ : μ ≠ 0) :
    (matrixSupport (vanDerPolTheta μ)).card = 4 :=
  card_matrixSupport_vanDerPolThetaOfLe le_rfl hμ

private lemma third_diff_quadratic_vanishes (P : MvPolynomial (Fin 2) ℝ)
    (hdeg : P.totalDegree ≤ 2) :
    let q : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![t, t] P
    q 2 - 3 * q 1 + 3 * q 0 - q (-1) = 0 := by
  intro q
  have hdiag : ∀ t : ℝ, q t = ∑ α ∈ P.support, P.coeff α * t ^ (α 0 + α 1) := by
    intro t; change MvPolynomial.eval ![t, t] P = _
    conv_lhs => rw [P.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow, Fin.prod_univ_two]; simp [pow_add]
  simp only [hdiag]
  have hlin : (∑ α ∈ P.support, P.coeff α * (2 : ℝ) ^ (α 0 + α 1)) -
      3 * (∑ α ∈ P.support, P.coeff α * (1 : ℝ) ^ (α 0 + α 1)) +
      3 * (∑ α ∈ P.support, P.coeff α * (0 : ℝ) ^ (α 0 + α 1)) -
      (∑ α ∈ P.support, P.coeff α * (-1 : ℝ) ^ (α 0 + α 1)) =
      ∑ α ∈ P.support, P.coeff α * ((2 : ℝ) ^ (α 0 + α 1) - 3 * (1 : ℝ) ^ (α 0 + α 1) +
        3 * (0 : ℝ) ^ (α 0 + α 1) - (-1 : ℝ) ^ (α 0 + α 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hlin]; refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hle : α 0 + α 1 ≤ 2 := by
    have hsup : (α.sum fun _ e ↦ e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hα
    have hsum : (α.sum fun _ e ↦ e) = α 0 + α 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  obtain hk | hk | hk : α 0 + α 1 = 0 ∨ α 0 + α 1 = 1 ∨ α 0 + α 1 = 2 := by omega
  all_goals rw [hk]; ring

/-- Four-point diagonal obstruction: for $\mu \ne 0$, no bivariate polynomial $P$ of degree
$\le 2$ matches component $1$ of `vanDerPolField μ` at $(0, 0), (1, 1), (-1, -1), (2, 2)$. -/
theorem vanDerPol_cubic_obstruction_four_points {μ : ℝ} (hμ : μ ≠ 0)
    (P : MvPolynomial (Fin 2) ℝ) (hdeg : P.totalDegree ≤ 2) :
    ¬ (MvPolynomial.eval ![0, 0] P = vanDerPolField μ ![0, 0] 1 ∧
       MvPolynomial.eval ![1, 1] P = vanDerPolField μ ![1, 1] 1 ∧
       MvPolynomial.eval ![-1, -1] P = vanDerPolField μ ![-1, -1] 1 ∧
       MvPolynomial.eval ![2, 2] P = vanDerPolField μ ![2, 2] 1) := by
  rintro ⟨h0, h1, hm1, h2⟩
  have hzero := third_diff_quadratic_vanishes P hdeg; dsimp only at hzero
  rw [h0, h1, hm1, h2] at hzero
  simp only [vanDerPolField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
  exact mul_ne_zero (by norm_num : (-6 : ℝ) ≠ 0) hμ (by linear_combination hzero)

/-- No bivariate polynomial vector field with `(P 1).totalDegree ≤ 2` realizes `vanDerPolField μ`
when $\mu \ne 0$. -/
theorem vanDerPol_not_realizable_totalDegree_le_two {μ : ℝ} (hμ : μ ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (hdeg : (P 1).totalDegree ≤ 2) :
    ∃ x : Fin 2 → ℝ, (fun i ↦ MvPolynomial.eval x (P i)) ≠ vanDerPolField μ x := by
  by_contra h; push Not at h
  exact vanDerPol_cubic_obstruction_four_points hμ (P 1) hdeg
    ⟨congr_fun (h ![0, 0]) 1, congr_fun (h ![1, 1]) 1,
      congr_fun (h ![-1, -1]) 1, congr_fun (h ![2, 2]) 1⟩

/-- Insufficiency of the full quadratic library `monomialExponentsLe 2 2` (including constant) for
`vanDerPolField μ` when $\mu \ne 0$. -/
theorem vanDerPol_insufficient_full_library_p2 {μ : ℝ} (hμ : μ ≠ 0)
    (θ : Matrix (Fin 2) (monomialExponentsLe 2 2) ℝ) :
    ∃ x : Fin 2 → ℝ, evalMonomialMatrix (monomialExponentsLe 2 2) θ x ≠ vanDerPolField μ x := by
  obtain ⟨x, hx⟩ := vanDerPol_not_realizable_totalDegree_le_two hμ
    (monomialMatrixToPoly (monomialExponentsLe 2 2) θ)
    (totalDegree_monomialMatrixToPoly_le Finset.Subset.rfl θ 1)
  exact ⟨x, fun heq ↦ hx (funext fun i ↦ by rw [eval_monomialMatrixToPoly, heq])⟩

/-- Insufficiency of the $10$-parameter nonconstant quadratic candidate library
`nonconstMonomialExponentsLe 2 2` for `vanDerPolField μ` when $\mu \ne 0$. -/
theorem vanDerPol_insufficient_library_p2 {μ : ℝ} (hμ : μ ≠ 0)
    (θ : Matrix (Fin 2) (nonconstMonomialExponentsLe 2 2) ℝ) :
    ∃ x : Fin 2 → ℝ,
      evalMonomialMatrix (nonconstMonomialExponentsLe 2 2) θ x ≠ vanDerPolField μ x := by
  obtain ⟨x, hx⟩ := vanDerPol_not_realizable_totalDegree_le_two hμ
    (monomialMatrixToPoly (nonconstMonomialExponentsLe 2 2) θ)
    (totalDegree_monomialMatrixToPoly_le (nonconstMonomialExponentsLe_subset 2 2) θ 1)
  exact ⟨x, fun heq ↦ hx (funext fun i ↦ by rw [eval_monomialMatrixToPoly, heq])⟩

end VanDerPol

/-! ### 2. Lorenz system -/

section Lorenz

/-- Lorenz vector field as written in the compiled manuscript:
$(\sigma(x_1 - x_0),\, x_0(\rho - x_2) + x_1,\, x_0 x_1 - \beta x_1)$. -/
def lorenzField (σ ρ β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (ρ - x 2) + x 1, x 0 * x 1 - β * x 1]

theorem lorenzField_def (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x =
      ![σ * (x 1 - x 0), x 0 * (ρ - x 2) + x 1, x 0 * x 1 - β * x 1] := by rfl

/-- Classical Lorenz (1963) vector field
$(\sigma(x_1 - x_0),\, x_0(\rho - x_2) - x_1,\, x_0 x_1 - \beta x_2)$. -/
def classicalLorenzField (σ ρ β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

theorem classicalLorenzField_def (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    classicalLorenzField σ ρ β x =
      ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] := by rfl

private def lorenzPairs {p : ℕ} (hp : 2 ≤ p) :
    Fin 7 → Fin 3 × nonconstMonomialExponentsLe 3 p :=
  ![(0, ⟨Finsupp.single 0 1, single_mem_nonconst 0 le_rfl (by omega)⟩),
    (0, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 1, single_mem_nonconst 0 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 1 + Finsupp.single 2 1, add_single_mem_nonconst 0 2 (by omega) hp⟩),
    (2, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (2, ⟨Finsupp.single 0 1 + Finsupp.single 1 1, add_single_mem_nonconst 0 1 (by omega) hp⟩)]

private def classicalLorenzPairs {p : ℕ} (hp : 2 ≤ p) :
    Fin 7 → Fin 3 × nonconstMonomialExponentsLe 3 p :=
  ![(0, ⟨Finsupp.single 0 1, single_mem_nonconst 0 le_rfl (by omega)⟩),
    (0, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 1, single_mem_nonconst 0 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 1 1, single_mem_nonconst 1 le_rfl (by omega)⟩),
    (1, ⟨Finsupp.single 0 1 + Finsupp.single 2 1, add_single_mem_nonconst 0 2 (by omega) hp⟩),
    (2, ⟨Finsupp.single 2 1, single_mem_nonconst 2 le_rfl (by omega)⟩),
    (2, ⟨Finsupp.single 0 1 + Finsupp.single 1 1, add_single_mem_nonconst 0 1 (by omega) hp⟩)]

private lemma injective_lorenzPairs {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (lorenzPairs hp) := by
  let tag : Fin 3 × nonconstMonomialExponentsLe 3 p → ℕ × ℕ × ℕ :=
    fun q ↦ (q.1.1, q.2.1 0, q.2.1 2)
  have htag : ∀ r : Fin 7, tag (lorenzPairs hp r) =
      ![(0, 1, 0), (0, 0, 0), (1, 1, 0), (1, 0, 0), (1, 1, 1), (2, 0, 0), (2, 1, 0)] r := by
    intro r; fin_cases r <;> simp [tag, lorenzPairs]
  intro r s hrs
  have h := congrArg tag hrs; rw [htag r, htag s] at h
  fin_cases r <;> fin_cases s <;> first | rfl | cases h

private lemma injective_classicalLorenzPairs {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (classicalLorenzPairs hp) := by
  let tag : Fin 3 × nonconstMonomialExponentsLe 3 p → ℕ × ℕ × ℕ :=
    fun q ↦ (q.1.1, q.2.1 0, q.2.1 2)
  have htag : ∀ r : Fin 7, tag (classicalLorenzPairs hp r) =
      ![(0, 1, 0), (0, 0, 0), (1, 1, 0), (1, 0, 0), (1, 1, 1), (2, 0, 1), (2, 1, 0)] r := by
    intro r; fin_cases r <;> simp [tag, classicalLorenzPairs]
  intro r s hrs
  have h := congrArg tag hrs; rw [htag r, htag s] at h
  fin_cases r <;> fin_cases s <;> first | rfl | cases h

/-- Ground-truth coefficient matrix for `lorenzField` in `nonconstMonomialExponentsLe 3 p`
($p \ge 2$). -/
def lorenzTheta {p : ℕ} (hp : 2 ≤ p) (σ ρ β : ℝ) :
    Matrix (Fin 3) (nonconstMonomialExponentsLe 3 p) ℝ :=
  ∑ r : Fin 7, monomialCoeff (lorenzPairs hp r).1 (lorenzPairs hp r).2
    (![-σ, σ, ρ, 1, -1, -β, 1] r)

/-- Ground-truth coefficient matrix for `classicalLorenzField` in
`nonconstMonomialExponentsLe 3 p` ($p \ge 2$). -/
def classicalLorenzTheta {p : ℕ} (hp : 2 ≤ p) (σ ρ β : ℝ) :
    Matrix (Fin 3) (nonconstMonomialExponentsLe 3 p) ℝ :=
  ∑ r : Fin 7, monomialCoeff (classicalLorenzPairs hp r).1 (classicalLorenzPairs hp r).2
    (![-σ, σ, ρ, -1, -1, -β, 1] r)

/-- Exact realization of `lorenzField` in `nonconstMonomialExponentsLe 3 p` ($p \ge 2$). -/
theorem evalMonomialMatrix_lorenzTheta {p : ℕ} (hp : 2 ≤ p) (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 p) (lorenzTheta hp σ ρ β) x =
      lorenzField σ ρ β x := by
  ext i; rw [lorenzTheta, evalMonomialMatrix_sum, Fin.sum_univ_seven]
  fin_cases i <;> simp [lorenzField, lorenzPairs, eval_monomial_add, eval_monomial_single] <;> ring

/-- Exact realization of `classicalLorenzField` in `nonconstMonomialExponentsLe 3 p` ($p \ge 2$). -/
theorem evalMonomialMatrix_classicalLorenzTheta {p : ℕ} (hp : 2 ≤ p) (σ ρ β : ℝ)
    (x : Fin 3 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 p) (classicalLorenzTheta hp σ ρ β) x =
      classicalLorenzField σ ρ β x := by
  ext i; rw [classicalLorenzTheta, evalMonomialMatrix_sum, Fin.sum_univ_seven]
  fin_cases i <;>
    simp [classicalLorenzField, classicalLorenzPairs, eval_monomial_add,
      eval_monomial_single] <;> ring

/-- Exact realization of both Lorenz variants in the $57$-parameter cubic library ($p = 3$). -/
theorem evalMonomialMatrix_lorenzTheta_p3 (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 3) (lorenzTheta (by omega) σ ρ β) x =
      lorenzField σ ρ β x ∧
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 3)
      (classicalLorenzTheta (by omega) σ ρ β) x = classicalLorenzField σ ρ β x :=
  ⟨evalMonomialMatrix_lorenzTheta (by omega) σ ρ β x,
    evalMonomialMatrix_classicalLorenzTheta (by omega) σ ρ β x⟩

/-- Exact realization of both Lorenz variants in the $102$-parameter quartic library ($p = 4$). -/
theorem evalMonomialMatrix_lorenzTheta_p4 (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 4) (lorenzTheta (by omega) σ ρ β) x =
      lorenzField σ ρ β x ∧
    evalMonomialMatrix (nonconstMonomialExponentsLe 3 4)
      (classicalLorenzTheta (by omega) σ ρ β) x = classicalLorenzField σ ρ β x :=
  ⟨evalMonomialMatrix_lorenzTheta (by omega) σ ρ β x,
    evalMonomialMatrix_classicalLorenzTheta (by omega) σ ρ β x⟩

/-- Whenever $\sigma, \rho, \beta \ne 0$, `lorenzTheta` and `classicalLorenzTheta` each have
exact active support size $7$. -/
theorem card_matrixSupport_lorenzTheta {p : ℕ} (hp : 2 ≤ p) {σ ρ β : ℝ}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
    (matrixSupport (lorenzTheta hp σ ρ β)).card = 7 ∧
      (matrixSupport (classicalLorenzTheta hp σ ρ β)).card = 7 :=
  ⟨card_matrixSupport_sum_monomial (lorenzPairs hp) (injective_lorenzPairs hp) _
      fun r ↦ by fin_cases r <;> simp [hσ, hρ, hβ],
    card_matrixSupport_sum_monomial (classicalLorenzPairs hp) (injective_classicalLorenzPairs hp) _
      fun r ↦ by fin_cases r <;> simp [hσ, hρ, hβ]⟩

/-- Active support count $7$ in the $57$-parameter cubic Lorenz library ($p = 3$). -/
theorem card_matrixSupport_lorenzTheta_p3 {σ ρ β : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
    (matrixSupport (lorenzTheta (p := 3) (by omega) σ ρ β)).card = 7 ∧
      (matrixSupport (classicalLorenzTheta (p := 3) (by omega) σ ρ β)).card = 7 :=
  card_matrixSupport_lorenzTheta (by omega) hσ hρ hβ

/-- Active support count $7$ in the $102$-parameter quartic Lorenz library ($p = 4$). -/
theorem card_matrixSupport_lorenzTheta_p4 {σ ρ β : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
    (matrixSupport (lorenzTheta (p := 4) (by omega) σ ρ β)).card = 7 ∧
      (matrixSupport (classicalLorenzTheta (p := 4) (by omega) σ ρ β)).card = 7 :=
  card_matrixSupport_lorenzTheta (by omega) hσ hρ hβ

end Lorenz

/-! ### 3. Lorenz-96 system -/

section Lorenz96

/-- Cyclic $N$-dimensional Lorenz-96 vector field
$\dot{x}_i = (x_{i+1} - x_{i-2}) x_{i-1} - x_i + F$ on `ZMod N`. -/
def lorenz96Field {N : ℕ} (F : ℝ) (x : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F

@[simp, grind =] theorem lorenz96Field_apply {N : ℕ} (F : ℝ) (x : ZMod N → ℝ) (i : ZMod N) :
    lorenz96Field F x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := by rfl

/-- Constant forcing state $(F, \dots, F)$ is an equilibrium of `lorenz96Field F`. -/
@[simp] theorem lorenz96Field_const {N : ℕ} (F : ℝ) :
    lorenz96Field (N := N) F (fun _ ↦ F) = 0 := by ext i; simp

/-- Cyclic shift equivariance of the Lorenz-96 vector field on `ZMod N`. -/
theorem lorenz96Field_shift {N : ℕ} (F : ℝ) (x : ZMod N → ℝ) (k i : ZMod N) :
    lorenz96Field F (fun j ↦ x (j + k)) i = lorenz96Field F x (i + k) := by
  simp only [lorenz96Field_apply]
  have h1 : i + 1 + k = i + k + 1 := by ring
  have h2 : i - 2 + k = i + k - 2 := by ring
  have h3 : i - 1 + k = i + k - 1 := by ring
  rw [h1, h2, h3]

/-- Five-dimensional Lorenz-96 vector field on `Fin 5`. -/
def lorenz96Fin5Field (F : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F

@[simp, grind =] theorem lorenz96Fin5Field_apply (F : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) :
    lorenz96Fin5Field F x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := by rfl

/-- Agreement between `lorenz96Fin5Field` on `Fin 5` and `lorenz96Field` on `ZMod 5`. -/
theorem lorenz96Fin5Field_eq_zmod (F : ℝ) (x : Fin 5 → ℝ) :
    lorenz96Fin5Field F x = lorenz96Field (N := 5) F x := by rfl

/-- Constant equilibrium $(F, F, F, F, F)$ of `lorenz96Fin5Field F`. -/
@[simp] theorem lorenz96Fin5Field_const (F : ℝ) :
    lorenz96Fin5Field F (fun _ ↦ F) = 0 := lorenz96Field_const (N := 5) F

private def l96RowTerm (i : Fin 5) : Fin 4 → monomialExponentsLe 5 2 :=
  ![⟨0, zero_mem_monomialExponentsLe 5 2⟩,
    ⟨Finsupp.single i 1, single_mem_monomial i (by omega)⟩,
    ⟨Finsupp.single (i + 1) 1 + Finsupp.single (i - 1) 1, add_single_mem_monomial _ _ le_rfl⟩,
    ⟨Finsupp.single (i - 2) 1 + Finsupp.single (i - 1) 1, add_single_mem_monomial _ _ le_rfl⟩]

private lemma injective_l96RowTerm (i : Fin 5) : Function.Injective (l96RowTerm i) := by
  have hne0 : i + 1 ≠ i := by fin_cases i <;> decide
  have hne1 : i + 1 ≠ i - 1 := by fin_cases i <;> decide
  have hne2 : i + 1 ≠ i - 2 := by fin_cases i <;> decide
  let tag : monomialExponentsLe 5 2 → ℕ × ℕ := fun m ↦ (∑ j, m.1 j, m.1 (i + 1))
  have htag : ∀ r : Fin 4, tag (l96RowTerm i r) = ![(0, 0), (1, 0), (2, 1), (2, 0)] r := by
    intro r; fin_cases r
    · simp [tag, l96RowTerm]
    · simp [tag, l96RowTerm, Finsupp.univ_sum_single_apply, Finsupp.single_eq_of_ne hne0]
    · simp [tag, l96RowTerm, Finset.sum_add_distrib, Finsupp.univ_sum_single_apply,
        Finsupp.single_eq_of_ne hne1]
    · simp [tag, l96RowTerm, Finset.sum_add_distrib, Finsupp.univ_sum_single_apply,
        Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
  intro r s hrs
  have h := congrArg tag hrs; rw [htag r, htag s] at h
  fin_cases r <;> fin_cases s <;> first | rfl | cases h

/-- Ground-truth coefficient matrix for `lorenz96Fin5Field F` in `monomialExponentsLe 5 2`. -/
def lorenz96Fin5Theta (F : ℝ) : Matrix (Fin 5) (monomialExponentsLe 5 2) ℝ :=
  ∑ p : Fin 5 × Fin 4, monomialCoeff p.1 (l96RowTerm p.1 p.2) (![F, -1, 1, -1] p.2)

/-- Exact realization of `lorenz96Fin5Field F` in `monomialExponentsLe 5 2` ($105$ parameters). -/
theorem evalMonomialMatrix_lorenz96Fin5Theta (F : ℝ) (x : Fin 5 → ℝ) :
    evalMonomialMatrix (monomialExponentsLe 5 2) (lorenz96Fin5Theta F) x =
      lorenz96Fin5Field F x := by
  ext j; rw [lorenz96Fin5Theta, evalMonomialMatrix_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, evalMonomialMatrix_monomialCoeff]
  rw [Finset.sum_eq_single j]
  · rw [Fin.sum_univ_four]
    simp [l96RowTerm, eval_monomial_add, eval_monomial_single]; ring
  · exact fun i _ hij ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hij.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Whenever $F \ne 0$, `lorenz96Fin5Theta F` has exact active support cardinality $20$. -/
theorem card_matrixSupport_lorenz96Fin5Theta {F : ℝ} (hF : F ≠ 0) :
    (matrixSupport (lorenz96Fin5Theta F)).card = 20 := by
  let e : Fin 20 ≃ Fin 5 × Fin 4 := (finCongr (by norm_num : 20 = 5 * 4)).trans finProdFinEquiv.symm
  let p : Fin 20 → Fin 5 × monomialExponentsLe 5 2 := fun k ↦ ((e k).1, l96RowTerm (e k).1 (e k).2)
  have hp : Function.Injective p := fun k₁ k₂ hk ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hk; dsimp only [p] at h1 h2
    rw [h1] at h2; exact e.injective (Prod.ext h1 (injective_l96RowTerm _ h2))
  have hsum : lorenz96Fin5Theta F =
      ∑ k : Fin 20, monomialCoeff (p k).1 (p k).2 (![F, -1, 1, -1] (e k).2) :=
    (Equiv.sum_comp e fun q ↦ monomialCoeff q.1 (l96RowTerm q.1 q.2) (![F, -1, 1, -1] q.2)).symm
  rw [hsum]
  exact card_matrixSupport_sum_monomial p hp _ fun k ↦ by
    generalize (e k).2 = r; fin_cases r <;> simp [hF]

end Lorenz96

/-! ### 4. Colpitts oscillator: exponential library realization vs. polynomial impossibility -/

section Colpitts

/-- Colpitts oscillator vector field
$(\alpha_C x_2,\, \eta(1 - \exp(a x_0) + x_2),\, -\gamma(x_0 + x_1) - q x_2)$. -/
def colpittsField (αC η γ q a : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![αC * x 2, η * (1 - Real.exp (a * x 0) + x 2), -γ * (x 0 + x 1) - q * x 2]

theorem colpittsField_def (αC η γ q a : ℝ) (x : Fin 3 → ℝ) :
    colpittsField αC η γ q a x =
      ![αC * x 2, η * (1 - Real.exp (a * x 0) + x 2), -γ * (x 0 + x 1) - q * x 2] := by rfl

@[simp] theorem colpittsField_zero (αC η γ q a : ℝ) :
    colpittsField αC η γ q a 0 = 0 := by ext i; fin_cases i <;> simp [colpittsField]

/-- Exponential-augmented Colpitts basis on `Option (monomialExponentsLe 3 2)`. -/
def colpittsBasis (a : ℝ) (k : Option (monomialExponentsLe 3 2)) (x : Fin 3 → ℝ) : ℝ :=
  match k with
  | some m => MvPolynomial.eval x (MvPolynomial.monomial m.1 1)
  | none => Real.exp (a * x 0)

@[simp] theorem colpittsBasis_some (a : ℝ) (m : monomialExponentsLe 3 2) (x : Fin 3 → ℝ) :
    colpittsBasis a (some m) x = MvPolynomial.eval x (MvPolynomial.monomial m.1 1) := by rfl

@[simp] theorem colpittsBasis_none (a : ℝ) (x : Fin 3 → ℝ) :
    colpittsBasis a none x = Real.exp (a * x 0) := by rfl

/-- Exact column count $11$ ($10$ quadratic monomials plus $\exp(a x_0)$) and $33$ linear entries
of `Option (monomialExponentsLe 3 2)`. -/
theorem card_colpitts_library :
    Fintype.card (Option (monomialExponentsLe 3 2)) = 11 ∧
      3 * Fintype.card (Option (monomialExponentsLe 3 2)) = 33 := by
  have h10 : (monomialExponentsLe 3 2).card = 10 := by rw [card_monomialExponentsLe]; rfl
  simp [Fintype.card_option, Fintype.card_coe, h10]

/-- Including the single nonlinear exponent parameter $a$, the displayed Colpitts candidate library
`Option (monomialExponentsLe 3 2)` has $34$ scalar parameters ($11 \ne 12$ columns and $34 \ne 37$
parameters). -/
theorem card_colpitts_total_params_ne_37 :
    3 * Fintype.card (Option (monomialExponentsLe 3 2)) + 1 = 34 ∧
      Fintype.card (Option (monomialExponentsLe 3 2)) ≠ 12 ∧
      3 * Fintype.card (Option (monomialExponentsLe 3 2)) + 1 ≠ 37 := by
  obtain ⟨h11, h33⟩ := card_colpitts_library
  omega

/-- Hadamard row-sum evaluation of the exponential-augmented Colpitts candidate library. -/
def evalColpittsLibrary (a : ℝ)
    (θ : Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∑ k : Option (monomialExponentsLe 3 2),
    (Matrix.of (fun (_ : Fin 3) k ↦ colpittsBasis a k x) ⊙ θ) i k

@[simp, grind =] theorem evalColpittsLibrary_apply (a : ℝ)
    (θ : Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    evalColpittsLibrary a θ x i =
      ∑ k : Option (monomialExponentsLe 3 2), colpittsBasis a k x * θ i k := by
  simp [evalColpittsLibrary]

private lemma sum_colpittsBasis_singleEntry (a : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3)
    (k : Option (monomialExponentsLe 3 2)) (c : ℝ) :
    (∑ k', colpittsBasis a k' x * singleEntry i k c j k') =
      if j = i then c * colpittsBasis a k x else 0 := by
  by_cases hj : j = i
  · subst hj; simp [singleEntry, mul_comm]
  · simp [singleEntry, hj]

private def colpittsPairs : Fin 7 → Fin 3 × Option (monomialExponentsLe 3 2) :=
  ![(0, some ⟨Finsupp.single 2 1, single_mem_monomial 2 (by omega)⟩),
    (1, some ⟨0, zero_mem_monomialExponentsLe 3 2⟩),
    (1, none),
    (1, some ⟨Finsupp.single 2 1, single_mem_monomial 2 (by omega)⟩),
    (2, some ⟨Finsupp.single 0 1, single_mem_monomial 0 (by omega)⟩),
    (2, some ⟨Finsupp.single 1 1, single_mem_monomial 1 (by omega)⟩),
    (2, some ⟨Finsupp.single 2 1, single_mem_monomial 2 (by omega)⟩)]

private lemma injective_colpittsPairs : Function.Injective colpittsPairs := by
  let tag : Fin 3 × Option (monomialExponentsLe 3 2) → ℕ × ℕ := fun q ↦
    (q.1.1, match q.2 with | none => 0 | some m => 1 + m.1 0 + 2 * m.1 1 + 4 * m.1 2)
  have htag : ∀ r : Fin 7,
      tag (colpittsPairs r) = ![(0, 5), (1, 1), (1, 0), (1, 5), (2, 2), (2, 3), (2, 5)] r := by
    intro r; fin_cases r <;> simp [tag, colpittsPairs]
  intro r s hrs
  have h := congrArg tag hrs; rw [htag r, htag s] at h
  fin_cases r <;> fin_cases s <;> first | rfl | cases h

/-- Ground-truth linear coefficient matrix for `colpittsField αC η γ q a`. -/
def colpittsTheta (αC η γ q : ℝ) : Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ :=
  ∑ r : Fin 7, singleEntry (colpittsPairs r).1 (colpittsPairs r).2 (![αC, η, -η, η, -γ, -γ, -q] r)

/-- Exact realization of `colpittsField αC η γ q a` in the exponential-augmented library. -/
theorem evalColpittsLibrary_colpittsTheta (αC η γ q a : ℝ) (x : Fin 3 → ℝ) :
    evalColpittsLibrary a (colpittsTheta αC η γ q) x = colpittsField αC η γ q a x := by
  ext j; rw [evalColpittsLibrary_apply, colpittsTheta]
  simp only [Matrix.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [sum_colpittsBasis_singleEntry, Fin.sum_univ_seven]
  fin_cases j <;> simp [colpittsField, colpittsPairs, eval_monomial_single] <;> ring

/-- Whenever $\alpha_C, \eta, \gamma, q \ne 0$, `colpittsTheta` has active support size $7$. -/
theorem card_matrixSupport_colpittsTheta {αC η γ q : ℝ}
    (hαC : αC ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hq : q ≠ 0) :
    (matrixSupport (colpittsTheta αC η γ q)).card = 7 :=
  card_matrixSupport_sum_singleEntry colpittsPairs injective_colpittsPairs _
    fun r ↦ by fin_cases r <;> simp [hαC, hη, hγ, hq]

/-- Rescaled Colpitts linear coefficient matrix under state normalization
$\bar{x}_i = x_i / s_i$. -/
def colpittsScaledTheta (s : Fin 3 → ℝ) (αC η γ q : ℝ) :
    Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ :=
  ∑ r : Fin 7, singleEntry (colpittsPairs r).1 (colpittsPairs r).2
    (![αC * s 2 / s 0, η / s 1, -η / s 1, η * s 2 / s 1,
      -(γ * s 0 / s 2), -(γ * s 1 / s 2), -q] r)

/-- State-rescaling closure of the Colpitts oscillator in the exponential-augmented library with
rescaled nonlinear parameter $a' = a s_0$. -/
theorem rescaleVectorField_colpittsField {s : Fin 3 → ℝ} (hs : ∀ i, s i ≠ 0)
    (αC η γ q a : ℝ) (xBar : Fin 3 → ℝ) :
    rescaleVectorField s (colpittsField αC η γ q a) xBar =
      evalColpittsLibrary (a * s 0) (colpittsScaledTheta s αC η γ q) xBar := by
  ext j; rw [rescaleVectorField_apply, evalColpittsLibrary_apply, colpittsScaledTheta]
  simp only [Matrix.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [sum_colpittsBasis_singleEntry, Fin.sum_univ_seven]
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2
  fin_cases j <;>
    simp [colpittsField, colpittsPairs, eval_monomial_single, mul_assoc] <;> field_simp <;> ring

/-- Closed-form inverse coefficient recovery on the exponential-augmented Colpitts library. -/
def recoverColpittsCoeffs (s : Fin 3 → ℝ)
    (θScaled : Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ) :
    Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ :=
  Matrix.of fun i k ↦
    match k with
    | some m => s i * (∏ j, s j ^ (-(m.1 j : ℤ))) * θScaled i (some m)
    | none => s i * θScaled i none

private lemma recoverColpittsCoeffs_singleEntry (s : Fin 3 → ℝ) (i : Fin 3)
    (k : Option (monomialExponentsLe 3 2)) (c : ℝ) :
    recoverColpittsCoeffs s (singleEntry i k c) =
      singleEntry i k (match k with
        | some m => s i * (∏ j, s j ^ (-(m.1 j : ℤ))) * c
        | none => s i * c) := by
  ext i' k'; cases k' <;> cases k <;>
    simp only [recoverColpittsCoeffs, singleEntry, Matrix.of_apply] <;>
    split_ifs <;> simp_all

/-- Applying `recoverColpittsCoeffs s` to `colpittsScaledTheta s αC η γ q` recovers
`colpittsTheta αC η γ q`. -/
theorem recoverColpittsCoeffs_colpittsScaledTheta {s : Fin 3 → ℝ} (hs : ∀ i, s i ≠ 0)
    (αC η γ q : ℝ) :
    recoverColpittsCoeffs s (colpittsScaledTheta s αC η γ q) = colpittsTheta αC η γ q := by
  have hsum : ∀ M : Fin 7 → Matrix (Fin 3) (Option (monomialExponentsLe 3 2)) ℝ,
      recoverColpittsCoeffs s (∑ r, M r) = ∑ r, recoverColpittsCoeffs s (M r) := by
    intro M; ext i k; cases k <;>
      simp [recoverColpittsCoeffs, Matrix.sum_apply, Finset.mul_sum]
  rw [colpittsScaledTheta, colpittsTheta, hsum]
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [recoverColpittsCoeffs_singleEntry]; congr 1
  fin_cases r <;> (simp [colpittsPairs, Fin.prod_univ_three]; field_simp)

private lemma not_exists_polynomial_eq_exp_const_mul {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t = Real.exp (a * t) := by
  rintro ⟨Q, hQ⟩
  let n : ℕ := Q.natDegree + 1
  have hexp : iteratedDeriv n (fun t : ℝ ↦ Real.exp (a * t)) 0 = a ^ n := by
    rw [iteratedDeriv_exp_const_mul]; simp
  have hfun : (fun t : ℝ ↦ Real.exp (a * t)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range n, Q.coeff k * t ^ k :=
    funext fun t ↦ by rw [← hQ t, Polynomial.eval_eq_sum_range]
  have hpoly : iteratedDeriv n (fun t : ℝ ↦ ∑ k ∈ Finset.range n, Q.coeff k * t ^ k) 0 = 0 := by
    rw [iteratedDeriv_fun_sum fun k _ ↦
      (contDiffAt_const (c := Q.coeff k)).mul (contDiffAt_fun_id.pow k)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnk : n ≠ k := Nat.ne_of_gt (Finset.mem_range.mp hk)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnk]
    simp
  rw [hfun, hpoly] at hexp
  exact pow_ne_zero n ha hexp.symm

private lemma eval_restrict_first_axis (P : MvPolynomial (Fin 3) ℝ) (t : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0, 0] P).eval t =
      MvPolynomial.eval ![t, 0, 0] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ih]
    fin_cases i <;> simp

/-- Polynomial impossibility for Colpitts: when $\eta \ne 0$ and $a \ne 0$, no polynomial vector
field $P : \mathrm{Fin}\,3 \to \mathbb{R}[x_0, x_1, x_2]$ agrees everywhere with `colpittsField`. -/
theorem colpitts_not_realizable_mvPolynomial {αC η γ q a : ℝ} (hη : η ≠ 0) (ha : a ≠ 0)
    (P : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    ∃ x : Fin 3 → ℝ, (fun i ↦ MvPolynomial.eval x (P i)) ≠ colpittsField αC η γ q a x := by
  by_contra h; push Not at h
  let R : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0, 0] (P 1)
  let Q : Polynomial ℝ := 1 - Polynomial.C η⁻¹ * R
  refine not_exists_polynomial_eq_exp_const_mul ha ⟨Q, fun t ↦ ?_⟩
  have ht : MvPolynomial.eval ![t, 0, 0] (P 1) = η * (1 - Real.exp (a * t) + 0) := by
    simpa [colpittsField] using congr_fun (h ![t, 0, 0]) 1
  have hR : R.eval t = η * (1 - Real.exp (a * t)) := by
    rw [show R.eval t = MvPolynomial.eval ![t, 0, 0] (P 1) from eval_restrict_first_axis (P 1) t,
      ht, add_zero]
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    hR]
  rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul]; ring

/-- Linear monomial-library impossibility for Colpitts: when $\eta \ne 0$ and $a \ne 0$, no finite
monomial library $L \subseteq \mathbb{N}_0^3$ of any degree represents `colpittsField`. -/
theorem colpitts_not_realizable_monomialMatrix {αC η γ q a : ℝ} (hη : η ≠ 0) (ha : a ≠ 0)
    (L : Finset (Fin 3 →₀ ℕ)) (θ : Matrix (Fin 3) L ℝ) :
    ∃ x : Fin 3 → ℝ, evalMonomialMatrix L θ x ≠ colpittsField αC η γ q a x := by
  obtain ⟨x, hx⟩ := colpitts_not_realizable_mvPolynomial (αC := αC) (γ := γ) (q := q) hη ha
    (monomialMatrixToPoly L θ)
  exact ⟨x, fun heq ↦ hx (funext fun i ↦ by rw [eval_monomialMatrixToPoly, heq])⟩

end Colpitts

end

end Papers.arxiv_2406_06707
