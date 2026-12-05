module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arseny Mingajev, "On the polynomial
   equation $P(Q(x_1,\ldots,x_m))=Q(P(x_1),\ldots,P(x_m))$", arXiv:2412.10465,
   https://arxiv.org/abs/2412.10465v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Papers.arxiv_2412_10465.Defs
public import TauCeti.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Counterexamples to Source Claims and Proof Steps

This module constructs explicit polynomial counterexamples demonstrating the false statements and
invalid proof steps in the source manuscript `arXiv:2412.10465v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_10465.lemma_1_1_counterexample`: $P(x) = x + 1$ has $\deg P > 0$ yet is not
  affinely conjugate to any polynomial vanishing at $0$.
* `Papers.arxiv_2412_10465.lemma_2_2_multiplicity_counterexample`: $(x^2, x_0^3 x_1^5)$ lies in
  $\mathscr{S}_2$ and is nondegenerate, yet the leading coefficient in $x_0$ has unique root $0$
  of multiplicity $5 \neq 3 = \deg_{x_0} Q$.
* `Papers.arxiv_2412_10465.lemma_2_2_nonmonic_counterexample`: $(2 x^2, 2 x_0 x_1)$ lies in
  $\mathscr{S}_2$, is nondegenerate, and has leading coefficient $2 x_1$ vanishing uniquely at
  $r_0 = 0$, yet $P(y) \neq (y - r_0)^n + r_0$ because $P$ is not monic.
* `Papers.arxiv_2412_10465.lemma_3_3_counterexample_one`: for $k = 1$, $P(y) = y^2 + 2y$ and
  $Q(x_0) = x_0 + 1$ satisfy the hypotheses of Lemma 3.3, yet $Q$ is not affinely conjugate to any
  monomial.
* `Papers.arxiv_2412_10465.lemma_3_3_counterexample_two`: for $k = 2$, $P(y) = y^2 + 2y$ and
  $Q(x_0, x_1) = (x_0 + 1)(x_1 + 1)$ satisfy the hypotheses of Lemma 3.3, yet $Q$ is not affinely
  conjugate to any monomial.
* `Papers.arxiv_2412_10465.proof_gap_line269_counterexample`: $Q = x_0^2 + x_1 + x_0 x_1$ is
  nondegenerate with constant leading coefficient in $x_0$, yet any decomposition
  $f(x_0) + g(x_1) + x_0 x_1 q$ violates $\min(\deg f, \deg g) > 1$ and
  $\deg_{x_1} q < \deg g - 1$.
* `Papers.arxiv_2412_10465.proof_gap_eq31_deg_zero_counterexample`: for $\nu = 3$,
  $P(x) = x^2 + 2x$ and $Q(x_0, x_1, x_2) = (x_0 + 1)(x_1 + 1) - 1$ satisfy all hypotheses of
  Theorem 1.2 and Lemma 1.1 with $m = \deg_{x_2} Q = 0$ and nonconstant $Q_0$, yet equating
  maximal powers of $x_2$ does not yield $Q_0^n = Q_0(P(x_0), P(x_1))$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2412.10465v1`):

* Section 1, Lemma 1.1 (`\label{lemma: 11}`, lines 200–209): `lemma_1_1_counterexample`.
* Section 2, Lemma 2.1 proof gap (lines 265–270): `proof_gap_line269_counterexample`.
* Section 2, Lemma 2.2 (lines 312–339):
  `lemma_2_2_multiplicity_counterexample`, `lemma_2_2_nonmonic_counterexample`.
* Section 3, equation `\eqref{3.1}` derivation gap (lines 448–452):
  `proof_gap_eq31_deg_zero_counterexample`.
* Section 3, Lemma 3.3 (`\label{lemma: 3.3}`, lines 457–459):
  `lemma_3_3_counterexample_one`, `lemma_3_3_counterexample_two`.

## Formalization Notes

* Lemma 1.1 (lines 200–209) fails when $\deg P = 1$ and the linear coefficient is $1$, as shown by
  $P(x) = x + 1$.
* Lemma 2.2 (lines 312–339) falsely asserts that the unique root of $Q_m$ has multiplicity $m$
  and omits the monicity hypothesis on $P$ before concluding $P(y) = (y - r_0)^n + r_0$.
* Lemma 3.3 (lines 457–459) fails for every $k \ge 1$: equation `\eqref{3.1}` alone admits shifted
  monomials $\prod_i (x_i - r_0)^{\alpha_i}$, which are not affinely conjugate to monomials via
  `conjMvPoly` when $r_0 \neq 0$.
* Two intermediate proof steps omit edge-case hypotheses: the decomposition bounds at line 269
  (when only one variable's leading coefficient is constant) and the derivation of `\eqref{3.1}`
  at lines 448–452 (when $\deg_{x_\nu} Q = 0$).
-/

public section

namespace Papers.arxiv_2412_10465

private lemma eval_polynomial_aeval {ν : ℕ} (x : Fin ν → ℂ) (R : MvPolynomial (Fin ν) ℂ)
    (P : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval R P) = P.eval (MvPolynomial.eval x R) :=
  (Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) R P).symm

private lemma eval_bind₁_aeval_X {ν : ℕ} (x : Fin ν → ℂ) (P : Polynomial ℂ)
    (Q : MvPolynomial (Fin ν) ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) =
      MvPolynomial.eval (fun i ↦ P.eval (x i)) Q := by
  change (MvPolynomial.aeval x) _ = (MvPolynomial.aeval _) Q
  rw [MvPolynomial.aeval_bind₁]
  exact congrArg (MvPolynomial.aeval · Q) (funext fun i ↦ by
    change MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) P) = P.eval (x i)
    rw [eval_polynomial_aeval, MvPolynomial.eval_X])

private lemma totalDegree_pos_of_eval_ne {ν : ℕ} {Q : MvPolynomial (Fin ν) ℂ} (x y : Fin ν → ℂ)
    (hne : MvPolynomial.eval x Q ≠ MvPolynomial.eval y Q) : 1 ≤ Q.totalDegree := by
  by_contra hlt
  have hC : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact hne (by rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C])

private lemma notUnivariate_fin2_of_eval_ne {Q : MvPolynomial (Fin 2) ℂ}
    (h0 : MvPolynomial.eval ![1, 0] Q ≠ MvPolynomial.eval ![1, 1] Q)
    (h1 : MvPolynomial.eval ![0, 1] Q ≠ MvPolynomial.eval ![1, 1] Q) :
    NotUnivariate Q := by
  rw [notUnivariate_def]
  intro i ⟨f, hf⟩
  fin_cases i <;> [apply h0; apply h1] <;>
    rw [hf, eval_polynomial_aeval, eval_polynomial_aeval] <;> simp

/-- Counterexample to the first part of Lemma 1.1 (`main.tex` lines 200–209): $P(x) = x + 1$
has `0 < P.natDegree`, yet `(conjPoly e P).eval 0 ≠ 0` for every affine bijection `e`. -/
theorem lemma_1_1_counterexample :
    let P : Polynomial ℂ := Polynomial.X + 1
    0 < P.natDegree ∧ ∀ e : ℂ ≃ᵃ[ℂ] ℂ, (conjPoly e P).eval 0 ≠ 0 := by
  intro P
  refine ⟨?_, fun e ↦ ?_⟩
  · have hdeg : P.natDegree = 1 := by dsimp [P]; compute_degree!
    omega
  · obtain ⟨a, b, ha, rfl⟩ := affineEquiv_eq_mkAff e
    rw [eval_conjPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      mkAff_symm_apply, mkAff_apply]
    have hval : a * (a⁻¹ * (0 - b) + 1) + b = a := by field_simp [ha]; ring
    rw [hval]
    exact ha

/-- Counterexample to the multiplicity assertion in Lemma 2.2 (`main.tex` line 312):
$(x^2, x_0^3 x_1^5)$ lies in $\mathscr{S}_2$ with `1 < P.natDegree` and `NotUnivariate Q`, yet
the leading coefficient in $x_0$ is $x_0^5$, whose root $0$ has multiplicity $5 \neq 3$. -/
theorem lemma_2_2_multiplicity_counterexample :
    let P : Polynomial ℂ := Polynomial.X ^ 2
    let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 5
    let Qpoly : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv' ℂ 0 Q
    let Qm : Polynomial ℂ :=
      (MvPolynomial.finSuccEquiv ℂ 0 Qpoly.leadingCoeff).map
        (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingHom
    (P, Q) ∈ commPairSet 2 ∧
      1 < P.natDegree ∧
      NotUnivariate Q ∧
      Qpoly.natDegree = 3 ∧
      Qpoly.leadingCoeff = MvPolynomial.X 0 ^ 5 ∧
      Qpoly.leadingCoeff.totalDegree = 5 ∧
      Qm.rootMultiplicity 0 = 5 ∧
      Qm.rootMultiplicity 0 ≠ Qpoly.natDegree ∧
      Qpoly.leadingCoeff.totalDegree ≠ Qpoly.natDegree := by
  intro P Q Qpoly Qm
  have hdegP : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hQpoly_eq : Qpoly = Polynomial.C (MvPolynomial.X 0 ^ 5) * Polynomial.X ^ 3 := by
    have hsucc : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := by decide
    simp only [Qpoly, Q, map_mul, map_pow, MvPolynomial.finSuccEquiv'_X_self]
    rw [hsucc, MvPolynomial.finSuccEquiv'_X_succAbove, ← map_pow, mul_comm]
  have hcoeff_ne : (MvPolynomial.X (0 : Fin 1) ^ 5 : MvPolynomial (Fin 1) ℂ) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℂ))) h0
  have hQpoly_deg : Qpoly.natDegree = 3 := by
    rw [hQpoly_eq, Polynomial.natDegree_C_mul_X_pow 3 _ hcoeff_ne]
  have hQpoly_lc : Qpoly.leadingCoeff = MvPolynomial.X 0 ^ 5 := by
    rw [hQpoly_eq, Polynomial.leadingCoeff_C_mul_X_pow]
  have hlc_tot : Qpoly.leadingCoeff.totalDegree = 5 := by
    rw [hQpoly_lc, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.totalDegree_monomial _ one_ne_zero]
    simp
  have hQm_eq : Qm = Polynomial.X ^ 5 := by
    simp only [Qm, hQpoly_lc, map_pow, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_pow,
      Polynomial.map_X]
  have hQm_mult : Qm.rootMultiplicity 0 = 5 := by
    rw [hQm_eq, show (Polynomial.X : Polynomial ℂ) ^ 5 = (Polynomial.X - Polynomial.C 0) ^ 5 by
      simp, Polynomial.rootMultiplicity_X_sub_C_pow]
  refine ⟨?_, by omega, notUnivariate_fin2_of_eval_ne (by simp [Q]) (by simp [Q]),
    hQpoly_deg, hQpoly_lc, hlc_tot, hQm_mult, by omega, by omega⟩
  rw [mem_commPairSet_iff, polyCommEq_iff_eval]
  refine ⟨by omega, totalDegree_pos_of_eval_ne ![0, 0] ![1, 1] (by simp [Q]), fun x ↦ ?_⟩
  simp only [P, Q, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, MvPolynomial.eval_X]
  ring

/-- Counterexample to the non-monic conclusion in Lemma 2.2 (`main.tex` line 312):
$(2 x^2, 2 x_0 x_1)$ lies in $\mathscr{S}_2$ with `1 < P.natDegree`, `NotUnivariate Q`, and
leading coefficient in $x_0$ vanishing uniquely at $0$, yet $P(x) \neq x^2$. -/
theorem lemma_2_2_nonmonic_counterexample :
    let P : Polynomial ℂ := Polynomial.C 2 * Polynomial.X ^ 2
    let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1
    (P, Q) ∈ commPairSet 2 ∧
      1 < P.natDegree ∧
      NotUnivariate Q ∧
      (∀ r : ℂ, MvPolynomial.eval (fun _ ↦ r)
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff = 0 ↔ r = 0) ∧
      P ≠ (Polynomial.X - Polynomial.C 0) ^ P.natDegree + Polynomial.C 0 := by
  intro P Q
  have hdegP : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hQpoly_eq : MvPolynomial.finSuccEquiv' ℂ 0 Q =
      Polynomial.C (MvPolynomial.C 2 * MvPolynomial.X 0) * Polynomial.X := by
    have hsucc : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := by decide
    simp only [Q, map_mul, MvPolynomial.finSuccEquiv'_C, MvPolynomial.finSuccEquiv'_X_self]
    rw [hsucc, MvPolynomial.finSuccEquiv'_X_succAbove, mul_assoc, mul_comm Polynomial.X,
      ← mul_assoc, ← map_mul]
  have hlc_eq : (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff =
      MvPolynomial.C 2 * MvPolynomial.X 0 := by
    rw [hQpoly_eq, Polynomial.leadingCoeff_C_mul_X]
  refine ⟨?_, by omega, notUnivariate_fin2_of_eval_ne (by simp [Q]) (by simp [Q]), ?_, ?_⟩
  · rw [mem_commPairSet_iff, polyCommEq_iff_eval]
    refine ⟨by omega, totalDegree_pos_of_eval_ne ![0, 0] ![1, 1] (by simp [Q]), fun x ↦ ?_⟩
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  · intro r
    rw [hlc_eq]
    simp
  · intro hP
    have h1 := congrArg (Polynomial.eval 1) hP
    simp [P, hdegP] at h1

private lemma x2_add_2x_props :
    (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X).natDegree = 2 ∧
      (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X).eval 0 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X).natDegree = 2 := by
    compute_degree!
  refine ⟨hdeg, ?_, by simp⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg]; simp

/-- Counterexample to Lemma 3.3 (`main.tex` lines 457–459) for $k = 1$: $P(y) = y^2 + 2y$ and
$Q(x_0) = x_0 + 1$ satisfy all stated hypotheses of Lemma 3.3, yet $Q$ is not affinely conjugate
to any monomial $c x^\alpha$. -/
theorem lemma_3_3_counterexample_one :
    let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
    let Q : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0 + 1
    1 ≤ Q.totalDegree ∧
      P.eval 0 = 0 ∧
      1 < P.natDegree ∧
      P.Monic ∧
      Q ^ P.natDegree = MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q ∧
      ∀ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin 1 →₀ ℕ),
        conjMvPoly e Q ≠ MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  intro P Q
  have hdegP : P.natDegree = 2 := x2_add_2x_props.1
  refine ⟨totalDegree_pos_of_eval_ne (fun _ ↦ 0) (fun _ ↦ 1) (by simp [Q]),
    x2_add_2x_props.2.2, by omega, x2_add_2x_props.2.1, ?_, ?_⟩
  · refine MvPolynomial.funext fun x ↦ ?_
    rw [MvPolynomial.eval_pow, eval_bind₁_aeval_X, hdegP]
    simp only [P, Q, map_add, MvPolynomial.eval_X, map_one, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  · intro e c α hmon
    obtain ⟨a, b, ha, rfl⟩ := affineEquiv_eq_mkAff e
    have heval : ∀ z : ℂ, z + a = c * z ^ (α 0) := fun z ↦ by
      have hz := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ z)) hmon
      rw [eval_conjMvPoly, map_add, MvPolynomial.eval_X, map_one, mkAff_symm_apply,
        mkAff_apply] at hz
      have hL : a * (a⁻¹ * (z - b) + 1) + b = z + a := by field_simp [ha]; ring
      have hR : MvPolynomial.eval (fun _ : Fin 1 ↦ z)
          (MvPolynomial.C c * MvPolynomial.monomial α 1) = c * z ^ (α 0) := by
        simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp
      rwa [hL, hR] at hz
    have h0 := heval 0; have h1 := heval 1
    by_cases hα0 : α 0 = 0
    · rw [hα0, pow_zero, mul_one] at h0 h1
      exact one_ne_zero (by linear_combination h1 - h0)
    · rw [zero_pow hα0, mul_zero, zero_add] at h0
      exact ha h0

/-- Counterexample to Lemma 3.3 (`main.tex` lines 457–459) for $k = 2$: $P(y) = y^2 + 2y$ and
$Q(x_0, x_1) = (x_0 + 1)(x_1 + 1)$ satisfy all stated hypotheses of Lemma 3.3, yet $Q$ is not
affinely conjugate to any monomial $c x^\alpha$. -/
theorem lemma_3_3_counterexample_two :
    let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
    let Q : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)
    1 ≤ Q.totalDegree ∧
      P.eval 0 = 0 ∧
      1 < P.natDegree ∧
      P.Monic ∧
      Q ^ P.natDegree = MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q ∧
      ∀ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin 2 →₀ ℕ),
        conjMvPoly e Q ≠ MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  intro P Q
  have hdegP : P.natDegree = 2 := x2_add_2x_props.1
  refine ⟨totalDegree_pos_of_eval_ne ![0, 0] ![1, 0] (by simp [Q]),
    x2_add_2x_props.2.2, by omega, x2_add_2x_props.2.1, ?_, ?_⟩
  · refine MvPolynomial.funext fun x ↦ ?_
    rw [MvPolynomial.eval_pow, eval_bind₁_aeval_X, hdegP]
    simp only [P, Q, map_mul, map_add, MvPolynomial.eval_X, map_one, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  · intro e c α hmon
    obtain ⟨a, b, ha, rfl⟩ := affineEquiv_eq_mkAff e
    have heval : ∀ z₀ z₁ : ℂ,
        a⁻¹ * (z₀ - (b - a)) * (z₁ - (b - a)) + b = c * z₀ ^ (α 0) * z₁ ^ (α 1) := by
      intro z₀ z₁
      have hz := congrArg (MvPolynomial.eval ![z₀, z₁]) hmon
      simp only [eval_conjMvPoly, Q, map_mul, map_add, MvPolynomial.eval_X, map_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, mkAff_symm_apply, mkAff_apply] at hz
      have hL : a * ((a⁻¹ * (z₀ - b) + 1) * (a⁻¹ * (z₁ - b) + 1)) + b =
          a⁻¹ * (z₀ - (b - a)) * (z₁ - (b - a)) + b := by field_simp [ha]; ring
      have hR : (MvPolynomial.eval ![z₀, z₁]) (MvPolynomial.C c) *
          (MvPolynomial.eval ![z₀, z₁]) (MvPolynomial.monomial α 1) =
          c * z₀ ^ (α 0) * z₁ ^ (α 1) := by
        simp only [MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [mul_assoc]
      rwa [hL, hR] at hz
    have h00 := heval 0 0; have h10 := heval 1 0
    have h01 := heval 0 1; have h11 := heval 1 1
    have hα0 : α 0 ≠ 0 := fun hz ↦ by
      rw [hz, pow_zero, mul_one] at h00 h10 h01 h11
      exact inv_ne_zero ha (by linear_combination h11 - h10 - h01 + h00)
    have hα1 : α 1 ≠ 0 := fun hz ↦ by
      rw [hz, pow_zero, mul_one] at h00 h10 h01 h11
      exact inv_ne_zero ha (by linear_combination h11 - h10 - h01 + h00)
    rw [zero_pow hα0, mul_zero, zero_mul] at h00
    rw [zero_pow hα1, mul_zero] at h10
    have hba : b - a = 0 :=
      (mul_eq_zero.mp (by linear_combination h00 - h10)).resolve_left (inv_ne_zero ha)
    rw [hba, sub_zero, sub_eq_zero.mp hba] at h00
    simp only [mul_zero, zero_add] at h00
    exact ha h00

/-- Counterexample to the proof step at `main.tex` line 269:
$Q = x_0^2 + x_1 + x_0 x_1$ is nondegenerate and has constant leading coefficient $1$ in $x_0$,
yet no decomposition $Q = f(x_0) + g(x_1) + x_0 x_1 q$ satisfies $\min(\deg f, \deg g) > 1$ or
$\deg_{x_1} q < \deg g - 1$. -/
theorem proof_gap_line269_counterexample :
    let Q : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1
    let f : Polynomial ℂ := Polynomial.X ^ 2
    let g : Polynomial ℂ := Polynomial.X
    let q : MvPolynomial (Fin 2) ℂ := 1
    NotUnivariate Q ∧
      (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff = 1 ∧
      Q = Polynomial.aeval (MvPolynomial.X 0) f + Polynomial.aeval (MvPolynomial.X 1) g +
        MvPolynomial.X 0 * MvPolynomial.X 1 * q ∧
      min f.natDegree g.natDegree = 1 ∧
      MvPolynomial.degreeOf 1 q = 0 ∧
      ¬ (MvPolynomial.degreeOf 1 q < g.natDegree - 1) ∧
      (∀ (f' g' : Polynomial ℂ) (q' : MvPolynomial (Fin 2) ℂ),
        Q = Polynomial.aeval (MvPolynomial.X 0) f' + Polynomial.aeval (MvPolynomial.X 1) g' +
          MvPolynomial.X 0 * MvPolynomial.X 1 * q' →
        ¬ (1 < min f'.natDegree g'.natDegree) ∧
          ¬ (MvPolynomial.degreeOf 1 q' < g'.natDegree - 1)) := by
  intro Q f g q
  have hdegf : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hdegg : g.natDegree = 1 := by dsimp [g]; compute_degree!
  have hQpoly : MvPolynomial.finSuccEquiv' ℂ 0 Q =
      Polynomial.X ^ 2 + (Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0)) := by
    have hsucc : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := by decide
    simp only [Q, map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv'_X_self]
    rw [hsucc, MvPolynomial.finSuccEquiv'_X_succAbove]
    ring
  have hlc : (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff = 1 := by
    rw [hQpoly, Polynomial.leadingCoeff_add_of_degree_lt']
    · exact Polynomial.leadingCoeff_X_pow 2
    · have hlt : (Polynomial.C (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) *
          Polynomial.X + Polynomial.C (MvPolynomial.X 0)).degree ≤ 1 := by
        compute_degree!
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt hlt (by norm_num)
  refine ⟨notUnivariate_fin2_of_eval_ne (by simp [Q]) (by simp [Q]), hlc, by simp [Q, f, g, q],
    by rw [hdegf, hdegg]; decide, by simp [q], by simp [q, hdegg], fun f' g' q' hdecomp ↦ ?_⟩
  have hev := congrArg
    (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ)) hdecomp
  have hL : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) Q = Polynomial.X := by
    simp [Q]
  have hR : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ)
      (Polynomial.aeval (MvPolynomial.X 0) f' + Polynomial.aeval (MvPolynomial.X 1) g' +
        MvPolynomial.X 0 * MvPolynomial.X 1 * q') = Polynomial.C (f'.eval 0) + g' := by
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero]
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.aeval_X_left]
    rw [show (0 : Polynomial ℂ) = Polynomial.CAlgHom (R := ℂ) (A := ℂ) 0 by simp,
      Polynomial.aeval_algHom_apply (Polynomial.CAlgHom (R := ℂ) (A := ℂ))]
    simp
  rw [hL, hR] at hev
  have hdegg' : g'.natDegree = 1 := by
    rw [eq_sub_of_add_eq' hev.symm, Polynomial.natDegree_X_sub_C]
  exact ⟨by have hle : min f'.natDegree g'.natDegree ≤ 1 := hdegg' ▸ min_le_right _ _; omega,
    by omega⟩

/-- Counterexample to the derivation of `\eqref{3.1}` at `main.tex` lines 448–452 when
$\deg_{x_\nu} Q = 0$: for $\nu = 3$, $P(x) = x^2 + 2x$ and
$Q(x_0, x_1, x_2) = (x_0 + 1)(x_1 + 1) - 1$ satisfy all standing hypotheses of Theorem 1.2 and
Lemma 1.1 with $\deg_{x_2} Q = 0$ and nonconstant $Q_0$, yet $Q_0^2 \neq Q_0(P(x_0), P(x_1))$. -/
theorem proof_gap_eq31_deg_zero_counterexample :
    let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
    let Q : MvPolynomial (Fin 3) ℂ := (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) - 1
    let Q₀ : MvPolynomial (Fin 2) ℂ := (MvPolynomial.finSuccEquiv' ℂ (Fin.last 2) Q).leadingCoeff
    (P, Q) ∈ commPairSet 3 ∧
      NotUnivariate Q ∧
      P.eval 0 = 0 ∧
      P.Monic ∧
      1 < P.natDegree ∧
      (MvPolynomial.finSuccEquiv' ℂ (Fin.last 2) Q).natDegree = 0 ∧
      1 ≤ Q₀.totalDegree ∧
      Q₀ ^ P.natDegree ≠
        MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q₀ := by
  intro P Q Q₀
  set Qpoly : Polynomial (MvPolynomial (Fin 2) ℂ) := MvPolynomial.finSuccEquiv' ℂ (Fin.last 2) Q
  have hdegP : P.natDegree = 2 := x2_add_2x_props.1
  have hQpoly : Qpoly = Polynomial.C ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) - 1) := by
    have h0 : (0 : Fin 3) = (Fin.last 2).succAbove 0 := by decide
    have h1 : (1 : Fin 3) = (Fin.last 2).succAbove 1 := by decide
    change MvPolynomial.finSuccEquiv' ℂ (Fin.last 2)
      ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) - 1) = _
    rw [map_sub, map_mul, map_add, map_add, map_one, h0, h1,
      MvPolynomial.finSuccEquiv'_X_succAbove, MvPolynomial.finSuccEquiv'_X_succAbove,
      ← map_one Polynomial.C, ← map_add, ← map_add, ← map_mul, ← map_sub]
  have hQ₀ : Q₀ = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) - 1 := by
    rw [show Q₀ = Qpoly.leadingCoeff from rfl, hQpoly, Polynomial.leadingCoeff_C]
  have hcomm : (P, Q) ∈ commPairSet 3 := by
    rw [mem_commPairSet_iff, polyCommEq_iff_eval]
    refine ⟨by omega, totalDegree_pos_of_eval_ne ![0, 0, 0] ![1, 0, 0] (by norm_num [Q]),
      fun x ↦ ?_⟩
    simp only [P, Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, map_sub, map_mul, map_add, MvPolynomial.eval_X,
      map_one]
    ring
  have hnondeg : NotUnivariate Q := by
    rw [notUnivariate_def]
    intro i ⟨f, hf⟩
    fin_cases i
    · have h00 := congrArg (MvPolynomial.eval ![0, 0, 0]) hf
      have h01 := congrArg (MvPolynomial.eval ![0, 1, 0]) hf
      rw [eval_polynomial_aeval, MvPolynomial.eval_X] at h00 h01
      norm_num [Q] at h00 h01
      exact absurd (h00.trans h01.symm) (by norm_num)
    · have h00 := congrArg (MvPolynomial.eval ![0, 0, 0]) hf
      have h10 := congrArg (MvPolynomial.eval ![1, 0, 0]) hf
      rw [eval_polynomial_aeval, MvPolynomial.eval_X] at h00 h10
      norm_num [Q] at h00 h10
      exact absurd (h00.trans h10.symm) (by norm_num)
    · have h00 := congrArg (MvPolynomial.eval ![0, 0, 0]) hf
      have h10 := congrArg (MvPolynomial.eval ![1, 0, 0]) hf
      rw [eval_polynomial_aeval, MvPolynomial.eval_X] at h00 h10
      norm_num [Q] at h00 h10
      exact absurd (h00.trans h10.symm) (by norm_num)
  refine ⟨hcomm, hnondeg, x2_add_2x_props.2.2, x2_add_2x_props.2.1, by omega,
    by rw [hQpoly, Polynomial.natDegree_C],
    hQ₀ ▸ totalDegree_pos_of_eval_ne ![0, 0] ![1, 1] (by norm_num), fun heq ↦ ?_⟩
  have h1 := congrArg (MvPolynomial.eval ![1, 1]) heq
  rw [MvPolynomial.eval_pow, eval_bind₁_aeval_X, hQ₀, hdegP] at h1
  norm_num [P] at h1

end Papers.arxiv_2412_10465
