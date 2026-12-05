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

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Core Definitions and Section 1 Results

This module formalizes the basic definitions, affine conjugation actions, and preliminary
Section 1 results for the multivariate polynomial commuting equation
$$P(Q(x_1, \ldots, x_\nu)) = Q(P(x_1), \ldots, P(x_\nu))$$
with $P \in \mathbb{C}[x]$ and $Q \in \mathbb{C}[x_1, \ldots, x_\nu]$.

## Main declarations

* `Papers.arxiv_2412_10465.polyCommEq`: the polynomial functional equation
  $P(Q(x_1, \ldots, x_\nu)) = Q(P(x_1), \ldots, P(x_\nu))$.
* `Papers.arxiv_2412_10465.commPairSet`: the solution set $\mathscr{S}_\nu$ of pairs $(P, Q)$
  with $\deg P \ge 1$, $\deg Q \ge 1$, and `polyCommEq P Q`.
* `Papers.arxiv_2412_10465.mkAff`, `Papers.arxiv_2412_10465.affToPoly`: explicit
  construction of affine bijections $z \mapsto a z + b$ on $\mathbb{C}$ and their associated
  linear polynomials.
* `Papers.arxiv_2412_10465.conjPoly`, `Papers.arxiv_2412_10465.conjMvPoly`: conjugation
  actions $C_e(P) = e \circ P \circ e^{-1}$ and
  $C_e(Q)(z_1, \ldots, z_\nu) = e(Q(e^{-1}(z_1), \ldots, e^{-1}(z_\nu)))$ of
  $\mathrm{Aff}(\mathbb{C})$.
* `Papers.arxiv_2412_10465.NotUnivariate`: the nondegeneracy condition
  $Q \notin \mathbb{C}[x_i]$ for every coordinate $i$.
* `Papers.arxiv_2412_10465.mem_commPairSet_conj_iff`: affine conjugation invariance of
  $\mathscr{S}_\nu$.
* `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_of_ne_one`,
  `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_of_natDegree_gt_one`,
  `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_and_monic`: normalization of a univariate
  polynomial $P$ by affine conjugation to vanish at $0$ and, when $\deg P > 1$, to be monic.
* `Papers.arxiv_2412_10465.monomial_mem_commPairSet_iff`: characterization of monomial solutions
  $(x^n, c x^\alpha) \in \mathscr{S}_\nu$ by $c^{n - 1} = 1$.
* `Papers.arxiv_2412_10465.chebyshev_mem_commPairSet_not_monomial`: necessity of the
  nondegeneracy hypothesis, exhibited by the Chebyshev pair $(T_2(x), T_3(x_0))$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2412.10465v1`):

* Section 1, equation `\eqref{main}` and lines 176–180:
  `polyCommEq`, `commPairSet`.
* Section 1, lines 183–198:
  `mkAff`, `affToPoly`, `conjPoly`, `conjMvPoly`, `polyCommEq_conj_iff`,
  `mem_commPairSet_conj_iff`.
* Section 1, Lemma 1.1:
  `exists_conjPoly_eval_zero_of_ne_one`, `exists_conjPoly_eval_zero_of_natDegree_gt_one`,
  `exists_conjPoly_eval_zero_and_monic`.
* Section 1, equation `\eqref{nondeg}`:
  `NotUnivariate`.
* Section 1, Remark 1.3(a)–(b):
  `monomial_mem_commPairSet_iff`, `chebyshev_mem_commPairSet_not_monomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10465

/-! ### Functional Equation and Solution Set -/

/-- The polynomial functional equation
$$P(Q(x_1, \ldots, x_\nu)) = Q(P(x_1), \ldots, P(x_\nu))$$
for a univariate complex polynomial $P \in \mathbb{C}[x]$ and a $\nu$-variable complex
polynomial $Q \in \mathbb{C}[x_1, \ldots, x_\nu]$. -/
def polyCommEq {ν : ℕ} (P : Polynomial ℂ) (Q : MvPolynomial (Fin ν) ℂ) : Prop :=
  Polynomial.aeval Q P = MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q

theorem polyCommEq_def {ν : ℕ} (P : Polynomial ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    polyCommEq P Q ↔
      Polynomial.aeval Q P =
        MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q :=
  Iff.rfl

private lemma eval_polynomial_aeval {ν : ℕ} (x : Fin ν → ℂ) (R : MvPolynomial (Fin ν) ℂ)
    (P : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval R P) = P.eval (MvPolynomial.eval x R) :=
  (Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) R P).symm

private lemma eval_bind₁_aeval_X {ν : ℕ} (x : Fin ν → ℂ) (P : Polynomial ℂ)
    (Q : MvPolynomial (Fin ν) ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) =
      MvPolynomial.eval (fun i ↦ P.eval (x i)) Q := by
  change (MvPolynomial.aeval x)
      (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) =
    (MvPolynomial.aeval fun i ↦ P.eval (x i)) Q
  rw [MvPolynomial.aeval_bind₁]
  refine congrArg (fun f ↦ MvPolynomial.aeval f Q) (funext fun i ↦ ?_)
  change MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) P) = P.eval (x i)
  rw [eval_polynomial_aeval, MvPolynomial.eval_X]

/-- Evaluating a solution pair `(P, Q)` of `polyCommEq` at a point `x : Fin ν → ℂ` yields
`P.eval (MvPolynomial.eval x Q) = MvPolynomial.eval (fun i ↦ P.eval (x i)) Q`. -/
theorem eval_eq_of_polyCommEq {ν : ℕ} {P : Polynomial ℂ} {Q : MvPolynomial (Fin ν) ℂ}
    (h : polyCommEq P Q) (x : Fin ν → ℂ) :
    P.eval (MvPolynomial.eval x Q) = MvPolynomial.eval (fun i ↦ P.eval (x i)) Q := by
  rw [polyCommEq_def] at h
  have h1 := congrArg (MvPolynomial.eval x) h
  rw [eval_polynomial_aeval, eval_bind₁_aeval_X] at h1
  exact h1

/-- Pointwise evaluation characterization of `polyCommEq`. -/
theorem polyCommEq_iff_eval {ν : ℕ} (P : Polynomial ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    polyCommEq P Q ↔
      ∀ x : Fin ν → ℂ,
        P.eval (MvPolynomial.eval x Q) = MvPolynomial.eval (fun i ↦ P.eval (x i)) Q := by
  refine ⟨fun h ↦ eval_eq_of_polyCommEq h, fun h ↦ ?_⟩
  rw [polyCommEq_def]
  exact MvPolynomial.funext fun x ↦ by rw [eval_polynomial_aeval, eval_bind₁_aeval_X, h x]

/-- The set $\mathscr{S}_\nu$ of pairs
$(P, Q) \in \mathbb{C}[x] \times \mathbb{C}[x_1, \ldots, x_\nu]$
of polynomials with $\deg P \ge 1$ and $\deg Q \ge 1$ satisfying the functional equation
$P(Q(x_1, \ldots, x_\nu)) = Q(P(x_1), \ldots, P(x_\nu))$. -/
def commPairSet (ν : ℕ) : Set (Polynomial ℂ × MvPolynomial (Fin ν) ℂ) :=
  { pq | 1 ≤ pq.1.natDegree ∧ 1 ≤ pq.2.totalDegree ∧ polyCommEq pq.1 pq.2 }

theorem commPairSet_def (ν : ℕ) :
    commPairSet ν =
      { pq | 1 ≤ pq.1.natDegree ∧ 1 ≤ pq.2.totalDegree ∧ polyCommEq pq.1 pq.2 } := by
  rfl

@[simp]
theorem mem_commPairSet_iff {ν : ℕ} {P : Polynomial ℂ} {Q : MvPolynomial (Fin ν) ℂ} :
    (P, Q) ∈ commPairSet ν ↔ 1 ≤ P.natDegree ∧ 1 ≤ Q.totalDegree ∧ polyCommEq P Q := by
  rw [commPairSet_def]
  rfl

/-! ### Affine Bijections on $\mathbb{C}$ -/

/-- The affine bijection $z \mapsto a z + b$ on $\mathbb{C}$ for $a, b \in \mathbb{C}$ with
$a \neq 0$. -/
noncomputable def mkAff (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ᵃ[ℂ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ a ha).toAffineEquiv.trans (AffineEquiv.constVAdd ℂ ℂ b)

theorem mkAff_def (a b : ℂ) (ha : a ≠ 0) :
    mkAff a b ha =
      (LinearEquiv.smulOfNeZero ℂ ℂ a ha).toAffineEquiv.trans
        (AffineEquiv.constVAdd ℂ ℂ b) := by
  rfl

@[simp]
theorem mkAff_apply (a b : ℂ) (ha : a ≠ 0) (z : ℂ) : mkAff a b ha z = a * z + b := by
  rw [mkAff_def, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.smulOfNeZero_apply, smul_eq_mul, AffineEquiv.constVAdd_apply, vadd_eq_add,
    add_comm]

@[simp]
theorem mkAff_symm_apply (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    (mkAff a b ha).symm z = a⁻¹ * (z - b) := by
  rw [AffineEquiv.symm_apply_eq, mkAff_apply, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
    sub_add_cancel]

@[simp]
theorem mkAff_linear_one (a b : ℂ) (ha : a ≠ 0) : (mkAff a b ha).linear 1 = a := by
  have h1 := AffineEquiv.apply_eq_linear_one_mul_add (mkAff a b ha) 1
  simp only [mkAff_apply, mul_one, mul_zero, zero_add] at h1
  linear_combination -h1

/-- Every affine self-equivalence of $\mathbb{C}$ equals `mkAff a b ha` for some $a \neq 0$ and
$b \in \mathbb{C}$. -/
theorem affineEquiv_eq_mkAff (e : ℂ ≃ᵃ[ℂ] ℂ) :
    ∃ (a b : ℂ) (ha : a ≠ 0), e = mkAff a b ha := by
  refine ⟨e.linear 1, e 0, AffineEquiv.linear_one_ne_zero e, ?_⟩
  ext z
  rw [AffineEquiv.apply_eq_linear_one_mul_add, mkAff_apply]

/-- The linear polynomial $a x + b \in \mathbb{C}[x]$ representing an affine bijection
$e : z \mapsto a z + b$ on $\mathbb{C}$. -/
noncomputable def affToPoly (e : ℂ ≃ᵃ[ℂ] ℂ) : Polynomial ℂ :=
  Polynomial.C (e.linear 1) * Polynomial.X + Polynomial.C (e 0)

theorem affToPoly_def (e : ℂ ≃ᵃ[ℂ] ℂ) :
    affToPoly e = Polynomial.C (e.linear 1) * Polynomial.X + Polynomial.C (e 0) := by
  rfl

@[simp]
theorem eval_affToPoly (e : ℂ ≃ᵃ[ℂ] ℂ) (z : ℂ) : (affToPoly e).eval z = e z := by
  rw [affToPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C, ← AffineEquiv.apply_eq_linear_one_mul_add]

@[simp]
theorem affToPoly_mkAff (a b : ℂ) (ha : a ≠ 0) :
    affToPoly (mkAff a b ha) = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  rw [affToPoly_def, mkAff_linear_one, mkAff_apply, mul_zero, zero_add]

@[simp]
theorem affToPoly_one : affToPoly (1 : ℂ ≃ᵃ[ℂ] ℂ) = Polynomial.X := by
  rw [affToPoly_def, AffineEquiv.one_def, AffineEquiv.linear_refl, LinearEquiv.refl_apply,
    AffineEquiv.refl_apply, map_one, one_mul, map_zero, add_zero]

@[simp]
theorem affToPoly_mul (e₁ e₂ : ℂ ≃ᵃ[ℂ] ℂ) :
    affToPoly (e₁ * e₂) = (affToPoly e₁).comp (affToPoly e₂) := by
  apply Polynomial.funext
  intro z
  rw [eval_affToPoly, Polynomial.eval_comp, eval_affToPoly, eval_affToPoly,
    AffineEquiv.coe_mul, Function.comp_apply]

@[simp]
theorem affToPoly_symm_comp (e : ℂ ≃ᵃ[ℂ] ℂ) :
    (affToPoly e.symm).comp (affToPoly e) = Polynomial.X := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp, eval_affToPoly, eval_affToPoly, AffineEquiv.symm_apply_apply,
    Polynomial.eval_X]

@[simp]
theorem comp_affToPoly_symm (e : ℂ ≃ᵃ[ℂ] ℂ) :
    (affToPoly e).comp (affToPoly e.symm) = Polynomial.X := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp, eval_affToPoly, eval_affToPoly, AffineEquiv.apply_symm_apply,
    Polynomial.eval_X]

@[simp]
theorem natDegree_affToPoly (e : ℂ ≃ᵃ[ℂ] ℂ) : (affToPoly e).natDegree = 1 := by
  rw [affToPoly_def, Polynomial.natDegree_add_C,
    Polynomial.natDegree_C_mul_X _ (AffineEquiv.linear_one_ne_zero e)]

@[simp]
theorem leadingCoeff_affToPoly (e : ℂ ≃ᵃ[ℂ] ℂ) : (affToPoly e).leadingCoeff = e.linear 1 := by
  rw [affToPoly_def, Polynomial.leadingCoeff_add_of_degree_lt',
    Polynomial.leadingCoeff_C_mul_X]
  exact Polynomial.degree_C_lt_degree_C_mul_X (AffineEquiv.linear_one_ne_zero e)

/-! ### Affine Conjugation on Univariate and Multivariate Polynomials -/

/-- Affine conjugation $C_e(P) = e \circ P \circ e^{-1}$ of a univariate polynomial
$P \in \mathbb{C}[x]$ by an affine bijection $e \in \mathrm{Aff}(\mathbb{C})$. -/
noncomputable def conjPoly (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  (affToPoly e).comp (P.comp (affToPoly e.symm))

theorem conjPoly_def (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) :
    conjPoly e P = (affToPoly e).comp (P.comp (affToPoly e.symm)) := by
  rfl

@[simp]
theorem conjPoly_one (P : Polynomial ℂ) : conjPoly (1 : ℂ ≃ᵃ[ℂ] ℂ) P = P := by
  have h1 : (1 : ℂ ≃ᵃ[ℂ] ℂ).symm = 1 := rfl
  rw [conjPoly_def, h1, affToPoly_one, Polynomial.comp_X, Polynomial.X_comp]

@[simp]
theorem conjPoly_mul (e₁ e₂ : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) :
    conjPoly (e₁ * e₂) P = conjPoly e₁ (conjPoly e₂ P) := by
  have hsymm : (e₁ * e₂).symm = e₂.symm * e₁.symm := rfl
  simp only [conjPoly_def, hsymm, affToPoly_mul, Polynomial.comp_assoc]

@[simp]
theorem conjPoly_symm_apply (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) :
    conjPoly e.symm (conjPoly e P) = P := by
  have hsymm : e.symm.symm = e := rfl
  simp only [conjPoly_def, hsymm, Polynomial.comp_assoc]
  rw [affToPoly_symm_comp, Polynomial.comp_X, ← Polynomial.comp_assoc,
    affToPoly_symm_comp, Polynomial.X_comp]

@[simp]
theorem conjPoly_apply_symm (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) :
    conjPoly e (conjPoly e.symm P) = P := by
  have hsymm : e.symm.symm = e := rfl
  simp only [conjPoly_def, hsymm, Polynomial.comp_assoc]
  rw [comp_affToPoly_symm, Polynomial.comp_X, ← Polynomial.comp_assoc,
    comp_affToPoly_symm, Polynomial.X_comp]

@[simp]
theorem eval_conjPoly (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) (z : ℂ) :
    (conjPoly e P).eval z = e (P.eval (e.symm z)) := by
  rw [conjPoly_def, Polynomial.eval_comp, Polynomial.eval_comp, eval_affToPoly, eval_affToPoly]

@[simp]
theorem natDegree_conjPoly (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ) :
    (conjPoly e P).natDegree = P.natDegree := by
  rw [conjPoly_def, Polynomial.natDegree_comp, Polynomial.natDegree_comp,
    natDegree_affToPoly, natDegree_affToPoly, one_mul, mul_one]

@[simp]
theorem conjPoly_comp (e : ℂ ≃ᵃ[ℂ] ℂ) (P₁ P₂ : Polynomial ℂ) :
    conjPoly e (P₁.comp P₂) = (conjPoly e P₁).comp (conjPoly e P₂) := by
  rw [conjPoly_def, conjPoly_def, conjPoly_def]
  simp only [Polynomial.comp_assoc]
  rw [← Polynomial.comp_assoc (affToPoly e.symm), affToPoly_symm_comp, Polynomial.X_comp]

/-- Leading coefficient of $C_e(P)$ under the scaling $e(z) = a z$ ($a \neq 0$). -/
theorem leadingCoeff_conjPoly_mkAff_zero (a : ℂ) (ha : a ≠ 0) (P : Polynomial ℂ) :
    (conjPoly (mkAff a 0 ha) P).leadingCoeff = a * a⁻¹ ^ P.natDegree * P.leadingCoeff := by
  by_cases hP : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
    rw [conjPoly_def, Polynomial.C_comp, Polynomial.comp_C, eval_affToPoly, mkAff_apply,
      add_zero, Polynomial.natDegree_C, pow_zero, mul_one, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_C]
  · rw [conjPoly_def, Polynomial.leadingCoeff_comp, Polynomial.leadingCoeff_comp]
    · rw [leadingCoeff_affToPoly, leadingCoeff_affToPoly, natDegree_affToPoly, pow_one,
        AffineEquiv.linear_symm, mkAff_linear_one]
      have hlin : (mkAff a 0 ha).linear.symm 1 = a⁻¹ := by
        rw [LinearEquiv.symm_apply_eq, AffineEquiv.linear_apply_eq_linear_one_mul,
          mkAff_linear_one, mul_inv_cancel₀ ha]
      rw [hlin]
      ring
    · rw [natDegree_affToPoly]
      exact one_ne_zero
    · rw [Polynomial.natDegree_comp, natDegree_affToPoly, mul_one]
      exact hP

/-- Affine conjugation
$$C_e(Q)(z_1, \ldots, z_\nu) = e(Q(e^{-1}(z_1), \ldots, e^{-1}(z_\nu)))$$
of a multivariate polynomial $Q \in \mathbb{C}[x_1, \ldots, x_\nu]$ by an affine bijection
$e \in \mathrm{Aff}(\mathbb{C})$. -/
noncomputable def conjMvPoly {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    MvPolynomial (Fin ν) ℂ :=
  Polynomial.aeval
    (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e.symm)) Q)
    (affToPoly e)

theorem conjMvPoly_def {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    conjMvPoly e Q =
      Polynomial.aeval
        (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e.symm)) Q)
        (affToPoly e) := by
  rfl

@[simp]
theorem eval_conjMvPoly {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) (x : Fin ν → ℂ) :
    MvPolynomial.eval x (conjMvPoly e Q) = e (MvPolynomial.eval (fun i ↦ e.symm (x i)) Q) := by
  rw [conjMvPoly_def, eval_polynomial_aeval, eval_affToPoly, eval_bind₁_aeval_X]
  refine congrArg e (congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun i ↦ ?_))
  rw [eval_affToPoly]

@[simp]
theorem conjMvPoly_one {ν : ℕ} (Q : MvPolynomial (Fin ν) ℂ) :
    conjMvPoly (1 : ℂ ≃ᵃ[ℂ] ℂ) Q = Q := by
  apply MvPolynomial.funext
  intro x
  rw [eval_conjMvPoly, AffineEquiv.one_def, AffineEquiv.refl_apply]
  rfl

@[simp]
theorem conjMvPoly_mul {ν : ℕ} (e₁ e₂ : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    conjMvPoly (e₁ * e₂) Q = conjMvPoly e₁ (conjMvPoly e₂ Q) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_conjMvPoly, eval_conjMvPoly, eval_conjMvPoly, AffineEquiv.coe_mul,
    Function.comp_apply]
  rfl

@[simp]
theorem conjMvPoly_symm_apply {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    conjMvPoly e.symm (conjMvPoly e Q) = Q := by
  apply MvPolynomial.funext
  intro x
  have hsymm : e.symm.symm = e := rfl
  rw [eval_conjMvPoly, eval_conjMvPoly]
  simp only [hsymm, AffineEquiv.symm_apply_apply]

@[simp]
theorem conjMvPoly_apply_symm {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    conjMvPoly e (conjMvPoly e.symm Q) = Q := by
  apply MvPolynomial.funext
  intro x
  have hsymm : e.symm.symm = e := rfl
  rw [eval_conjMvPoly, eval_conjMvPoly]
  simp only [hsymm, AffineEquiv.apply_symm_apply]

private lemma totalDegree_C_mul_eq {ν : ℕ} {c : ℂ} (hc : c ≠ 0) (R : MvPolynomial (Fin ν) ℂ) :
    (MvPolynomial.C c * R).totalDegree = R.totalDegree := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  · have hmul : MvPolynomial.C c⁻¹ * (MvPolynomial.C c * R) = R := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    conv_lhs => rw [← hmul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_aeval_affToPoly (e : ℂ ≃ᵃ[ℂ] ℂ) {ν : ℕ} (R : MvPolynomial (Fin ν) ℂ) :
    (Polynomial.aeval R (affToPoly e)).totalDegree = R.totalDegree := by
  rw [affToPoly_def, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
  change (MvPolynomial.C (e.linear 1) * R + MvPolynomial.C (e 0)).totalDegree = R.totalDegree
  have hne : e.linear 1 ≠ 0 := AffineEquiv.linear_one_ne_zero e
  by_cases hR : R.totalDegree = 0
  · have hc : R = MvPolynomial.C (R.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hR
    rw [hc, ← map_mul, ← map_add, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_C]
  · have hpos : (MvPolynomial.C (e 0) : MvPolynomial (Fin ν) ℂ).totalDegree <
        (MvPolynomial.C (e.linear 1) * R).totalDegree := by
      rw [MvPolynomial.totalDegree_C, totalDegree_C_mul_eq hne]
      exact Nat.pos_of_ne_zero hR
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hpos, totalDegree_C_mul_eq hne]

private lemma totalDegree_bind₁_affToPoly {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    (MvPolynomial.bind₁
        (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e)) Q).totalDegree =
      Q.totalDegree := by
  have hle : ∀ (e' : ℂ ≃ᵃ[ℂ] ℂ) (P : MvPolynomial (Fin ν) ℂ),
      (MvPolynomial.bind₁
        (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e')) P).totalDegree ≤
        P.totalDegree := by
    intro e' P
    conv_lhs => rw [P.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.bind₁_monomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hterm : ∀ i ∈ m.support,
        ((Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin ν) ℂ)
            (affToPoly e')) ^ m i).totalDegree ≤ m i := by
      intro i _
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [totalDegree_aeval_affToPoly, MvPolynomial.totalDegree_X, mul_one]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [MvPolynomial.totalDegree_eq]
    refine le_trans ?_ (Finset.le_sup hm)
    simp [Finsupp.sum]
  apply le_antisymm (hle e Q)
  have hinv : MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e.symm))
      (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e)) Q) = Q := by
    rw [MvPolynomial.bind₁_bind₁]
    have hid := congrArg (fun φ ↦ φ Q)
      (MvPolynomial.bind₁_X_left (R := ℂ) (σ := Fin ν))
    rw [AlgHom.id_apply] at hid
    conv_rhs => rw [← hid]
    refine congrArg (fun f ↦ MvPolynomial.bind₁ f Q) (funext fun i ↦ ?_)
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.bind₁_X_right,
      ← Polynomial.aeval_comp, comp_affToPoly_symm, Polynomial.aeval_X]
  conv_lhs => rw [← hinv]
  exact hle e.symm _

@[simp]
theorem totalDegree_conjMvPoly {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    (conjMvPoly e Q).totalDegree = Q.totalDegree := by
  rw [conjMvPoly_def, totalDegree_aeval_affToPoly, totalDegree_bind₁_affToPoly]

@[simp]
theorem conjMvPoly_aeval_X {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (i : Fin ν) (P : Polynomial ℂ) :
    conjMvPoly e (Polynomial.aeval (MvPolynomial.X i) P) =
      Polynomial.aeval (MvPolynomial.X i) (conjPoly e P) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_conjMvPoly, eval_polynomial_aeval, eval_polynomial_aeval, MvPolynomial.eval_X,
    MvPolynomial.eval_X, eval_conjPoly]

/-- Action of the scaling $e(z) = a z$ ($a \neq 0$) on a monomial $c x^\alpha$. -/
theorem conjMvPoly_C_mul_monomial {ν : ℕ} (a : ℂ) (ha : a ≠ 0) (c : ℂ) (α : Fin ν →₀ ℕ) :
    conjMvPoly (mkAff a 0 ha) (MvPolynomial.C c * MvPolynomial.monomial α 1) =
      MvPolynomial.C (a * c * a⁻¹ ^ (α.sum fun _ k ↦ k)) * MvPolynomial.monomial α 1 := by
  apply MvPolynomial.funext
  intro x
  simp only [eval_conjMvPoly, mkAff_apply, add_zero, mkAff_symm_apply, sub_zero, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  have hprod : (∏ i ∈ α.support, (a⁻¹) ^ (α i)) = a⁻¹ ^ (α.sum fun _ k ↦ k) := by
    rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

/-! ### Nondegeneracy Condition -/

/-- Nondegeneracy condition stating that $Q \in \mathbb{C}[x_1, \ldots, x_\nu]$ does not depend on
only a single variable $x_i$, i.e., $Q \notin \mathbb{C}[x_i]$ for every $i$. -/
def NotUnivariate {ν : ℕ} (Q : MvPolynomial (Fin ν) ℂ) : Prop :=
  ∀ i : Fin ν, ¬ ∃ f : Polynomial ℂ, Q = Polynomial.aeval (MvPolynomial.X i) f

theorem notUnivariate_def {ν : ℕ} (Q : MvPolynomial (Fin ν) ℂ) :
    NotUnivariate Q ↔
      ∀ i : Fin ν, ¬ ∃ f : Polynomial ℂ, Q = Polynomial.aeval (MvPolynomial.X i) f :=
  Iff.rfl

@[simp]
theorem notUnivariate_conjMvPoly_iff {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (Q : MvPolynomial (Fin ν) ℂ) :
    NotUnivariate (conjMvPoly e Q) ↔ NotUnivariate Q := by
  refine ⟨fun h i ⟨f, hf⟩ ↦ h i ⟨conjPoly e f, ?_⟩, fun h i ⟨f, hf⟩ ↦ h i ⟨conjPoly e.symm f, ?_⟩⟩
  · rw [hf, conjMvPoly_aeval_X]
  · rw [← conjMvPoly_symm_apply e Q, hf, conjMvPoly_aeval_X]

/-! ### Section 1 Invariance, Normalization, and Examples -/

/-- Invariance of the functional equation `polyCommEq P Q` under simultaneous affine conjugation
$(P, Q) \mapsto (C_e(P), C_e(Q))$. -/
theorem polyCommEq_conj_iff {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ)
    (Q : MvPolynomial (Fin ν) ℂ) :
    polyCommEq (conjPoly e P) (conjMvPoly e Q) ↔ polyCommEq P Q := by
  simp only [polyCommEq_iff_eval, eval_conjMvPoly, eval_conjPoly, EquivLike.apply_eq_iff_eq,
    AffineEquiv.symm_apply_apply]
  refine ⟨fun h x ↦ ?_, fun h x ↦ h (fun i ↦ e.symm (x i))⟩
  have hx := h (fun i ↦ e (x i))
  simpa only [AffineEquiv.symm_apply_apply] using hx

/-- Invariance of the solution set $\mathscr{S}_\nu$ under simultaneous affine conjugation
$(P, Q) \mapsto (C_e(P), C_e(Q))$. -/
theorem mem_commPairSet_conj_iff {ν : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ) (P : Polynomial ℂ)
    (Q : MvPolynomial (Fin ν) ℂ) :
    (conjPoly e P, conjMvPoly e Q) ∈ commPairSet ν ↔ (P, Q) ∈ commPairSet ν := by
  simp [mem_commPairSet_iff, polyCommEq_conj_iff]

/-- Any complex polynomial $P \in \mathbb{C}[x]$ with $\deg P > 1$ is affinely conjugate to a
polynomial vanishing at $0$. -/
theorem exists_conjPoly_eval_zero_of_natDegree_gt_one {P : Polynomial ℂ}
    (hdeg : 1 < P.natDegree) :
    ∃ e : ℂ ≃ᵃ[ℂ] ℂ, (conjPoly e P).eval 0 = 0 := by
  have hsub : (P - Polynomial.X).natDegree = P.natDegree := by
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_X]
    exact hdeg
  have hpos : 0 < (P - Polynomial.X).degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    rw [hsub]
    omega
  obtain ⟨r, hr⟩ := Complex.exists_root hpos
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, sub_eq_zero] at hr
  refine ⟨mkAff 1 (-r) one_ne_zero, ?_⟩
  simp [hr]

/-- Any nonconstant complex polynomial $P \in \mathbb{C}[x]$ whose linear coefficient differs from
$1$ is affinely conjugate to a polynomial vanishing at $0$. -/
theorem exists_conjPoly_eval_zero_of_ne_one {P : Polynomial ℂ} (hdeg : 0 < P.natDegree)
    (hcoeff : P.coeff 1 ≠ 1) :
    ∃ e : ℂ ≃ᵃ[ℂ] ℂ, (conjPoly e P).eval 0 = 0 := by
  rcases Nat.eq_or_lt_of_le hdeg with h1 | hgt1
  · have hP := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : P.natDegree ≤ 1)
    let r : ℂ := P.coeff 0 / (1 - P.coeff 1)
    have hsub : 1 - P.coeff 1 ≠ 0 := sub_ne_zero.mpr hcoeff.symm
    refine ⟨mkAff 1 (-r) one_ne_zero, ?_⟩
    simp only [eval_conjPoly, mkAff_symm_apply, inv_one, zero_sub, neg_neg, one_mul,
      mkAff_apply, add_neg_eq_zero]
    conv_lhs => rw [hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    field_simp [hsub]
    ring
  · exact exists_conjPoly_eval_zero_of_natDegree_gt_one hgt1

/-- Any complex polynomial $P \in \mathbb{C}[x]$ with $\deg P > 1$ is affinely conjugate to a
monic polynomial vanishing at $0$. -/
theorem exists_conjPoly_eval_zero_and_monic {P : Polynomial ℂ} (hdeg : 1 < P.natDegree) :
    ∃ e : ℂ ≃ᵃ[ℂ] ℂ, (conjPoly e P).eval 0 = 0 ∧ (conjPoly e P).Monic := by
  obtain ⟨e₁, he₁⟩ := exists_conjPoly_eval_zero_of_natDegree_gt_one hdeg
  set P₁ := conjPoly e₁ P
  have hdeg₁ : P₁.natDegree = P.natDegree := natDegree_conjPoly e₁ P
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg₁
    omega
  have hlc : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
  set m := P.natDegree - 1
  have hm : 0 < m := by omega
  have hdeg_root : 0 < (Polynomial.X ^ m - Polynomial.C P₁.leadingCoeff).degree := by
    rw [Polynomial.degree_X_pow_sub_C hm P₁.leadingCoeff]
    exact Nat.cast_pos.mpr hm
  obtain ⟨c, hc_root⟩ := Complex.exists_root hdeg_root
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hc_root
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hm.ne'] at hc_root
    exact hlc hc_root.symm
  refine ⟨mkAff c 0 hc * e₁, ?_, ?_⟩
  · rw [conjPoly_mul]
    simp [P₁, he₁]
  · rw [conjPoly_mul, Polynomial.Monic.def, leadingCoeff_conjPoly_mkAff_zero, hdeg₁]
    have hsplit : P.natDegree = m + 1 := by omega
    rw [hsplit, ← hc_root, pow_succ]
    calc
      c * (c⁻¹ ^ m * c⁻¹) * c ^ m = (c * c⁻¹) * (c⁻¹ * c) ^ m := by
        rw [mul_pow]
        ring
      _ = 1 := by simp [hc]

/-- Characterization of nontrivial monomial pairs $(x^n, c x^\alpha)$ in $\mathscr{S}_\nu$: for
$n \ge 1$, $c \neq 0$, and $\alpha \neq 0$, $(x^n, c x^\alpha) \in \mathscr{S}_\nu$ holds if and
only if $c^{n - 1} = 1$. -/
theorem monomial_mem_commPairSet_iff {ν n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hc : c ≠ 0)
    {α : Fin ν →₀ ℕ} (hα : α ≠ 0) :
    (Polynomial.X ^ n, MvPolynomial.C c * MvPolynomial.monomial α 1) ∈ commPairSet ν ↔
      c ^ (n - 1) = 1 := by
  have hdegP : 1 ≤ (Polynomial.X ^ n : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact hn
  have hdegQ : 1 ≤ (MvPolynomial.C c * MvPolynomial.monomial α 1).totalDegree := by
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.totalDegree_monomial _ hc]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
    have hi_pos : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    exact le_trans hi_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  rw [mem_commPairSet_iff, polyCommEq_iff_eval]
  refine ⟨fun ⟨_, _, hcomm⟩ ↦ ?_, fun hcn ↦ ⟨hdegP, hdegQ, fun x ↦ ?_⟩⟩
  · have h1 := hcomm (fun _ ↦ 1)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_monomial, one_mul, one_pow] at h1
    rw [Finsupp.prod, Finset.prod_const_one, mul_one] at h1
    have hsplit : n = (n - 1) + 1 := by omega
    rw [hsplit, pow_succ] at h1
    exact mul_left_cancel₀ hc (by linear_combination h1)
  · simp only [Polynomial.eval_pow, Polynomial.eval_X, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_monomial, one_mul]
    rw [Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, ← pow_mul]
    rw [← Finset.prod_pow]
    simp only [← pow_mul]
    have hsplit : n = (n - 1) + 1 := by omega
    rw [show c ^ n = c from by rw [hsplit, pow_succ, hcn, one_mul]]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm]

private lemma totalDegree_aeval_X {ν : ℕ} (i : Fin ν) (f : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin ν) ℂ) f).totalDegree =
      f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · apply le_antisymm
    · rw [Polynomial.aeval_eq_sum_range]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      rw [MvPolynomial.totalDegree_X_pow]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    · have hcoeff :
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin ν) ℂ) f).coeff
            (Finsupp.single i f.natDegree) = f.coeff f.natDegree := by
        rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum,
          Finset.sum_eq_single f.natDegree]
        · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          simp
        · intro k _ hk
          rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          split_ifs with hsing
          · exact False.elim (hk (Finsupp.single_injective i hsing))
          · simp
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have hsupp : Finsupp.single i f.natDegree ∈
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin ν) ℂ) f).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf
      rw [MvPolynomial.totalDegree_eq]
      refine le_trans ?_ (Finset.le_sup hsupp)
      simp

/-- Necessity of the nondegeneracy condition `NotUnivariate`: for $\nu \ge 2$, the Chebyshev pair
$P(x) = T_2(x)$ and $Q(x_0, \ldots, x_{\nu - 1}) = T_3(x_0)$ belongs to $\mathscr{S}_\nu$, yet
$Q$ is not affinely conjugate to any monomial $c x^\alpha$. -/
theorem chebyshev_mem_commPairSet_not_monomial {ν : ℕ} (hν : 2 ≤ ν) :
    (Polynomial.Chebyshev.T ℂ 2,
        Polynomial.aeval (MvPolynomial.X ⟨0, by omega⟩) (Polynomial.Chebyshev.T ℂ 3)) ∈
      commPairSet ν ∧
    ∀ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin ν →₀ ℕ),
      conjMvPoly e
          (Polynomial.aeval (MvPolynomial.X ⟨0, by omega⟩) (Polynomial.Chebyshev.T ℂ 3)) ≠
        MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  let i₀ : Fin ν := ⟨0, by omega⟩
  have hT2 : Polynomial.Chebyshev.T ℂ 2 = 2 * Polynomial.X ^ 2 - 1 :=
    Polynomial.Chebyshev.T_two ℂ
  have hT3 : Polynomial.Chebyshev.T ℂ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have hrec := Polynomial.Chebyshev.T_add_two ℂ 1
    rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      Polynomial.Chebyshev.T_one, hT2] at hrec
    rw [hrec]
    ring
  have hdeg2 : (Polynomial.Chebyshev.T ℂ 2).natDegree = 2 := by
    rw [hT2]
    compute_degree!
  have hdeg3 : (Polynomial.Chebyshev.T ℂ 3).natDegree = 3 := by
    rw [hT3]
    compute_degree!
  refine ⟨?_, ?_⟩
  · rw [mem_commPairSet_iff, polyCommEq_iff_eval, hdeg2, totalDegree_aeval_X, hdeg3]
    refine ⟨by omega, by omega, fun x ↦ ?_⟩
    rw [eval_polynomial_aeval, eval_polynomial_aeval, MvPolynomial.eval_X, MvPolynomial.eval_X,
      ← Polynomial.eval_comp, ← Polynomial.eval_comp,
      ← Polynomial.Chebyshev.T_mul, ← Polynomial.Chebyshev.T_mul,
      show (2 : ℤ) * 3 = 3 * 2 by norm_num]
  · intro e c α hmon
    rw [conjMvPoly_aeval_X] at hmon
    set g := conjPoly e (Polynomial.Chebyshev.T ℂ 3)
    have hdeg_g : g.natDegree = 3 := by
      rw [natDegree_conjPoly, hdeg3]
    have hdeg_rhs : (MvPolynomial.C c * MvPolynomial.monomial α 1).totalDegree = 3 := by
      rw [← hmon, totalDegree_aeval_X, hdeg_g]
    have hc : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero, zero_mul, MvPolynomial.totalDegree_zero] at hdeg_rhs
      omega
    have h_eval : ∀ t : ℂ, g.eval t = c * t ^ (α i₀) := by
      intro t
      let xt : Fin ν → ℂ := fun i ↦ if i = i₀ then t else 1
      have hpt := congrArg (MvPolynomial.eval xt) hmon
      have hL : MvPolynomial.eval xt (Polynomial.aeval (MvPolynomial.X i₀) g) = g.eval t := by
        rw [eval_polynomial_aeval, MvPolynomial.eval_X]
        simp [xt]
      have hR : MvPolynomial.eval xt (MvPolynomial.C c * MvPolynomial.monomial α 1) =
          c * t ^ (α i₀) := by
        simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul]
        rw [Finsupp.prod]
        congr 1
        by_cases hi₀ : i₀ ∈ α.support
        · rw [Finset.prod_eq_single i₀]
          · simp [xt]
          · intro j _ hj
            simp [xt, hj]
          · intro hmem
            exact absurd hi₀ hmem
        · have hzero : α i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀
          rw [hzero, pow_zero, Finset.prod_eq_one]
          intro j hj
          have hj_ne : j ≠ i₀ := fun hjeq ↦ hi₀ (hjeq ▸ hj)
          simp [xt, hj_ne]
      rw [← hL, ← hR, hpt]
    have hg_eq : g = Polynomial.C c * Polynomial.X ^ (α i₀) := by
      apply Polynomial.funext
      intro t
      simp [h_eval t]
    have hαi₀ : α i₀ = 3 := by
      have hd : (Polynomial.C c * Polynomial.X ^ (α i₀)).natDegree = 3 := by
        rw [← hg_eq, hdeg_g]
      rw [Polynomial.natDegree_C_mul_X_pow _ _ hc] at hd
      exact hd
    rw [hαi₀] at hg_eq
    set a := e.linear 1
    set b := e 0
    have ha : a ≠ 0 := AffineEquiv.linear_one_ne_zero e
    have hrel : ∀ w : ℂ, a * (4 * w ^ 3 - 3 * w) + b = c * (a * w + b) ^ 3 := by
      intro w
      have h1 := congrArg (Polynomial.eval (e w)) hg_eq
      simp only [g, eval_conjPoly, AffineEquiv.symm_apply_apply, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hT3, Polynomial.eval_sub,
        Polynomial.eval_ofNat] at h1
      rw [AffineEquiv.apply_eq_linear_one_mul_add e (4 * w ^ 3 - 3 * w),
        AffineEquiv.apply_eq_linear_one_mul_add e w] at h1
      exact h1
    have h0 := hrel 0
    have h1 := hrel 1
    have hm1 := hrel (-1)
    have h2 := hrel 2
    have hb : b = 0 := by
      have hsum : 6 * c * a ^ 2 * b = 0 := by
        linear_combination -(h1 + hm1 - 2 * h0)
      rcases mul_eq_zero.mp hsum with hca | hb0
      · rcases mul_eq_zero.mp hca with hc6 | ha2
        · rcases mul_eq_zero.mp hc6 with h6 | hc0
          · norm_num at h6
          · exact absurd hc0 hc
        · exact absurd ha2 (pow_ne_zero 2 ha)
      · exact hb0
    rw [hb] at h1 h2
    have ha_zero : 18 * a = 0 := by
      linear_combination h2 - 8 * h1
    rcases mul_eq_zero.mp ha_zero with h18 | ha0
    · norm_num at h18
    · exact ha ha0

end Papers.arxiv_2412_10465
