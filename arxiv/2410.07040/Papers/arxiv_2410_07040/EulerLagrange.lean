module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Join, Emmanuel Delaleau, Michel
   Fliess, "The Euler-Lagrange equation and optimal control: Preliminary results",
   arXiv:2410.07040, https://arxiv.org/abs/2410.07040. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07040.ModuleSetting
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Euler-Lagrange Equations, LQR Pullbacks, and Two-Point Boundary Problems

Formalization of Section 3 of Join, Delaleau, and Fliess,
*The Euler-Lagrange equation and optimal control: Preliminary results* (`arXiv:2410.07040`):

1. **Shifted quadratic Lagrangians and Euler-Lagrange equations (Section 3.1, Eqs. 3–4,
   Proposition 1)**: jet coordinates `JetIndex ν`, evaluation `jetEval`, shifted quadratic
   Lagrangians `shiftedQuadLagrangian`, partial derivative calculation via `HasDerivAt`,
   Euler-Lagrange differential operator `eulerLagrangeQuadOp`, membership of the homogeneous
   operator `eulerLagrangeHomOp` in $\mathrm{span}_{\mathbb{R}[\frac{d}{dt}]}(\mathbf{z})$,
   Proposition 1 (`eulerLagrangeQuadOp_eq_zero_iff` and
   `eulerLagrangeQuadOp_eq_two_chi_zero_of_row_zero_id`), and a concrete counterexample
   `eulerLagrangeQuadOp_counterexample_prop1` when cross-derivative terms couple $z$ and $\dot{z}$.
2. **Connection with classic LQR (Section 3.2, Eqs. 5–6, Proposition 2)**: pullback of the LQR
   cost $x^T Q x + u^T R u$ along a linear flat parameterization `(Mx, Mu)`, proving positive
   semidefiniteness in full generality (`lqrPullback_posSemidef`), strict positive definiteness
   when `(Mx, Mu)` is injective (`lqrPullback_posDef_of_injective`) and explicitly for the SISO
   controllability canonical form (`sisoCanonicalLqrPullback_posDef`), plus a multivariable
   counterexample (`lqrPullback_not_posDef_counterexample`) when $\sum_\lambda (\nu_\lambda + 1) >
   n + m$.
3. **Two-point boundary-value problem (Section 3.3, Eqs. 7–8, Proposition 3)**: boundary evaluation
   matrix `twoPointBoundaryMatrix` on $2n$ basis solutions $\{s_1, \dots, s_{2n}\}$, Cramer's rule
   solution `twoPointBoundary_cramer`, basis invariance of invertibility
   `twoPointBoundary_basis_invariant`, and an explicit $n = 1$ witness on $\{e^t, e^{-t}\}$.

## Main declarations

- `Papers.arxiv_2410_07040.JetIndex`, `Papers.arxiv_2410_07040.jetEval`
- `Papers.arxiv_2410_07040.shiftedQuadLagrangian`,
  `Papers.arxiv_2410_07040.shiftedQuadLagrangian_pos_of_posDef`,
  `Papers.arxiv_2410_07040.partialShiftedQuadLagrangian_eq`
- `Papers.arxiv_2410_07040.eulerLagrangeQuadOp`, `Papers.arxiv_2410_07040.eulerLagrangeHomOp`
- `Papers.arxiv_2410_07040.eulerLagrangeHomOp_eq_sum_evalDiffOp`
- `Papers.arxiv_2410_07040.eulerLagrangeQuadOp_eq_zero_iff`
- `Papers.arxiv_2410_07040.eulerLagrangeQuadOp_eq_two_chi_zero_of_row_zero_id`
- `Papers.arxiv_2410_07040.eulerLagrangeQuadOp_counterexample_prop1`
- `Papers.arxiv_2410_07040.lqrInstantCost`, `Papers.arxiv_2410_07040.lqrIntegralCost`
- `Papers.arxiv_2410_07040.lqrPullbackMatrix`, `Papers.arxiv_2410_07040.lqrPullback_posSemidef`,
  `Papers.arxiv_2410_07040.lqrPullback_posDef_of_injective`,
  `Papers.arxiv_2410_07040.sisoCanonicalLqrPullback_posDef`,
  `Papers.arxiv_2410_07040.lqrPullback_not_posDef_counterexample`
- `Papers.arxiv_2410_07040.twoPointBoundaryMatrix`,
  `Papers.arxiv_2410_07040.twoPointBoundary_linear_combination`,
  `Papers.arxiv_2410_07040.twoPointBoundary_cramer`,
  `Papers.arxiv_2410_07040.twoPointBoundary_basis_invariant`,
  `Papers.arxiv_2410_07040.integratorTwoPointBoundary_invertible`

## Source correspondence

Compiled `Conf_0.tex`, Section 3:
- Eq. (3): `shiftedQuadLagrangian`
- Eq. (4) & Proposition 1 (line 223): `eulerLagrangeQuadOp`,
  `eulerLagrangeQuadOp_eq_zero_iff`, `eulerLagrangeQuadOp_eq_two_chi_zero_of_row_zero_id`
- Eq. (5), Eq. (6), & Proposition 2 (line 273):
  `lqrInstantCost`, `lqrIntegralCost`, `lqrPullbackMatrix`, `lqrPullback_posSemidef`,
  `lqrPullback_posDef_of_injective`, `sisoCanonicalLqrPullback_posDef`
- Eq. (7), Eq. (8), & Proposition 3 (line 319):
  `twoPointBoundaryMatrix`, `twoPointBoundary_cramer`, `twoPointBoundary_basis_invariant`
-/

public section

namespace Papers.arxiv_2410_07040

open Polynomial
open scoped Matrix

private lemma finsupp_quad_eq_dotProduct {α : Type*} [Fintype α]
    (Q : Matrix α α ℝ) (v : α → ℝ) :
    ((Finsupp.equivFunOnFinite.symm v).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm v).sum fun j xj ↦ star xi * Q i j * xj) =
      dotProduct v (Q *ᵥ v) := by
  classical
  simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma posSemidef_dotProduct_nonneg {α : Type*} [Fintype α]
    {Q : Matrix α α ℝ} (hQ : Q.PosSemidef) (v : α → ℝ) :
    0 ≤ dotProduct v (Q *ᵥ v) := by
  rw [← finsupp_quad_eq_dotProduct]
  exact hQ.2 (Finsupp.equivFunOnFinite.symm v)

private lemma posDef_dotProduct_pos {α : Type*} [Fintype α]
    {Q : Matrix α α ℝ} (hQ : Q.PosDef) {v : α → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (Q *ᵥ v) := by
  rw [← finsupp_quad_eq_dotProduct]
  refine @hQ.2 (Finsupp.equivFunOnFinite.symm v) fun h0 ↦ hv ?_
  have h1 := congr_arg Finsupp.equivFunOnFinite h0
  exact h1

private lemma posDef_of_dotProduct_pos {α : Type*} [Fintype α]
    {Q : Matrix α α ℝ} (hQ : Q.IsSymm) (hpos : ∀ v : α → ℝ, v ≠ 0 → 0 < dotProduct v (Q *ᵥ v)) :
    Q.PosDef := by
  classical
  refine ⟨hQ, fun vf hvf ↦ ?_⟩
  have hv : (vf : α → ℝ) ≠ 0 := fun h0 ↦ hvf (Finsupp.ext fun a ↦ congr_fun h0 a)
  have hlt := hpos (vf : α → ℝ) hv
  have heq : ((Finsupp.equivFunOnFinite.symm (vf : α → ℝ)).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm (vf : α → ℝ)).sum fun j xj ↦ star xi * Q i j * xj) =
      vf.sum fun i xi ↦ vf.sum fun j xj ↦ star xi * Q i j * xj := by
    simp [Finsupp.sum_fintype]
  rw [← finsupp_quad_eq_dotProduct, heq] at hlt
  exact hlt

private lemma posSemidef_of_dotProduct_nonneg {α : Type*} [Fintype α]
    {Q : Matrix α α ℝ} (hQ : Q.IsSymm) (hnn : ∀ v : α → ℝ, 0 ≤ dotProduct v (Q *ᵥ v)) :
    Q.PosSemidef := by
  classical
  refine ⟨hQ, fun vf ↦ ?_⟩
  have hle := hnn (vf : α → ℝ)
  have heq : ((Finsupp.equivFunOnFinite.symm (vf : α → ℝ)).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm (vf : α → ℝ)).sum fun j xj ↦ star xi * Q i j * xj) =
      vf.sum fun i xi ↦ vf.sum fun j xj ↦ star xi * Q i j * xj := by
    simp [Finsupp.sum_fintype]
  rw [← finsupp_quad_eq_dotProduct, heq] at hle
  exact hle

/-! ### 1. Shifted quadratic Lagrangians and Proposition 1 (Section 3.1) -/

section ShiftedQuadratic

/-- Jet coordinate index $(\iota, k)$ representing the $k$-th derivative $z_\iota^{(k)}$ for
$\iota \in \mathrm{Fin}\, m$ and $0 \le k \le \nu_\iota$. -/
abbrev JetIndex {m : ℕ} (ν : Fin m → ℕ) := (ι : Fin m) × Fin (ν ι + 1)

/-- Jet vector $(z_1(t), \dots, z_1^{(\nu_1)}(t), \dots, z_m(t), \dots, z_m^{(\nu_m)}(t))$
evaluated at $t \in \mathbb{R}$. -/
noncomputable def jetEval {m : ℕ} (ν : Fin m → ℕ) (z : Fin m → ℝ → ℝ) (t : ℝ) :
    JetIndex ν → ℝ :=
  fun p ↦ iteratedDeriv p.2.val (z p.1) t

/-- Equation (3): Time-invariant shifted quadratic Lagrangian
$\mathcal{L}(v) = (v - \chi)^T Q (v - \chi)$. -/
def shiftedQuadLagrangian {m : ℕ} {ν : Fin m → ℕ} (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ)
    (χ : JetIndex ν → ℝ) (v : JetIndex ν → ℝ) : ℝ :=
  dotProduct (v - χ) (Q *ᵥ (v - χ))

lemma shiftedQuadLagrangian_def {m : ℕ} {ν : Fin m → ℕ} (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ)
    (χ : JetIndex ν → ℝ) (v : JetIndex ν → ℝ) :
    shiftedQuadLagrangian Q χ v = dotProduct (v - χ) (Q *ᵥ (v - χ)) := by
  rfl

/-- Strict positivity of `shiftedQuadLagrangian Q χ v` for $v \neq \chi$ when $Q$ is positive
definite. -/
theorem shiftedQuadLagrangian_pos_of_posDef {m : ℕ} {ν : Fin m → ℕ}
    {Q : Matrix (JetIndex ν) (JetIndex ν) ℝ} (hQ : Q.PosDef) {χ v : JetIndex ν → ℝ}
    (hv : v ≠ χ) : 0 < shiftedQuadLagrangian Q χ v := by
  exact posDef_dotProduct_pos hQ (sub_ne_zero.mpr hv)

/-- Partial derivative of `shiftedQuadLagrangian Q χ`
along coordinate $p \in \mathrm{JetIndex}\,\nu$ for symmetric $Q$:
$\frac{\partial \mathcal{L}}{\partial v_p}(v) = 2 \sum_q Q_{p, q} (v_q - \chi_q)$. -/
theorem partialShiftedQuadLagrangian_eq {m : ℕ} {ν : Fin m → ℕ}
    {Q : Matrix (JetIndex ν) (JetIndex ν) ℝ} (hQ : Q.IsSymm) (χ v : JetIndex ν → ℝ)
    (p : JetIndex ν) :
    deriv (fun s : ℝ ↦ shiftedQuadLagrangian Q χ (Function.update v p s)) (v p) =
      2 * ∑ q : JetIndex ν, Q p q * (v q - χ q) := by
  have hfun : (fun s : ℝ ↦ shiftedQuadLagrangian Q χ (Function.update v p s)) =
      fun s : ℝ ↦ ∑ i : JetIndex ν, ∑ j : JetIndex ν,
        (Function.update v p s i - χ i) *
          (Q i j * (Function.update v p s j - χ j)) := by
    ext s
    simp [shiftedQuadLagrangian, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hfun]
  have hterm : ∀ i j : JetIndex ν,
      HasDerivAt (fun s : ℝ ↦
          (Function.update v p s i - χ i) * (Q i j * (Function.update v p s j - χ j)))
        ((if i = p then 1 else 0) * (Q i j * (v j - χ j)) +
          (v i - χ i) * (Q i j * (if j = p then 1 else 0))) (v p) := by
    intro i j
    have hi : HasDerivAt (fun s : ℝ ↦ Function.update v p s i - χ i)
        (if i = p then 1 else 0) (v p) := by
      by_cases hip : i = p
      · subst hip
        simpa using (hasDerivAt_id (v i)).sub_const (χ i)
      · simp [hip, hasDerivAt_const]
    have hj : HasDerivAt (fun s : ℝ ↦ Q i j * (Function.update v p s j - χ j))
        (Q i j * (if j = p then 1 else 0)) (v p) := by
      by_cases hjp : j = p
      · subst hjp
        simpa using ((hasDerivAt_id (v j)).sub_const (χ j)).const_mul (Q i j)
      · simp [hjp, hasDerivAt_const]
    simpa [Function.update_self] using hi.fun_mul hj
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : JetIndex ν, ∑ j : JetIndex ν,
        (Function.update v p s i - χ i) * (Q i j * (Function.update v p s j - χ j)))
      (∑ i : JetIndex ν, ∑ j : JetIndex ν,
        ((if i = p then 1 else 0) * (Q i j * (v j - χ j)) +
          (v i - χ i) * (Q i j * (if j = p then 1 else 0)))) (v p) :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  rw [hsum.deriv]
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ i : JetIndex ν, ∑ j : JetIndex ν,
      (if i = p then (1 : ℝ) else 0) * (Q i j * (v j - χ j))) =
      ∑ j : JetIndex ν, Q p j * (v j - χ j) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hip
      simp [hip]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have h2 : (∑ i : JetIndex ν, ∑ j : JetIndex ν,
      (v i - χ i) * (Q i j * (if j = p then (1 : ℝ) else 0))) =
      ∑ i : JetIndex ν, Q p i * (v i - χ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · have hsym : Q i p = Q p i := congr_fun (congr_fun hQ p) i
      simp [hsym, mul_comm]
    · intro j _ hjp
      simp [hjp]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  rw [h1, h2, two_mul]

/-- Equation (4): The $\iota$-th Euler-Lagrange differential operator
$\sum_{k=0}^{\nu_\iota} (-1)^k \frac{d^k}{dt^k}\left(\frac{\partial \mathcal{L}}{\partial
z_\iota^{(k)}}\right)(t)$ associated to `shiftedQuadLagrangian Q χ`. -/
noncomputable def eulerLagrangeQuadOp {m : ℕ} {ν : Fin m → ℕ}
    (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ) (χ : JetIndex ν → ℝ)
    (z : Fin m → ℝ → ℝ) (ι : Fin m) (t : ℝ) : ℝ :=
  ∑ k : Fin (ν ι + 1), (-1 : ℝ) ^ k.val *
    iteratedDeriv k.val (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * (jetEval ν z s q - χ q)) t

/-- For symmetric $Q$, `eulerLagrangeQuadOp` equals the literal Euler-Lagrange expression
$\sum_{k=0}^{\nu_\iota} (-1)^k \frac{d^k}{dt^k}\left(\frac{\partial \mathcal{L}}{\partial
z_\iota^{(k)}}\right)(t)$ of `shiftedQuadLagrangian Q χ`. -/
theorem eulerLagrangeQuadOp_eq_partialDeriv {m : ℕ} {ν : Fin m → ℕ}
    {Q : Matrix (JetIndex ν) (JetIndex ν) ℝ} (hQ : Q.IsSymm) (χ : JetIndex ν → ℝ)
    (z : Fin m → ℝ → ℝ) (ι : Fin m) (t : ℝ) :
    eulerLagrangeQuadOp Q χ z ι t =
      ∑ k : Fin (ν ι + 1), (-1 : ℝ) ^ k.val *
        iteratedDeriv k.val
          (fun s ↦ deriv
            (fun r : ℝ ↦ shiftedQuadLagrangian Q χ (Function.update (jetEval ν z s) ⟨ι, k⟩ r))
            (jetEval ν z s ⟨ι, k⟩)) t := by
  unfold eulerLagrangeQuadOp
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn :
      (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * (jetEval ν z s q - χ q)) =
        (fun s ↦ deriv
          (fun r : ℝ ↦ shiftedQuadLagrangian Q χ (Function.update (jetEval ν z s) ⟨ι, k⟩ r))
          (jetEval ν z s ⟨ι, k⟩)) := by
    ext s
    exact (partialShiftedQuadLagrangian_eq hQ χ (jetEval ν z s) ⟨ι, k⟩).symm
  rw [hfn]

/-- Homogeneous linear part $H_\iota(\mathbf{z})(t)$ of the quadratic Euler-Lagrange operator. -/
noncomputable def eulerLagrangeHomOp {m : ℕ} {ν : Fin m → ℕ}
    (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ) (z : Fin m → ℝ → ℝ) (ι : Fin m) (t : ℝ) : ℝ :=
  ∑ k : Fin (ν ι + 1), (-1 : ℝ) ^ k.val *
    iteratedDeriv k.val (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * jetEval ν z s q) t

private lemma iteratedDeriv_comp_eq {k j : ℕ} {f : ℝ → ℝ} :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (k + j) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_infty_iteratedDeriv_el {j : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j f) := by
  rw [contDiff_infty]
  intro n
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · rw [iteratedDeriv_comp_eq]
    exact hf.continuous_iteratedDeriv (r + j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (r + j))).le
  · rw [iteratedDeriv_comp_eq]
    exact hf.differentiable_iteratedDeriv (r + j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (r + j)))

private lemma iteratedDeriv_finset_sum_el {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g a)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ ∑ a ∈ s, g a x) t = ∑ a ∈ s, iteratedDeriv k (g a) t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, g b x) = g a + fun x ↦ ∑ b ∈ s, g b x := by
      ext x
      simp [Finset.sum_insert ha]
    have hga : ContDiff ℝ (⊤ : ℕ∞) (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ b ∈ s, g b x) :=
      ContDiff.sum fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hle : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)).le
    rw [hsum, iteratedDeriv_add (hga.contDiffAt.of_le hle) (hgs.contDiffAt.of_le hle),
      Finset.sum_insert ha, ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))]

private lemma iteratedDeriv_const_eq_zero {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ c) = 0 := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k =>
    ext t
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun _ : ℝ ↦ c) = 0 := by
      ext s
      exact deriv_const s c
    rw [hderiv]
    simp

/-- Proposition 1 (structural membership): For smooth flat outputs $z_1, \dots, z_m$, each
homogeneous Euler-Lagrange expression $H_\iota(\mathbf{z})$ belongs to
$\mathrm{span}_{\mathbb{R}[\frac{d}{dt}]}(\mathbf{z})$, realized explicitly by polynomial
differential operators $P_{\iota,\mu} \in \mathbb{R}[X]$. -/
theorem eulerLagrangeHomOp_eq_sum_evalDiffOp {m : ℕ} {ν : Fin m → ℕ}
    (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ) {z : Fin m → ℝ → ℝ}
    (hz : ∀ μ : Fin m, ContDiff ℝ (⊤ : ℕ∞) (z μ)) (ι : Fin m) (t : ℝ) :
    eulerLagrangeHomOp Q z ι t =
      ∑ μ : Fin m, evalDiffOp
        (∑ k : Fin (ν ι + 1), ∑ j : Fin (ν μ + 1),
          monomial (k.val + j.val) (2 * (-1 : ℝ) ^ k.val * Q ⟨ι, k⟩ ⟨μ, j⟩))
        (z μ) t := by
  let P : Fin m → ℝ[X] := fun μ ↦ ∑ k : Fin (ν ι + 1), ∑ j : Fin (ν μ + 1),
    monomial (k.val + j.val) (2 * (-1 : ℝ) ^ k.val * Q ⟨ι, k⟩ ⟨μ, j⟩)
  change eulerLagrangeHomOp Q z ι t = ∑ μ : Fin m, evalDiffOp (P μ) (z μ) t
  unfold eulerLagrangeHomOp jetEval
  have hk_term : ∀ k : Fin (ν ι + 1),
      (-1 : ℝ) ^ k.val * iteratedDeriv k.val
        (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * iteratedDeriv q.2.val (z q.1) s) t =
      ∑ μ : Fin m, ∑ j : Fin (ν μ + 1),
        (2 * (-1 : ℝ) ^ k.val * Q ⟨ι, k⟩ ⟨μ, j⟩) * iteratedDeriv (k.val + j.val) (z μ) t := by
    intro k
    have hrew : (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * iteratedDeriv q.2.val (z q.1) s) =
        fun s ↦ ∑ q : JetIndex ν, (2 * Q ⟨ι, k⟩ q) * iteratedDeriv q.2.val (z q.1) s := by
      ext s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hrew, iteratedDeriv_finset_sum_el]
    · rw [Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let q : JetIndex ν := ⟨μ, j⟩
      rw [iteratedDeriv_const_mul_field (2 * Q ⟨ι, k⟩ q) (iteratedDeriv q.2.val (z q.1)),
        iteratedDeriv_comp_eq]
      dsimp [q]
      ring
    · intro q _
      exact contDiff_const.mul (contDiff_infty_iteratedDeriv_el (hz q.1))
  simp_rw [hk_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hP : evalDiffOp (P μ) (z μ) t =
      ∑ k : Fin (ν ι + 1), ∑ j : Fin (ν μ + 1),
        evalDiffOp (monomial (k.val + j.val) (2 * (-1 : ℝ) ^ k.val * Q ⟨ι, k⟩ ⟨μ, j⟩))
          (z μ) t := by
    simp only [P]
    induction (Finset.univ : Finset (Fin (ν ι + 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalDiffOp_add, ih]
      congr 1
      induction (Finset.univ : Finset (Fin (ν μ + 1))) using Finset.induction_on with
      | empty => simp
      | insert b s' hb ih' =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, evalDiffOp_add, ih']
  rw [hP]
  simp_rw [evalDiffOp_monomial]

/-- Proposition 1 (`Conf_0.tex`, line 223, exact form): On smooth trajectories $z$, the
Euler-Lagrange equation $\mathrm{EL}_\iota(\mathbf{z})(t) = 0$ holds if and only if
$H_\iota(\mathbf{z})(t) = 2 \sum_{q : \mathrm{JetIndex}\,\nu} Q_{(\iota, 0), q} \chi_q$. -/
theorem eulerLagrangeQuadOp_eq_zero_iff {m : ℕ} {ν : Fin m → ℕ}
    (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ) (χ : JetIndex ν → ℝ) {z : Fin m → ℝ → ℝ}
    (hz : ∀ μ : Fin m, ContDiff ℝ (⊤ : ℕ∞) (z μ)) (ι : Fin m) (t : ℝ) :
    eulerLagrangeQuadOp Q χ z ι t = 0 ↔
      eulerLagrangeHomOp Q z ι t = 2 * ∑ q : JetIndex ν, Q ⟨ι, 0⟩ q * χ q := by
  have hsplit : eulerLagrangeQuadOp Q χ z ι t =
      eulerLagrangeHomOp Q z ι t - 2 * ∑ q : JetIndex ν, Q ⟨ι, 0⟩ q * χ q := by
    unfold eulerLagrangeQuadOp eulerLagrangeHomOp
    have hterm : ∀ k : Fin (ν ι + 1),
        (-1 : ℝ) ^ k.val * iteratedDeriv k.val
          (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * (jetEval ν z s q - χ q)) t =
        (-1 : ℝ) ^ k.val * iteratedDeriv k.val
          (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * jetEval ν z s q) t -
        (-1 : ℝ) ^ k.val * iteratedDeriv k.val
          (fun _ : ℝ ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * χ q) t := by
      intro k
      have hdiff : (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * (jetEval ν z s q - χ q)) =
          (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * jetEval ν z s q) -
          (fun _ : ℝ ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * χ q) := by
        ext s
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * jetEval ν z s q) := by
        refine contDiff_const.mul (ContDiff.sum fun q _ ↦ ?_)
        exact contDiff_const.mul (contDiff_infty_iteratedDeriv_el (hz q.1))
      have hcd2 : ContDiff ℝ (⊤ : ℕ∞)
          (fun _ : ℝ ↦ 2 * ∑ q : JetIndex ν, Q ⟨ι, k⟩ q * χ q) := contDiff_const
      have hle : (k.val : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k.val)).le
      rw [hdiff, iteratedDeriv_sub (hcd1.contDiffAt.of_le hle) (hcd2.contDiffAt.of_le hle)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (ν ι + 1))]
    · simp
    · intro k _ hk0
      have hkval : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      rw [iteratedDeriv_const_eq_zero hkval]
      simp
    · intro hmem
      exact (hmem (Finset.mem_univ 0)).elim
  rw [hsplit, sub_eq_zero]

/-- Proposition 1 (diagonal zero-derivative row specialization): When $Q_{(\iota, 0), (\mu, j)} =
\delta_{\iota,\mu}\delta_{0,j}$, $\mathrm{EL}_\iota(\mathbf{z})(t) = 0$ reduces to
$H_\iota(\mathbf{z})(t) = 2\chi_{(\iota, 0)}$, which is homogeneous iff $\chi_{(\iota, 0)} = 0$.
-/
theorem eulerLagrangeQuadOp_eq_two_chi_zero_of_row_zero_id {m : ℕ} {ν : Fin m → ℕ}
    (Q : Matrix (JetIndex ν) (JetIndex ν) ℝ)
    (hrow : ∀ (ι μ : Fin m) (j : Fin (ν μ + 1)),
      Q ⟨ι, 0⟩ ⟨μ, j⟩ = if ι = μ ∧ j.val = 0 then 1 else 0)
    (χ : JetIndex ν → ℝ) {z : Fin m → ℝ → ℝ}
    (hz : ∀ μ : Fin m, ContDiff ℝ (⊤ : ℕ∞) (z μ)) (ι : Fin m) (t : ℝ) :
    eulerLagrangeQuadOp Q χ z ι t = 0 ↔ eulerLagrangeHomOp Q z ι t = 2 * χ ⟨ι, 0⟩ := by
  rw [eulerLagrangeQuadOp_eq_zero_iff Q χ hz ι t]
  have hsum : (∑ q : JetIndex ν, Q ⟨ι, 0⟩ q * χ q) = χ ⟨ι, 0⟩ := by
    rw [Finset.sum_eq_single (⟨ι, 0⟩ : JetIndex ν)]
    · simp [hrow]
    · intro q _ hq
      rcases q with ⟨μ, j⟩
      rw [hrow]
      simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      rintro ⟨rfl, hj0⟩
      exact (hq (Sigma.ext rfl (heq_of_eq (Fin.ext hj0)))).elim
    · intro hmem
      exact (hmem (Finset.mem_univ (⟨ι, 0⟩ : JetIndex ν))).elim
  rw [hsum]

/-- Counterexample to the unnormalized RHS $2(\chi_1^0,\dots,\chi_m^0)^T$ in Proposition 1
(`Conf_0.tex`, line 223): for $m = 1$, $\nu_0 = 1$, symmetric positive-definite
$Q = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$, and $\chi = (0, 1)$, we have
$\chi_1^0 = 0$ yet $\mathrm{EL}_1(z)(t) = 0 \iff 2 z_1(t) - 2 \ddot{z}_1(t) = 1 \neq 0$. -/
theorem eulerLagrangeQuadOp_counterexample_prop1 :
    let ν : Fin 1 → ℕ := fun _ ↦ 1
    let p₀ : JetIndex ν := ⟨0, 0⟩
    let p₁ : JetIndex ν := ⟨0, 1⟩
    let Q : Matrix (JetIndex ν) (JetIndex ν) ℝ :=
      Matrix.of fun a b ↦ if a = b then 1 else (1 / 2 : ℝ)
    let χ : JetIndex ν → ℝ := fun p ↦ if p = p₁ then 1 else 0
    Q.PosDef ∧ χ p₀ = 0 ∧
      ∀ {z : Fin 1 → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (z 0) → ∀ t : ℝ,
        (eulerLagrangeQuadOp Q χ z 0 t = 0 ↔
          2 * z 0 t - 2 * iteratedDeriv 2 (z 0) t = 1) := by
  intro ν p₀ p₁ Q χ
  have hQ_symm : Q.IsSymm := by
    ext a b
    simp [Q, eq_comm]
  have hQ_pos : Q.PosDef := by
    refine posDef_of_dotProduct_pos hQ_symm fun v hv ↦ ?_
    have hv_ne : v p₀ ≠ 0 ∨ v p₁ ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext p
      rcases p with ⟨i, j⟩
      fin_cases i
      fin_cases j
      · exact h.1
      · exact h.2
    have hquad : dotProduct v (Q *ᵥ v) =
        (v p₀ + (1 / 2 : ℝ) * v p₁) ^ 2 + (3 / 4 : ℝ) * (v p₁) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fin.sum_univ_one]
      change ∑ x : Fin 2, v ⟨0, x⟩ * ∑ y : Fin 2, Q ⟨0, x⟩ ⟨0, y⟩ * v ⟨0, y⟩ = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Q, p₀, p₁]
      ring
    rw [hquad]
    rcases hv_ne with h0 | h1
    · by_cases h1' : v p₁ = 0
      · simp [h1', sq_pos_of_ne_zero h0]
      · have h2 : 0 < (3 / 4 : ℝ) * (v p₁) ^ 2 := by positivity
        have h3 : 0 ≤ (v p₀ + (1 / 2 : ℝ) * v p₁) ^ 2 := sq_nonneg _
        linarith
    · have h2 : 0 < (3 / 4 : ℝ) * (v p₁) ^ 2 := by positivity
      have h3 : 0 ≤ (v p₀ + (1 / 2 : ℝ) * v p₁) ^ 2 := sq_nonneg _
      linarith
  refine ⟨hQ_pos, by simp [χ, p₀, p₁], ?_⟩
  intro z hz t
  rw [eulerLagrangeQuadOp_eq_zero_iff Q χ (fun i ↦ by fin_cases i; exact hz) 0 t]
  have hhom : eulerLagrangeHomOp Q z 0 t = 2 * z 0 t - 2 * iteratedDeriv 2 (z 0) t := by
    unfold eulerLagrangeHomOp jetEval
    change ∑ k : Fin 2, (-1 : ℝ) ^ k.val * iteratedDeriv k.val
      (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨0, k⟩ q * iteratedDeriv q.2.val (z q.1) s) t = _
    rw [Fin.sum_univ_two]
    have h0 : (-1 : ℝ) ^ (0 : Fin 2).val * iteratedDeriv (0 : Fin 2).val
        (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨0, 0⟩ q * iteratedDeriv q.2.val (z q.1) s) t =
        2 * z 0 t + deriv (z 0) t := by
      simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fintype.sum_sigma,
        Fin.sum_univ_one]
      change 2 * ∑ j : Fin 2, Q ⟨0, 0⟩ ⟨0, j⟩ * iteratedDeriv j.val (z 0) t = _
      rw [Fin.sum_univ_two]
      simp [Q, iteratedDeriv_one]
      ring
    have h1 : (-1 : ℝ) ^ (1 : Fin 2).val * iteratedDeriv (1 : Fin 2).val
        (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨0, 1⟩ q * iteratedDeriv q.2.val (z q.1) s) t =
        -(deriv (z 0) t + 2 * iteratedDeriv 2 (z 0) t) := by
      have hfun : (fun s ↦ 2 * ∑ q : JetIndex ν, Q ⟨0, 1⟩ q * iteratedDeriv q.2.val (z q.1) s) =
          fun s ↦ z 0 s + 2 * deriv (z 0) s := by
        ext s
        simp only [Fintype.sum_sigma, Fin.sum_univ_one]
        change 2 * ∑ j : Fin 2, Q ⟨0, 1⟩ ⟨0, j⟩ * iteratedDeriv j.val (z 0) s = _
        rw [Fin.sum_univ_two]
        simp [Q, iteratedDeriv_one]
        ring
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (z 0)) := by
        simpa [iteratedDeriv_one] using contDiff_infty_iteratedDeriv_el (j := 1) hz
      have hdiff0 : Differentiable ℝ (z 0) :=
        hz.differentiable (WithTop.coe_ne_zero.mpr (by simp))
      have hdiff1 : Differentiable ℝ (deriv (z 0)) :=
        hcd1.differentiable (WithTop.coe_ne_zero.mpr (by simp))
      simp only [Fin.val_one, pow_one, neg_mul, one_mul]
      rw [hfun, iteratedDeriv_one, deriv_fun_add (hdiff0 t) ((hdiff1.const_mul 2) t),
        deriv_const_mul 2 (hdiff1 t),
        show deriv (deriv (z 0)) t = iteratedDeriv 2 (z 0) t by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
    rw [h0, h1]
    ring
  have hrhs : (2 * ∑ q : JetIndex ν, Q ⟨0, 0⟩ q * χ q) = 1 := by
    simp only [Fintype.sum_sigma, Fin.sum_univ_one]
    change 2 * ∑ j : Fin 2, Q ⟨0, 0⟩ ⟨0, j⟩ * χ ⟨0, j⟩ = 1
    rw [Fin.sum_univ_two]
    simp [Q, χ, p₁]
  rw [hhom, hrhs]

end ShiftedQuadratic

/-! ### 2. Connection with classic LQR and Proposition 2 (Section 3.2) -/

section LQRConnection

/-- Instantaneous LQR quadratic cost $x^T Q x + u^T R u$ in Equation (6). -/
def lqrInstantCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  dotProduct x (Q *ᵥ x) + dotProduct u (R *ᵥ u)

/-- Finite-horizon LQR integral cost
$J_{\mathrm{LQR}} = \int_0^T (x(t)^T Q x(t) + u(t)^T R u(t))\,dt$ in Eq. (6). -/
noncomputable def lqrIntegralCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, lqrInstantCost Q R (x t) (u t)

/-- Pulled-back quadratic form matrix $M_x^T Q M_x + M_u^T R M_u$ on flat-output jet coordinates
when $x = M_x \zeta$ and $u = M_u \zeta$. -/
def lqrPullbackMatrix {n m r : ℕ} {ν : Fin r → ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Mx : Matrix (Fin n) (JetIndex ν) ℝ)
    (Mu : Matrix (Fin m) (JetIndex ν) ℝ) : Matrix (JetIndex ν) (JetIndex ν) ℝ :=
  Mxᵀ * Q * Mx + Muᵀ * R * Mu

theorem dotProduct_lqrPullbackMatrix {n m r : ℕ} {ν : Fin r → ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Mx : Matrix (Fin n) (JetIndex ν) ℝ) (Mu : Matrix (Fin m) (JetIndex ν) ℝ)
    (ζ : JetIndex ν → ℝ) :
    dotProduct ζ ((lqrPullbackMatrix Q R Mx Mu) *ᵥ ζ) =
      lqrInstantCost Q R (Mx *ᵥ ζ) (Mu *ᵥ ζ) := by
  unfold lqrPullbackMatrix lqrInstantCost
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  · calc
      dotProduct ζ ((Mxᵀ * Q * Mx) *ᵥ ζ) =
          dotProduct ζ (Mxᵀ *ᵥ (Q *ᵥ (Mx *ᵥ ζ))) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (ζ ᵥ* Mxᵀ) (Q *ᵥ (Mx *ᵥ ζ)) :=
          Matrix.dotProduct_mulVec ζ Mxᵀ (Q *ᵥ (Mx *ᵥ ζ))
      _ = dotProduct (Mx *ᵥ ζ) (Q *ᵥ (Mx *ᵥ ζ)) := by rw [Matrix.vecMul_transpose]
  · calc
      dotProduct ζ ((Muᵀ * R * Mu) *ᵥ ζ) =
          dotProduct ζ (Muᵀ *ᵥ (R *ᵥ (Mu *ᵥ ζ))) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (ζ ᵥ* Muᵀ) (R *ᵥ (Mu *ᵥ ζ)) :=
          Matrix.dotProduct_mulVec ζ Muᵀ (R *ᵥ (Mu *ᵥ ζ))
      _ = dotProduct (Mu *ᵥ ζ) (R *ᵥ (Mu *ᵥ ζ)) := by rw [Matrix.vecMul_transpose]

theorem lqrPullbackMatrix_isSymm {n m r : ℕ} {ν : Fin r → ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (Mx : Matrix (Fin n) (JetIndex ν) ℝ) (Mu : Matrix (Fin m) (JetIndex ν) ℝ) :
    (lqrPullbackMatrix Q R Mx Mu).IsSymm := by
  unfold lqrPullbackMatrix
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hQ.eq, hR.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Proposition 2 (`Conf_0.tex`, line 273, general semidefinite form): Whenever $Q$ and $R$ are
positive semidefinite, the pulled-back LQR quadratic form $M_x^T Q M_x + M_u^T R M_u$ on the
flat-output jet space is positive semidefinite. -/
theorem lqrPullback_posSemidef {n m r : ℕ} {ν : Fin r → ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (Mx : Matrix (Fin n) (JetIndex ν) ℝ) (Mu : Matrix (Fin m) (JetIndex ν) ℝ) :
    (lqrPullbackMatrix Q R Mx Mu).PosSemidef := by
  refine posSemidef_of_dotProduct_nonneg (lqrPullbackMatrix_isSymm hQ.1 hR.1 Mx Mu) fun ζ ↦ ?_
  rw [dotProduct_lqrPullbackMatrix]
  exact add_nonneg (posSemidef_dotProduct_nonneg hQ (Mx *ᵥ ζ))
    (posSemidef_dotProduct_nonneg hR (Mu *ᵥ ζ))

/-- Proposition 2 (`Conf_0.tex`, line 273, strict positive-definite criterion): If $Q$ and $R$ are
positive definite and the linear jet-to-$(x,u)$ parameterization $\zeta \mapsto (M_x \zeta,
M_u \zeta)$ has trivial kernel, then the pulled-back LQR quadratic form on the jet space is
strictly positive definite (`Matrix.PosDef`). -/
theorem lqrPullback_posDef_of_injective {n m r : ℕ} {ν : Fin r → ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (Mx : Matrix (Fin n) (JetIndex ν) ℝ) (Mu : Matrix (Fin m) (JetIndex ν) ℝ)
    (hinj : ∀ ζ : JetIndex ν → ℝ, Mx *ᵥ ζ = 0 → Mu *ᵥ ζ = 0 → ζ = 0) :
    (lqrPullbackMatrix Q R Mx Mu).PosDef := by
  refine posDef_of_dotProduct_pos (lqrPullbackMatrix_isSymm hQ.1 hR.1 Mx Mu) fun ζ hζ ↦ ?_
  rw [dotProduct_lqrPullbackMatrix]
  unfold lqrInstantCost
  by_cases hx : Mx *ᵥ ζ = 0
  · have hu : Mu *ᵥ ζ ≠ 0 := fun hu0 ↦ hζ (hinj ζ hx hu0)
    have h1 : dotProduct (Mx *ᵥ ζ) (Q *ᵥ (Mx *ᵥ ζ)) = 0 := by simp [hx]
    have h2 : 0 < dotProduct (Mu *ᵥ ζ) (R *ᵥ (Mu *ᵥ ζ)) := posDef_dotProduct_pos hR hu
    linarith
  · have h1 : 0 < dotProduct (Mx *ᵥ ζ) (Q *ᵥ (Mx *ᵥ ζ)) := posDef_dotProduct_pos hQ hx
    have h2 : 0 ≤ dotProduct (Mu *ᵥ ζ) (R *ᵥ (Mu *ᵥ ζ)) :=
      posSemidef_dotProduct_nonneg hR.posSemidef (Mu *ᵥ ζ)
    linarith

/-- Intended-domain witness for Proposition 2: for every $n$-dimensional SISO controllable
canonical form system Eq. (2) (`companionMatrix a`, `companionInput b` with $b \neq 0$) and flat
output $z = x_1$ ($\nu_0 = n$), the jet parameterization $x_i = z^{(i)}$,
$u = b^{-1}(z^{(n)} + \sum_{i=0}^{n-1} a_i z^{(i)})$ has trivial kernel, so `lqrPullbackMatrix`
is strictly `PosDef` for all positive-definite $Q \in \mathbb{R}^{n \times n}$ and $R \in
\mathbb{R}^{1 \times 1}$. -/
theorem sisoCanonicalLqrPullback_posDef {n : ℕ} (a : Fin n → ℝ) {b : ℝ} (hb : b ≠ 0)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    let ν : Fin 1 → ℕ := fun _ ↦ n
    let Mx : Matrix (Fin n) (JetIndex ν) ℝ :=
      Matrix.of fun i p ↦ if p.2.val = i.val then 1 else 0
    let Mu : Matrix (Fin 1) (JetIndex ν) ℝ :=
      Matrix.of fun _ p ↦
        if h : p.2.val < n then b⁻¹ * a ⟨p.2.val, h⟩ else b⁻¹
    (lqrPullbackMatrix Q R Mx Mu).PosDef := by
  intro ν Mx Mu
  refine lqrPullback_posDef_of_injective hQ hR Mx Mu fun ζ hx hu ↦ ?_
  have hx_zero : ∀ k : ℕ, (hk : k < n) → ζ ⟨0, ⟨k, Nat.lt_succ_of_lt hk⟩⟩ = 0 := by
    intro k hk
    have hrow := congr_fun hx ⟨k, hk⟩
    simp only [Mx, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
      Fin.sum_univ_one] at hrow
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_lt hk⟩] at hrow
    · simpa using hrow
    · intro j _ hj
      have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hu0 := congr_fun hu 0
  simp only [Mu, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma,
    Fin.sum_univ_one] at hu0
  rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩] at hu0
  · simp only [lt_self_iff_false, ↓reduceDIte] at hu0
    have hζn : ζ ⟨0, ⟨n, Nat.lt_succ_self n⟩⟩ = 0 :=
      (mul_eq_zero.mp hu0).resolve_left (inv_ne_zero hb)
    ext p
    rcases p with ⟨i, j⟩
    fin_cases i
    dsimp only [ν] at j
    by_cases hlt : j.val < n
    · exact hx_zero j.val hlt
    · have hj_eq : j.val = n := by
        have hle := Nat.lt_succ_iff.mp j.isLt
        omega
      have heq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj_eq
      subst heq
      exact hζn
  · intro j _ hj
    dsimp only [ν] at j
    have hlt : j.val < n := by
      have hne : j.val ≠ n := fun h ↦ hj (Fin.ext h)
      have hle := Nat.lt_succ_iff.mp j.isLt
      omega
    rw [hx_zero j.val hlt, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Counterexample to strict positive definiteness on the unconstrained flat-output jet space in
Proposition 2 (`Conf_0.tex`, line 273): for the controllable 2-state, 2-input system
$\dot{x}_1 = x_2 + u_1, \dot{x}_2 = u_2$ with $Q = I_2, R = I_2$ (`PosDef`) and flat output
$z_1 = x_1, z_2 = \dot{x}_1 + x_2$ ($x_1 = z_1, x_2 = z_2 - \dot{z}_1, u_1 = 2\dot{z}_1 - z_2,
u_2 = \dot{z}_2 - \ddot{z}_1$), the jet space has dimension $5 > 4 = n + m$, so the nonzero jet
vector $(z_1, \dot{z}_1, \ddot{z}_1, z_2, \dot{z}_2) = (0, 0, 1, 0, 1)$ maps to $(x, u) = (0, 0)$
and gives `¬ (lqrPullbackMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 Mx Mu).PosDef`. -/
theorem lqrPullback_not_posDef_counterexample :
    let ν : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
    let Mx : Matrix (Fin 2) (JetIndex ν) ℝ :=
      Matrix.of fun i p ↦
        if i = 0 then
          if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
        else
          if p.1 = 1 ∧ p.2.val = 0 then 1
          else if p.1 = 0 ∧ p.2.val = 1 then -1
          else 0
    let Mu : Matrix (Fin 2) (JetIndex ν) ℝ :=
      Matrix.of fun i p ↦
        if i = 0 then
          if p.1 = 0 ∧ p.2.val = 1 then 2
          else if p.1 = 1 ∧ p.2.val = 0 then -1
          else 0
        else
          if p.1 = 1 ∧ p.2.val = 1 then 1
          else if p.1 = 0 ∧ p.2.val = 2 then -1
          else 0
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ¬ (lqrPullbackMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 Mx Mu).PosDef := by
  intro ν Mx Mu
  have hOne : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine posDef_of_dotProduct_pos Matrix.isSymm_one fun v hv ↦ ?_
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hquad : dotProduct v ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hquad]
    rcases hv_ne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]
  refine ⟨hOne, fun hpos ↦ ?_⟩
  let ζ : JetIndex ν → ℝ := fun p ↦
    if (p.1 = 0 ∧ p.2.val = 2) ∨ (p.1 = 1 ∧ p.2.val = 1) then 1 else 0
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have hval := congr_fun h0 (⟨1, ⟨1, by decide⟩⟩ : JetIndex ν)
    simp only [ζ, Pi.zero_apply] at hval
    simp at hval
  have hx0 : Mx *ᵥ ζ = 0 := by
    funext i
    match i with
    | 0 =>
      have hrow : (Mx *ᵥ ζ) 0 =
          (∑ j : Fin 3, Mx 0 ⟨0, j⟩ * ζ ⟨0, j⟩) + (∑ j : Fin 2, Mx 0 ⟨1, j⟩ * ζ ⟨1, j⟩) := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, ν]
      rw [hrow, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Mx, ζ, ν]
    | 1 =>
      have hrow : (Mx *ᵥ ζ) 1 =
          (∑ j : Fin 3, Mx 1 ⟨0, j⟩ * ζ ⟨0, j⟩) + (∑ j : Fin 2, Mx 1 ⟨1, j⟩ * ζ ⟨1, j⟩) := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, ν]
      rw [hrow, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Mx, ζ, ν]
  have hu0 : Mu *ᵥ ζ = 0 := by
    funext i
    match i with
    | 0 =>
      have hrow : (Mu *ᵥ ζ) 0 =
          (∑ j : Fin 3, Mu 0 ⟨0, j⟩ * ζ ⟨0, j⟩) + (∑ j : Fin 2, Mu 0 ⟨1, j⟩ * ζ ⟨1, j⟩) := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, ν]
      rw [hrow, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Mu, ζ, ν]
    | 1 =>
      have hrow : (Mu *ᵥ ζ) 1 =
          (∑ j : Fin 3, Mu 1 ⟨0, j⟩ * ζ ⟨0, j⟩) + (∑ j : Fin 2, Mu 1 ⟨1, j⟩ * ζ ⟨1, j⟩) := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, ν]
      rw [hrow, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Mu, ζ, ν]
  have hquad : dotProduct ζ ((lqrPullbackMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 Mx Mu) *ᵥ ζ) =
      0 := by
    rw [dotProduct_lqrPullbackMatrix]
    unfold lqrInstantCost
    simp [hx0, hu0]
  have hlt := posDef_dotProduct_pos hpos hζ_ne
  linarith

/-- Verification that the Proposition 2 counterexample system $\dot{x}_1 = x_2 + u_1$,
$\dot{x}_2 = u_2$ is Kalman-controllable (`Matrix.IsControllable`) and that the jet matrices
`(Mx, Mu)` in `lqrPullback_not_posDef_counterexample` realize $(x, u)$ from any $C^2$ trajectory
$(z_1, z_2)$ solving $\dot{x} = A x + B u$ with $z_1 = x_1$, $z_2 = \dot{x}_1 + x_2$. -/
theorem lqrPullback_counterexample_system_valid :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ν : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
    let Mx : Matrix (Fin 2) (JetIndex ν) ℝ :=
      Matrix.of fun i p ↦
        if i = 0 then
          if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
        else
          if p.1 = 1 ∧ p.2.val = 0 then 1
          else if p.1 = 0 ∧ p.2.val = 1 then -1
          else 0
    let Mu : Matrix (Fin 2) (JetIndex ν) ℝ :=
      Matrix.of fun i p ↦
        if i = 0 then
          if p.1 = 0 ∧ p.2.val = 1 then 2
          else if p.1 = 1 ∧ p.2.val = 0 then -1
          else 0
        else
          if p.1 = 1 ∧ p.2.val = 1 then 1
          else if p.1 = 0 ∧ p.2.val = 2 then -1
          else 0
    Matrix.IsControllable A B ∧
      ∀ (z : Fin 2 → ℝ → ℝ), ContDiff ℝ 2 (z 0) → ContDiff ℝ 2 (z 1) → ∀ t : ℝ,
        let x : ℝ → Fin 2 → ℝ := fun s ↦ Mx *ᵥ jetEval ν z s
        let u : ℝ → Fin 2 → ℝ := fun s ↦ Mu *ᵥ jetEval ν z s
        deriv (fun s ↦ x s 0) t = (A *ᵥ x t + B *ᵥ u t) 0 ∧
        deriv (fun s ↦ x s 1) t = (A *ᵥ x t + B *ᵥ u t) 1 ∧
        z 0 t = x t 0 ∧
        z 1 t = deriv (fun s ↦ x s 0) t + x t 1 := by
  intro A B ν Mx Mu
  constructor
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card (A := A) (B := B),
      Fintype.card_fin, eq_top_iff]
    intro v _
    simpa [B] using Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo
      (A := A) (B := B) (k := 0) (N := 2) (by decide) v
  · intro z hz0 hz1 t x u
    have hx0_fn : (fun s ↦ x s 0) = z 0 := by
      ext s
      simp [x, Mx, jetEval, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_three, ν]
    have hx1_fn : (fun s ↦ x s 1) = fun s ↦ z 1 s - deriv (z 0) s := by
      ext s
      simp [x, Mx, jetEval, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_three, ν]
      ring
    have hu0_val : u t 0 = 2 * deriv (z 0) t - z 1 t := by
      simp [u, Mu, jetEval, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_three, ν]
      ring
    have hu1_val : u t 1 = deriv (z 1) t - iteratedDeriv 2 (z 0) t := by
      simp [u, Mu, jetEval, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_three, ν]
      ring
    have hd0 : DifferentiableAt ℝ (z 0) t := by
      simpa using hz0.differentiable_iteratedDeriv 0 (by decide : ((0 : ℕ) : WithTop ℕ∞) < 2) t
    have hd1 : DifferentiableAt ℝ (z 1) t := by
      simpa using hz1.differentiable_iteratedDeriv 0 (by decide : ((0 : ℕ) : WithTop ℕ∞) < 2) t
    have hdd0 : HasDerivAt (deriv (z 0)) (iteratedDeriv 2 (z 0) t) t := by
      have hdiff1 : DifferentiableAt ℝ (deriv (z 0)) t := by
        simpa [iteratedDeriv_one] using
          hz0.differentiable_iteratedDeriv 1 (by decide : ((1 : ℕ) : WithTop ℕ∞) < 2) t
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff1.hasDerivAt
    have hdx0 : deriv (fun s ↦ x s 0) t = deriv (z 0) t := by rw [hx0_fn]
    have hdx1 : deriv (fun s ↦ x s 1) t = deriv (z 1) t - iteratedDeriv 2 (z 0) t := by
      rw [hx1_fn]
      exact (hd1.hasDerivAt.sub hdd0).deriv
    have hAx0 : (A *ᵥ x t + B *ᵥ u t) 0 = x t 1 + u t 0 := by
      simp [A, B, Matrix.mulVec, dotProduct]
    have hAx1 : (A *ᵥ x t + B *ᵥ u t) 1 = u t 1 := by
      simp [A, B, Matrix.mulVec, dotProduct]
    have hx1_val : x t 1 = z 1 t - deriv (z 0) t := congr_fun hx1_fn t
    have hx0_val : x t 0 = z 0 t := congr_fun hx0_fn t
    refine ⟨?_, ?_, hx0_val.symm, ?_⟩
    · rw [hdx0, hAx0, hx1_val, hu0_val]; ring
    · rw [hdx1, hAx1, hu1_val]
    · rw [hdx0, hx1_val]; ring

end LQRConnection

/-! ### 3. Two-point boundary-value problem and Proposition 3 (Section 3.3) -/

section TwoPointBVP

/-- Equation (8) (repaired derivative order $n - 1$): The $2n \times 2n$ boundary
evaluation matrix $W(s, T)$ of a $2n$-element basis $\{s_0, \dots, s_{2n-1}\}$ of the linear
Euler-Lagrange equation, with rows $s_\mu^{(k)}(0)$ ($0 \le k < n$) followed by $s_\mu^{(k)}(T)$
($0 \le k < n$). -/
noncomputable def twoPointBoundaryMatrix {n : ℕ} (s : Fin (2 * n) → ℝ → ℝ) (T : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun row μ ↦
    if row.val < n then
      iteratedDeriv row.val (s μ) 0
    else
      iteratedDeriv (row.val - n) (s μ) T

/-- For any linear combination $x_1(t) = \sum_{\mu=0}^{2n-1} c_\mu s_\mu(t)$ of smooth basis
solutions, the stacked boundary values $(x_1(0), \dots, x_1^{(n-1)}(0), x_1(T), \dots,
x_1^{(n-1)}(T))^T$ equal $W(s, T) *ᵥ c$. -/
theorem twoPointBoundary_linear_combination {n : ℕ} {s : Fin (2 * n) → ℝ → ℝ}
    (hs : ∀ μ : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (s μ)) (T : ℝ) (c : Fin (2 * n) → ℝ)
    (row : Fin (2 * n)) :
    let x₁ : ℝ → ℝ := fun t ↦ ∑ μ : Fin (2 * n), c μ * s μ t
    (twoPointBoundaryMatrix s T *ᵥ c) row =
      if row.val < n then iteratedDeriv row.val x₁ 0
      else iteratedDeriv (row.val - n) x₁ T := by
  intro x₁
  have hderiv : ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k x₁ t = ∑ μ : Fin (2 * n), c μ * iteratedDeriv k (s μ) t := by
    intro k t
    have hdiff : ∀ μ ∈ (Finset.univ : Finset (Fin (2 * n))),
        ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ c μ * s μ r) :=
      fun μ _ ↦ contDiff_const.mul (hs μ)
    rw [show x₁ = fun r ↦ ∑ μ ∈ Finset.univ, c μ * s μ r from rfl,
      iteratedDeriv_finset_sum_el _ _ hdiff]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
  simp only [twoPointBoundaryMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with hlt
  · rw [hderiv row.val 0]
    refine Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
  · rw [hderiv (row.val - n) T]
    refine Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

/-- Proposition 3 (`Conf_0.tex`, line 319, Cramer's rule): Whenever $\det W(s, T)$ is a unit in
$\mathbb{R}$ (i.e., $\det W(s, T) \neq 0$), for every two-point boundary vector $b \in
\mathbb{R}^{2n}$ the unique coefficient vector $c$ solving $W(s, T) *ᵥ c = b$ is given by
Cramer's rule $c = (\det W(s, T))^{-1} \cdot W(s, T).\mathrm{cramer}\, b$. -/
theorem twoPointBoundary_cramer {n : ℕ} (s : Fin (2 * n) → ℝ → ℝ) (T : ℝ)
    (hdet : IsUnit (twoPointBoundaryMatrix s T).det) (b : Fin (2 * n) → ℝ) :
    let W := twoPointBoundaryMatrix s T
    let c : Fin (2 * n) → ℝ := W.det⁻¹ • W.cramer b
    W *ᵥ c = b ∧ ∀ c' : Fin (2 * n) → ℝ, W *ᵥ c' = b → c' = c := by
  intro W c
  have hdet_ne : W.det ≠ 0 := hdet.ne_zero
  have hsol : W *ᵥ c = b := by
    simp only [c, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hdet_ne, one_smul]
  refine ⟨hsol, fun c' hc' ↦ ?_⟩
  have hmul : W *ᵥ (c' - c) = 0 := by
    rw [Matrix.mulVec_sub, hc', hsol, sub_self]
  have hinv_mul : W⁻¹ *ᵥ (W *ᵥ (c' - c)) = W⁻¹ *ᵥ 0 := congr_arg (W⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero, sub_eq_zero] at hinv_mul
  exact hinv_mul

/-- Proposition 3 (`Conf_0.tex`, line 319, basis invariance): Under any change of basis
$\tilde{s}_\nu(t) = \sum_\mu P_{\mu,\nu} s_\mu(t)$ with $P \in \mathrm{GL}_{2n}(\mathbb{R})$,
$W(\tilde{s}, T) = W(s, T) * P$, so $\det W(\tilde{s}, T) = \det W(s, T) \cdot \det P$ and the
invertibility of $W(\cdot, T)$ is independent of the choice of basis $\{s_1, \dots, s_{2n}\}$. -/
theorem twoPointBoundary_basis_invariant {n : ℕ} {s : Fin (2 * n) → ℝ → ℝ}
    (hs : ∀ μ : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (s μ))
    (P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (T : ℝ) :
    let s' : Fin (2 * n) → ℝ → ℝ := fun ν t ↦ ∑ μ : Fin (2 * n), P μ ν * s μ t
    twoPointBoundaryMatrix s' T = twoPointBoundaryMatrix s T * P ∧
      (IsUnit P.det →
        (IsUnit (twoPointBoundaryMatrix s' T).det ↔ IsUnit (twoPointBoundaryMatrix s T).det)) := by
  intro s'
  have hmat : twoPointBoundaryMatrix s' T = twoPointBoundaryMatrix s T * P := by
    ext row ν
    have hderiv : ∀ (k : ℕ) (t : ℝ),
        iteratedDeriv k (s' ν) t = ∑ μ : Fin (2 * n), iteratedDeriv k (s μ) t * P μ ν := by
      intro k t
      have hdiff : ∀ μ ∈ (Finset.univ : Finset (Fin (2 * n))),
          ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ P μ ν * s μ r) :=
        fun μ _ ↦ contDiff_const.mul (hs μ)
      rw [show s' ν = fun r ↦ ∑ μ ∈ Finset.univ, P μ ν * s μ r from rfl,
        iteratedDeriv_finset_sum_el _ _ hdiff]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, mul_comm]
    simp only [twoPointBoundaryMatrix, Matrix.of_apply, Matrix.mul_apply]
    split_ifs with hlt
    · exact hderiv row.val 0
    · exact hderiv (row.val - n) T
  refine ⟨hmat, fun hP ↦ ?_⟩
  rw [hmat, Matrix.det_mul]
  exact ⟨fun hprod ↦ isUnit_of_mul_isUnit_left hprod, fun hW ↦ hW.mul hP⟩

/-- Concrete $n = 1$ intended-domain witness for Proposition 3: for the double-integrator/regulator
basis $s_0(t) = e^t$, $s_1(t) = e^{-t}$ solving $\ddot{x}_1 - x_1 = 0$, the $2 \times 2$ boundary
evaluation matrix $W(s, T)$ has determinant $e^{-T} - e^T \neq 0$ for every horizon $T > 0$. -/
theorem integratorTwoPointBoundary_invertible {T : ℝ} (hT : 0 < T) :
    let s : Fin (2 * 1) → ℝ → ℝ := fun μ t ↦ if μ = 0 then Real.exp t else Real.exp (-t)
    (twoPointBoundaryMatrix s T).det = Real.exp (-T) - Real.exp T ∧
      IsUnit (twoPointBoundaryMatrix s T).det := by
  intro s
  have hdet : (twoPointBoundaryMatrix s T).det = Real.exp (-T) - Real.exp T := by
    rw [Matrix.det_fin_two]
    simp [twoPointBoundaryMatrix, s]
  refine ⟨hdet, ?_⟩
  rw [hdet, isUnit_iff_ne_zero, sub_ne_zero]
  have hlt1 : Real.exp (-T) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  have hlt2 : Real.exp 0 < Real.exp T := Real.exp_lt_exp.mpr hT
  linarith

end TwoPointBVP

end Papers.arxiv_2410_07040
