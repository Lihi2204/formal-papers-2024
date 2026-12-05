module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.DivergenceMatrix

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Lagrangian Duality, KKT Conditions, and Spectral Optimality for the Wiretap QCQP

Lagrangian formulation, dual problem, weak duality, unconditional dual-multiplier structure, KKT
stationarity, Appendix B spectral eigenvector analysis, and counterexamples to unguarded primal-dual
nullspace conditions for the QCQP of `arXiv:2403.13345v1`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section IV & Appendix B):
- , : `kMatrix`, `qcqpLagrangian`, `IsDualDomain`,
  `qcqpDualFunction`, `IsPrimalOptimal`, `IsDualOptimal`, `qcqpWeakDuality`,
  `posSemidef_kMatrix_of_bddBelow`, `isDualDomain_zero_of_posSemidef`.
- , –, –,
  , , :
  `qcqpDualFunction_eq_of_isDualOptimal`, `dualOptimal_eq_20_21`, `IsKKTStationary`,
  `isKKTStationary_of_isMin`, `isKKTStationary_of_zero_duality_gap`,
  `posSemidef_orthog_mulVec_eq_smul`, `kkt_optimality_conditions`, `kkt_optimality_conditions_pos`,
  `primal_dual_zero_gap_optimality`, `primal_dual_zero_gap_optimality_pos`,
  `primal_dual_zero_gap_optimality_dtm`.

## Formalization Notes

1. In `arXiv:2403.13345v1` (Section IV, line 636), the claim that $0 < \mathcal{G} < \infty$
   whenever $K(\nu, \rho) \succeq 0$ fails in both directions: for nonnegative bounds and
   multipliers, $\mathcal{G} \le \mathcal{L}(0) = -\nu\Theta - \rho R \le 0$
   (`qcqpDualFunction_nonpos_of_nonneg`), and even with $K \succeq 0$ the linear terms make
   $\mathcal{L}$ unbounded below outside $(\ker K)^\perp$ (`not_bddBelow_qcqpLagrangian_of_ker`).
2. In `arXiv:2403.13345v1` (, Eq. (22) ), the unqualified
   claim that every primal-dual optimal pair satisfies $K(\nu^\star, \rho^\star) L^\star_u = 0$
   requires zero duality gap and $P_U(u) > 0$. Eqs. (20)–(21) hold unconditionally for all dual
   optima, and $P_U(u) K L^\star_u = 0$ holds under zero duality gap; constructive counterexamples
   to both unqualified claims live in `LagrangianCounterexamples.lean`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2403_13345

section KMatrix
variable {X : Type*}

/-- The Lagrangian Hessian matrix $K(\nu, \rho) = -V + \nu \Lambda + \rho I$. -/
def kMatrix [DecidableEq X] (V Λ : Matrix X X ℝ) (ν ρ : ℝ) : Matrix X X ℝ :=
  -V + ν • Λ + ρ • (1 : Matrix X X ℝ)

/-- Definitional unfolding of `kMatrix`. -/
lemma kMatrix_def [DecidableEq X] (V Λ : Matrix X X ℝ) (ν ρ : ℝ) :
    kMatrix V Λ ν ρ = -V + ν • Λ + ρ • (1 : Matrix X X ℝ) := by rfl

/-- Entrywise evaluation of `kMatrix`. -/
@[simp, grind =] theorem kMatrix_apply [DecidableEq X] (V Λ : Matrix X X ℝ) (ν ρ : ℝ) (i j : X) :
    kMatrix V Λ ν ρ i j = -V i j + ν * Λ i j + ρ * if i = j then 1 else 0 := by
  simp [kMatrix_def, Matrix.one_apply]

/-- Symmetry of `kMatrix V Λ ν ρ` when `V` and `Λ` are symmetric. -/
theorem isSymm_kMatrix [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm) (hΛ : Λ.IsSymm)
    (ν ρ : ℝ) : (kMatrix V Λ ν ρ).IsSymm := by simp [Matrix.IsSymm, kMatrix_def, hV.eq, hΛ.eq]

/-- Hermitian property of `kMatrix V Λ ν ρ` over `ℝ` when `V` and `Λ` are symmetric. -/
theorem isHermitian_kMatrix [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm) (hΛ : Λ.IsSymm)
    (ν ρ : ℝ) : (kMatrix V Λ ν ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_kMatrix hV hΛ ν ρ).eq

/-- Quadratic form expansion of `kMatrix V Λ ν ρ`. -/
theorem quadFormVal_kMatrix [Fintype X] [DecidableEq X] (V Λ : Matrix X X ℝ) (ν ρ : ℝ)
    (v : EuclideanSpace ℝ X) : quadFormVal (kMatrix V Λ ν ρ) v =
      -quadFormVal V v + ν * quadFormVal Λ v + ρ * dotProduct v.ofLp v.ofLp := by
  simp [quadFormVal_def, kMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul]

/-- KKT stationarity $2 P_U(u) K(\nu, \rho) L_u + \xi(u) \sqrt{P_X} + P_U(u) \mu = 0$. -/
def IsKKTStationary {U : Type*} [Fintype X] [DecidableEq X] (V Λ : Matrix X X ℝ) (pX : PMF X)
    (pU : PMF U) (L : U → EuclideanSpace ℝ X) (ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) :
    Prop := ∀ u : U, (2 * (pU u).toReal) • WithLp.toLp 2 (kMatrix V Λ ν ρ *ᵥ (L u).ofLp) +
      ξ u • sqrtPMF pX + (pU u).toReal • μ = 0

/-- Definitional unfolding of `IsKKTStationary`. -/
lemma isKKTStationary_def {U : Type*} [Fintype X] [DecidableEq X] (V Λ : Matrix X X ℝ)
    (pX : PMF X) (pU : PMF U) (L : U → EuclideanSpace ℝ X) (ν ρ : ℝ) (ξ : U → ℝ)
    (μ : EuclideanSpace ℝ X) : IsKKTStationary V Λ pX pU L ν ρ ξ μ = (∀ u : U,
      (2 * (pU u).toReal) • WithLp.toLp 2 (kMatrix V Λ ν ρ *ᵥ (L u).ofLp) +
        ξ u • sqrtPMF pX + (pU u).toReal • μ = 0) := by rfl

private lemma inner_toLp_mulVec [Fintype X] (K : Matrix X X ℝ) (u v : EuclideanSpace ℝ X) :
    inner ℝ v (WithLp.toLp 2 (K *ᵥ u.ofLp)) = v.ofLp ⬝ᵥ (K *ᵥ u.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Spectral orthogonal-eigenspace lemma: for PSD `K`, `K w = c p`, `w ⊥ p`, `p ≠ 0` gives
`c = 0` and `K w = 0`. -/
theorem posSemidef_orthog_mulVec_eq_smul [Fintype X] {K : Matrix X X ℝ} (hK : K.PosSemidef)
    {p w : EuclideanSpace ℝ X} (hp : p ≠ 0) (horth : inner ℝ p w = 0) {c : ℝ}
    (hcw : WithLp.toLp 2 (K *ᵥ w.ofLp) = c • p) : c = 0 ∧ K *ᵥ w.ofLp = 0 := by
  classical
  let b := hK.isHermitian.eigenvectorBasis; let lam := hK.isHermitian.eigenvalues
  have hKsym : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hrepr : ∀ i : X, lam i * b.repr w i = c * b.repr p i := fun i ↦ by
    have hlhs : b.repr (WithLp.toLp 2 (K *ᵥ w.ofLp)) i = lam i * b.repr w i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, inner_toLp_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKsym,
        hK.isHermitian.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul, PiLp.inner_apply,
        dotProduct]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simpa [hlhs] using congrArg (fun v : EuclideanSpace ℝ X ↦ b.repr v i) hcw
  have hc : c = 0 := by
    by_contra hc0; let term : X → ℝ := fun i ↦ if lam i = 0 then 0 else b.repr p i ^ 2 / lam i
    have hcterm : ∀ i : X, c * term i = b.repr p i * b.repr w i := fun i ↦ by
      dsimp [term]; have hri := hrepr i; by_cases hli : lam i = 0
      · rw [hli, zero_mul] at hri; simp [hli, (mul_eq_zero.mp hri.symm).resolve_left hc0]
      · simp only [hli, ↓reduceIte]; field_simp [hli]; linear_combination b.repr p i * hri.symm
    have hmap := b.repr.inner_map_map p w; rw [horth, PiLp.inner_apply] at hmap
    simp only [RCLike.inner_apply, conj_trivial, mul_comm] at hmap
    have hsum0 : ∑ i : X, term i = 0 :=
      (mul_eq_zero.mp (by rw [Finset.mul_sum]; simpa [hcterm] using hmap)).resolve_left hc0
    have htz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := term) fun i _ ↦ by
      dsimp [term]; split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _)
        (hK.eigenvalues_nonneg i)]).mp hsum0
    refine hp (b.repr.injective (by ext i; by_cases hli : lam i = 0 <;> [
      (have hri := hrepr i; rw [hli, zero_mul] at hri
       simpa using (mul_eq_zero.mp hri.symm).resolve_left hc0);
      (have hti := htz i (Finset.mem_univ i); simp [term, hli] at hti; simpa using hti)]))
  refine ⟨hc, ?_⟩; rw [hc, zero_smul] at hcw; exact congrArg WithLp.ofLp hcw
end KMatrix

section Duality
variable {U X : Type*} [Fintype U] [Fintype X]

/-- Lagrangian $\mathcal{L}(L, \nu, \rho, \xi, \mu)$ of the matrix-quadratic problem. -/
def qcqpLagrangian (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound : ℝ)
    (L : U → EuclideanSpace ℝ X) (ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) : ℝ :=
  (- ∑ u : U, (pU u).toReal * quadFormVal V (L u)) +
    ν * ((∑ u : U, (pU u).toReal * quadFormVal Λ (L u)) - θBound) +
    ρ * ((∑ u : U, (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp) - rBound) +
    (∑ u : U, ξ u * inner ℝ (sqrtPMF pX) (L u)) + (∑ u : U, (pU u).toReal * inner ℝ μ (L u))

/-- Definitional unfolding of `qcqpLagrangian`. -/
lemma qcqpLagrangian_def (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound : ℝ)
    (L : U → EuclideanSpace ℝ X) (ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) :
    qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ = (- ∑ u : U, (pU u).toReal * quadFormVal V
      (L u)) + ν * ((∑ u : U, (pU u).toReal * quadFormVal Λ (L u)) - θBound) + ρ * ((∑ u : U,
      (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp) - rBound) + (∑ u : U, ξ u * inner ℝ
      (sqrtPMF pX) (L u)) + (∑ u : U, (pU u).toReal * inner ℝ μ (L u)) := by rfl

/-- Evaluation of `qcqpLagrangian` at `L = 0`. -/
@[simp] theorem qcqpLagrangian_zero (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U)
    (rBound θBound ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) :
    qcqpLagrangian V Λ pX pU rBound θBound 0 ν ρ ξ μ = -ν * θBound - ρ * rBound := by
  rw [qcqpLagrangian_def]; simp; ring

/-- Quadratic-plus-linear decomposition of `qcqpLagrangian` via `kMatrix V Λ ν ρ`. -/
theorem qcqpLagrangian_eq_kMatrix [DecidableEq X] (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U)
    (rBound θBound : ℝ) (L : U → EuclideanSpace ℝ X) (ν ρ : ℝ) (ξ : U → ℝ)
    (μ : EuclideanSpace ℝ X) : qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ =
      (∑ u : U, (pU u).toReal * quadFormVal (kMatrix V Λ ν ρ) (L u)) - ν * θBound - ρ * rBound +
        ∑ u : U, inner ℝ (ξ u • sqrtPMF pX + (pU u).toReal • μ) (L u) := by
  rw [qcqpLagrangian_def]; simp_rw [quadFormVal_kMatrix, inner_add_left, real_inner_smul_left,
    mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : ∀ c : ℝ, ∀ f : U → ℝ, (∑ u : U, (pU u).toReal * (c * f u)) =
      c * ∑ u : U, (pU u).toReal * f u := fun c f ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h1]; ring

private lemma qcqpLagrangian_single [DecidableEq X] [DecidableEq U] (V Λ : Matrix X X ℝ)
    (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X)
    (u₀ : U) (v : EuclideanSpace ℝ X) :
    qcqpLagrangian V Λ pX pU rBound θBound (fun u ↦ if u = u₀ then v else 0) ν ρ ξ μ =
      (pU u₀).toReal * quadFormVal (kMatrix V Λ ν ρ) v - ν * θBound - ρ * rBound +
        inner ℝ (ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ) v := by
  rw [qcqpLagrangian_eq_kMatrix, Finset.sum_eq_single u₀ (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single u₀ (fun _ _ h ↦ by simp [h]) (by simp)]; simp

/-- Dual feasibility domain: `0 ≤ ν`, `0 ≤ ρ`, and `BddBelow` Lagrangian range. -/
def IsDualDomain (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) : Prop :=
  0 ≤ ν ∧ 0 ≤ ρ ∧ BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ)

/-- Definitional unfolding of `IsDualDomain`. -/
lemma isDualDomain_def (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) : IsDualDomain V Λ pX pU rBound θBound ν ρ ξ μ = (0 ≤ ν ∧
      0 ≤ ρ ∧ BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ)) := by
  rfl

/-- Dual objective $\mathcal{G}(\nu, \rho, \xi, \mu) = \inf_L \mathcal{L}(L, \nu, \rho, \xi, \mu)$.
-/
def qcqpDualFunction (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) : ℝ :=
  sInf (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ)

/-- Definitional unfolding of `qcqpDualFunction`. -/
lemma qcqpDualFunction_def (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) : qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ =
      sInf (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ) := by rfl

/-- Primal optimality of `LStar` for the matrix-quadratic problem with matrices `(V, Λ)`. -/
def IsPrimalOptimal (V Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ) (pU : PMF U)
    (LStar : U → EuclideanSpace ℝ X) : Prop := IsQCQPFeasible Λ pX rBound θBound pU LStar ∧
  ∀ L, IsQCQPFeasible Λ pX rBound θBound pU L → qcqpCost V pU LStar ≤ qcqpCost V pU L

/-- Definitional unfolding of `IsPrimalOptimal`. -/
lemma isPrimalOptimal_def (V Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ) (pU : PMF U)
    (LStar : U → EuclideanSpace ℝ X) : IsPrimalOptimal V Λ pX rBound θBound pU LStar =
      (IsQCQPFeasible Λ pX rBound θBound pU LStar ∧ ∀ L, IsQCQPFeasible Λ pX rBound θBound pU L →
        qcqpCost V pU LStar ≤ qcqpCost V pU L) := by rfl

/-- Dual optimality of `(νStar, ρStar, ξStar, μStar)` over `IsDualDomain`. -/
def IsDualOptimal (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U) (rBound θBound νStar ρStar : ℝ)
    (ξStar : U → ℝ) (μStar : EuclideanSpace ℝ X) : Prop :=
  IsDualDomain V Λ pX pU rBound θBound νStar ρStar ξStar μStar ∧
    ∀ ν ρ ξ μ, IsDualDomain V Λ pX pU rBound θBound ν ρ ξ μ →
      qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ ≤
        qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar

/-- Definitional unfolding of `IsDualOptimal`. -/
lemma isDualOptimal_def (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U)
    (rBound θBound νStar ρStar : ℝ) (ξStar : U → ℝ) (μStar : EuclideanSpace ℝ X) :
    IsDualOptimal V Λ pX pU rBound θBound νStar ρStar ξStar μStar =
      (IsDualDomain V Λ pX pU rBound θBound νStar ρStar ξStar μStar ∧
        ∀ ν ρ ξ μ, IsDualDomain V Λ pX pU rBound θBound ν ρ ξ μ →
          qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ ≤
            qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar) := by rfl

/-- For primal-feasible `L` and `0 ≤ ν`, `0 ≤ ρ`, `qcqpLagrangian ... L ≤ qcqpCost V pU L`. -/
theorem qcqpLagrangian_le_qcqpCost_of_feasible (V Λ : Matrix X X ℝ) {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) {rBound θBound : ℝ}
    {L : U → EuclideanSpace ℝ X} (hFeas : IsQCQPFeasible Λ pX rBound θBound pU L) {ν ρ : ℝ}
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) :
    qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ ≤ qcqpCost V pU L := by
  rw [isQCQPFeasible_def] at hFeas; rcases hFeas with ⟨hr, hθ, horth, hmean⟩
  have hsum := (sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero hpX pU L).mp hmean
  have hμ : (∑ u : U, (pU u).toReal * inner ℝ μ (L u)) = 0 := by
    simp_rw [← real_inner_smul_right, ← inner_sum, hsum, inner_zero_right]
  rw [qcqpLagrangian_def, qcqpCost_def,
    show (∑ u : U, ξ u * inner ℝ (sqrtPMF pX) (L u)) = 0 by simp [horth], hμ]
  linarith [mul_nonpos_of_nonneg_of_nonpos hν (sub_nonpos.mpr hθ),
    mul_nonpos_of_nonneg_of_nonpos hρ (sub_nonpos.mpr hr)]

/-- Weak duality: under `IsStrictlyPositivePMF pX`, every dual value bounds every feasible cost. -/
theorem qcqpWeakDuality (V Λ : Matrix X X ℝ) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (pU : PMF U) {rBound θBound : ℝ} {L : U → EuclideanSpace ℝ X}
    (hFeas : IsQCQPFeasible Λ pX rBound θBound pU L) {ν ρ : ℝ} {ξ : U → ℝ}
    {μ : EuclideanSpace ℝ X} (hDual : IsDualDomain V Λ pX pU rBound θBound ν ρ ξ μ) :
    qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ ≤ qcqpCost V pU L :=
  (csInf_le hDual.2.2 ⟨L, rfl⟩).trans
    (qcqpLagrangian_le_qcqpCost_of_feasible V Λ hpX pU hFeas hDual.1 hDual.2.1 ξ μ)

/-- Boundedness below of the Lagrangian for symmetric `V, Λ` forces `kMatrix V Λ ν ρ` to be PSD. -/
theorem posSemidef_kMatrix_of_bddBelow [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm)
    (hΛ : Λ.IsSymm) (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ) (ξ : U → ℝ)
    (μ : EuclideanSpace ℝ X)
    (hBdd : BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ)) :
    (kMatrix V Λ ν ρ).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_kMatrix hV hΛ ν ρ) fun v ↦ ?_
  rw [star_trivial]; by_contra hv; push Not at hv
  obtain ⟨M, hM⟩ := hBdd; obtain ⟨u₀, hu₀⟩ := PMF.support_nonempty pU
  have hp₀ : 0 < (pU u₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff pU u₀).mp hu₀) (PMF.apply_ne_top pU u₀)
  let d := -((pU u₀).toReal * (v ⬝ᵥ (kMatrix V Λ ν ρ *ᵥ v)))
  have hd : 0 < d := neg_pos.mpr (mul_neg_of_pos_of_neg hp₀ hv)
  let b := inner ℝ (ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ) (WithLp.toLp 2 v)
  let c := -ν * θBound - ρ * rBound; let t := max 1 ((|b| + |c - M| + 1) / d)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hdt : |b| + |c - M| + 1 ≤ d * t := mul_comm t d ▸ (div_le_iff₀ hd).mp (le_max_right _ _)
  have hLag : qcqpLagrangian V Λ pX pU rBound θBound
      (fun u ↦ if u = u₀ then t • WithLp.toLp 2 v else 0) ν ρ ξ μ = -d * t ^ 2 + b * t + c := by
    rw [qcqpLagrangian_single]; simp only [quadFormVal_def, WithLp.ofLp_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, real_inner_smul_right, d, b, c]; ring
  have hM0 := hM ⟨fun u ↦ if u = u₀ then t • WithLp.toLp 2 v else 0, rfl⟩
  dsimp only at hM0
  rw [hLag] at hM0
  linarith [hM0, show (|b| + |c - M| + 1) * t ≤ d * t ^ 2 by
      simpa [mul_assoc, sq] using mul_le_mul_of_nonneg_right hdt ht0.le,
    mul_le_mul_of_nonneg_right (le_abs_self b) ht0.le,
    (le_abs_self (c - M)).trans (le_mul_of_one_le_right (abs_nonneg _) ht1)]

/-- Nonnegative `(ν, ρ)` making `kMatrix V Λ ν ρ` PSD give `(ν, ρ, 0, 0) ∈ IsDualDomain`. -/
theorem isDualDomain_zero_of_posSemidef [DecidableEq X] (V Λ : Matrix X X ℝ) (pX : PMF X)
    (pU : PMF U) (rBound θBound : ℝ) {ν ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ)
    (hK : (kMatrix V Λ ν ρ).PosSemidef) : IsDualDomain V Λ pX pU rBound θBound ν ρ 0 0 ∧
      qcqpDualFunction V Λ pX pU rBound θBound ν ρ 0 0 = -ν * θBound - ρ * rBound := by
  have hge : ∀ L, -ν * θBound - ρ * rBound ≤ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ 0 0 :=
    fun L ↦ by
      rw [qcqpLagrangian_eq_kMatrix]
      have hnn : 0 ≤ ∑ u : U, (pU u).toReal * quadFormVal (kMatrix V Λ ν ρ) (L u) :=
        Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (by simpa [quadFormVal_def] using hK.dotProduct_mulVec_nonneg (L u).ofLp)
      simp only [Pi.zero_apply, zero_smul, zero_add, real_inner_smul_left, inner_zero_left,
        mul_zero, Finset.sum_const_zero, add_zero]
      linarith
  have hbdd : BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ 0 0) :=
    ⟨-ν * θBound - ρ * rBound, by rintro _ ⟨L, rfl⟩; exact hge L⟩
  refine ⟨⟨hν, hρ, hbdd⟩, le_antisymm ?_ (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨L, hL⟩ ↦ hL ▸ hge L)⟩
  exact (csInf_le hbdd ⟨0, rfl⟩).trans (by dsimp only; rw [qcqpLagrangian_zero])

/-- Every dual optimum for symmetric `V, Λ` achieves dual value `-νStar * θBound - ρStar * rBound`.
-/
theorem qcqpDualFunction_eq_of_isDualOptimal {V Λ : Matrix X X ℝ} (hV : V.IsSymm) (hΛ : Λ.IsSymm)
    (pX : PMF X) (pU : PMF U) (rBound θBound νStar ρStar : ℝ) (ξStar : U → ℝ)
    (μStar : EuclideanSpace ℝ X) (hOpt : IsDualOptimal V Λ pX pU rBound θBound νStar ρStar ξStar
      μStar) : qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar =
        -νStar * θBound - ρStar * rBound := by
  classical
  have h0 := isDualDomain_zero_of_posSemidef V Λ pX pU rBound θBound hOpt.1.1 hOpt.1.2.1
    (posSemidef_kMatrix_of_bddBelow hV hΛ pX pU rBound θBound νStar ρStar ξStar μStar hOpt.1.2.2)
  exact le_antisymm ((csInf_le hOpt.1.2.2 ⟨0, rfl⟩).trans (by dsimp only; rw [qcqpLagrangian_zero]))
    (h0.2 ▸ hOpt.2 νStar ρStar 0 0 h0.1)

private lemma kkt_grad_eq_zero [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm) (hΛ : Λ.IsSymm)
    (pX : PMF X) (pU : PMF U) (rBound θBound : ℝ) (L₀ : U → EuclideanSpace ℝ X) (ν ρ : ℝ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X)
    (hMin : ∀ L, qcqpLagrangian V Λ pX pU rBound θBound L₀ ν ρ ξ μ ≤
      qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ) (u : U) :
    (2 * (pU u).toReal) • WithLp.toLp 2 (kMatrix V Λ ν ρ *ᵥ (L₀ u).ofLp) +
      ξ u • sqrtPMF pX + (pU u).toReal • μ = 0 := by
  classical
  let K := kMatrix V Λ ν ρ; let kVec := WithLp.toLp 2 (K *ᵥ (L₀ u).ofLp)
  let g := (2 * (pU u).toReal) • kVec + ξ u • sqrtPMF pX + (pU u).toReal • μ
  change g = 0; by_contra hg0
  let s := ‖g‖ ^ 2; have hs : 0 < s := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hg0)
  let a := (pU u).toReal * quadFormVal K g; let t := -s / (2 * (|a| + 1))
  have ha1 : 0 < 2 * (|a| + 1) := by positivity
  let L : U → EuclideanSpace ℝ X := fun u' ↦ if u' = u then L₀ u + t • g else L₀ u'
  have hinn : g.ofLp ⬝ᵥ K *ᵥ (L₀ u).ofLp = inner ℝ kVec g := by
    rw [real_inner_comm, inner_toLp_mulVec]
  have hsym : (L₀ u).ofLp ⬝ᵥ K *ᵥ g.ofLp = inner ℝ kVec g := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_kMatrix hV hΛ ν ρ).eq,
      dotProduct_comm, hinn]
  have hs_in : 2 * (pU u).toReal * inner ℝ kVec g +
      inner ℝ (ξ u • sqrtPMF pX + (pU u).toReal • μ) g = s := by
    rw [← real_inner_smul_left, ← inner_add_left, show (2 * (pU u).toReal) • kVec +
      (ξ u • sqrtPMF pX + (pU u).toReal • μ) = g by simp [g, add_assoc],
      real_inner_self_eq_norm_sq]
  have hq : (∑ u', (pU u').toReal * quadFormVal K (L u')) -
      (∑ u', (pU u').toReal * quadFormVal K (L₀ u')) =
      t ^ 2 * a + t * (2 * (pU u).toReal * inner ℝ kVec g) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u (fun _ _ h ↦ by simp [L, h]) (by simp)]
    simp only [L, ↓reduceIte, quadFormVal_def, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, a, hsym, hinn]
    ring
  have hl : (∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L u')) -
      (∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L₀ u')) =
      t * inner ℝ (ξ u • sqrtPMF pX + (pU u).toReal • μ) g := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u (fun _ _ h ↦ by simp [L, h]) (by simp)]
    simp only [L, ↓reduceIte, inner_add_right, real_inner_smul_right]
    ring
  have hdiff : qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ -
      qcqpLagrangian V Λ pX pU rBound θBound L₀ ν ρ ξ μ = t ^ 2 * a + t * s := by
    rw [qcqpLagrangian_eq_kMatrix, qcqpLagrangian_eq_kMatrix]
    dsimp only [K] at hq
    calc (∑ u', (pU u').toReal * quadFormVal (kMatrix V Λ ν ρ) (L u')) - ν * θBound - ρ * rBound +
          ∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L u') -
          ((∑ u', (pU u').toReal * quadFormVal (kMatrix V Λ ν ρ) (L₀ u')) - ν * θBound -
            ρ * rBound + ∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L₀ u'))
        = ((∑ u', (pU u').toReal * quadFormVal (kMatrix V Λ ν ρ) (L u')) -
            (∑ u', (pU u').toReal * quadFormVal (kMatrix V Λ ν ρ) (L₀ u'))) +
          ((∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L u')) -
            (∑ u', inner ℝ (ξ u' • sqrtPMF pX + (pU u').toReal • μ) (L₀ u'))) := by ring
      _ = t ^ 2 * a + t * (2 * (pU u).toReal * inner ℝ kVec g +
            inner ℝ (ξ u • sqrtPMF pX + (pU u).toReal • μ) g) := by rw [hq, hl]; ring
      _ = t ^ 2 * a + t * s := by rw [hs_in]
  have hval : t ^ 2 * (|a| + 1) + t * s = -(s ^ 2) / (4 * (|a| + 1)) := by
    dsimp [t]; field_simp [ha1.ne']; ring
  linarith [hdiff ▸ sub_nonneg.mpr (hMin L),
    mul_le_mul_of_nonneg_left (show a ≤ |a| + 1 by linarith [le_abs_self a]) (sq_nonneg t), hval,
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hs))
      (show (0 : ℝ) < 4 * (|a| + 1) by positivity)]

/-- Any unconstrained Lagrangian minimizer `LStar` for symmetric `V, Λ` satisfies `IsKKTStationary`.
-/
theorem isKKTStationary_of_isMin [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm)
    (hΛ : Λ.IsSymm) (pX : PMF X) (pU : PMF U) (rBound θBound : ℝ)
    {LStar : U → EuclideanSpace ℝ X} {νStar ρStar : ℝ} {ξStar : U → ℝ}
    {μStar : EuclideanSpace ℝ X} (hMin : ∀ L, qcqpLagrangian V Λ pX pU rBound θBound LStar νStar
      ρStar ξStar μStar ≤ qcqpLagrangian V Λ pX pU rBound θBound L νStar ρStar ξStar μStar) :
    IsKKTStationary V Λ pX pU LStar νStar ρStar ξStar μStar :=
  kkt_grad_eq_zero hV hΛ pX pU rBound θBound LStar νStar ρStar ξStar μStar hMin

/-- Every dual optimum for symmetric `V, Λ` unconditionally satisfies `μStar` and `ξStar`
proportionality equations. -/
theorem dualOptimal_eq_20_21 {V Λ : Matrix X X ℝ} (hV : V.IsSymm) (hΛ : Λ.IsSymm) (pX : PMF X)
    (pU : PMF U) (rBound θBound νStar ρStar : ℝ) (ξStar : U → ℝ) (μStar : EuclideanSpace ℝ X)
    (hOpt : IsDualOptimal V Λ pX pU rBound θBound νStar ρStar ξStar μStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      ∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal := by
  classical
  have hval := qcqpDualFunction_eq_of_isDualOptimal hV hΛ pX pU rBound θBound νStar ρStar ξStar
    μStar hOpt
  have hb : ∀ u : U, ξStar u • sqrtPMF pX + (pU u).toReal • μStar = 0 := fun u ↦ by
    simpa [add_assoc] using kkt_grad_eq_zero hV hΛ pX pU rBound θBound 0 νStar ρStar ξStar μStar
      (fun L ↦ by rw [qcqpLagrangian_zero, ← hval]; exact csInf_le hOpt.1.2.2 ⟨L, rfl⟩) u
  have hμ : μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX := by
    have hsum : (∑ u : U, (ξStar u • sqrtPMF pX + (pU u).toReal • μStar)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hb u
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul, PMF.sum_toReal_eq_one pU,
      one_smul] at hsum
    exact (eq_neg_of_add_eq_zero_right hsum).trans (neg_smul _ _).symm
  refine ⟨hμ, fun u ↦ ?_⟩; have hbu := hb u
  rw [hμ, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, ← sub_smul, smul_eq_zero] at hbu
  linarith [hbu.resolve_right (sqrtPMF_ne_zero pX)]

/-- Under zero duality gap for symmetric `V, Λ` and strictly positive `pX`, primal-feasible
`LStar` and dual-domain `(νStar, ρStar, ξStar, μStar)` satisfy `IsKKTStationary`. -/
theorem isKKTStationary_of_zero_duality_gap [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm)
    (hΛ : Λ.IsSymm) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) {rBound θBound : ℝ}
    {LStar : U → EuclideanSpace ℝ X} (hFeas : IsQCQPFeasible Λ pX rBound θBound pU LStar)
    {νStar ρStar : ℝ} {ξStar : U → ℝ} {μStar : EuclideanSpace ℝ X}
    (hDual : IsDualDomain V Λ pX pU rBound θBound νStar ρStar ξStar μStar) (hGap :
      qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar = qcqpCost V pU LStar) :
    IsKKTStationary V Λ pX pU LStar νStar ρStar ξStar μStar :=
  isKKTStationary_of_isMin hV hΛ pX pU rBound θBound fun L ↦
    (qcqpLagrangian_le_qcqpCost_of_feasible V Λ hpX pU hFeas hDual.1 hDual.2.1 ξStar μStar).trans
      (hGap.symm ▸ csInf_le hDual.2.2 ⟨L, rfl⟩)

/-- KKT optimality conditions: under `IsStrictlyPositivePMF pX`, feasibility, PSD `kMatrix`, and
`IsKKTStationary`, multiplier equations and weighted nullspace hold. -/
theorem kkt_optimality_conditions [DecidableEq X] {V Λ : Matrix X X ℝ} {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) {rBound θBound : ℝ}
    {LStar : U → EuclideanSpace ℝ X} (hFeas : IsQCQPFeasible Λ pX rBound θBound pU LStar)
    {νStar ρStar : ℝ} {ξStar : U → ℝ} {μStar : EuclideanSpace ℝ X}
    (hK : (kMatrix V Λ νStar ρStar).PosSemidef)
    (hKKT : IsKKTStationary V Λ pX pU LStar νStar ρStar ξStar μStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      (∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal) ∧
      (∀ u : U, (pU u).toReal • (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) = 0) := by
  rw [isQCQPFeasible_def] at hFeas
  have hmean := (sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero hpX pU LStar).mp hFeas.2.2.2
  have hsmul : (∑ u : U, (2 * (pU u).toReal) •
      WithLp.toLp 2 (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp)) = 0 := by
    have ht : ∀ u : U, (2 * (pU u).toReal) • WithLp.toLp 2
        (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) = ((2 : ℝ) •
        (kMatrix V Λ νStar ρStar).toEuclideanLin) ((pU u).toReal • LStar u) := fun u ↦ by
      rw [LinearMap.smul_apply, map_smul, Matrix.toLpLin_apply, smul_smul]
    simp_rw [ht]; rw [← map_sum, hmean, map_zero]
  have hsum : (∑ u : U, (ξStar u • sqrtPMF pX + (pU u).toReal • μStar)) = 0 := by
    have hz : ∑ u : U, ((2 * (pU u).toReal) • WithLp.toLp 2
        (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) +
        ξStar u • sqrtPMF pX + (pU u).toReal • μStar) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hKKT u
    simpa [Finset.sum_add_distrib, add_assoc, hsmul] using hz
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_smul, PMF.sum_toReal_eq_one pU, one_smul] at hsum
  have hμ : μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX :=
    (eq_neg_of_add_eq_zero_right hsum).trans (neg_smul _ _).symm
  have hξ_k : ∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal ∧
      (pU u).toReal • (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) = 0 := fun u ↦ by
    have hrearr : (2 * (pU u).toReal) • WithLp.toLp 2 (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) =
        ((pU u).toReal * ∑ u' : U, ξStar u' - ξStar u) • sqrtPMF pX := by
      have hu := hKKT u; rw [hμ, add_assoc] at hu; rw [eq_neg_of_add_eq_zero_left hu]; module
    by_cases hp0 : (pU u).toReal = 0
    · rw [hp0, mul_zero, zero_smul, zero_mul, zero_sub] at hrearr
      have h0 := (smul_eq_zero.mp hrearr.symm).resolve_right (sqrtPMF_ne_zero pX)
      exact ⟨by simp [hp0]; linarith, by simp [hp0]⟩
    · have h2p : 2 * (pU u).toReal ≠ 0 := mul_ne_zero two_ne_zero hp0
      have hcw : WithLp.toLp 2 (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) =
          (((pU u).toReal * ∑ u' : U, ξStar u' - ξStar u) / (2 * (pU u).toReal)) • sqrtPMF pX := by
        rw [← one_smul ℝ (WithLp.toLp 2 _), ← inv_mul_cancel₀ h2p, ← smul_smul, hrearr, smul_smul,
          ← div_eq_inv_mul]
      obtain ⟨hc, hKw⟩ := posSemidef_orthog_mulVec_eq_smul hK (sqrtPMF_ne_zero pX)
        (hFeas.2.2.1 u) hcw
      have := (div_eq_zero_iff.mp hc).resolve_right h2p
      exact ⟨by linarith [mul_comm (pU u).toReal (∑ u' : U, ξStar u')], by simp [hKw]⟩
  exact ⟨hμ, fun u ↦ (hξ_k u).1, fun u ↦ (hξ_k u).2⟩

/-- Full nullspace KKT optimality conditions under `IsStrictlyPositivePMF pU`. -/
theorem kkt_optimality_conditions_pos [DecidableEq X] {V Λ : Matrix X X ℝ} {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) {pU : PMF U} (hpU : IsStrictlyPositivePMF pU)
    {rBound θBound : ℝ} {LStar : U → EuclideanSpace ℝ X}
    (hFeas : IsQCQPFeasible Λ pX rBound θBound pU LStar) {νStar ρStar : ℝ} {ξStar : U → ℝ}
    {μStar : EuclideanSpace ℝ X} (hK : (kMatrix V Λ νStar ρStar).PosSemidef)
    (hKKT : IsKKTStationary V Λ pX pU LStar νStar ρStar ξStar μStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      (∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal) ∧
      (∀ u : U, kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp = 0) :=
  let ⟨hμ, hξ, hw⟩ := kkt_optimality_conditions hpX pU hFeas hK hKKT
  ⟨hμ, hξ, fun u ↦ (smul_eq_zero.mp (hw u)).resolve_left (hpU.toReal_pos u).ne'⟩

/-- Primal-dual zero-duality-gap optimality theorem (weighted nullspace). -/
theorem primal_dual_zero_gap_optimality [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm)
    (hΛ : Λ.IsSymm) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (pU : PMF U) {rBound θBound : ℝ}
    {LStar : U → EuclideanSpace ℝ X} (hPrimal : IsPrimalOptimal V Λ pX rBound θBound pU LStar)
    {νStar ρStar : ℝ} {ξStar : U → ℝ} {μStar : EuclideanSpace ℝ X}
    (hDual : IsDualOptimal V Λ pX pU rBound θBound νStar ρStar ξStar μStar) (hGap :
      qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar = qcqpCost V pU LStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      (∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal) ∧
      (∀ u : U, (pU u).toReal • (kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp) = 0) :=
  kkt_optimality_conditions hpX pU hPrimal.1
    (posSemidef_kMatrix_of_bddBelow hV hΛ pX pU rBound θBound νStar ρStar ξStar μStar hDual.1.2.2)
    (isKKTStationary_of_zero_duality_gap hV hΛ hpX pU hPrimal.1 hDual.1 hGap)

/-- Primal-dual zero-duality-gap optimality theorem under `IsStrictlyPositivePMF pU`. -/
theorem primal_dual_zero_gap_optimality_pos [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsSymm)
    (hΛ : Λ.IsSymm) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) {pU : PMF U}
    (hpU : IsStrictlyPositivePMF pU) {rBound θBound : ℝ} {LStar : U → EuclideanSpace ℝ X}
    (hPrimal : IsPrimalOptimal V Λ pX rBound θBound pU LStar) {νStar ρStar : ℝ}
    {ξStar : U → ℝ} {μStar : EuclideanSpace ℝ X}
    (hDual : IsDualOptimal V Λ pX pU rBound θBound νStar ρStar ξStar μStar) (hGap :
      qcqpDualFunction V Λ pX pU rBound θBound νStar ρStar ξStar μStar = qcqpCost V pU LStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      (∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal) ∧
      (∀ u : U, kMatrix V Λ νStar ρStar *ᵥ (LStar u).ofLp = 0) :=
  let ⟨hμ, hξ, hw⟩ := primal_dual_zero_gap_optimality hV hΛ hpX pU hPrimal hDual hGap
  ⟨hμ, hξ, fun u ↦ (smul_eq_zero.mp (hw u)).resolve_left (hpU.toReal_pos u).ne'⟩

/-- DTM specialization of `primal_dual_zero_gap_optimality_pos` for `V = dtmGramMatrix pX Wm`
and `Λ = dtmGramMatrix pX We`. -/
theorem primal_dual_zero_gap_optimality_dtm [DecidableEq X] {Y Z : Type*} [Fintype Y] [Fintype Z]
    {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) {pU : PMF U} (hpU : IsStrictlyPositivePMF pU)
    (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) {rBound θBound : ℝ}
    {LStar : U → EuclideanSpace ℝ X}
    (hPrimal : IsPrimalOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX rBound θBound pU
      LStar) {νStar ρStar : ℝ} {ξStar : U → ℝ} {μStar : EuclideanSpace ℝ X}
    (hDual : IsDualOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX pU rBound θBound νStar
      ρStar ξStar μStar) (hGap : qcqpDualFunction (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX
      pU rBound θBound νStar ρStar ξStar μStar = qcqpCost (dtmGramMatrix pX Wm) pU LStar) :
    μStar = - (∑ u' : U, ξStar u') • sqrtPMF pX ∧
      (∀ u : U, ξStar u = (∑ u' : U, ξStar u') * (pU u).toReal) ∧
      (∀ u : U, kMatrix (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) νStar ρStar *ᵥ
        (LStar u).ofLp = 0) :=
  primal_dual_zero_gap_optimality_pos (isSymm_dtmGramMatrix pX Wm) (isSymm_dtmGramMatrix pX We)
    hpX hpU hPrimal hDual hGap

/-- For `0 ≤ rBound, θBound, ν, ρ`, the dual function `qcqpDualFunction` is never positive. -/
theorem qcqpDualFunction_nonpos_of_nonneg (V Λ : Matrix X X ℝ) (pX : PMF X) (pU : PMF U)
    {rBound θBound ν ρ : ℝ} (hr : 0 ≤ rBound) (hθ : 0 ≤ θBound) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ)
    (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) :
    qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ ≤ 0 := by
  by_cases hbdd : BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ)
  · have hle : qcqpDualFunction V Λ pX pU rBound θBound ν ρ ξ μ ≤ -ν * θBound - ρ * rBound :=
      (csInf_le hbdd ⟨0, rfl⟩).trans (by dsimp only; rw [qcqpLagrangian_zero])
    nlinarith
  · rw [qcqpDualFunction_def, Real.sInf_of_not_bddBelow hbdd]

/-- Even with PSD `kMatrix`, `qcqpLagrangian` is unbounded below whenever a kernel vector pairs
non-orthogonally with `ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ`. -/
theorem not_bddBelow_qcqpLagrangian_of_ker [DecidableEq X] (V Λ : Matrix X X ℝ) (pX : PMF X)
    (pU : PMF U) (rBound θBound ν ρ : ℝ) (ξ : U → ℝ) (μ : EuclideanSpace ℝ X) {u₀ : U}
    {v : EuclideanSpace ℝ X} (hKv : kMatrix V Λ ν ρ *ᵥ v.ofLp = 0)
    (hlin : inner ℝ (ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ) v ≠ 0) :
    ¬BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ) := by
  classical
  rintro ⟨M, hM⟩; let s := inner ℝ (ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ) v
  let c := -ν * θBound - ρ * rBound; let t := (M - c - 1) / s
  have hLag : qcqpLagrangian V Λ pX pU rBound θBound
      (fun u ↦ if u = u₀ then t • v else 0) ν ρ ξ μ = c + t * s := by
    rw [qcqpLagrangian_single]
    simp [quadFormVal_def, Matrix.mulVec_smul, hKv, real_inner_smul_right, c, s]
  have hM0 := hM ⟨fun u ↦ if u = u₀ then t • v else 0, rfl⟩; dsimp only at hM0
  rw [hLag, show c + t * s = M - 1 by dsimp [t]; rw [div_mul_cancel₀ _ hlin]; ring] at hM0
  linarith

/-- Special case: `kMatrix = 0` does not bound `qcqpLagrangian` below unless the linear terms
vanish identically. -/
theorem not_bddBelow_qcqpLagrangian_of_zero_kMatrix [DecidableEq X] {V Λ : Matrix X X ℝ}
    (pX : PMF X) (pU : PMF U) (rBound θBound ν ρ : ℝ) {ξ : U → ℝ} {μ : EuclideanSpace ℝ X}
    (hK0 : kMatrix V Λ ν ρ = 0) {u₀ : U} (hu : ξ u₀ • sqrtPMF pX + (pU u₀).toReal • μ ≠ 0) :
    ¬BddBelow (Set.range fun L ↦ qcqpLagrangian V Λ pX pU rBound θBound L ν ρ ξ μ) :=
  not_bddBelow_qcqpLagrangian_of_ker V Λ pX pU rBound θBound ν ρ ξ μ (by simp [hK0])
    (by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
end Duality
end Papers.arxiv_2403_13345
end
