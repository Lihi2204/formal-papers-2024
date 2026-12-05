module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.ACPTFM

/-!
# Second-Order Prediction Parabolic Target-Following Method (PTFM2): Local Theory

Formalizes the second-order predictor step, step-size lower bounds, local cubic convergence rate,
and a concrete counterexample to the $r$-omitted second inequality (`arXiv:2412.14934v1`,
Section 6). Global complexity and sequence trajectory invariants are in `PTFM2Global.lean`.

## Main declarations
`ptfm2SecondRhs`, `ptfm2G1`, `ptfm2G2`, `ptfm2Perturb`, `sum_ptfm2G1`, `sum_ptfm2G2`,
`sum_ptfm2Perturb`, `utd2_affine_eq`, `ptfm2_residualVec_eq`, `ptfm2_funcProxPsi_eq`,
`ptfm2_r_le_vecNorm_perturb_div`, `ptfm2_half_r_le`, `ptfm2_one_sub_alpha_le`, `ptfm2C1`,
`ptfm2C2`, `ptfm2C3`, `ptfm2C3_pos`, `ptfm2_g1_add_g2_le`, `ptfm2SecondRhs_vecNorm_le`,
`ptfm2_local_cubic_decay_of_tau`, `ptfm2_local_cubic_decay`, `ptfm2_local_cubic_decay_kappa`,
`eq_rate3_second_bound_counterexample`.

## Source correspondence
Compiled source `arXiv:2412.14934v1` (`main.tex`): `\label{met-PT2}` (Step b formulas),
`\label{eq-Rate3}`.

## Formalization Notes
1. Local UTD estimates in `\label{eq-Rate3}` use `basisKappaOp A` in place of `basisKappaInf A` per
   Section 3 (`LocalBounds.lean`).
2. Substituting $\pi_* \ge 4 \kappa f_0$ in the second inequality of `\label{eq-Rate3}` omits the
   denominator factor $r \in (0, 1)$. `eq_rate3_second_bound_counterexample` refutes the $r$-omitted
   bound on `Fin 1 ⊕ Fin 1` (`basisKappaInf A = basisKappaOp A = 1`), and
   `ptfm2_local_cubic_decay_kappa` proves the sharp repaired bound retaining $r$. Verified under
   standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2412_14934
open scoped Matrix
open Optimization.InteriorPoint
section PrivateHelpers
private lemma vecNorm_option_split {n : Type*} [Fintype n] (v : Option n → ℝ) :
    vecNorm v ^ 2 = v none ^ 2 + vecNorm (fun j ↦ v (some j)) ^ 2 := by
  rw [vecNorm_sq_eq_sum_sq, vecNorm_sq_eq_sum_sq, Fintype.sum_option]
private lemma vecNorm_zero_head_option {n : Type*} [Fintype n] (u : n → ℝ) :
    vecNorm (fun i : Option n ↦ Option.elim i 0 u) = vecNorm u :=
  le_antisymm (le_of_sq_le_sq (by rw [vecNorm_option_split]; simp) (vecNorm_nonneg _))
    (le_of_sq_le_sq (by rw [vecNorm_option_split]; simp) (vecNorm_nonneg _))
private lemma vecNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  rw [sub_eq_add_neg]; simpa only [vecNorm_neg] using vecNorm_add_le u (-v)
private lemma beta_ratio_eq_half_r {r : ℝ} (hr0 : 0 < r) :
    (r / (2 + r)) / (1 - r / (2 + r)) = r / 2 := by
  have h2r : (2 + r : ℝ) ≠ 0 := by linarith
  field_simp [h2r]; ring
private lemma utd_cross_dotProduct_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x s d1 d2 dx1 ds1 dx2 ds2 : n → ℝ} {dy1 dy2 : m → ℝ}
    (h1 : IsUTD A x s d1 dx1 ds1 dy1) (h2 : IsUTD A x s d2 dx2 ds2 dy2) : ds2 ⬝ᵥ dx1 = 0 := by
  rw [eq_neg_of_add_eq_zero_left h2.dual_eq, neg_dotProduct, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, h1.primal_eq, dotProduct_zero, neg_zero]
private lemma local_nbhd_of_feasible_tau {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar x s : m ⊕ k → ℝ} {y : m → ℝ} {v0_0 v0 τ : ℝ} {v : m ⊕ k → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hv0 : v0 = τ * v0_0) (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar) :
    4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar :=
  (mul_le_mul_of_nonneg_left (hfeas.dotProduct_lt.le.trans (by
    have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
    have : 0 < v0_0 := pos_of_mul_pos_right (hv0 ▸ hv0_pos) hτ0.le
    rw [hv0]; nlinarith)) (mul_nonneg (by norm_num) (basisKappaOp_nonneg A))).trans hnbhd
end PrivateHelpers

/-! ### 1. Second-Order Predictor RHS, Perturbation, and Proximity Representation -/

/-- Any pair of UTDs `(dx1, ds1, dy1)` and `(dx2, ds2, dy2)` preserves the affine primal and dual
LP equalities along the quadratic curve `t ↦ u + t • Δ₁ + t ^ 2 • Δ₂`. -/
theorem utd2_affine_eq {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s d1 d2 dx1 ds1 dx2 ds2 : n → ℝ} {y dy1 dy2 : m → ℝ}
    (hsx : IsStrictPrimalDualFeasible A b c x s y) (h1 : IsUTD A x s d1 dx1 ds1 dy1)
    (h2 : IsUTD A x s d2 dx2 ds2 dy2) (t : ℝ) :
    A *ᵥ (x + t • dx1 + t ^ 2 • dx2) = b ∧
      (s + t • ds1 + t ^ 2 • ds2) + Aᵀ *ᵥ (y + t • dy1 + t ^ 2 • dy2) = c := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1.primal_eq,
      h2.primal_eq, smul_zero, smul_zero, add_zero, add_zero, hsx.primal_eq]
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      show s + t • ds1 + t ^ 2 • ds2 + (Aᵀ *ᵥ y + t • (Aᵀ *ᵥ dy1) + t ^ 2 • (Aᵀ *ᵥ dy2)) =
        (s + Aᵀ *ᵥ y) + t • (ds1 + Aᵀ *ᵥ dy1) + t ^ 2 • (ds2 + Aᵀ *ᵥ dy2) by ext j; simp; ring,
      hsx.dual_eq, h1.dual_eq, h2.dual_eq, smul_zero, smul_zero, add_zero, add_zero]

section PTFM2Defs
variable {n : Type*}
/-- Cubic cross-perturbation vector `g₁` in `PTFM2` over `Option n`. -/
def ptfm2G1 (dx1 ds1 dx2 ds2 : n → ℝ) : Option n → ℝ
  | none => 0
  | some i => dx2 i * ds1 i + ds2 i * dx1 i
theorem ptfm2G1_def (dx1 ds1 dx2 ds2 : n → ℝ) : ptfm2G1 dx1 ds1 dx2 ds2 =
    fun | none => 0 | some i => dx2 i * ds1 i + ds2 i * dx1 i := rfl
@[simp, grind =] theorem ptfm2G1_none (dx1 ds1 dx2 ds2 : n → ℝ) :
    ptfm2G1 dx1 ds1 dx2 ds2 none = 0 := rfl
@[simp, grind =] theorem ptfm2G1_some (dx1 ds1 dx2 ds2 : n → ℝ) (i : n) :
    ptfm2G1 dx1 ds1 dx2 ds2 (some i) = dx2 i * ds1 i + ds2 i * dx1 i := rfl
/-- Quartic perturbation vector `g₂` in `PTFM2` over `Option n`. -/
def ptfm2G2 (dx2 ds2 : n → ℝ) : Option n → ℝ
  | none => 0
  | some i => dx2 i * ds2 i
theorem ptfm2G2_def (dx2 ds2 : n → ℝ) : ptfm2G2 dx2 ds2 =
    fun | none => 0 | some i => dx2 i * ds2 i := rfl
@[simp, grind =] theorem ptfm2G2_none (dx2 ds2 : n → ℝ) : ptfm2G2 dx2 ds2 none = 0 := rfl
@[simp, grind =] theorem ptfm2G2_some (dx2 ds2 : n → ℝ) (i : n) :
    ptfm2G2 dx2 ds2 (some i) = dx2 i * ds2 i := rfl

variable [Fintype n]
/-- Second-order predictor right-hand side `v i ^ 2 - (v ⬝ᵥ v) / (n + 1) - dx1 i * ds1 i`. -/
noncomputable def ptfm2SecondRhs (v dx1 ds1 : n → ℝ) : n → ℝ :=
  fun i ↦ v i ^ 2 - (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - dx1 i * ds1 i
theorem ptfm2SecondRhs_def (v dx1 ds1 : n → ℝ) : ptfm2SecondRhs v dx1 ds1 =
    fun i ↦ v i ^ 2 - (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - dx1 i * ds1 i := rfl
@[simp, grind =] theorem ptfm2SecondRhs_apply (v dx1 ds1 : n → ℝ) (i : n) :
    ptfm2SecondRhs v dx1 ds1 i =
      v i ^ 2 - (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - dx1 i * ds1 i := rfl
/-- Cubic–quartic perturbation vector `C(α)` along the `PTFM2` second-order curve. -/
noncomputable def ptfm2Perturb (x s : n → ℝ) (v0 : ℝ) (v dx1 ds1 dx2 ds2 : n → ℝ) (α : ℝ) :
    Option n → ℝ := fun i ↦ (1 - α) * (residualVec x s v0 v i - targetRho v0 v) +
      α ^ 3 * ptfm2G1 dx1 ds1 dx2 ds2 i + α ^ 4 * ptfm2G2 dx2 ds2 i
theorem ptfm2Perturb_def (x s : n → ℝ) (v0 : ℝ) (v dx1 ds1 dx2 ds2 : n → ℝ) (α : ℝ) :
    ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α = fun i ↦
      (1 - α) * (residualVec x s v0 v i - targetRho v0 v) +
        α ^ 3 * ptfm2G1 dx1 ds1 dx2 ds2 i + α ^ 4 * ptfm2G2 dx2 ds2 i := rfl
@[simp, grind =] theorem ptfm2Perturb_apply (x s : n → ℝ) (v0 : ℝ) (v dx1 ds1 dx2 ds2 : n → ℝ)
    (α : ℝ) (i : Option n) : ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α i =
      (1 - α) * (residualVec x s v0 v i - targetRho v0 v) +
        α ^ 3 * ptfm2G1 dx1 ds1 dx2 ds2 i + α ^ 4 * ptfm2G2 dx2 ds2 i := rfl
/-- Zero-sum property of `ptfm2G1` under any pair of UTDs at `(x, s)`. -/
theorem sum_ptfm2G1 {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s d1 d2 dx1 ds1 dx2 ds2 : n → ℝ}
    {dy1 dy2 : m → ℝ} (hutd1 : IsUTD A x s d1 dx1 ds1 dy1) (hutd2 : IsUTD A x s d2 dx2 ds2 dy2) :
    ∑ i : Option n, ptfm2G1 dx1 ds1 dx2 ds2 i = 0 := by
  rw [Fintype.sum_option, ptfm2G1_none, zero_add]
  simp_rw [ptfm2G1_some, Finset.sum_add_distrib]
  have h12 : ∑ i : n, dx2 i * ds1 i = 0 := by
    simpa [dotProduct, mul_comm] using utd_cross_dotProduct_eq_zero hutd2 hutd1
  rw [h12, show ∑ i : n, ds2 i * dx1 i = 0 from utd_cross_dotProduct_eq_zero hutd1 hutd2, add_zero]
/-- Zero-sum property of `ptfm2G2` under any UTD `(dx2, ds2, dy2)`. -/
theorem sum_ptfm2G2 {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s d2 dx2 ds2 : n → ℝ}
    {dy2 : m → ℝ} (hutd2 : IsUTD A x s d2 dx2 ds2 dy2) :
    ∑ i : Option n, ptfm2G2 dx2 ds2 i = 0 := by
  rw [Fintype.sum_option, ptfm2G2_none, zero_add]
  simpa [ptfm2G2_some, dotProduct, mul_comm] using hutd2.dotProduct_eq_zero
/-- Zero-sum property of `ptfm2Perturb` under any pair of UTDs at `(x, s)`. -/
theorem sum_ptfm2Perturb {m : Type*} [Fintype m] {A : Matrix m n ℝ}
    {x s d1 d2 dx1 ds1 dx2 ds2 : n → ℝ} {dy1 dy2 : m → ℝ}
    (hutd1 : IsUTD A x s d1 dx1 ds1 dy1) (hutd2 : IsUTD A x s d2 dx2 ds2 dy2)
    (v0 : ℝ) (v : n → ℝ) (α : ℝ) :
    ∑ i : Option n, ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α i = 0 := by
  simp only [ptfm2Perturb_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_residualVec, Finset.sum_const, Finset.card_univ,
    Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sum_ptfm2G1 hutd1 hutd2,
    sum_ptfm2G2 hutd2]
  ring
/-- Closed-form residual identity along the `PTFM2` second-order curve. -/
theorem ptfm2_residualVec_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ}
    {x s dx1 ds1 dx2 ds2 : n → ℝ} {dy1 dy2 : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2) (α : ℝ) (i : Option n) :
    residualVec (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
        ((1 - α) * v0) ((1 - α) • v) i =
      targetRho ((1 - α) * v0) ((1 - α) • v) + ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α i := by
  have h1 := acptfm_residualVec_eq (v0 := v0) hutd1 α i; rw [acptfmPerturb_apply] at h1
  cases i with
  | none =>
    have hsum_d2 : s ⬝ᵥ dx2 + ds2 ⬝ᵥ x = (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := by
      have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
      have hv2 : ∑ j : n, v j ^ 2 = v ⬝ᵥ v := Finset.sum_congr rfl fun j _ ↦ sq (v j)
      have hdxds1 : ∑ j : n, dx1 j * ds1 j = 0 := by
        simpa [dotProduct, mul_comm] using hutd1.dotProduct_eq_zero
      rw [show s ⬝ᵥ dx2 + ds2 ⬝ᵥ x = ∑ j : n, ptfm2SecondRhs v dx1 ds1 j by
        simp only [dotProduct, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by linarith [hutd2.comp_eq j]]
      simp only [ptfm2SecondRhs_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hv2, hdxds1]; field_simp [hden]; ring
    have hdot : (s + α • ds1 + α ^ 2 • ds2) ⬝ᵥ (x + α • dx1 + α ^ 2 • dx2) =
        (s + α • ds1) ⬝ᵥ (x + α • dx1) + α ^ 2 * (s ⬝ᵥ dx2 + ds2 ⬝ᵥ x) +
          α ^ 3 * (ds1 ⬝ᵥ dx2 + ds2 ⬝ᵥ dx1) + α ^ 4 * (ds2 ⬝ᵥ dx2) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [residualVec_none, hdot, utd_cross_dotProduct_eq_zero hutd2 hutd1,
      utd_cross_dotProduct_eq_zero hutd1 hutd2, hutd2.dotProduct_eq_zero, hsum_d2]
    rw [residualVec_none, tptfmG_none] at h1
    simp only [ptfm2Perturb_apply, ptfm2G1_none, ptfm2G2_none]; linarith
  | some j =>
    have hc2 := hutd2.comp_eq j; rw [ptfm2SecondRhs_apply] at hc2
    rw [residualVec_some, tptfmG_some] at h1
    simp only [residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ptfm2Perturb_apply,
      ptfm2G1_some, ptfm2G2_some] at h1 ⊢
    rw [show (x j + α * dx1 j + α ^ 2 * dx2 j) * (s j + α * ds1 j + α ^ 2 * ds2 j) =
      (x j + α * dx1 j) * (s j + α * ds1 j) + α ^ 2 * (x j * ds2 j + s j * dx2 j) +
        α ^ 3 * (dx2 j * ds1 j + ds2 j * dx1 j) + α ^ 4 * (dx2 j * ds2 j) by ring, hc2]
    linarith
/-- Closed-form functional proximity identity along the `PTFM2` second-order curve. -/
theorem ptfm2_funcProxPsi_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s dx1 ds1 dx2 ds2 : n → ℝ} {y dy1 dy2 : m → ℝ} {v0 : ℝ} {v : n → ℝ} {α : ℝ}
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
    (hfeas : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v)) :
    funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
        ((1 - α) * v0) ((1 - α) • v) =
      -∑ i : Option n, Real.log (1 + ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α i /
        targetRho ((1 - α) * v0) ((1 - α) • v)) := by
  have hρ := targetRho_pos hfeas.isParabolicTarget
  rw [funcProxPsi_eq_neg_sum_log hfeas.residualVec_pos]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.log ?_
  rw [ptfm2_residualVec_eq hutd1 hutd2 α i]; field_simp [hρ.ne']
end PTFM2Defs

/-! ### 2. Step-Size Lower Bounds -/

section PTFM2StepBounds
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
  {c x s dx1 ds1 dx2 ds2 : n → ℝ} {y dy1 dy2 : m → ℝ} {v0 α r : ℝ} {v : n → ℝ}
/-- Normalized perturbation norm lower bound `r ≤ ‖C(α)‖ / ρ((1 - α) w)` at boundary hit. -/
theorem ptfm2_r_le_vecNorm_perturb_div (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v)) (hr1 : r < 1)
    (hpsi : funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r) :
    r ≤ vecNorm (ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α) /
      targetRho ((1 - α) * v0) ((1 - α) • v) := by
  rw [ptfm2_funcProxPsi_eq hutd1 hutd2 hfeas'] at hpsi
  exact r_le_vecNorm_div_of_neg_sum_log_eq (targetRho_pos hfeas'.isParabolicTarget) hr1
    (sum_ptfm2Perturb hutd1 hutd2 v0 v α) hpsi
/-- Cubic–quartic step-size lower bound `r / 2 ≤ α ^ 3 / ((1 - α) * ρ(w)) * (‖g₁‖ + α * ‖g₂‖)`. -/
theorem ptfm2_half_r_le (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r) :
    r / 2 ≤ α ^ 3 / ((1 - α) * targetRho v0 v) *
      (vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) + α * vecNorm (ptfm2G2 dx2 ds2)) := by
  have h1α := sub_pos.mpr hα.2; have hρ := targetRho_pos hfeas.isParabolicTarget
  have hsize := ptfm2_r_le_vecNorm_perturb_div hutd1 hutd2 hfeas' hr1 hpsi
  have hchi0 : vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) ≤
      (r / 2) * targetRho v0 v := by
    rw [← div_le_iff₀ hρ, ← chiZero_eq_vecNorm_div hρ, ← beta_ratio_eq_half_r hr0]
    exact chiZero_le_of_proxDelta_le hfeas.residualVec_pos
      (div_nonneg hr0.le (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) hδ
  have hp_le : vecNorm (ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α) ≤
      (1 - α) * ((r / 2) * targetRho v0 v) +
        α ^ 3 * (vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) + α * vecNorm (ptfm2G2 dx2 ds2)) := by
    let p₀ : Option n → ℝ := fun i ↦ residualVec x s v0 v i - targetRho v0 v
    rw [show ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α =
      (1 - α) • p₀ + ((α ^ 3) • ptfm2G1 dx1 ds1 dx2 ds2 + (α ^ 4) • ptfm2G2 dx2 ds2) by
      ext i; simp [p₀, ptfm2Perturb_apply]; ring]
    have hadd1 := vecNorm_add_le ((1 - α) • p₀)
      ((α ^ 3) • ptfm2G1 dx1 ds1 dx2 ds2 + (α ^ 4) • ptfm2G2 dx2 ds2)
    have hadd2 := vecNorm_add_le ((α ^ 3) • ptfm2G1 dx1 ds1 dx2 ds2)
      ((α ^ 4) • ptfm2G2 dx2 ds2)
    rw [vecNorm_smul, abs_of_pos h1α] at hadd1
    rw [vecNorm_smul, vecNorm_smul, abs_of_pos (pow_pos hα.1 3),
      abs_of_pos (pow_pos hα.1 4)] at hadd2
    linarith [mul_le_mul_of_nonneg_left hchi0 h1α.le]
  have hmul : r * ((1 - α) * targetRho v0 v) ≤
      vecNorm (ptfm2Perturb x s v0 v dx1 ds1 dx2 ds2 α) :=
    (mul_le_mul_of_nonneg_left (targetRho_greedy_ge v0 v hα.1.le hα.2.le) hr0.le).trans
      ((le_div_iff₀ (targetRho_pos hfeas'.isParabolicTarget)).mp hsize)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos h1α hρ)]; linarith
/-- Relaxed local step-size upper bound `1 - α ≤ 2 / (ρ(w) * r) * (‖g₁‖ + ‖g₂‖)`. -/
theorem ptfm2_one_sub_alpha_le (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
      ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r) :
    1 - α ≤ 2 / (targetRho v0 v * r) *
      (vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) + vecNorm (ptfm2G2 dx2 ds2)) := by
  have h1α := sub_pos.mpr hα.2; have hρ := targetRho_pos hfeas.isParabolicTarget
  have hhalf := ptfm2_half_r_le hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hpsi
  have hle : r / 2 ≤ (vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) + vecNorm (ptfm2G2 dx2 ds2)) /
      ((1 - α) * targetRho v0 v) := by
    rw [div_mul_eq_mul_div] at hhalf
    exact hhalf.trans (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (add_nonneg (vecNorm_nonneg _)
        (mul_nonneg hα.1.le (vecNorm_nonneg _))) (pow_le_one₀ hα.1.le hα.2.le)).trans
        (add_le_add le_rfl (mul_le_of_le_one_left (vecNorm_nonneg _) hα.2.le)))
      (mul_pos h1α hρ).le)
  have hm := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (mul_pos h1α hρ)).mp hle
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hρ hr0)]; linarith
end PTFM2StepBounds

/-! ### 3. Local Cubic Convergence Rate and Erratum 2 Counterexample -/

section PTFM2Local
/-- Local norm constant `c₁(r) = √(11 + r ^ 2 / 8)`. -/
noncomputable def ptfm2C1 (r : ℝ) : ℝ := Real.sqrt (11 + r ^ 2 / 8)
theorem ptfm2C1_def (r : ℝ) : ptfm2C1 r = Real.sqrt (11 + r ^ 2 / 8) := rfl
/-- Local second-order constant `c₂(κ, π_*, r) = (2 * √2 * κ / π_*) * c₁(r) ^ 2`. -/
noncomputable def ptfm2C2 (κ π r : ℝ) : ℝ := (2 * Real.sqrt 2 * κ / π) * ptfm2C1 r ^ 2
theorem ptfm2C2_def (κ π r : ℝ) : ptfm2C2 κ π r = (2 * Real.sqrt 2 * κ / π) * ptfm2C1 r ^ 2 := rfl
/-- Local cubic rate constant `c₃(r) = (1 + c₁(r)^2 / √2) * (1 + 2 * c₁(r) + c₁(r)^2 / √2)`. -/
noncomputable def ptfm2C3 (r : ℝ) : ℝ :=
  (1 + ptfm2C1 r ^ 2 / Real.sqrt 2) * (1 + 2 * ptfm2C1 r + ptfm2C1 r ^ 2 / Real.sqrt 2)
theorem ptfm2C3_def (r : ℝ) : ptfm2C3 r =
    (1 + ptfm2C1 r ^ 2 / Real.sqrt 2) * (1 + 2 * ptfm2C1 r + ptfm2C1 r ^ 2 / Real.sqrt 2) := rfl
/-- `ptfm2C3 r` is strictly positive for every `r : ℝ`. -/
theorem ptfm2C3_pos (r : ℝ) : 0 < ptfm2C3 r := by
  have hc1_nn : 0 ≤ ptfm2C1 r := Real.sqrt_nonneg _
  rw [ptfm2C3_def]; positivity

section LocalPartition
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
  [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
  {c xStar sStar x s dx1 ds1 dx2 ds2 : m ⊕ k → ℝ} {yStar y dy1 dy2 : m → ℝ}
  {v0 v0_0 τ α r : ℝ} {v v_0 : m ⊕ k → ℝ}

/-- Local Euclidean norm bound on `‖g₁‖ + ‖g₂‖` in terms of `‖d̃‖` and `‖d̂‖`. -/
theorem ptfm2_g1_add_g2_le (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hsx : IsStrictPrimalDualFeasible A b c x s y)
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
    (hnbhd : 4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar) :
    vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) + vecNorm (ptfm2G2 dx2 ds2) ≤
      (5 / (2 * piStar xStar sStar)) * (1 + basisKappaOp A ^ 2) *
        (2 * vecNorm (ptfm2SecondRhs v dx1 ds1) * vecNorm (acptfmPredRhs x s v) +
          vecNorm (ptfm2SecondRhs v dx1 ds1) ^ 2) := by
  have hg1 : vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) ≤
      vecNorm dx2 * vecNorm ds1 + vecNorm ds2 * vecNorm dx1 := by
    let g1a : Option (m ⊕ k) → ℝ := fun i ↦ Option.elim i 0 (dx2 * ds1)
    let g1b : Option (m ⊕ k) → ℝ := fun i ↦ Option.elim i 0 (ds2 * dx1)
    rw [show ptfm2G1 dx1 ds1 dx2 ds2 = g1a + g1b by
      ext i; cases i <;> simp [g1a, g1b, ptfm2G1_none, ptfm2G1_some]]
    exact (vecNorm_add_le g1a g1b).trans (add_le_add
      ((vecNorm_zero_head_option (dx2 * ds1)).trans_le (vecNorm_mul_le dx2 ds1))
      ((vecNorm_zero_head_option (ds2 * dx1)).trans_le (vecNorm_mul_le ds2 dx1)))
  have hg2 : vecNorm (ptfm2G2 dx2 ds2) ≤ vecNorm dx2 * vecNorm ds2 := by
    let g2a : Option (m ⊕ k) → ℝ := fun i ↦ Option.elim i 0 (dx2 * ds2)
    rw [show ptfm2G2 dx2 ds2 = g2a by ext i; cases i <;> rfl]
    exact (vecNorm_zero_head_option (dx2 * ds2)).trans_le (vecNorm_mul_le dx2 ds2)
  have hxnn : ∀ j, 0 ≤ x j := fun j ↦ (hsx.x_pos j).le
  have hsnn : ∀ j, 0 ≤ s j := fun j ↦ (hsx.s_pos j).le
  have hnx1 := utd_norm_x_le (d := acptfmPredRhs x s v) hopt hsx.primal_eq hxnn hsx.dual_eq hsnn
    (fun j ↦ by linarith [hutd1.comp_eq j]) hutd1.primal_eq hutd1.dual_eq hnbhd
  have hns1 := utd_norm_s_le (d := acptfmPredRhs x s v) hopt hsx.primal_eq hxnn hsx.dual_eq hsnn
    (fun j ↦ by linarith [hutd1.comp_eq j]) hutd1.primal_eq hutd1.dual_eq hnbhd
  have hnx2 := utd_norm_x_le (d := ptfm2SecondRhs v dx1 ds1) hopt hsx.primal_eq hxnn hsx.dual_eq
    hsnn (fun j ↦ by linarith [hutd2.comp_eq j]) hutd2.primal_eq hutd2.dual_eq hnbhd
  have hns2 := utd_norm_s_le (d := ptfm2SecondRhs v dx1 ds1) hopt hsx.primal_eq hxnn hsx.dual_eq
    hsnn (fun j ↦ by linarith [hutd2.comp_eq j]) hutd2.primal_eq hutd2.dual_eq hnbhd
  let S := Real.sqrt ((5 / 2 : ℝ) * (1 + basisKappaOp A ^ 2))
  have hS_sq : S ^ 2 = (5 / 2 : ℝ) * (1 + basisKappaOp A ^ 2) := Real.sq_sqrt (by positivity)
  have hprod : ∀ {ux us dx ds_rhs : ℝ}, 0 ≤ us → 0 ≤ dx →
      ux ≤ S * (dx / sStarMin sStar) → us ≤ S * (ds_rhs / xStarMin xStar) →
      ux * us ≤ (5 / (2 * piStar xStar sStar)) * (1 + basisKappaOp A ^ 2) * (dx * ds_rhs) := by
    intro ux us dx ds_rhs hus hdx h1 h2
    refine (mul_le_mul h1 h2 hus
      (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hdx hopt.sStarMin_pos.le))).trans_eq ?_
    rw [show S * (dx / sStarMin sStar) * (S * (ds_rhs / xStarMin xStar)) =
      S ^ 2 * (dx * ds_rhs) / (xStarMin xStar * sStarMin sStar) by ring, hS_sq, ← piStar_def]; ring
  have hp1 := hprod (vecNorm_nonneg ds1) (vecNorm_nonneg _) hnx2 hns1
  have hp2 := hprod (vecNorm_nonneg ds2) (vecNorm_nonneg _) hnx1 hns2
  have hp3 := hprod (vecNorm_nonneg ds2) (vecNorm_nonneg _) hnx2 hns2
  linarith [show vecNorm ds2 * vecNorm dx1 = vecNorm dx1 * vecNorm ds2 by ring,
    show vecNorm (ptfm2SecondRhs v dx1 ds1) ^ 2 =
      vecNorm (ptfm2SecondRhs v dx1 ds1) * vecNorm (ptfm2SecondRhs v dx1 ds1) by ring]

/-- Local Euclidean norm bound `‖d̂‖ ≤ v ⬝ᵥ v + c₂(κ, π_*, r) * v0 ^ 2`. -/
theorem ptfm2SecondRhs_vecNorm_le (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
    (hnbhd : 4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r)) :
    vecNorm (ptfm2SecondRhs v dx1 ds1) ≤
      v ⬝ᵥ v + ptfm2C2 (basisKappaOp A) (piStar xStar sStar) r * v0 ^ 2 := by
  have hsx := hfeas.isStrictPrimalDualFeasible
  have h1 : vecNorm (ptfm2SecondRhs v dx1 ds1) ≤ v ⬝ᵥ v + vecNorm (dx1 * ds1) := by
    rw [show ptfm2SecondRhs v dx1 ds1 =
      -(fun j : m ⊕ k ↦ (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) - v j ^ 2) - dx1 * ds1 by
      ext j; simp [ptfm2SecondRhs_apply]]
    exact (vecNorm_sub_le _ _).trans (add_le_add
      ((vecNorm_neg _).trans_le (targetCenterShift_trunc_vecNorm_le v)) le_rfl)
  have hhad := utd_hadamard_le (d := acptfmPredRhs x s v) hopt hsx.primal_eq
    (fun j ↦ (hsx.x_pos j).le) hsx.dual_eq (fun j ↦ (hsx.s_pos j).le)
    (fun j ↦ by linarith [hutd1.comp_eq j]) hutd1.primal_eq hutd1.dual_eq hnbhd
  have hd1 := (acptfmPredRhs_half_vecNorm_sq_le_const hfeas.residualVec_pos hr0 hr1 hδ).2
  rw [← ptfm2C1_def] at hd1
  have hhad2 : vecNorm (dx1 * ds1) ≤
      ptfm2C2 (basisKappaOp A) (piStar xStar sStar) r * v0 ^ 2 :=
    (hhad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg _) hd1 2)
      (mul_nonneg (by positivity) (div_nonneg (basisKappaOp_nonneg A)
        hopt.piStar_pos.le)))).trans_eq (by rw [ptfm2C2_def]; ring)
  linarith

section LocalCubic
variable (hopt : IsNonDegenerateOpt A b c xStar sStar yStar) (hw0 : IsParabolicTarget v0_0 v_0)
  (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
  (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
  (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
  (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
  (hv0 : v0 = τ * v0_0) (hv : v = τ • v_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
  (hδ : proxDelta x s v0 v ≤ r / (2 + r)) (hr0 : 0 < r) (hr1 : r < 1)
  (hα : α ∈ Set.Ioo (0 : ℝ) 1)
  (hfeas' : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
    (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v))
  (hpsi : funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
    ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r)
include hopt hw0 hfeas hutd1 hutd2 hnbhd hv0 hv hτ0 hτ1 hδ hr0 hr1 hα hfeas' hpsi

/-- Local cubic convergence inequality for `PTFM2` valid for all `0 < τ ≤ 1` with positive
denominator `v0_0 - τ * (v_0 ⬝ᵥ v_0)`. -/
theorem ptfm2_local_cubic_decay_of_tau :
    (1 - α) * v0 ≤
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 + basisKappaOp A ^ 2) * ptfm2C3 r /
        (piStar xStar sStar * r * (v0_0 - τ * (v_0 ⬝ᵥ v_0))) * v0 ^ 3 := by
  let N : ℝ := Fintype.card (m ⊕ k); let κ : ℝ := basisKappaOp A; let π : ℝ := piStar xStar sStar
  have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hπ_pos : 0 < π := hopt.piStar_pos; have hκ_nn : 0 ≤ κ := basisKappaOp_nonneg A
  have hloc := local_nbhd_of_feasible_tau hfeas hτ0 hτ1 hv0 hnbhd
  have hdot_v : v ⬝ᵥ v = τ ^ 2 * (v_0 ⬝ᵥ v_0) := by
    rw [hv]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub_pos : 0 < v0_0 - τ * (v_0 ⬝ᵥ v_0) := pos_of_mul_pos_right
    (by have h := sub_pos.mpr hfeas.isParabolicTarget; rw [hv0, hdot_v] at h; linarith) hτ0.le
  have hρ_eq : targetRho v0 v = τ * (v0_0 - τ * (v_0 ⬝ᵥ v_0)) / (N + 1) := by
    dsimp only [N]; rw [targetRho_def, hv0, hdot_v]; ring
  have hd1_le : vecNorm (acptfmPredRhs x s v) ≤ ptfm2C1 r * v0 := by
    rw [ptfm2C1_def]; exact (acptfmPredRhs_half_vecNorm_sq_le_const hfeas.residualVec_pos hr0 hr1
      hδ).2
  have hd2_le : vecNorm (ptfm2SecondRhs v dx1 ds1) ≤ τ * v0 * (1 + ptfm2C2 κ π r * v0_0) := by
    have hd2_le0 := ptfm2SecondRhs_vecNorm_le hopt hfeas hutd1 hloc hr0 hr1 hδ
    have hvv_le : v ⬝ᵥ v ≤ τ * v0 := by rw [hdot_v, hv0]; nlinarith [hw0.le, sq_nonneg τ]
    have hv0_sq_le : ptfm2C2 κ π r * v0 ^ 2 ≤ ptfm2C2 κ π r * (τ * v0 * v0_0) :=
      mul_le_mul_of_nonneg_left (by rw [hv0]; nlinarith [sq_nonneg v0_0, hτ0.le])
        (by rw [ptfm2C2_def]; positivity)
    dsimp only [κ, π] at hv0_sq_le ⊢; linarith
  have hc2_v0_le : ptfm2C2 κ π r * v0_0 ≤ ptfm2C1 r ^ 2 / Real.sqrt 2 := by
    have hkv : κ * v0_0 / π ≤ 1 / 4 := (div_le_iff₀ hπ_pos).mpr (by dsimp only [κ, π]; linarith)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : 2 * Real.sqrt 2 * (κ * v0_0 / π) ≤ 1 / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_left hkv (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)).trans_eq (by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith)
    calc ptfm2C2 κ π r * v0_0
        = (2 * Real.sqrt 2 * (κ * v0_0 / π)) * ptfm2C1 r ^ 2 := by rw [ptfm2C2_def]; ring
      _ ≤ (1 / Real.sqrt 2) * ptfm2C1 r ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ptfm2C1 r ^ 2 / Real.sqrt 2 := by ring
  have hbrac_le : 2 * vecNorm (ptfm2SecondRhs v dx1 ds1) * vecNorm (acptfmPredRhs x s v) +
      vecNorm (ptfm2SecondRhs v dx1 ds1) ^ 2 ≤ τ * v0 ^ 2 * ptfm2C3 r := by
    have hv0_0_pos := pos_of_isParabolicTarget hw0
    let B : ℝ := 1 + ptfm2C2 κ π r * v0_0; let M : ℝ := 1 + ptfm2C1 r ^ 2 / Real.sqrt 2
    have hB_nn : 0 ≤ B := by dsimp only [B]; rw [ptfm2C2_def]; positivity
    have hB_le : B ≤ M := by dsimp only [B, M]; linarith
    have hc1_nn : 0 ≤ ptfm2C1 r := Real.sqrt_nonneg _
    have ht1 : 2 * vecNorm (ptfm2SecondRhs v dx1 ds1) * vecNorm (acptfmPredRhs x s v) ≤
        2 * (τ * v0 * B) * (ptfm2C1 r * v0) := by
      linarith [mul_le_mul hd2_le hd1_le (vecNorm_nonneg _) (by positivity)]
    have ht2 := pow_le_pow_left₀ (vecNorm_nonneg _) hd2_le 2
    have hpoly : 2 * ptfm2C1 r * B + τ * B ^ 2 ≤ ptfm2C3 r := by
      have hB2 := (mul_le_of_le_one_left (sq_nonneg B) hτ1).trans (pow_le_pow_left₀ hB_nn hB_le 2)
      have h2c := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 2 * ptfm2C1 r)
      rw [ptfm2C3_def]; dsimp only [M] at hB2 h2c
      linarith [show 2 * ptfm2C1 r * (1 + ptfm2C1 r ^ 2 / Real.sqrt 2) +
          (1 + ptfm2C1 r ^ 2 / Real.sqrt 2) ^ 2 = (1 + ptfm2C1 r ^ 2 / Real.sqrt 2) *
          (1 + 2 * ptfm2C1 r + ptfm2C1 r ^ 2 / Real.sqrt 2) by ring]
    exact ((add_le_add ht1 ht2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hpoly (by positivity))
  have hg12 := (ptfm2_g1_add_g2_le hopt hfeas.isStrictPrimalDualFeasible hutd1 hutd2 hloc).trans
    (mul_le_mul_of_nonneg_left hbrac_le
      (mul_nonneg (div_nonneg (by norm_num) (by positivity)) (by positivity)))
  have h1α := (ptfm2_one_sub_alpha_le hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hpsi).trans
    (mul_le_mul_of_nonneg_left hg12
      (div_nonneg (by norm_num) (mul_pos (targetRho_pos hfeas.isParabolicTarget) hr0).le))
  refine (mul_le_mul_of_nonneg_right h1α hv0_pos.le).trans_eq ?_
  have hN1_ne : N + 1 ≠ 0 := by positivity
  rw [hρ_eq]; dsimp only [N, κ, π]; field_simp [hτ0.ne', hsub_pos.ne', hN1_ne, hr0.ne', hπ_pos.ne']

/-- First local cubic convergence inequality of `\label{eq-Rate3}` whenever `v0 < v0_0`. -/
theorem ptfm2_local_cubic_decay (hlt : v0 < v0_0) :
    (1 - α) * v0 ≤
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 + basisKappaOp A ^ 2) * ptfm2C3 r /
        (piStar xStar sStar * r * (v0_0 - v0)) * v0 ^ 3 := by
  have hc3_pos := ptfm2C3_pos r
  have hden_le : v0_0 - v0 ≤ v0_0 - τ * (v_0 ⬝ᵥ v_0) := by rw [hv0]; nlinarith [hw0.le, hτ0.le]
  have hdiv := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 + basisKappaOp A ^ 2) *
      ptfm2C3 r)
    (mul_pos (mul_pos hopt.piStar_pos hr0) (sub_pos.mpr hlt))
    (mul_le_mul_of_nonneg_left hden_le (mul_pos hopt.piStar_pos hr0).le)
  exact (ptfm2_local_cubic_decay_of_tau hopt hw0 hfeas hutd1 hutd2 hnbhd hv0 hv hτ0 hτ1 hδ
    hr0 hr1 hα hfeas' hpsi).trans (mul_le_mul_of_nonneg_right hdiv
      (pow_nonneg (pos_of_isParabolicTarget hfeas.isParabolicTarget).le 3))

/-- Sharp repaired second local cubic convergence inequality of `\label{eq-Rate3}` retaining `r`
in the denominator when `0 < basisKappaOp A` and `v0 < v0_0`. -/
theorem ptfm2_local_cubic_decay_kappa (hκ_pos : 0 < basisKappaOp A) (hlt : v0 < v0_0) :
    (1 - α) * v0 ≤
      ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 / basisKappaOp A + basisKappaOp A) *
        (5 * ptfm2C3 r * v0 ^ 3 / (4 * r * v0_0 * (v0_0 - v0))) := by
  have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hv0_0_pos := pos_of_isParabolicTarget hw0; have hsub_pos := sub_pos.mpr hlt
  have hc3_pos := ptfm2C3_pos r
  have hdiv := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 + basisKappaOp A ^ 2) *
      ptfm2C3 r) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnbhd hr0.le) hsub_pos.le)
  refine (ptfm2_local_cubic_decay hopt hw0 hfeas hutd1 hutd2 hnbhd hv0 hv hτ0 hτ1 hδ hr0 hr1 hα
    hfeas' hpsi hlt).trans ((mul_le_mul_of_nonneg_right hdiv
      (pow_nonneg hv0_pos.le 3)).trans_eq ?_)
  field_simp [hκ_pos.ne', hr0.ne', hv0_0_pos.ne', hsub_pos.ne']
end LocalCubic
end LocalPartition

section Rate3Counterexample
/-- Counterexample refuting the `r`-omitted second inequality of `\label{eq-Rate3}` on a
non-degenerate `Fin 1 ⊕ Fin 1` LP where `basisKappaInf A = basisKappaOp A = 1`: all standing and
local hypotheses hold jointly, yet `(1 - α) * v0` strictly exceeds the `r`-omitted bound. -/
theorem eq_rate3_second_bound_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (b : Fin 1 → ℝ)
      (c xStar sStar x0 s0 x s dx1 ds1 dx2 ds2 v : Fin 1 ⊕ Fin 1 → ℝ)
      (yStar y0 y dy1 dy2 : Fin 1 → ℝ) (v0 τ r α : ℝ),
      IsNonDegenerateOpt A b c xStar sStar yStar ∧
      basisKappaInf A = 1 ∧ basisKappaOp A = 1 ∧
      IsStrictPrimalDualFeasible A b c x0 s0 y0 ∧
      IsParabolicTarget (initV0 x0 s0) (initV x0 s0) ∧
      4 * basisKappaOp A * initV0 x0 s0 ≤ piStar xStar sStar ∧
      0 < τ ∧ τ < 1 ∧ v0 = τ * initV0 x0 s0 ∧ v0 < initV0 x0 s0 ∧ v = τ • initV x0 s0 ∧
      IsFeasibleTargetPair A b c x s y v0 v ∧
      0 < r ∧ r < 1 ∧ proxDelta x s v0 v ≤ r / (2 + r) ∧
      IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1 ∧
      IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2 ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
        (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v) ∧
      funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
        ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r ∧
      ((Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) + 1) * (1 / basisKappaOp A + basisKappaOp A) *
        (5 * ptfm2C3 r * v0 ^ 3 / (4 * initV0 x0 s0 * (initV0 x0 s0 - v0))) < (1 - α) * v0 := by
  let A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let xStar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let sStar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let yStar : Fin 1 → ℝ := fun _ ↦ 0
  let x0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 19 / 20) (fun _ ↦ 1 / 20)
  let s0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 18) (fun _ ↦ 19 / 18)
  let y0 : Fin 1 → ℝ := fun _ ↦ -(1 / 18 : ℝ)
  let x : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1999 / 2000) (fun _ ↦ 1 / 2000)
  let s : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 1998) (fun _ ↦ 1999 / 1998)
  let y : Fin 1 → ℝ := fun _ ↦ -(1 / 1998 : ℝ)
  let ρ : ℝ := 1999 / 3996000; let v0 : ℝ := 3 * ρ; let τ : ℝ := v0 / (19 / 120)
  let D : ℝ := 1999 / 1998 - 1 / 2000
  let p1 : ℝ := -((1999 / 2000 - 1 / 2000) * ρ) / D; let q1 : ℝ := -2 * ρ - p1
  let dx1 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ -p1) (fun _ ↦ p1)
  let ds1 : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ q1; let dy1 : Fin 1 → ℝ := fun _ ↦ -q1
  let p2 : ℝ := -(p1 * q1) / D; let q2 : ℝ := -p2
  let dx2 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ -p2) (fun _ ↦ p2)
  let ds2 : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ q2; let dy2 : Fin 1 → ℝ := fun _ ↦ -q2
  have hAB : basisMatrix A = 1 := by ext i j; fin_cases i; fin_cases j; simp [basisMatrix_apply, A]
  have hBR : basisRatio A = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    rw [basisRatio_def, hAB, inv_one, one_mul]; ext i j; simp [nonBasisMatrix_apply, A]
  have hκ_inf : basisKappaInf A = 1 := le_antisymm
    (by rw [basisKappaInf_def, hBR, matInfNorm_le_iff]; exact ⟨by norm_num, fun _ _ ↦ by norm_num⟩)
    (by simpa [basisKappaInf_def, hBR] using
      abs_apply_le_matInfNorm (Matrix.of (fun (_ _ : Fin 1) ↦ (1 : ℝ))) 0 0)
  have hκ_op : basisKappaOp A = 1 := le_antisymm
    (by rw [basisKappaOp_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
        rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [hBR, Matrix.mulVec, dotProduct])
    (hκ_inf ▸ basisKappaInf_le_basisKappaOp A)
  have hπ : piStar xStar sStar = 1 := by
    have hxm : xStarMin xStar = 1 := le_antisymm (by simpa [xStar] using xStarMin_le xStar 0)
      (le_xStarMin_iff.mpr fun _ ↦ by simp [xStar])
    have hsm : sStarMin sStar = 1 := le_antisymm (by simpa [sStar] using sStarMin_le sStar 0)
      (le_sStarMin_iff.mpr fun _ ↦ by simp [sStar])
    rw [piStar_def, hxm, hsm, mul_one]
  have hopt : IsNonDegenerateOpt A b c xStar sStar yStar := by
    refine ⟨hAB ▸ isUnit_one, ?_, fun _ ↦ by simp [xStar], fun _ ↦ by simp [xStar], ?_,
      fun _ ↦ by simp [sStar], fun _ ↦ by simp [sStar]⟩
    · ext i; fin_cases i; simp [A, b, xStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext (i | j) <;> [fin_cases i; fin_cases j] <;>
        simp [A, c, sStar, yStar, Matrix.mulVec, dotProduct]
  have hfeas0 : IsStrictPrimalDualFeasible A b c x0 s0 y0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i
      simp [A, b, x0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; norm_num
    · rintro (i | j) <;> simp [x0]
    · ext (i | j)
      · fin_cases i; simp [A, c, s0, y0, Matrix.mulVec, dotProduct]
      · fin_cases j; simp [A, c, s0, y0, Matrix.mulVec, dotProduct]; norm_num
    · rintro (i | j) <;> simp [s0]
  have hσ0 : initSigma x0 s0 = 19 / 360 := le_antisymm
    ((initSigma_le x0 s0 (Sum.inl 0)).trans_eq (by simp [x0, s0]; norm_num))
    ((Finset.le_inf'_iff Finset.univ_nonempty (fun j ↦ x0 j * s0 j)).mpr fun j _ ↦ by
      rcases j with i | j <;> simp [x0, s0] <;> norm_num)
  have hv0_0 : initV0 x0 s0 = 19 / 120 := by
    rw [initV0_def, hσ0]; simp [s0, x0, dotProduct, Fintype.sum_sum_type]; norm_num
  have hv_0 : initV x0 s0 = 0 := by
    ext (i | j) <;> { rw [initV_apply, hσ0]; simp [x0, s0]; norm_num }
  have hsx : IsStrictPrimalDualFeasible A b c x s y := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i; simp [A, b, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; norm_num
    · rintro (i | j) <;> simp [x]
    · ext (i | j)
      · fin_cases i; simp [A, c, s, y, Matrix.mulVec, dotProduct]
      · fin_cases j; simp [A, c, s, y, Matrix.mulVec, dotProduct]; norm_num
    · rintro (i | j) <;> simp [s]
  have hρ_val : targetRho v0 (0 : Fin 1 ⊕ Fin 1 → ℝ) = ρ := by
    rw [targetRho_def]; simp [v0, ρ, Fintype.card_sum]; norm_num
  have hres0 : ∀ i : Option (Fin 1 ⊕ Fin 1), residualVec x s v0 0 i = ρ := fun i ↦ by
    cases i with
    | none => rw [residualVec_none]; simp [v0, ρ, s, x, dotProduct, Fintype.sum_sum_type]; norm_num
    | some j => rcases j with i | j <;> { rw [residualVec_some]; simp [x, s, ρ]; norm_num }
  have hfeas : IsFeasibleTargetPair A b c x s y v0 0 := by
    refine ⟨hsx, ?_, fun j ↦ ?_, ?_⟩
    · rw [isParabolicTarget_iff]; simp [v0, ρ]
    · rcases j with i | j <;> simp [x, s]
    · simp [v0, ρ, s, x, dotProduct, Fintype.sum_sum_type]; norm_num
  have hδ0 : proxDelta x s v0 0 = 0 := by
    rw [proxDelta_def, chiOne_def]; simp [hres0, hρ_val]
  have hψ0 : funcProxPsi x s v0 0 = 0 :=
    (funcProxPsi_eq_zero_iff (fun i ↦ by rw [hres0 i]; positivity)).mpr fun i ↦ by
      rw [hres0 i, hρ_val]
  have hutd1 : IsUTD A x s (acptfmPredRhs x s 0) dx1 ds1 dy1 := by
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · rcases j with i | j
      · rw [acptfmPredRhs_apply]; simp [x, s, dx1, ds1, p1, q1, ρ, D]; norm_num
      · rw [acptfmPredRhs_apply]; simp [x, s, dx1, ds1, p1, q1, ρ, D]; norm_num
    · ext i; fin_cases i; simp [A, dx1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [A, ds1, dy1, Matrix.mulVec, dotProduct]
  have hutd2 : IsUTD A x s (ptfm2SecondRhs 0 dx1 ds1) dx2 ds2 dy2 := by
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · rcases j with i | j
      · rw [ptfm2SecondRhs_apply]; simp [x, s, dx1, ds1, dx2, ds2, p1, q1, p2, q2, ρ, D]; norm_num
      · rw [ptfm2SecondRhs_apply]; simp [x, s, dx1, ds1, dx2, ds2, p1, q1, p2, q2, ρ, D]; norm_num
    · ext i; fin_cases i; simp [A, dx2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [A, ds2, dy2, Matrix.mulVec, dotProduct]
  let xC : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦ x + t • dx1 + t ^ 2 • dx2
  let sC : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦ s + t • ds1 + t ^ 2 • ds2
  let yC : ℝ → Fin 1 → ℝ := fun t ↦ y + t • dy1 + t ^ 2 • dy2
  have hρ_t : ∀ t : ℝ, targetRho ((1 - t) * v0) ((1 - t) • (0 : Fin 1 ⊕ Fin 1 → ℝ)) =
      (1 - t) * ρ := fun t ↦ by rw [targetRho_greedy_eq, hρ_val]; simp
  have hfeas_t : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), IsFeasibleTargetPair A b c (xC t) (sC t) (yC t)
      ((1 - t) * v0) ((1 - t) • (0 : Fin 1 ⊕ Fin 1 → ℝ)) := by
    intro t ⟨ht0, ht1⟩
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 / 4 := ⟨sq_nonneg t, by nlinarith⟩
    have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 / 8 := ⟨pow_nonneg ht0 3, by nlinarith⟩
    have ht4 : 0 ≤ t ^ 4 ∧ t ^ 4 ≤ 1 / 16 := ⟨pow_nonneg ht0 4, by nlinarith⟩
    obtain ⟨hpr, hdu⟩ := utd2_affine_eq hsx hutd1 hutd2 t
    have hx_pos : ∀ j, 0 < xC t j := fun j ↦ by
      rcases j with i | j <;> (simp only [xC, x, dx1, dx2, p1, q1, p2, ρ, D, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]; nlinarith)
    have hs_pos : ∀ j, 0 < sC t j := fun j ↦ by
      rcases j with i | j <;> (simp only [sC, s, ds1, ds2, p1, q1, p2, q2, ρ, D, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]; nlinarith)
    have hr_pos : ∀ i : Option (Fin 1 ⊕ Fin 1),
        0 < residualVec (xC t) (sC t) ((1 - t) * v0) ((1 - t) • 0) i := fun i ↦ by
      rw [ptfm2_residualVec_eq hutd1 hutd2 t i, hρ_t, ptfm2Perturb_apply, hres0 i, hρ_val, sub_self,
        mul_zero, zero_add]
      cases i with
      | none => simp only [ptfm2G1_none, ptfm2G2_none, ρ]; nlinarith
      | some j => rcases j with i | j <;> (simp only [ptfm2G1_some, ptfm2G2_some, dx1, ds1, dx2,
          ds2, p1, q1, p2, q2, ρ, D, Sum.elim_inl, Sum.elim_inr]; nlinarith)
    refine ⟨⟨⟨hpr, hx_pos⟩, hdu, hs_pos⟩, ?_, fun j ↦ ?_, ?_⟩
    · rw [isParabolicTarget_iff]; simp only [smul_zero, dotProduct_zero, v0, ρ]; nlinarith
    · have h := hr_pos (some j); simp only [residualVec_some, smul_zero, Pi.zero_apply] at h ⊢
      linarith
    · have h := hr_pos none; rw [residualVec_none] at h; linarith
  let ψ : ℝ → ℝ := fun t ↦
    funcProxPsi (xC t) (sC t) ((1 - t) * v0) ((1 - t) • (0 : Fin 1 ⊕ Fin 1 → ℝ))
  have hψ_zero : ψ 0 = 0 := by simpa [ψ, xC, sC] using hψ0
  have hψ_half_pos : 0 < ψ (1 / 2) := by
    have hf12 := hfeas_t (1 / 2) ⟨by norm_num, le_rfl⟩
    refine lt_of_le_of_ne (funcProxPsi_nonneg hf12.residualVec_pos) fun h0 ↦ ?_
    have heq := (funcProxPsi_eq_zero_iff hf12.residualVec_pos).mp h0.symm (some (Sum.inl 0))
    rw [ptfm2_residualVec_eq hutd1 hutd2 (1 / 2) (some (Sum.inl 0))] at heq
    have hp0 : ptfm2Perturb x s v0 0 dx1 ds1 dx2 ds2 (1 / 2) (some (Sum.inl 0)) = 0 := by linarith
    revert hp0
    simp only [ptfm2Perturb_apply, hres0, hρ_val, sub_self, mul_zero, zero_add, ptfm2G1_some,
      ptfm2G2_some, dx1, ds1, dx2, ds2, p1, q1, p2, q2, ρ, D, Sum.elim_inl]
    norm_num
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (Conic.hasDerivAt_nesterovOmegaStar zero_lt_one).continuousAt (ψ (1 / 2)) hψ_half_pos
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hω_pos : 0 < Conic.nesterovOmegaStar r := Conic.nesterovOmegaStar_pos hr0 hr1
  have hω_lt : Conic.nesterovOmegaStar r < ψ (1 / 2) := by
    have hd := hδ_ball (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [Real.dist_eq, Conic.nesterovOmegaStar_zero, sub_zero, abs_of_pos hω_pos] at hd; exact hd
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 (1 / 2)) := by
    let g : ℝ → ℝ := fun t ↦ -∑ i : Option (Fin 1 ⊕ Fin 1), Real.log (1 +
      ptfm2Perturb x s v0 0 dx1 ds1 dx2 ds2 t i / ((1 - t) * ρ))
    have hci : ∀ i : Option (Fin 1 ⊕ Fin 1), ContinuousOn (fun t ↦ Real.log (1 +
        ptfm2Perturb x s v0 0 dx1 ds1 dx2 ds2 t i / ((1 - t) * ρ))) (Set.Icc 0 (1 / 2)) :=
      fun i ↦ (continuousOn_const.add (ContinuousOn.div
        (by simp only [ptfm2Perturb_apply]; fun_prop) (by fun_prop)
        fun t ht ↦ by dsimp only [ρ]; nlinarith [ht.2])).log fun t ht ↦ by
        have hpos := (hfeas_t t ht).residualVec_pos i
        have hρt_pos : 0 < (1 - t) * ρ := by dsimp only [ρ]; nlinarith [ht.2]
        rw [ptfm2_residualVec_eq hutd1 hutd2 t i, hρ_t] at hpos
        change 1 + ptfm2Perturb x s v0 0 dx1 ds1 dx2 ds2 t i / ((1 - t) * ρ) ≠ 0
        rw [one_add_div hρt_pos.ne']
        exact (div_pos (by linarith) hρt_pos).ne'
    refine ContinuousOn.congr (f := g) ?_ fun t ht ↦ ?_
    · simp only [g, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one]
      exact ((hci _).add ((hci _).add (hci _))).neg
    · dsimp only [ψ, g]; rw [ptfm2_funcProxPsi_eq hutd1 hutd2 (hfeas_t t ht), hρ_t]
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hψ_cont
    ⟨by rw [hψ_zero]; exact hω_pos.le, hω_lt.le⟩
  have hα_pos : 0 < α := lt_of_le_of_ne hα_Icc.1 fun h0 ↦ by linarith [h0 ▸ hα_eq, hψ_zero]
  have hα_lt_half : α < 1 / 2 := lt_of_le_of_ne hα_Icc.2 fun h12 ↦ by linarith [h12 ▸ hα_eq]
  have hc3_lt : ptfm2C3 r < 180 := by
    have hc1_sq : ptfm2C1 r ^ 2 = 11 + r ^ 2 / 8 := by
      rw [ptfm2C1_def, Real.sq_sqrt (by positivity)]
    have hc1_lt : ptfm2C1 r < 4 := by
      rw [ptfm2C1_def]; refine (Real.sqrt_lt' (by norm_num)).mpr ?_; nlinarith [hr0, hr1]
    have hsqrt2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]; exact Real.sqrt_lt_sqrt (by norm_num)
        (by norm_num)
    have hdiv_lt : ptfm2C1 r ^ 2 / Real.sqrt 2 < 9 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
    have hc1_nn : 0 ≤ ptfm2C1 r := Real.sqrt_nonneg _
    have hdiv_nn : 0 ≤ ptfm2C1 r ^ 2 / Real.sqrt 2 := by positivity
    rw [ptfm2C3_def]; nlinarith
  refine ⟨A, b, c, xStar, sStar, x0, s0, x, s, dx1, ds1, dx2, ds2, 0, yStar, y0, y, dy1, dy2, v0,
    τ, r, α, hopt, hκ_inf, hκ_op, hfeas0, (isFeasibleTargetPair_init hfeas0).isParabolicTarget,
    by rw [hκ_op, hv0_0, hπ]; norm_num, by dsimp [τ, v0, ρ]; norm_num,
    by dsimp [τ, v0, ρ]; norm_num, by rw [hv0_0]; dsimp [τ]; ring,
    by rw [hv0_0]; dsimp [v0, ρ]; norm_num, by rw [hv_0, smul_zero], hfeas, hr0, hr1,
    by rw [hδ0]; positivity, hutd1, hutd2, ⟨hα_pos, by linarith⟩,
    by simpa [xC, sC, yC] using hfeas_t α hα_Icc, by simpa [ψ, xC, sC] using hα_eq, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, hκ_op, hv0_0]
  have hrhs_lt : ((↑(1 + 1) : ℝ) + 1) * (1 / 1 + 1) *
      (5 * ptfm2C3 r * v0 ^ 3 / (4 * (19 / 120) * (19 / 120 - v0))) < (1 / 2 : ℝ) * v0 := by
    have h1 := mul_lt_mul_of_pos_right hc3_lt
      (by dsimp [v0, ρ]; norm_num : (0 : ℝ) <
        ((↑(1 + 1) : ℝ) + 1) * (1 / 1 + 1) * (5 * v0 ^ 3 / (4 * (19 / 120) * (19 / 120 - v0))))
    refine (le_of_eq (by ring)).trans_lt (h1.trans ?_)
    dsimp only [v0, ρ]; norm_num
  have hv0_pos : 0 < v0 := by dsimp [v0, ρ]; norm_num
  linarith [show (1 / 2 : ℝ) * v0 < (1 - α) * v0 by nlinarith]
end Rate3Counterexample
end PTFM2Local

end Papers.arxiv_2412_14934
