module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Basic
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasi-Linear Polynomial Generalized Nash Equilibrium Problems and KKT Theory

This module formalizes the core game-theoretic and optimization carriers for generalized Nash
equilibrium problems (GNEPs) with polynomial objectives and quasi-linear constraints from
`arXiv:2405.03926`, together with constraint-qualification-free linear KKT necessity (via the
homogeneous Farkas lemma) and convex KKT sufficiency, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03926.StrategyIdx`, `Papers.arxiv_2405_03926.OtherStrategyIdx`,
  `Papers.arxiv_2405_03926.StrategyProfile`: joint and rival player-variable index types and
  tuples of player strategies `x = (x_1, ..., x_N)`.
- `Papers.arxiv_2405_03926.flatStrategy`, `Papers.arxiv_2405_03926.unflatStrategy`,
  `Papers.arxiv_2405_03926.flatStrategyEquiv`, `Papers.arxiv_2405_03926.otherStrategy`,
  `Papers.arxiv_2405_03926.liftOtherPoly`: linear flattening equivalence and rival-strategy
  polynomial embedding.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP`: polynomial GNEPs with own-strategy linear
  inequality constraints `A_i x_i - b_i(x_{-i}) ≥ 0`.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP.playerFeasibleSet`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.feasibleSet`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.playerMinimizerSet`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsGNE`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.gneSet`: feasible sets, Nash equilibrium problems,
  convex GNEPs, player minimizers, generalized Nash equilibria, and gap verification criteria.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP.partialGrad`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsPlayerKKTWith`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsPlayerKKT`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.kktSet`: own-strategy polynomial gradients and
  Karush-Kuhn-Tucker (KKT) conditions.
- `Papers.arxiv_2405_03926.hasDerivAt_evalObj_line`,
  `Papers.arxiv_2405_03926.isPlayerKKT_of_mem_playerMinimizerSet`,
  `Papers.arxiv_2405_03926.isGNE_imp_mem_kktSet`,
  `Papers.arxiv_2405_03926.mem_playerMinimizerSet_of_isPlayerKKT_of_convexOn`,
  `Papers.arxiv_2405_03926.gneSet_eq_kktSet_of_isConvexGNEP`: directional-derivative bridge,
  Farkas KKT necessity without LICQ, and convex KKT sufficiency.

## Source correspondence

- `main.tex`, Section 1 (`eq:GNEP`, `set:S`, `eq:gij`, `eq:Ai`,
  `eq:setXi`, `eq:X`, `eq:KKT1`, lines 238-378).
- `main.tex`, Section 3 (`GNEP:Axi>=bi`, `eq:KKT:sp`, `eq:mcK`,
  lines 602-643).
- `main.tex`, Section 4 (`eq:verifyGNE`, lines 975-1032, 1178).

## Formalization Notes

None in this module (in `(4.2)` / `eq:verifyGNE` at lines 1019 and 1030, the prose writes `i ∈ [m]`
as a typographical slip for the player index `i ∈ [N]`, as stated explicitly at line 1029).
-/

public section

namespace Papers.arxiv_2405_03926

open Matrix Topology

/-! ### Strategy indexing, flattening, and rival-strategy polynomials -/

/-- Joint scalar variable index `(i, j)` for player `i : Fin N` and coordinate `j : Fin (n i)`. -/
abbrev StrategyIdx (N : ℕ) (n : Fin N → ℕ) : Type :=
  Σ i : Fin N, Fin (n i)

/-- Scalar variable index `(k, j)` ranging over rival players `k ≠ i` and coordinates
`j : Fin (n k)`. -/
abbrev OtherStrategyIdx (N : ℕ) (n : Fin N → ℕ) (i : Fin N) : Type :=
  Σ k : {k : Fin N // k ≠ i}, Fin (n k.1)

/-- Joint strategy tuple `x = (x_1, ..., x_N)` assigning each player `i : Fin N` a vector
`x i : Fin (n i) → ℝ`. -/
abbrev StrategyProfile (N : ℕ) (n : Fin N → ℕ) : Type :=
  ∀ i : Fin N, Fin (n i) → ℝ

/-- Flattens a joint strategy profile `x` into a vector indexed by `StrategyIdx N n`. -/
def flatStrategy {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) : StrategyIdx N n → ℝ :=
  fun ⟨i, j⟩ ↦ x i j

theorem flatStrategy_def {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    flatStrategy x = fun ⟨i, j⟩ ↦ x i j := by
  rfl

@[simp]
theorem flatStrategy_apply {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n)
    (idx : StrategyIdx N n) :
    flatStrategy x idx = x idx.1 idx.2 := by
  rfl

/-- Unflattens a vector indexed by `StrategyIdx N n` back into a `StrategyProfile N n`. -/
def unflatStrategy {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) : StrategyProfile N n :=
  fun i j ↦ z ⟨i, j⟩

theorem unflatStrategy_def {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    unflatStrategy z = fun i j ↦ z ⟨i, j⟩ := by
  rfl

@[simp]
theorem unflatStrategy_apply {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ)
    (i : Fin N) (j : Fin (n i)) :
    unflatStrategy z i j = z ⟨i, j⟩ := by
  rfl

@[simp]
theorem unflatStrategy_flatStrategy {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    unflatStrategy (flatStrategy x) = x := by
  rfl

@[simp]
theorem flatStrategy_unflatStrategy {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    flatStrategy (unflatStrategy z) = z := by
  ext ⟨i, j⟩
  rfl

/-- Linear equivalence between structured strategy profiles `StrategyProfile N n` and flat vectors
`StrategyIdx N n → ℝ`. -/
def flatStrategyEquiv (N : ℕ) (n : Fin N → ℕ) :
    StrategyProfile N n ≃ₗ[ℝ] (StrategyIdx N n → ℝ) where
  toFun := flatStrategy
  invFun := unflatStrategy
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl
  left_inv := unflatStrategy_flatStrategy
  right_inv := flatStrategy_unflatStrategy

@[simp]
theorem flatStrategyEquiv_apply {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    flatStrategyEquiv N n x = flatStrategy x := by
  rfl

@[simp]
theorem flatStrategyEquiv_symm_apply {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    (flatStrategyEquiv N n).symm z = unflatStrategy z := by
  rfl

/-- Extracts the rival strategy subvector `x_{-i}` for player `i` from a joint strategy profile
`x`. -/
def otherStrategy {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) (i : Fin N) :
    OtherStrategyIdx N n i → ℝ :=
  fun ⟨k, j⟩ ↦ x k.1 j

theorem otherStrategy_def {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) (i : Fin N) :
    otherStrategy x i = fun ⟨k, j⟩ ↦ x k.1 j := by
  rfl

@[simp]
theorem otherStrategy_apply {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) (i : Fin N)
    (idx : OtherStrategyIdx N n i) :
    otherStrategy x i idx = x idx.1.1 idx.2 := by
  rfl

/-- Updating player `i`'s own strategy leaves the rival strategy profile `x_{-i}` unchanged. -/
@[simp]
theorem otherStrategy_update_self {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n)
    (i : Fin N) (xi : Fin (n i) → ℝ) :
    otherStrategy (Function.update x i xi) i = otherStrategy x i := by
  ext ⟨⟨k, hk⟩, j⟩
  simp [hk]

/-- Two joint profiles have identical rival strategies `x_{-i} = y_{-i}` if and only if they agree
on every player `k ≠ i`. -/
theorem otherStrategy_eq_iff {N : ℕ} {n : Fin N → ℕ} {x y : StrategyProfile N n} {i : Fin N} :
    otherStrategy x i = otherStrategy y i ↔ ∀ k : Fin N, k ≠ i → x k = y k := by
  constructor
  · intro h k hk
    ext j
    exact congr_fun h ⟨⟨k, hk⟩, j⟩
  · intro h
    ext ⟨⟨k, hk⟩, j⟩
    exact congr_fun (h k hk) j

/-- Canonical `ℝ`-algebra homomorphism embedding a polynomial in rival variables `x_{-i}` into the
full polynomial ring in `x`. -/
noncomputable def liftOtherPoly {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    MvPolynomial (OtherStrategyIdx N n i) ℝ →ₐ[ℝ] MvPolynomial (StrategyIdx N n) ℝ :=
  MvPolynomial.rename (fun ⟨k, j⟩ ↦ ⟨k.1, j⟩)

theorem liftOtherPoly_def {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    liftOtherPoly (n := n) i = MvPolynomial.rename (fun ⟨k, j⟩ ↦ ⟨k.1, j⟩) := by
  rfl

@[simp]
theorem liftOtherPoly_X {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (idx : OtherStrategyIdx N n i) :
    liftOtherPoly i (MvPolynomial.X idx) = MvPolynomial.X ⟨idx.1.1, idx.2⟩ := by
  simp [liftOtherPoly_def]

/-- Evaluating a lifted rival-strategy polynomial at `flatStrategy x` agrees with evaluating the
original polynomial at `otherStrategy x i`. -/
@[simp]
theorem eval_liftOtherPoly {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) (i : Fin N)
    (p : MvPolynomial (OtherStrategyIdx N n i) ℝ) :
    MvPolynomial.eval (flatStrategy x) (liftOtherPoly i p) =
      MvPolynomial.eval (otherStrategy x i) p := by
  rw [liftOtherPoly_def, MvPolynomial.eval_rename]
  rfl

/-- Every polynomial in the rival variables `x_{-i}` has zero partial derivative with respect to
any own-strategy variable `x_{i, j}` of player `i`. -/
@[simp]
theorem pderiv_liftOtherPoly_self {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (j : Fin (n i))
    (p : MvPolynomial (OtherStrategyIdx N n i) ℝ) :
    MvPolynomial.pderiv (⟨i, j⟩ : StrategyIdx N n) (liftOtherPoly i p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [liftOtherPoly_def, MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add q r hq hr =>
    simp [map_add, hq, hr]
  | mul_X q idx hq =>
    rw [map_mul, Derivation.leibniz, hq, liftOtherPoly_X]
    have hne : (⟨idx.1.1, idx.2⟩ : StrategyIdx N n) ≠ ⟨i, j⟩ := by
      intro h
      exact idx.1.2 (congr_arg Sigma.fst h)
    simp [MvPolynomial.pderiv_X_of_ne hne]

/-! ### Quasi-linear polynomial GNEP structure and constraint evaluation -/

/-- A generalized Nash equilibrium problem with `N` players, strategy dimensions `n : Fin N → ℕ`,
constraint counts `m : Fin N → ℕ`, polynomial objectives `f_i(x)`, and quasi-linear inequality
constraints `A_i x_i - b_i(x_{-i}) ≥ 0` that are linear in player `i`'s own strategy `x_i` and
polynomial in the rival strategies `x_{-i}`. -/
@[ext]
structure QuasiLinearGNEP (N : ℕ) (n m : Fin N → ℕ) where
  /-- Polynomial objective `f_i(x)` of player `i`. -/
  obj : Fin N → MvPolynomial (StrategyIdx N n) ℝ
  /-- Own-strategy constraint coefficient matrix `A_i ∈ ℝ^{m_i × n_i}` of player `i`. -/
  matA : ∀ i : Fin N, Matrix (Fin (m i)) (Fin (n i)) ℝ
  /-- Tuple of rival-strategy right-hand side polynomials `b_i(x_{-i})` for player `i`. -/
  rhsB : ∀ i : Fin N, Fin (m i) → MvPolynomial (OtherStrategyIdx N n i) ℝ

/-- Evaluates player `i`'s polynomial objective `f_i(x)` at a joint strategy profile `x`. -/
def QuasiLinearGNEP.evalObj {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : ℝ :=
  MvPolynomial.eval (flatStrategy x) (G.obj i)

theorem evalObj_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.evalObj i x = MvPolynomial.eval (flatStrategy x) (G.obj i) := by
  rfl

/-- Evaluates player `i`'s right-hand side polynomial vector `b_i(x_{-i})` at a joint strategy
profile `x`. -/
def QuasiLinearGNEP.evalRhsB {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : Fin (m i) → ℝ :=
  fun j ↦ MvPolynomial.eval (otherStrategy x i) (G.rhsB i j)

theorem evalRhsB_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.evalRhsB i x = fun j ↦ MvPolynomial.eval (otherStrategy x i) (G.rhsB i j) := by
  rfl

@[simp]
theorem evalRhsB_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (j : Fin (m i)) :
    G.evalRhsB i x j = MvPolynomial.eval (otherStrategy x i) (G.rhsB i j) := by
  rfl

/-- Updating player `i`'s own strategy `x_i` does not change `b_i(x_{-i})`. -/
@[simp]
theorem evalRhsB_update_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    G.evalRhsB i (Function.update x i xi) = G.evalRhsB i x := by
  ext j
  simp

/-- Evaluates `b_i(x_{-i})` identically on any two profiles sharing the same rival strategies. -/
theorem evalRhsB_eq_of_otherStrategy_eq {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    {i : Fin N} {x y : StrategyProfile N n} (h : otherStrategy x i = otherStrategy y i) :
    G.evalRhsB i x = G.evalRhsB i y := by
  ext j
  simp [h]

/-- Constraint vector `g_i(x) = A_i x_i - b_i(x_{-i})` of player `i` at a joint strategy profile
`x`. -/
def QuasiLinearGNEP.constraintSlack {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : Fin (m i) → ℝ :=
  G.matA i *ᵥ x i - G.evalRhsB i x

theorem constraintSlack_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.constraintSlack i x = G.matA i *ᵥ x i - G.evalRhsB i x := by
  rfl

theorem constraintSlack_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (k : Fin (m i)) :
    G.constraintSlack i x k = (G.matA i *ᵥ x i) k - G.evalRhsB i x k := by
  rfl

@[simp]
theorem constraintSlack_update_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    G.constraintSlack i (Function.update x i xi) = G.matA i *ᵥ xi - G.evalRhsB i x := by
  simp [constraintSlack_def]

/-- Polynomial representation `g_{i, k}(x) = a_{i, k}ᵀ x_i - b_{i, k}(x_{-i})` of player `i`'s
`k`-th constraint in the joint polynomial ring. -/
noncomputable def QuasiLinearGNEP.constraintPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (k : Fin (m i)) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  (∑ j : Fin (n i), MvPolynomial.C (G.matA i k j) * MvPolynomial.X ⟨i, j⟩) -
    liftOtherPoly i (G.rhsB i k)

theorem constraintPoly_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (k : Fin (m i)) :
    G.constraintPoly i k =
      (∑ j : Fin (n i), MvPolynomial.C (G.matA i k j) * MvPolynomial.X ⟨i, j⟩) -
        liftOtherPoly i (G.rhsB i k) := by
  rfl

/-- Evaluating `G.constraintPoly i k` at `flatStrategy x` yields the `k`-th constraint slack
`G.constraintSlack i x k`. -/
@[simp]
theorem eval_constraintPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (k : Fin (m i)) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (G.constraintPoly i k) = G.constraintSlack i x k := by
  simp [constraintPoly_def, constraintSlack_apply, mulVec, dotProduct]

/-- The partial derivative of `g_{i, k}(x)` with respect to `x_{i, j}` is the constant polynomial
`A_i(k, j)`. -/
@[simp]
theorem pderiv_constraintPoly_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (k : Fin (m i)) (j : Fin (n i)) :
    MvPolynomial.pderiv (⟨i, j⟩ : StrategyIdx N n) (G.constraintPoly i k) =
      MvPolynomial.C (G.matA i k j) := by
  rw [constraintPoly_def, map_sub, pderiv_liftOtherPoly_self, sub_zero, map_sum]
  have hterm : ∀ l : Fin (n i),
      MvPolynomial.pderiv (⟨i, j⟩ : StrategyIdx N n)
        (MvPolynomial.C (G.matA i k l) * MvPolynomial.X ⟨i, l⟩) =
        if l = j then MvPolynomial.C (G.matA i k l) else 0 := by
    intro l
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
    by_cases hlj : l = j
    · subst hlj
      simp
    · have hne : (⟨i, l⟩ : StrategyIdx N n) ≠ ⟨i, j⟩ := fun h ↦
        hlj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp [MvPolynomial.pderiv_X_of_ne hne, hlj]
  simp_rw [hterm]
  simp

/-! ### Feasible sets, NEP, convex GNEPs, minimizers, and GNE verification -/

/-- Player `i`'s feasible strategy set `X_i(x_{-i}) = {ξ ∈ ℝ^{n_i} : A_i ξ - b_i(x_{-i}) ≥ 0}`
given rival strategies from `x`. -/
def QuasiLinearGNEP.playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : Set (Fin (n i) → ℝ) :=
  {xi | 0 ≤ G.matA i *ᵥ xi - G.evalRhsB i x}

theorem playerFeasibleSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.playerFeasibleSet i x = {xi | 0 ≤ G.matA i *ᵥ xi - G.evalRhsB i x} := by
  rfl

theorem mem_playerFeasibleSet_iff_sub_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} {xi : Fin (n i) → ℝ} :
    xi ∈ G.playerFeasibleSet i x ↔ 0 ≤ G.matA i *ᵥ xi - G.evalRhsB i x := by
  rfl

@[simp]
theorem mem_playerFeasibleSet_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} {xi : Fin (n i) → ℝ} :
    xi ∈ G.playerFeasibleSet i x ↔ G.evalRhsB i x ≤ G.matA i *ᵥ xi := by
  rw [mem_playerFeasibleSet_iff_sub_nonneg, sub_nonneg]

theorem mem_playerFeasibleSet_iff_constraintSlack_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} {xi : Fin (n i) → ℝ} :
    xi ∈ G.playerFeasibleSet i x ↔ 0 ≤ G.constraintSlack i (Function.update x i xi) := by
  simp [constraintSlack_update_self]

theorem self_mem_playerFeasibleSet_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} :
    x i ∈ G.playerFeasibleSet i x ↔ 0 ≤ G.constraintSlack i x := by
  rfl

/-- Player `i`'s feasible set `X_i(x_{-i})` is independent of `x_i`. -/
@[simp]
theorem playerFeasibleSet_update_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    G.playerFeasibleSet i (Function.update x i xi) = G.playerFeasibleSet i x := by
  ext y
  simp

/-- Player `i`'s feasible set depends only on the rival strategy subvector `x_{-i}`. -/
theorem playerFeasibleSet_eq_of_otherStrategy_eq {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) {i : Fin N} {x y : StrategyProfile N n}
    (h : otherStrategy x i = otherStrategy y i) :
    G.playerFeasibleSet i x = G.playerFeasibleSet i y := by
  ext xi
  simp [evalRhsB_eq_of_otherStrategy_eq G h]

/-- Player `i`'s feasible set `X_i(x_{-i})` is convex for every rival strategy profile `x_{-i}`. -/
theorem convex_playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    Convex ℝ (G.playerFeasibleSet i x) := by
  intro u hu v hv a b ha hb hab
  rw [mem_playerFeasibleSet_iff] at hu hv ⊢
  intro k
  have hu' := hu k
  have hv' := hv k
  have hlin : (G.matA i *ᵥ (a • u + b • v)) k =
      a * (G.matA i *ᵥ u) k + b * (G.matA i *ᵥ v) k := by
    simp [mulVec_add, mulVec_smul]
  rw [hlin]
  calc
    G.evalRhsB i x k = (a + b) * G.evalRhsB i x k := by rw [hab, one_mul]
    _ = a * G.evalRhsB i x k + b * G.evalRhsB i x k := by ring
    _ ≤ a * (G.matA i *ᵥ u) k + b * (G.matA i *ᵥ v) k :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)

/-- Joint feasible set `X = {x : ∀ i, A_i x_i - b_i(x_{-i}) ≥ 0}` of the quasi-linear GNEP. -/
def QuasiLinearGNEP.feasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    Set (StrategyProfile N n) :=
  {x | ∀ i, x i ∈ G.playerFeasibleSet i x}

theorem feasibleSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.feasibleSet = {x | ∀ i, x i ∈ G.playerFeasibleSet i x} := by
  rfl

theorem mem_feasibleSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {x : StrategyProfile N n} :
    x ∈ G.feasibleSet ↔ ∀ i, x i ∈ G.playerFeasibleSet i x := by
  rfl

theorem mem_feasibleSet_iff_constraintSlack_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {x : StrategyProfile N n} :
    x ∈ G.feasibleSet ↔ ∀ i, 0 ≤ G.constraintSlack i x := by
  rfl

/-- Active constraint index set `Ĵ_i(x) = {k ∈ [m_i] : (A_i x_i - b_i(x_{-i}))_k = 0}` for
player `i` at `x`. -/
noncomputable def QuasiLinearGNEP.activeConstraintSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (x : StrategyProfile N n) : Finset (Fin (m i)) :=
  @Finset.filter (Fin (m i)) (fun k ↦ G.constraintSlack i x k = 0)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem activeConstraintSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.activeConstraintSet i x =
      @Finset.filter (Fin (m i)) (fun k ↦ G.constraintSlack i x k = 0)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp]
theorem mem_activeConstraintSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {x : StrategyProfile N n} {k : Fin (m i)} :
    k ∈ G.activeConstraintSet i x ↔ G.constraintSlack i x k = 0 := by
  simp [QuasiLinearGNEP.activeConstraintSet]

/-- A quasi-linear GNEP is a standard Nash equilibrium problem (NEP) if every player's feasible set
`X_i(x_{-i})` is independent of the rival strategies `x_{-i}`. -/
def QuasiLinearGNEP.IsNEP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) : Prop :=
  ∀ i x y, G.playerFeasibleSet i x = G.playerFeasibleSet i y

theorem isNEP_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.IsNEP ↔ ∀ i x y, G.playerFeasibleSet i x = G.playerFeasibleSet i y := by
  rfl

/-- A quasi-linear GNEP is convex if for every player `i` and every profile `x` with nonempty
`X_i(x_{-i})`, the own-strategy objective `ξ ↦ f_i(ξ, x_{-i})` is convex on `X_i(x_{-i})`. -/
def QuasiLinearGNEP.IsConvexGNEP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) : Prop :=
  ∀ i x, (G.playerFeasibleSet i x).Nonempty →
    ConvexOn ℝ (G.playerFeasibleSet i x) (fun xi ↦ G.evalObj i (Function.update x i xi))

theorem isConvexGNEP_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.IsConvexGNEP ↔ ∀ i x, (G.playerFeasibleSet i x).Nonempty →
      ConvexOn ℝ (G.playerFeasibleSet i x) (fun xi ↦ G.evalObj i (Function.update x i xi)) := by
  rfl

/-- Set `𝒮_i(x_{-i})` of global minimizers of player `i`'s decision problem `F_i(x_{-i})` over
`X_i(x_{-i})`. -/
def QuasiLinearGNEP.playerMinimizerSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : Set (Fin (n i) → ℝ) :=
  {ui ∈ G.playerFeasibleSet i x |
    ∀ xi ∈ G.playerFeasibleSet i x,
      G.evalObj i (Function.update x i ui) ≤ G.evalObj i (Function.update x i xi)}

theorem playerMinimizerSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.playerMinimizerSet i x =
      {ui ∈ G.playerFeasibleSet i x |
        ∀ xi ∈ G.playerFeasibleSet i x,
          G.evalObj i (Function.update x i ui) ≤ G.evalObj i (Function.update x i xi)} := by
  rfl

theorem mem_playerMinimizerSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {x : StrategyProfile N n} {ui : Fin (n i) → ℝ} :
    ui ∈ G.playerMinimizerSet i x ↔
      ui ∈ G.playerFeasibleSet i x ∧
        ∀ xi ∈ G.playerFeasibleSet i x,
          G.evalObj i (Function.update x i ui) ≤ G.evalObj i (Function.update x i xi) := by
  rfl

theorem playerMinimizerSet_subset_playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (x : StrategyProfile N n) :
    G.playerMinimizerSet i x ⊆ G.playerFeasibleSet i x :=
  fun _ h ↦ h.1

@[simp]
theorem playerMinimizerSet_update_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    G.playerMinimizerSet i (Function.update x i xi) = G.playerMinimizerSet i x := by
  ext ui
  simp [mem_playerMinimizerSet_iff]

/-- A joint strategy profile `u` is a generalized Nash equilibrium (GNE) if each player's strategy
`u_i` belongs to the global minimizer set `𝒮_i(u_{-i})`. -/
def QuasiLinearGNEP.IsGNE {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (u : StrategyProfile N n) : Prop :=
  ∀ i, u i ∈ G.playerMinimizerSet i u

theorem isGNE_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (u : StrategyProfile N n) :
    G.IsGNE u ↔ ∀ i, u i ∈ G.playerMinimizerSet i u := by
  rfl

/-- Every generalized Nash equilibrium belongs to the joint feasible set `X`. -/
theorem isGNE_imp_mem_feasibleSet {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {u : StrategyProfile N n} (hu : G.IsGNE u) :
    u ∈ G.feasibleSet :=
  fun i ↦ (hu i).1

/-- Set `𝒮` of all generalized Nash equilibria of `G`. -/
def QuasiLinearGNEP.gneSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    Set (StrategyProfile N n) :=
  {u | G.IsGNE u}

theorem gneSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.gneSet = {u | G.IsGNE u} := by
  rfl

@[simp]
theorem mem_gneSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {u : StrategyProfile N n} :
    u ∈ G.gneSet ↔ G.IsGNE u := by
  rfl

theorem gneSet_subset_feasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.gneSet ⊆ G.feasibleSet :=
  fun _ hu ↦ isGNE_imp_mem_feasibleSet hu

/-- Unilateral deviation objective gap `f_i(ξ, u_{-i}) - f_i(u_i, u_{-i})` used to certify whether
a candidate KKT point `u` is a GNE. -/
def QuasiLinearGNEP.verifyGap {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) (xi : Fin (n i) → ℝ) : ℝ :=
  G.evalObj i (Function.update u i xi) - G.evalObj i u

theorem verifyGap_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    G.verifyGap i u xi = G.evalObj i (Function.update u i xi) - G.evalObj i u := by
  rfl

@[simp]
theorem verifyGap_self {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    G.verifyGap i u (u i) = 0 := by
  simp [verifyGap_def]

/-- Optimal value `ε_i = inf_{ξ ∈ X_i(u_{-i})} (f_i(ξ, u_{-i}) - f_i(u_i, u_{-i}))` of player `i`'s
GNE verification subproblem. -/
noncomputable def QuasiLinearGNEP.verifyOptVal {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (u : StrategyProfile N n) : ℝ :=
  sInf (G.verifyGap i u '' G.playerFeasibleSet i u)

theorem verifyOptVal_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    G.verifyOptVal i u = sInf (G.verifyGap i u '' G.playerFeasibleSet i u) := by
  rfl

/-- A feasible profile `u ∈ X` is a GNE if and only if for every player `i` and every feasible
own-strategy `ξ ∈ X_i(u_{-i})`, the deviation gap `f_i(ξ, u_{-i}) - f_i(u)` is nonnegative. -/
theorem isGNE_iff_forall_verifyGap_nonneg {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet) :
    G.IsGNE u ↔ ∀ i, ∀ xi ∈ G.playerFeasibleSet i u, 0 ≤ G.verifyGap i u xi := by
  constructor
  · intro hgne i xi hxi
    have hle := (hgne i).2 xi hxi
    rw [Function.update_eq_self] at hle
    rw [verifyGap_def]
    exact sub_nonneg.mpr hle
  · intro hgap i
    refine ⟨hu i, fun xi hxi ↦ ?_⟩
    rw [Function.update_eq_self]
    have h := hgap i xi hxi
    rw [verifyGap_def] at h
    exact sub_nonneg.mp h

/-- When each player's deviation gap is bounded below on `X_i(u_{-i})`, a feasible profile `u ∈ X`
is a GNE if and only if `0 ≤ sInf (G.verifyGap i u '' G.playerFeasibleSet i u)` for all `i`. -/
theorem isGNE_iff_forall_sInf_verifyGap_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet)
    (hbdd : ∀ i, BddBelow (G.verifyGap i u '' G.playerFeasibleSet i u)) :
    G.IsGNE u ↔ ∀ i, 0 ≤ sInf (G.verifyGap i u '' G.playerFeasibleSet i u) := by
  rw [isGNE_iff_forall_verifyGap_nonneg hu]
  refine forall_congr' fun i ↦ ?_
  have hne : (G.verifyGap i u '' G.playerFeasibleSet i u).Nonempty :=
    ⟨G.verifyGap i u (u i), u i, hu i, rfl⟩
  rw [le_csInf_iff (hbdd i) hne]
  constructor
  · intro h y hy
    rcases hy with ⟨xi, hxi, rfl⟩
    exact h xi hxi
  · intro h xi hxi
    exact h (G.verifyGap i u xi) ⟨xi, hxi, rfl⟩

/-- Equivalent formulation of `isGNE_iff_forall_sInf_verifyGap_nonneg` in terms of `verifyOptVal`.
-/
theorem isGNE_iff_forall_verifyOptVal_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet)
    (hbdd : ∀ i, BddBelow (G.verifyGap i u '' G.playerFeasibleSet i u)) :
    G.IsGNE u ↔ ∀ i, 0 ≤ G.verifyOptVal i u := by
  simp_rw [verifyOptVal_def]
  exact isGNE_iff_forall_sInf_verifyGap_nonneg hu hbdd

/-! ### Partial gradients, KKT conditions, Farkas necessity, and convex sufficiency -/

/-- Symbolic `j`-th partial derivative `∂f_i / ∂x_{i, j}` of player `i`'s objective polynomial. -/
noncomputable def QuasiLinearGNEP.partialGradPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (j : Fin (n i)) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  MvPolynomial.pderiv ⟨i, j⟩ (G.obj i)

theorem partialGradPoly_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (j : Fin (n i)) :
    G.partialGradPoly i j = MvPolynomial.pderiv ⟨i, j⟩ (G.obj i) := by
  rfl

/-- Evaluated own-strategy gradient vector `∇_{x_i} f_i(x) ∈ ℝ^{n_i}` of player `i` at `x`. -/
noncomputable def QuasiLinearGNEP.partialGrad {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (x : StrategyProfile N n) : Fin (n i) → ℝ :=
  fun j ↦ MvPolynomial.eval (flatStrategy x) (MvPolynomial.pderiv ⟨i, j⟩ (G.obj i))

theorem partialGrad_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.partialGrad i x =
      fun j ↦ MvPolynomial.eval (flatStrategy x) (MvPolynomial.pderiv ⟨i, j⟩ (G.obj i)) := by
  rfl

theorem partialGrad_apply {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (j : Fin (n i)) :
    G.partialGrad i x j =
      MvPolynomial.eval (flatStrategy x) (MvPolynomial.pderiv ⟨i, j⟩ (G.obj i)) := by
  rfl

@[simp]
theorem eval_partialGradPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (j : Fin (n i)) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (G.partialGradPoly i j) = G.partialGrad i x j := by
  rfl

private lemma hasDerivAt_eval_update_line {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (x : StrategyProfile N n) (d : Fin (n i) → ℝ) (p : MvPolynomial (StrategyIdx N n) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (flatStrategy (Function.update x i (x i + t • d))) p)
      (∑ j : Fin (n i),
        MvPolynomial.eval (flatStrategy x) (MvPolynomial.pderiv ⟨i, j⟩ p) * d j) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const 0 a
  | add q r hq hr =>
    have hsum := hq.add hr
    convert hsum using 1
    · ext t
      exact map_add _ q r
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_add, add_mul]
  | mul_X q idx hq =>
    have hX : HasDerivAt
        (fun t : ℝ ↦
          MvPolynomial.eval (flatStrategy (Function.update x i (x i + t • d))) (MvPolynomial.X idx))
        (∑ j : Fin (n i),
          MvPolynomial.eval (flatStrategy x) (MvPolynomial.pderiv ⟨i, j⟩ (MvPolynomial.X idx)) *
            d j) 0 := by
      rcases idx with ⟨k, l⟩
      by_cases hki : k = i
      · subst hki
        have hlin : HasDerivAt (fun t : ℝ ↦ x k l + t * d l) (0 + 1 * d l) 0 :=
          (hasDerivAt_const (0 : ℝ) (x k l)).add ((hasDerivAt_id (0 : ℝ)).mul_const (d l))
        rw [zero_add, one_mul] at hlin
        have hsum_eq :
            (∑ j : Fin (n k),
              MvPolynomial.eval (flatStrategy x)
                (MvPolynomial.pderiv ⟨k, j⟩ (MvPolynomial.X (⟨k, l⟩ : StrategyIdx N n))) * d j) =
            d l := by
          have hterm : ∀ j : Fin (n k),
              MvPolynomial.eval (flatStrategy x)
                (MvPolynomial.pderiv ⟨k, j⟩ (MvPolynomial.X (⟨k, l⟩ : StrategyIdx N n))) * d j =
              if j = l then d l else 0 := by
            intro j
            by_cases hjl : j = l
            · subst hjl
              simp
            · have hne : (⟨k, l⟩ : StrategyIdx N n) ≠ ⟨k, j⟩ := by
                intro h
                exact hjl (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
              simp [MvPolynomial.pderiv_X_of_ne hne, hjl]
          simp_rw [hterm]
          simp
        rw [hsum_eq]
        convert hlin using 1
        ext t
        simp
      · have hsum_zero :
            (∑ j : Fin (n i),
              MvPolynomial.eval (flatStrategy x)
                (MvPolynomial.pderiv ⟨i, j⟩ (MvPolynomial.X (⟨k, l⟩ : StrategyIdx N n))) * d j) =
            0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (⟨k, l⟩ : StrategyIdx N n) ≠ ⟨i, j⟩ := fun h ↦
            hki (congr_arg Sigma.fst h)
          simp [MvPolynomial.pderiv_X_of_ne hne]
        rw [hsum_zero]
        convert hasDerivAt_const (0 : ℝ) (x k l) using 1
        ext t
        simp [hki]
    have hmul := hq.mul hX
    have h0q : MvPolynomial.eval (flatStrategy (Function.update x i (x i + (0 : ℝ) • d))) q =
        MvPolynomial.eval (flatStrategy x) q := by
      simp
    have h0X :
        MvPolynomial.eval (flatStrategy (Function.update x i (x i + (0 : ℝ) • d)))
          (MvPolynomial.X idx) =
        MvPolynomial.eval (flatStrategy x) (MvPolynomial.X idx) := by
      simp
    rw [h0q, h0X] at hmul
    convert hmul using 1
    · ext t
      exact map_mul _ q (MvPolynomial.X idx)
    · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul]
      ring

/-- Directional derivative of player `i`'s polynomial objective along an own-strategy ray
`t ↦ x_i + t • d` equals `∇_{x_i} f_i(x) ⬝ᵥ d`. -/
theorem hasDerivAt_evalObj_line {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (d : Fin (n i) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ G.evalObj i (Function.update x i (x i + t • d)))
      (G.partialGrad i x ⬝ᵥ d) 0 := by
  simpa only [evalObj_def, partialGrad_def, dotProduct] using
    hasDerivAt_eval_update_line i x d (G.obj i)

/-- Orthogonality relation `u ⊥ v` (`u ⬝ᵥ v = 0`) between finite-dimensional real vectors, used for
KKT complementarity conditions. -/
def IsVecPerp {ι : Type*} [Fintype ι] (u v : ι → ℝ) : Prop :=
  u ⬝ᵥ v = 0

theorem isVecPerp_def {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    IsVecPerp u v = (u ⬝ᵥ v = 0) := by
  rfl

@[simp]
theorem isVecPerp_iff {ι : Type*} [Fintype ι] {u v : ι → ℝ} :
    IsVecPerp u v ↔ u ⬝ᵥ v = 0 := by
  rfl

theorem isVecPerp_comm {ι : Type*} [Fintype ι] {u v : ι → ℝ} :
    IsVecPerp u v ↔ IsVecPerp v u := by
  simp [dotProduct_comm]

/-- Two componentwise nonnegative vectors `u, v ≥ 0` satisfy `u ⊥ v` if and only if every
componentwise product `u j * v j` vanishes. -/
theorem isVecPerp_iff_forall_mul_eq_zero {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsVecPerp u v ↔ ∀ j : ι, u j * v j = 0 := by
  rw [isVecPerp_iff, dotProduct, Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · intro j _
    exact mul_nonneg (hu j) (hv j)

/-- First-order Karush-Kuhn-Tucker (KKT) optimality conditions for player `i`'s decision problem
`F_i(x_{-i})` at `x` with explicit Lagrange multiplier vector `λ_i : Fin (m i) → ℝ`:
`∇_{x_i} f_i(x) - A_iᵀ λ_i = 0` and `0 ≤ λ_i ⊥ (A_i x_i - b_i(x_{-i})) ≥ 0`. -/
def QuasiLinearGNEP.IsPlayerKKTWith {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (lam : Fin (m i) → ℝ) : Prop :=
  G.partialGrad i x - (G.matA i)ᵀ *ᵥ lam = 0 ∧
    0 ≤ lam ∧
    0 ≤ G.constraintSlack i x ∧
    IsVecPerp lam (G.constraintSlack i x)

theorem isPlayerKKTWith_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) (lam : Fin (m i) → ℝ) :
    G.IsPlayerKKTWith i x lam ↔
      G.partialGrad i x - (G.matA i)ᵀ *ᵥ lam = 0 ∧
        0 ≤ lam ∧
        0 ≤ G.constraintSlack i x ∧
        IsVecPerp lam (G.constraintSlack i x) := by
  rfl

theorem isPlayerKKTWith_iff_eq {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {x : StrategyProfile N n} {lam : Fin (m i) → ℝ} :
    G.IsPlayerKKTWith i x lam ↔
      G.partialGrad i x = (G.matA i)ᵀ *ᵥ lam ∧
        0 ≤ lam ∧
        0 ≤ G.constraintSlack i x ∧
        lam ⬝ᵥ G.constraintSlack i x = 0 := by
  rw [isPlayerKKTWith_def, sub_eq_zero, isVecPerp_iff]

/-- Player `i` satisfies the KKT conditions at `x` if there exists a Lagrange multiplier vector
`λ_i ∈ ℝ^{m_i}` witnessing `IsPlayerKKTWith`. -/
def QuasiLinearGNEP.IsPlayerKKT {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) : Prop :=
  ∃ lam : Fin (m i) → ℝ, G.IsPlayerKKTWith i x lam

theorem isPlayerKKT_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (x : StrategyProfile N n) :
    G.IsPlayerKKT i x ↔ ∃ lam : Fin (m i) → ℝ, G.IsPlayerKKTWith i x lam := by
  rfl

theorem isPlayerKKT_imp_mem_playerFeasibleSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n} (h : G.IsPlayerKKT i x) :
    x i ∈ G.playerFeasibleSet i x := by
  rcases h with ⟨_, _, _, hslack, _⟩
  exact self_mem_playerFeasibleSet_iff.mpr hslack

/-- Set `𝒦` of all joint KKT strategy profiles of `G`. -/
def QuasiLinearGNEP.kktSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    Set (StrategyProfile N n) :=
  {x ∈ G.feasibleSet | ∀ i, G.IsPlayerKKT i x}

theorem kktSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.kktSet = {x ∈ G.feasibleSet | ∀ i, G.IsPlayerKKT i x} := by
  rfl

@[simp]
theorem mem_kktSet_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {x : StrategyProfile N n} :
    x ∈ G.kktSet ↔ x ∈ G.feasibleSet ∧ ∀ i, G.IsPlayerKKT i x := by
  rfl

theorem mem_kktSet_iff_forall_isPlayerKKT {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {x : StrategyProfile N n} :
    x ∈ G.kktSet ↔ ∀ i, G.IsPlayerKKT i x :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ isPlayerKKT_imp_mem_playerFeasibleSet (h i), h⟩⟩

theorem kktSet_subset_feasibleSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.kktSet ⊆ G.feasibleSet :=
  fun _ h ↦ h.1

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Linear-constraint KKT necessity (local minimizers).** Because player `i`'s constraints
`A_i ξ - b_i(x_{-i}) ≥ 0` are affine in `ξ`, every feasible local minimizer `x_i` of `F_i(x_{-i})`
satisfies the KKT conditions without any constraint qualification. -/
theorem isPlayerKKT_of_isLocalMinOn {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {i : Fin N} {x : StrategyProfile N n} (hfeas : x i ∈ G.playerFeasibleSet i x)
    (hmin : IsLocalMinOn (fun xi ↦ G.evalObj i (Function.update x i xi))
      (G.playerFeasibleSet i x) (x i)) :
    G.IsPlayerKKT i x := by
  classical
  have hslack : 0 ≤ G.constraintSlack i x := self_mem_playerFeasibleSet_iff.mp hfeas
  let Act := {k : Fin (m i) // G.constraintSlack i x k = 0}
  let B : Matrix Act (Fin (n i)) ℝ := fun k j ↦ -(G.matA i k.1 j)
  have hfarkas : ∀ d : Fin (n i) → ℝ, B *ᵥ d ≤ 0 → (-(G.partialGrad i x)) ⬝ᵥ d ≤ 0 := by
    intro d hd
    have hray_feas : ∀ᶠ t : ℝ in 𝓝[>] 0, x i + t • d ∈ G.playerFeasibleSet i x := by
      have hcoord : ∀ k : Fin (m i),
          ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (G.matA i *ᵥ (x i + t • d) - G.evalRhsB i x) k := by
        intro k
        have hexpand : ∀ t : ℝ,
            (G.matA i *ᵥ (x i + t • d) - G.evalRhsB i x) k =
              G.constraintSlack i x k + t * (G.matA i *ᵥ d) k := by
          intro t
          simp [constraintSlack_apply, mulVec_add, mulVec_smul]
          ring
        by_cases hk : G.constraintSlack i x k = 0
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [hexpand, hk, zero_add]
          have hdk : 0 ≤ (G.matA i *ᵥ d) k := by
            have hBk : (B *ᵥ d) ⟨k, hk⟩ ≤ 0 := hd ⟨k, hk⟩
            have hB_eq : (B *ᵥ d) ⟨k, hk⟩ = -((G.matA i *ᵥ d) k) := by
              simp [B, mulVec, dotProduct]
            linarith
          exact mul_nonneg ht.le hdk
        · have hpos : 0 < G.constraintSlack i x k :=
            lt_of_le_of_ne (hslack k) (Ne.symm hk)
          have hcont : Continuous (fun t : ℝ ↦ G.constraintSlack i x k + t * (G.matA i *ᵥ d) k) :=
            continuous_const.add (continuous_id.mul continuous_const)
          have hnhds : ∀ᶠ t : ℝ in 𝓝 0,
              0 < G.constraintSlack i x k + t * (G.matA i *ᵥ d) k := by
            have h0 : 0 < G.constraintSlack i x k + (0 : ℝ) * (G.matA i *ᵥ d) k := by simp [hpos]
            exact (hcont.tendsto 0).eventually (lt_mem_nhds h0)
          filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
          rw [hexpand]
          exact ht.le
      filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
      exact mem_playerFeasibleSet_iff_sub_nonneg.mpr ht
    have hcont_ray : Continuous (fun t : ℝ ↦ x i + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend_ray : Filter.Tendsto (fun t : ℝ ↦ x i + t • d)
        (𝓝[>] 0) (𝓝[G.playerFeasibleSet i x] (x i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hray_feas⟩
      have h0 : x i + (0 : ℝ) • d = x i := by simp
      simpa only [h0] using (hcont_ray.tendsto 0).mono_left nhdsWithin_le_nhds
    have hloc_ray : ∀ᶠ t : ℝ in 𝓝[>] 0,
        G.evalObj i x ≤ G.evalObj i (Function.update x i (x i + t • d)) := by
      filter_upwards [htend_ray.eventually hmin] with t ht
      simpa using ht
    have hslope_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ slope (fun t : ℝ ↦ G.evalObj i (Function.update x i (x i + t • d))) 0 t := by
      filter_upwards [self_mem_nhdsWithin, hloc_ray] with t (ht : 0 < t) hle
      rw [slope_def_field]
      simp only [zero_smul, add_zero, Function.update_eq_self, sub_zero]
      exact div_nonneg (sub_nonneg.mpr hle) ht.le
    have hderiv := hasDerivAt_evalObj_line G i x d
    have htend : Filter.Tendsto
        (slope (fun t : ℝ ↦ G.evalObj i (Function.update x i (x i + t • d))) 0)
        (𝓝[>] 0) (𝓝 (G.partialGrad i x ⬝ᵥ d)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
    have hge : 0 ≤ G.partialGrad i x ⬝ᵥ d := ge_of_tendsto htend hslope_nonneg
    have hneg : (-(G.partialGrad i x)) ⬝ᵥ d = -(G.partialGrad i x ⬝ᵥ d) := neg_dotProduct _ _
    linarith
  rcases (Matrix.farkas_homogeneous B (-(G.partialGrad i x))).mpr hfarkas with ⟨u, hu, hBu⟩
  let lam : Fin (m i) → ℝ := fun k ↦
    if hk : G.constraintSlack i x k = 0 then u ⟨k, hk⟩ else 0
  refine ⟨lam, isPlayerKKTWith_iff_eq.mpr ⟨?_, ?_, hslack, ?_⟩⟩
  · ext j
    have hBu_j := congr_fun hBu j
    have hB_sum : (Bᵀ *ᵥ u) j = -(((G.matA i)ᵀ *ᵥ lam) j) := by
      have lhs_eq : (Bᵀ *ᵥ u) j = -(∑ k : Act, G.matA i k.1 j * u k) := by
        simp only [mulVec, dotProduct, transpose_apply]
        simp only [B, neg_mul, Finset.sum_neg_distrib]
      have rhs_eq : ((G.matA i)ᵀ *ᵥ lam) j = ∑ k : Act, G.matA i k.1 j * u k := by
        calc
          ((G.matA i)ᵀ *ᵥ lam) j
              = ∑ r : Fin (m i), G.matA i r j * lam r := by
                  simp [mulVec, dotProduct]
          _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (m i) ↦ G.constraintSlack i x r = 0),
                G.matA i r j * lam r := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
                have hr' : G.constraintSlack i x r ≠ 0 := by simpa using hr
                simp [lam, hr']
          _ = ∑ k : Act, G.matA i k.1 j * lam k.1 := by
                refine Finset.sum_subtype _ (fun _ ↦ ?_) (fun r ↦ G.matA i r j * lam r)
                simp
          _ = ∑ k : Act, G.matA i k.1 j * u k := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp [lam, k.2]
      rw [lhs_eq, rhs_eq]
    have hneg_j : (-(G.partialGrad i x)) j = -(G.partialGrad i x j) := rfl
    linarith
  · intro k
    dsimp only [lam]
    split_ifs with hk
    · exact hu ⟨k, hk⟩
    · exact le_rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [lam]
    split_ifs with hk
    · simp [hk]
    · simp

/-- **Linear-constraint KKT necessity (global minimizers).** Every global minimizer
`x_i ∈ 𝒮_i(x_{-i})` satisfies player `i`'s KKT conditions without any constraint qualification. -/
theorem isPlayerKKT_of_mem_playerMinimizerSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    (hmin : x i ∈ G.playerMinimizerSet i x) :
    G.IsPlayerKKT i x := by
  refine isPlayerKKT_of_isLocalMinOn hmin.1 ?_
  rw [IsLocalMinOn, IsMinFilter]
  exact Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun y hy ↦ hmin.2 y hy)

/-- Every generalized Nash equilibrium `u` of a quasi-linear GNEP belongs to the KKT set `𝒦`. -/
theorem isGNE_imp_mem_kktSet {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {u : StrategyProfile N n} (hu : G.IsGNE u) :
    u ∈ G.kktSet :=
  ⟨isGNE_imp_mem_feasibleSet hu, fun i ↦ isPlayerKKT_of_mem_playerMinimizerSet (hu i)⟩

/-- Inclusion `𝒮 ⊆ 𝒦` of the generalized Nash equilibrium set in the KKT set. -/
theorem gneSet_subset_kktSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m) :
    G.gneSet ⊆ G.kktSet :=
  fun _ hu ↦ isGNE_imp_mem_kktSet hu

/-- **Convex KKT sufficiency (single player).** If player `i`'s objective `ξ ↦ f_i(ξ, x_{-i})` is
convex on `X_i(x_{-i})` and `x` satisfies player `i`'s KKT conditions, then `x_i` is a global
minimizer in `𝒮_i(x_{-i})`. -/
theorem mem_playerMinimizerSet_of_isPlayerKKT_of_convexOn {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {x : StrategyProfile N n}
    (hcvx : ConvexOn ℝ (G.playerFeasibleSet i x) (fun xi ↦ G.evalObj i (Function.update x i xi)))
    (hkkt : G.IsPlayerKKT i x) :
    x i ∈ G.playerMinimizerSet i x := by
  rcases hkkt with ⟨lam, hkkt_lam⟩
  rcases isPlayerKKTWith_iff_eq.mp hkkt_lam with ⟨hgrad, hlam, hslack, hperp⟩
  have hx_feas : x i ∈ G.playerFeasibleSet i x := self_mem_playerFeasibleSet_iff.mpr hslack
  refine ⟨hx_feas, fun y hy ↦ ?_⟩
  rw [Function.update_eq_self]
  let d : Fin (n i) → ℝ := y - x i
  have hgrad_nonneg : 0 ≤ G.partialGrad i x ⬝ᵥ d := by
    rw [hgrad, dotProduct_transpose_mulVec]
    have hAd : G.matA i *ᵥ d =
        (G.matA i *ᵥ y - G.evalRhsB i x) - G.constraintSlack i x := by
      ext k
      simp [d, constraintSlack_apply, mulVec_sub]
    rw [hAd, dotProduct_sub, hperp, sub_zero]
    have hy_sub : 0 ≤ G.matA i *ᵥ y - G.evalRhsB i x :=
      mem_playerFeasibleSet_iff_sub_nonneg.mp hy
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (hy_sub k)
  let g : ℝ → ℝ := fun t ↦ G.evalObj i (Function.update x i (x i + t • d))
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      slope g 0 t ≤ G.evalObj i (Function.update x i y) - G.evalObj i x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hcomb : (1 - t) • x i + t • y = x i + t • d := by
      ext j
      simp [d]
      ring
    have hcvx_t := hcvx.2 hx_feas hy h1t ht0.le (sub_add_cancel 1 t)
    dsimp only at hcvx_t
    rw [hcomb, Function.update_eq_self, smul_eq_mul, smul_eq_mul] at hcvx_t
    have hg0 : g 0 = G.evalObj i x := by simp [g]
    have hdiff : g t - g 0 ≤ (G.evalObj i (Function.update x i y) - G.evalObj i x) * t := by
      rw [hg0]
      dsimp only [g]
      linarith
    rw [slope_def_field, sub_zero]
    exact (div_le_iff₀ ht0).mpr hdiff
  have hderiv : HasDerivAt g (G.partialGrad i x ⬝ᵥ d) 0 :=
    hasDerivAt_evalObj_line G i x d
  have htend : Filter.Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (G.partialGrad i x ⬝ᵥ d)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
  have hle : G.partialGrad i x ⬝ᵥ d ≤ G.evalObj i (Function.update x i y) - G.evalObj i x :=
    le_of_tendsto htend hslope_le
  linarith

/-- For a convex quasi-linear GNEP, every KKT point `u ∈ 𝒦` is a generalized Nash equilibrium. -/
theorem isGNE_of_mem_kktSet_of_isConvexGNEP {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} (hcvx : G.IsConvexGNEP) {u : StrategyProfile N n}
    (hu : u ∈ G.kktSet) :
    G.IsGNE u :=
  fun i ↦ mem_playerMinimizerSet_of_isPlayerKKT_of_convexOn (hcvx i u ⟨u i, hu.1 i⟩) (hu.2 i)

/-- For a convex quasi-linear GNEP, the GNE set `𝒮` coincides with the KKT set `𝒦`. -/
theorem gneSet_eq_kktSet_of_isConvexGNEP {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} (hcvx : G.IsConvexGNEP) :
    G.gneSet = G.kktSet :=
  Set.Subset.antisymm (gneSet_subset_kktSet G)
    (fun _ hu ↦ isGNE_of_mem_kktSet_of_isConvexGNEP hcvx hu)

end Papers.arxiv_2405_03926
