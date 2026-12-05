module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Łukasz Cholewa, Fryderyk
   Falniowski, "The emergence of chaos in population game dynamics induced by comparisons",
   arXiv:2412.06037, https://arxiv.org/abs/2412.06037. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import PaperLib.Dynamics.Interval.Sharkovskii.Coppel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity

/-!
# Game-Theoretic Settings, Revision Protocols, and 1D Chaos Tools (`arXiv:2412.06037`)

Foundational definitions and one-dimensional dynamical systems results from Sections 2–3 and
Appendix B of Jakub Bielawski, Łukasz Cholewa, and Fryderyk Falniowski, *The emergence of chaos in
population game dynamics induced by comparisons* (`arXiv:2412.06037`, `revchaos-rev2.tex`).

## Main declarations

- **Simplex & $2 \times 2$ anti-coordination games (`GameTheory`)**:
  `GameTheory.toSimplex`, `GameTheory.simplexHomeomorphIcc`, `GameTheory.IsAntiCoordMatrix`,
  `GameTheory.dualMatrix`, `GameTheory.isAntiCoordMatrix_dualMatrix`, `GameTheory.strategyPayoff`,
  `GameTheory.coordPayoff`, `GameTheory.meanPayoff`, `GameTheory.twoPlayerSymmGame`,
  `GameTheory.isPermInvariant_twoPlayerSymmGame`, `GameTheory.antiCoordEqProb`,
  `GameTheory.antiCoordEqProb_mem_Ioo`, `GameTheory.antiCoordEqSimplex`,
  `GameTheory.antiCoordEqProb_dualMatrix`, `GameTheory.coordPayoff_sub_eq`,
  `GameTheory.coordPayoff_zero_le_one_iff`, `GameTheory.coordPayoff_zero_lt_one_iff`,
  `GameTheory.isMixedNashEquilibrium_twoPlayerSymmGame_const_iff`.
- **Revision protocols & inflow-outflow dynamics (`GameTheory`)**:
  `GameTheory.IsImitativeProtocol`, `GameTheory.isImitativeProtocol_iff_fin_two`,
  `GameTheory.imitativeSwitchRate`, `GameTheory.IsInnovativeProtocol`,
  `GameTheory.isInnovativeProtocol_iff_fin_two`, `GameTheory.ppiRate`,
  `GameTheory.isImitativeProtocol_ppiRate`, `GameTheory.pcRate`,
  `GameTheory.isInnovativeProtocol_pcRate`, `GameTheory.inflowOutflowStep`,
  `GameTheory.updateMap`, `GameTheory.imitUpdateMap`, `GameTheory.simplexUpdateMap`,
  `GameTheory.innovUpdateMap_eq_cases`, `GameTheory.fixedPt_innovUpdateMap_iff`,
  `GameTheory.fixedPt_imitUpdateMap_iff`.
- **Stability, Li–Yorke chaos, Proposition 1, and conjugacy (`Dynamics`)**:
  `Dynamics.IsAttractingFixedPtOn`, `Dynamics.IsRepellingFixedPtOn`,
  `Dynamics.isAttractingFixedPtOn_Icc_of_abs_derivWithin_lt_one`,
  `Dynamics.isRepellingFixedPtOn_Icc_of_abs_derivWithin_gt_one`,
  `Dynamics.isRepellingFixedPtOn_Icc_of_derivWithin_lt_neg_one`,
  `Dynamics.isMetricLiYorkePair_iff_liminf_limsup`,
  `Dynamics.exists_apply_lt_self_lt_iterate_three_of_chaos_cond`,
  `Dynamics.exists_minimalPeriod_three_of_apply_lt_self_lt_iterate_three`,
  `Dynamics.exists_minimalPeriod_and_isLiYorkeChaoticOn_of_apply_lt_self_lt_iterate_three`,
  `Dynamics.chaos_and_all_periods_of_chaos_cond`, `Dynamics.reflect_conjugacy_Icc`,
  `Dynamics.innov_symmetry_conjugacy`, `Dynamics.imit_symmetry_conjugacy`.

## Source correspondence

- Section 2 (`\label{sec:prelim}`–`\label{eq:updmap}`): `GameTheory.toSimplex` through
  `GameTheory.fixedPt_imitUpdateMap_iff`.
- Section 3 (`\label{sec:discrete}`, `\label{eq:chaos}`, `\label{lem:chaos_cond}`):
  `Dynamics.IsAttractingFixedPtOn` through `Dynamics.chaos_and_all_periods_of_chaos_cond`.
- Section 4 (`\label{eq:game_dynamics-PC}`, `\label{eq:game_dynamics_imit}`), Appendix A
  (`\label{def_tilda_switch}`), and Lemma 5 (`\label{lem:symmetry}`):
  `GameTheory.innovUpdateMap_eq_cases`, `Dynamics.reflect_conjugacy_Icc`,
  `Dynamics.innov_symmetry_conjugacy`, `Dynamics.imit_symmetry_conjugacy`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2412_06037

namespace GameTheory

open _root_.GameTheory

section SimplexAndPayoffs

/-- Embed $x \in [0, 1]$ into `Convexity.StdSimplex ℝ (Fin 2)` with weights $(x, 1 - x)$. -/
noncomputable def toSimplex (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 hx.1 (sub_nonneg.mpr hx.2) (add_sub_cancel x 1)

/-- Definitional equality for `GameTheory.toSimplex`. -/
theorem toSimplex_def (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : toSimplex x hx =
    Convexity.StdSimplex.duple (0 : Fin 2) 1 hx.1 (sub_nonneg.mpr hx.2) (add_sub_cancel x 1) :=
  rfl

/-- Coordinate $0$ weight of `toSimplex x hx` is $x$. -/
@[simp, grind =]
theorem toSimplex_weights_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (toSimplex x hx).weights 0 = x := by
  simp [toSimplex_def]

/-- Coordinate $1$ weight of `toSimplex x hx` is $1 - x$. -/
@[simp, grind =]
theorem toSimplex_weights_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (toSimplex x hx).weights 1 = 1 - x := by
  simp [toSimplex_def]

/-- `toSimplex` at $0$ is `single 1`. -/
@[simp]
theorem toSimplex_zero :
    toSimplex 0 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) = Convexity.StdSimplex.single (1 : Fin 2) := by
  ext i; revert i; rw [Fin.forall_fin_two]; simp

/-- `toSimplex` at $1$ is `single 0`. -/
@[simp]
theorem toSimplex_one :
    toSimplex 1 (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) = Convexity.StdSimplex.single (0 : Fin 2) := by
  ext i; revert i; rw [Fin.forall_fin_two]; simp

/-- Reconstructing a two-strategy simplex from its $0$-coordinate weight. -/
@[simp]
theorem toSimplex_weights_zero_eq (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    toSimplex (σ.weights 0) (mem_Icc.mpr ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩) = σ := by
  ext i; revert i; rw [Fin.forall_fin_two]
  exact ⟨toSimplex_weights_zero _, by rw [toSimplex_weights_one, ← σ.total_fin_two]; ring⟩

/-- Injectivity of `toSimplex` in the real coordinate $x \in [0, 1]$. -/
theorem toSimplex_eq_iff {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    toSimplex x hx = toSimplex y hy ↔ x = y :=
  ⟨fun h ↦ by simpa using congrArg (fun σ : Convexity.StdSimplex ℝ (Fin 2) ↦ σ.weights 0) h,
    fun h ↦ by subst h; rfl⟩

/-- Homeomorphism `Convexity.StdSimplex ℝ (Fin 2) ≃ₜ Icc (0 : ℝ) 1` via $\sigma \mapsto \sigma_0$.
-/
noncomputable def simplexHomeomorphIcc : Convexity.StdSimplex ℝ (Fin 2) ≃ₜ Icc (0 : ℝ) 1 where
  toFun σ := ⟨σ.weights 0, σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩
  invFun x := toSimplex x.1 x.2
  left_inv σ := toSimplex_weights_zero_eq σ
  right_inv x := Subtype.ext (toSimplex_weights_zero x.2)
  continuous_toFun := (Convexity.StdSimplex.continuous_weights_apply ℝ (0 : Fin 2)).subtype_mk _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff,
      continuous_pi_iff]
    intro i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simpa [toSimplex_weights_zero] using continuous_subtype_val,
      by simpa [toSimplex_weights_one] using
        (by fun_prop : Continuous fun x : Icc (0 : ℝ) 1 ↦ 1 - x.1)⟩

/-- Definitional equality for `GameTheory.simplexHomeomorphIcc`. -/
theorem simplexHomeomorphIcc_def (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphIcc σ : ℝ) = σ.weights 0 := rfl

/-- Evaluation of `simplexHomeomorphIcc`. -/
@[simp, grind =]
theorem simplexHomeomorphIcc_apply_coe (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphIcc σ : ℝ) = σ.weights 0 := rfl

/-- Evaluation of the inverse of `simplexHomeomorphIcc`. -/
@[simp, grind =]
theorem simplexHomeomorphIcc_symm_apply (x : Icc (0 : ℝ) 1) :
    simplexHomeomorphIcc.symm x = toSimplex x.1 x.2 := rfl

/-- $2 \times 2$ payoff matrix $M$ defines an anti-coordination game when $M_{00} < M_{10}$ and
$M_{11} < M_{01}$. -/
def IsAntiCoordMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop := M 0 0 < M 1 0 ∧ M 1 1 < M 0 1

/-- Definitional equality for `GameTheory.IsAntiCoordMatrix`. -/
theorem isAntiCoordMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsAntiCoordMatrix M = (M 0 0 < M 1 0 ∧ M 1 1 < M 0 1) := rfl

/-- Characterization of `GameTheory.IsAntiCoordMatrix`. -/
@[simp, grind =]
theorem isAntiCoordMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsAntiCoordMatrix M ↔ M 0 0 < M 1 0 ∧ M 1 1 < M 0 1 := Iff.rfl

/-- Strategy-swap dual matrix $\widetilde{M}_{ij} = M_{1-i, 1-j}$. -/
def dualMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ M (1 - i) (1 - j)

/-- Definitional equality for `GameTheory.dualMatrix`. -/
theorem dualMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    dualMatrix M = Matrix.of fun i j ↦ M (1 - i) (1 - j) := rfl

/-- Entrywise evaluation of `GameTheory.dualMatrix`. -/
@[simp, grind =]
theorem dualMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    dualMatrix M i j = M (1 - i) (1 - j) := rfl

/-- `dualMatrix` is an involution on $2 \times 2$ matrices. -/
@[simp]
theorem dualMatrix_dualMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : dualMatrix (dualMatrix M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The dual matrix of an anti-coordination matrix is an anti-coordination matrix. -/
theorem isAntiCoordMatrix_dualMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) : IsAntiCoordMatrix (dualMatrix M) := by
  rw [isAntiCoordMatrix_iff] at hM ⊢; simpa using ⟨hM.2, hM.1⟩

/-- `dualMatrix M` is an anti-coordination matrix iff $M$ is. -/
theorem isAntiCoordMatrix_dualMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsAntiCoordMatrix (dualMatrix M) ↔ IsAntiCoordMatrix M :=
  ⟨fun h ↦ dualMatrix_dualMatrix M ▸ isAntiCoordMatrix_dualMatrix h, isAntiCoordMatrix_dualMatrix⟩

/-- Random-matching payoff $u_i(\sigma) = \sum_{j} M_{ij} \sigma_j$. -/
def strategyPayoff (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) : ℝ := ∑ j : Fin 2, M i j * σ.weights j

/-- Definitional equality for `GameTheory.strategyPayoff`. -/
theorem strategyPayoff_def (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    strategyPayoff M i σ = ∑ j : Fin 2, M i j * σ.weights j := rfl

/-- Coordinate payoff function $u_i(x)$ as a function of the $A$-share $x \in \mathbb{R}$. -/
def coordPayoff (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then (M 0 0 - M 0 1) * x + M 0 1 else (M 1 0 - M 1 1) * x + M 1 1

/-- Definitional equality for `GameTheory.coordPayoff`. -/
theorem coordPayoff_def (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (x : ℝ) : coordPayoff M i x =
    if i = 0 then (M 0 0 - M 0 1) * x + M 0 1 else (M 1 0 - M 1 1) * x + M 1 1 := rfl

/-- Strategy-$A$ coordinate payoff $u_A(x) = (M_{00} - M_{01}) x + M_{01}$. -/
@[simp, grind =]
theorem coordPayoff_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    coordPayoff M 0 x = (M 0 0 - M 0 1) * x + M 0 1 := rfl

/-- Strategy-$B$ coordinate payoff $u_B(x) = (M_{10} - M_{11}) x + M_{11}$. -/
@[simp, grind =]
theorem coordPayoff_one (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    coordPayoff M 1 x = (M 1 0 - M 1 1) * x + M 1 1 := rfl

/-- Linear combination form $u_i(x) = M_{i0} x + M_{i1} (1 - x)$ of `coordPayoff`. -/
theorem coordPayoff_eq_linear (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (x : ℝ) :
    coordPayoff M i x = M i 0 * x + M i 1 * (1 - x) := by fin_cases i <;> simp <;> ring

/-- Strategy-swap duality for coordinate payoffs. -/
theorem coordPayoff_dualMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (x : ℝ) :
    coordPayoff (dualMatrix M) i x = coordPayoff M (1 - i) (1 - x) := by
  fin_cases i <;> simp [dualMatrix_apply] <;> ring

/-- Agreement between `strategyPayoff M i (toSimplex x hx)` and `coordPayoff M i x`. -/
@[simp]
theorem strategyPayoff_toSimplex_eq_coordPayoff (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    strategyPayoff M i (toSimplex x hx) = coordPayoff M i x := by
  rw [strategyPayoff_def, Fin.sum_univ_two, toSimplex_weights_zero, toSimplex_weights_one,
    coordPayoff_eq_linear]

/-- Expressing `strategyPayoff M i σ` via `coordPayoff M i (σ.weights 0)`. -/
theorem strategyPayoff_eq_coordPayoff (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    strategyPayoff M i σ = coordPayoff M i (σ.weights 0) := by
  simpa using strategyPayoff_toSimplex_eq_coordPayoff M i
    ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩

/-- Population mean payoff $u(\sigma) = \sum_i \sigma_i u_i(\sigma)$. -/
noncomputable def meanPayoff (M : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) : ℝ := ∑ i : Fin 2, σ.weights i * strategyPayoff M i σ

/-- Definitional equality for `GameTheory.meanPayoff`. -/
theorem meanPayoff_def (M : Matrix (Fin 2) (Fin 2) ℝ) (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    meanPayoff M σ = ∑ i : Fin 2, σ.weights i * strategyPayoff M i σ := rfl

/-- Mean payoff evaluated at `toSimplex x hx`. -/
theorem meanPayoff_toSimplex (M : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    meanPayoff M (toSimplex x hx) = x * coordPayoff M 0 x + (1 - x) * coordPayoff M 1 x := by
  simp [meanPayoff_def, Fin.sum_univ_two]

/-- Two-player symmetric strategic-form game induced by payoff matrix $M$. -/
def twoPlayerSymmGame (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  fun i a ↦ if i = 0 then M (a 0) (a 1) else M (a 1) (a 0)

/-- Definitional equality for `GameTheory.twoPlayerSymmGame`. -/
theorem twoPlayerSymmGame_def (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) :
    twoPlayerSymmGame M i a = if i = 0 then M (a 0) (a 1) else M (a 1) (a 0) := rfl

/-- Pointwise evaluation of `GameTheory.twoPlayerSymmGame`. -/
@[simp, grind =]
theorem twoPlayerSymmGame_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) :
    twoPlayerSymmGame M i a = if i = 0 then M (a 0) (a 1) else M (a 1) (a 0) := rfl

/-- `twoPlayerSymmGame M` is permutation-invariant on `Fin 2`. -/
theorem isPermInvariant_twoPlayerSymmGame (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPermInvariant (twoPlayerSymmGame M) := by
  rw [isPermInvariant_iff]; intro π i x
  simp only [twoPlayerSymmGame_apply, permuteProfile_apply]
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
  rcases (by omega : π 0 = 0 ∨ π 0 = 1) with h0 | h0 <;>
    rcases (by omega : π 1 = 0 ∨ π 1 = 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · fin_cases i <;> simp [h0, h1]
  · fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

/-- Expected payoff of a pure deviation `b` against symmetric profile `fun _ ↦ σ`. -/
theorem mixedPayoff_twoPlayerSymmGame_update_single (M : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) (i b : Fin 2) :
    mixedPayoff (twoPlayerSymmGame M) i (Function.update (fun _ ↦ σ) i (.single b)) =
      strategyPayoff M b σ := by
  rw [mixedPayoff_apply, strategyPayoff_def]
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun a ↦ (a 0, a 1), invFun := fun p j ↦ if j = 0 then p.1 else p.2,
      left_inv := fun a ↦ by ext j; fin_cases j <;> rfl, right_inv := fun _ ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases b <;> simp [e, Fin.prod_univ_two, Fin.sum_univ_two, mul_comm]

/-- Interior Nash equilibrium fraction $p = (b - d) / (c - a + b - d)$ of $2 \times 2$
anti-coordination matrix $M$. -/
noncomputable def antiCoordEqProb (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 1 - M 1 1) / (M 1 0 - M 0 0 + M 0 1 - M 1 1)

/-- Definitional equality for `GameTheory.antiCoordEqProb`. -/
theorem antiCoordEqProb_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    antiCoordEqProb M = (M 0 1 - M 1 1) / (M 1 0 - M 0 0 + M 0 1 - M 1 1) := rfl

/-- For any anti-coordination matrix $M$, `antiCoordEqProb M ∈ Ioo 0 1`. -/
theorem antiCoordEqProb_mem_Ioo {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb M ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hden : 0 < M 1 0 - M 0 0 + M 0 1 - M 1 1 := by linarith
  rw [antiCoordEqProb_def, mem_Ioo]
  exact ⟨div_pos (sub_pos.mpr hdb) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For any anti-coordination matrix $M$, `antiCoordEqProb M ∈ Icc 0 1`. -/
theorem antiCoordEqProb_mem_Icc {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb M ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (antiCoordEqProb_mem_Ioo hM)

/-- Unique interior symmetric mixed Nash equilibrium simplex $\mathbf{p} = (p, 1 - p)$. -/
noncomputable def antiCoordEqSimplex (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : IsAntiCoordMatrix M) : Convexity.StdSimplex ℝ (Fin 2) :=
  toSimplex (antiCoordEqProb M) (antiCoordEqProb_mem_Icc hM)

/-- Definitional equality for `GameTheory.antiCoordEqSimplex`. -/
theorem antiCoordEqSimplex_def (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsAntiCoordMatrix M) :
    antiCoordEqSimplex M hM = toSimplex (antiCoordEqProb M) (antiCoordEqProb_mem_Icc hM) := rfl

/-- Coordinate $0$ weight of `antiCoordEqSimplex M hM`. -/
@[simp]
theorem antiCoordEqSimplex_weights_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : IsAntiCoordMatrix M) : (antiCoordEqSimplex M hM).weights 0 = antiCoordEqProb M :=
  toSimplex_weights_zero _

/-- Coordinate $1$ weight of `antiCoordEqSimplex M hM`. -/
@[simp]
theorem antiCoordEqSimplex_weights_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : IsAntiCoordMatrix M) : (antiCoordEqSimplex M hM).weights 1 = 1 - antiCoordEqProb M :=
  toSimplex_weights_one _

/-- Equilibrium probability under strategy-swap duality: `1 - antiCoordEqProb M`. -/
theorem antiCoordEqProb_dualMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb (dualMatrix M) = 1 - antiCoordEqProb M := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hden : M 1 0 - M 0 0 + M 0 1 - M 1 1 ≠ 0 := by linarith
  have hden' : M 0 1 - M 1 1 + M 1 0 - M 0 0 ≠ 0 := by linarith
  simp only [antiCoordEqProb_def, dualMatrix_apply,
    show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
  field_simp [hden, hden']; ring

/-- Payoff difference factorization $u_B(x) - u_A(x) = \frac{b - d}{p} (x - p)$. -/
theorem coordPayoff_sub_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) (x : ℝ) :
    coordPayoff M 1 x - coordPayoff M 0 x =
      ((M 0 1 - M 1 1) / antiCoordEqProb M) * (x - antiCoordEqProb M) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hbd : M 0 1 - M 1 1 ≠ 0 := by linarith
  have hp : antiCoordEqProb M ≠ 0 := (antiCoordEqProb_mem_Ioo hM).1.ne'
  have hden : M 1 0 - M 0 0 + M 0 1 - M 1 1 ≠ 0 := by linarith
  simp only [coordPayoff_one, coordPayoff_zero, antiCoordEqProb_def]
  field_simp [hbd, hp, hden]; ring

/-- At equilibrium probability $p$, both strategies yield equal payoff. -/
theorem coordPayoff_at_antiCoordEqProb {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    coordPayoff M 0 (antiCoordEqProb M) = coordPayoff M 1 (antiCoordEqProb M) := by
  linarith [coordPayoff_sub_eq hM (antiCoordEqProb M)]

/-- Strategy $A$ earns weakly less than strategy $B$ iff $p \le x$. -/
theorem coordPayoff_zero_le_one_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (x : ℝ) : coordPayoff M 0 x ≤ coordPayoff M 1 x ↔ antiCoordEqProb M ≤ x := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr hdb) (antiCoordEqProb_mem_Ioo hM).1
  rw [← sub_nonneg, coordPayoff_sub_eq hM x, mul_nonneg_iff_of_pos_left hK, sub_nonneg]

/-- Strategy $B$ earns weakly less than strategy $A$ iff $x \le p$. -/
theorem coordPayoff_one_le_zero_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (x : ℝ) : coordPayoff M 1 x ≤ coordPayoff M 0 x ↔ x ≤ antiCoordEqProb M := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr hdb) (antiCoordEqProb_mem_Ioo hM).1
  rw [← sub_nonpos, coordPayoff_sub_eq hM x, ← neg_nonneg, ← mul_neg,
    mul_nonneg_iff_of_pos_left hK, neg_nonneg, sub_nonpos]

/-- Strategy $A$ earns strictly less than strategy $B$ iff $p < x$. -/
theorem coordPayoff_zero_lt_one_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (x : ℝ) : coordPayoff M 0 x < coordPayoff M 1 x ↔ antiCoordEqProb M < x := by
  rw [← not_le, coordPayoff_one_le_zero_iff hM x, not_le]

/-- Strategy $B$ earns strictly less than strategy $A$ iff $x < p$. -/
theorem coordPayoff_one_lt_zero_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (x : ℝ) : coordPayoff M 1 x < coordPayoff M 0 x ↔ x < antiCoordEqProb M := by
  rw [← not_le, coordPayoff_zero_le_one_iff hM x, not_le]

/-- **Unique symmetric mixed Nash equilibrium**: `fun _ ↦ σ` is a mixed Nash equilibrium of
`twoPlayerSymmGame M` iff $\sigma = \mathbf{p}$ (`antiCoordEqSimplex M hM`). -/
theorem isMixedNashEquilibrium_twoPlayerSymmGame_const_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (twoPlayerSymmGame M) (fun _ ↦ σ) ↔
      σ = antiCoordEqSimplex M hM := by
  have hmean : ∀ i : Fin 2,
      mixedPayoff (twoPlayerSymmGame M) i (fun _ ↦ σ) = meanPayoff M σ := fun i ↦ by
    nth_rw 1 [← Function.update_eq_self i (fun _ ↦ σ)]
    rw [mixedPayoff_update_eq_sum]
    simp_rw [mixedPayoff_twoPlayerSymmGame_update_single, meanPayoff_def]
  rw [isMixedNashEquilibrium_iff_pure]
  simp_rw [mixedPayoff_twoPlayerSymmGame_update_single, hmean, meanPayoff_def,
    Fin.sum_univ_two, strategyPayoff_eq_coordPayoff]
  have hσ1 : σ.weights 1 = 1 - σ.weights 0 := by linarith [σ.total_fin_two]
  have hp := antiCoordEqProb_mem_Ioo hM
  constructor
  · intro h
    set x := σ.weights 0
    have hx0 : 0 ≤ x := σ.weights_nonneg 0; have hx1 : x ≤ 1 := σ.weights_apply_le_one 0
    have h0 := h 0 0; have h1 := h 0 1; rw [hσ1] at h0 h1
    rcases lt_trichotomy x (antiCoordEqProb M) with hlt | heq | hgt
    · have hu := (coordPayoff_one_lt_zero_iff hM x).mpr hlt
      have h1x : 0 < 1 - x := by linarith [hp.2]
      nlinarith
    · rw [← toSimplex_weights_zero_eq σ]
      exact (toSimplex_eq_iff ⟨hx0, hx1⟩ (antiCoordEqProb_mem_Icc hM)).mpr heq
    · have hu := (coordPayoff_zero_lt_one_iff hM x).mpr hgt
      have hxpos : 0 < x := lt_trans hp.1 hgt
      nlinarith
  · rintro rfl _ b
    have hu := coordPayoff_at_antiCoordEqProb hM
    rw [antiCoordEqSimplex_weights_zero, antiCoordEqSimplex_weights_one]
    revert b; rw [Fin.forall_fin_two]; simp only [hu]; constructor <;> linarith

end SimplexAndPayoffs

/-! ### Section 2: Revision protocols and inflow-outflow game dynamics -/

section RevisionProtocolsAndDynamics

/-- Conditional imitation rates $r_{ij}$ form an **imitative revision protocol** for $M$ if on
$[0, 1]$ each $r_{ij}$ is nonnegative, Lipschitz continuous, and satisfies monotone net rates. -/
def IsImitativeProtocol (M : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → Fin 2 → ℝ → ℝ) : Prop :=
  (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r i j x) ∧
  (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (r i j) (Icc (0 : ℝ) 1)) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ i j k : Fin 2,
    coordPayoff M i x ≤ coordPayoff M j x ↔ r k i x - r i k x ≤ r k j x - r j k x)

/-- Definitional equality for `GameTheory.IsImitativeProtocol`. -/
theorem isImitativeProtocol_def (M : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → Fin 2 → ℝ → ℝ) :
    IsImitativeProtocol M r =
      ((∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r i j x) ∧
       (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (r i j) (Icc (0 : ℝ) 1)) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, ∀ i j k : Fin 2,
         coordPayoff M i x ≤ coordPayoff M j x ↔ r k i x - r i k x ≤ r k j x - r j k x)) := rfl

/-- Nonnegativity of an imitative protocol on $[0, 1]$. -/
theorem IsImitativeProtocol.nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ r i j x := hr.1 i j x hx

/-- Lipschitz continuity of an imitative protocol on $[0, 1]$. -/
theorem IsImitativeProtocol.lipschitzOnWith {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) (i j : Fin 2) :
    ∃ K : NNReal, LipschitzOnWith K (r i j) (Icc (0 : ℝ) 1) := hr.2.1 i j

/-- Monotone net conditional imitation rate condition on $[0, 1]$. -/
theorem IsImitativeProtocol.monotone_net {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (i j k : Fin 2) :
    coordPayoff M i x ≤ coordPayoff M j x ↔ r k i x - r i k x ≤ r k j x - r j k x :=
  hr.2.2 x hx i j k

/-- Two-strategy characterization of `IsImitativeProtocol` eliminating $k$. -/
theorem isImitativeProtocol_iff_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} :
    IsImitativeProtocol M r ↔
      (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r i j x) ∧
      (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (r i j) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (coordPayoff M 0 x ≤ coordPayoff M 1 x ↔ r 1 0 x ≤ r 0 1 x) ∧
        (coordPayoff M 1 x ≤ coordPayoff M 0 x ↔ r 0 1 x ≤ r 1 0 x)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor
  · intro h
    exact ⟨by simpa only [sub_self, sub_nonneg] using h 0 1 0,
      by simpa only [sub_self, sub_nonpos] using h 1 0 0⟩
  · rintro ⟨h01, h10⟩ i j k
    revert i j k; simp only [Fin.forall_fin_two, sub_self]
    refine ⟨⟨⟨by simp, by simp⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩⟩⟩
    · rwa [sub_nonneg]
    · rwa [sub_nonpos]
    · rwa [sub_nonpos]
    · rwa [sub_nonneg]

/-- Characterization of `IsImitativeProtocol` for an anti-coordination matrix via $p$. -/
theorem isImitativeProtocol_iff_of_isAntiCoordMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {r : Fin 2 → Fin 2 → ℝ → ℝ} :
    IsImitativeProtocol M r ↔
      (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r i j x) ∧
      (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (r i j) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (x < antiCoordEqProb M → r 0 1 x < r 1 0 x) ∧
        (x = antiCoordEqProb M → r 1 0 x = r 0 1 x) ∧
        (antiCoordEqProb M < x → r 1 0 x < r 0 1 x)) := by
  rw [isImitativeProtocol_iff_fin_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [coordPayoff_zero_le_one_iff hM, coordPayoff_one_le_zero_iff hM]
  constructor
  · rintro ⟨h01, h10⟩
    refine ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ hlt.not_ge (h01.mpr hge),
      fun heq ↦ le_antisymm (h01.mp heq.ge) (h10.mp heq.le),
      fun hgt ↦ lt_of_not_ge fun hge ↦ hgt.not_ge (h10.mpr hge)⟩
  · rintro ⟨hlt, heq, hgt⟩
    refine ⟨⟨fun hpx ↦ ?_, fun hrle ↦ by_contra fun hn ↦ (hlt (lt_of_not_ge hn)).not_ge hrle⟩,
      ⟨fun hxp ↦ ?_, fun hrle ↦ by_contra fun hn ↦ (hgt (lt_of_not_ge hn)).not_ge hrle⟩⟩
    · rcases eq_or_lt_of_le hpx with rfl | hpx'; exacts [(heq rfl).le, (hgt hpx').le]
    · rcases eq_or_lt_of_le hxp with rfl | hxp'; exacts [(heq rfl).ge, (hlt hxp').le]

/-- Below equilibrium ($x < p$), an imitative protocol satisfies $r_{AB}(x) < r_{BA}(x)$. -/
theorem IsImitativeProtocol.r01_lt_r10_of_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hlt : x < antiCoordEqProb M) : r 0 1 x < r 1 0 x :=
  ((isImitativeProtocol_iff_of_isAntiCoordMatrix hM).mp hr).2.2 x hx |>.1 hlt

/-- At equilibrium ($x = p$), an imitative protocol satisfies $r_{BA}(p) = r_{AB}(p)$. -/
theorem IsImitativeProtocol.r10_eq_r01_at_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (heq : x = antiCoordEqProb M) : r 1 0 x = r 0 1 x :=
  ((isImitativeProtocol_iff_of_isAntiCoordMatrix hM).mp hr).2.2 x hx |>.2.1 heq

/-- Above equilibrium ($p < x$), an imitative protocol satisfies $r_{BA}(x) < r_{AB}(x)$. -/
theorem IsImitativeProtocol.r10_lt_r01_of_gt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hgt : antiCoordEqProb M < x) : r 1 0 x < r 0 1 x :=
  ((isImitativeProtocol_iff_of_isAntiCoordMatrix hM).mp hr).2.2 x hx |>.2.2 hgt

/-- Conditional switch rate $\rho_{ij}(x) = x_j r_{ij}(x)$ induced by an imitative protocol. -/
def imitativeSwitchRate (r : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  (if j = 0 then x else 1 - x) * r i j x

/-- Definitional equality for `GameTheory.imitativeSwitchRate`. -/
theorem imitativeSwitchRate_def (r : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (x : ℝ) :
    imitativeSwitchRate r i j x = (if j = 0 then x else 1 - x) * r i j x := rfl

/-- Pointwise evaluation of `GameTheory.imitativeSwitchRate`. -/
@[simp, grind =]
theorem imitativeSwitchRate_apply (r : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (x : ℝ) :
    imitativeSwitchRate r i j x = (if j = 0 then x else 1 - x) * r i j x := rfl

/-- Conditional switch rates $\rho_{ij}$ form an **innovative revision protocol** for $M$ if on
$[0, 1]$ each $\rho_{ij}$ is nonnegative, Lipschitz, and has sign $\mathrm{sgn}([u_j - u_i]_+)$. -/
def IsInnovativeProtocol (M : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → Fin 2 → ℝ → ℝ) : Prop :=
  (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ i j x) ∧
  (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1)) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 2,
    Real.sign (ρ i j x) = Real.sign (max (coordPayoff M j x - coordPayoff M i x) 0))

/-- Definitional equality for `GameTheory.IsInnovativeProtocol`. -/
theorem isInnovativeProtocol_def (M : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → Fin 2 → ℝ → ℝ) :
    IsInnovativeProtocol M ρ =
      ((∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ i j x) ∧
       (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1)) ∧
       (∀ x ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 2,
         Real.sign (ρ i j x) = Real.sign (max (coordPayoff M j x - coordPayoff M i x) 0))) := rfl

/-- Nonnegativity of an innovative protocol on $[0, 1]$. -/
theorem IsInnovativeProtocol.nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ ρ i j x := hρ.1 i j x hx

/-- Lipschitz continuity of an innovative protocol on $[0, 1]$. -/
theorem IsInnovativeProtocol.lipschitzOnWith {M : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ) (i j : Fin 2) :
    ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1) := hρ.2.1 i j

/-- Sign condition of an innovative protocol on $[0, 1]$. -/
theorem IsInnovativeProtocol.sign_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (i j : Fin 2) :
    Real.sign (ρ i j x) = Real.sign (max (coordPayoff M j x - coordPayoff M i x) 0) :=
  hρ.2.2 x hx i j

private lemma sign_eq_sign_max_zero_iff {a b : ℝ} (ha : 0 ≤ a) :
    Real.sign a = Real.sign (max b 0) ↔ (b ≤ 0 → a = 0) ∧ (0 < b → 0 < a) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right hb, Real.sign_zero, Real.sign_eq_zero_iff]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun hp ↦ absurd hp hb.not_gt⟩, fun h ↦ h.1 hb⟩
  · rw [max_eq_left hb.le, Real.sign_of_pos hb]
    refine ⟨fun h ↦ ⟨fun hle ↦ absurd hle hb.not_ge, fun _ ↦ ha.lt_of_ne fun h0 ↦ ?_⟩,
      fun h ↦ Real.sign_of_pos (h.2 hb)⟩
    rw [← h0, Real.sign_zero] at h; norm_num at h

/-- Characterization of `IsInnovativeProtocol` for an anti-coordination matrix via $p$. -/
theorem isInnovativeProtocol_iff_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {ρ : Fin 2 → Fin 2 → ℝ → ℝ} :
    IsInnovativeProtocol M ρ ↔
      (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ i j x) ∧
      (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ρ 0 0 x = 0 ∧ ρ 1 1 x = 0 ∧
        (x < antiCoordEqProb M → ρ 0 1 x = 0 ∧ 0 < ρ 1 0 x) ∧
        (x = antiCoordEqProb M → ρ 0 1 x = 0 ∧ ρ 1 0 x = 0) ∧
        (antiCoordEqProb M < x → 0 < ρ 0 1 x ∧ ρ 1 0 x = 0)) := by
  constructor
  · intro hρ; refine ⟨hρ.1, hρ.2.1, fun x hx ↦ ?_⟩
    have h01 := (sign_eq_sign_max_zero_iff (hρ.nonneg 0 1 hx)).mp (hρ.sign_eq hx 0 1)
    have h10 := (sign_eq_sign_max_zero_iff (hρ.nonneg 1 0 hx)).mp (hρ.sign_eq hx 1 0)
    rw [sub_nonpos, coordPayoff_one_le_zero_iff hM, sub_pos, coordPayoff_zero_lt_one_iff hM] at h01
    rw [sub_nonpos, coordPayoff_zero_le_one_iff hM, sub_pos, coordPayoff_one_lt_zero_iff hM] at h10
    exact ⟨by simpa using hρ.sign_eq hx 0 0, by simpa using hρ.sign_eq hx 1 1,
      fun hlt ↦ ⟨h01.1 hlt.le, h10.2 hlt⟩, fun heq ↦ ⟨h01.1 heq.le, h10.1 heq.ge⟩,
      fun hgt ↦ ⟨h01.2 hgt, h10.1 hgt.le⟩⟩
  · rintro ⟨hnn, hlip, hcond⟩; refine ⟨hnn, hlip, fun x hx i j ↦ ?_⟩
    obtain ⟨h00, h11, hlt, heq, hgt⟩ := hcond x hx
    rw [sign_eq_sign_max_zero_iff (hnn i j x hx)]
    fin_cases i <;> fin_cases j
    · simp [h00]
    · refine ⟨fun hsub ↦ ?_, fun hsub ↦ (hgt ((coordPayoff_zero_lt_one_iff hM x).mp
        (sub_pos.mp hsub))).1⟩
      rcases eq_or_lt_of_le ((coordPayoff_one_le_zero_iff hM x).mp (sub_nonpos.mp hsub))
        with rfl | hxp
      exacts [(heq rfl).1, (hlt hxp).1]
    · refine ⟨fun hsub ↦ ?_, fun hsub ↦ (hlt ((coordPayoff_one_lt_zero_iff hM x).mp
        (sub_pos.mp hsub))).2⟩
      rcases eq_or_lt_of_le ((coordPayoff_zero_le_one_iff hM x).mp (sub_nonpos.mp hsub))
        with rfl | hpx
      exacts [(heq rfl).2, (hgt hpx).2]
    · simp [h11]

/-- Below equilibrium ($x < p$), an innovative protocol has $\rho_{AB}(x) = 0 < \rho_{BA}(x)$. -/
theorem IsInnovativeProtocol.eq_zero_and_pos_of_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hlt : x < antiCoordEqProb M) : ρ 0 1 x = 0 ∧ 0 < ρ 1 0 x :=
  ((isInnovativeProtocol_iff_fin_two hM).mp hρ).2.2 x hx |>.2.2.1 hlt

/-- At equilibrium ($x = p$), an innovative protocol has $\rho_{AB}(p) = \rho_{BA}(p) = 0$. -/
theorem IsInnovativeProtocol.eq_zero_at_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (heq : x = antiCoordEqProb M) : ρ 0 1 x = 0 ∧ ρ 1 0 x = 0 :=
  ((isInnovativeProtocol_iff_fin_two hM).mp hρ).2.2 x hx |>.2.2.2.1 heq

/-- Above equilibrium ($p < x$), an innovative protocol has $\rho_{BA}(x) = 0 < \rho_{AB}(x)$. -/
theorem IsInnovativeProtocol.pos_and_eq_zero_of_gt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hgt : antiCoordEqProb M < x) : 0 < ρ 0 1 x ∧ ρ 1 0 x = 0 :=
  ((isInnovativeProtocol_iff_fin_two hM).mp hρ).2.2 x hx |>.2.2.2.2 hgt

private lemma lipschitzOnWith_reflect_comp {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f (Icc (0 : ℝ) 1)) :
    LipschitzOnWith K (fun x ↦ f (1 - x)) (Icc (0 : ℝ) 1) := fun x hx y hy ↦ by
  have h := hf ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩ ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  have hdist : edist (1 - x) (1 - y) = edist x y := by
    simp only [edist_dist, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  simpa only [hdist] using h

/-- Dual-game transfer for `IsImitativeProtocol` under strategy reversal $x \mapsto 1 - x$. -/
theorem isImitativeProtocol_dualMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r r_tilde : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r)
    (hsym : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, r_tilde i j x = r (1 - i) (1 - j) (1 - x)) :
    IsImitativeProtocol (dualMatrix M) r_tilde := by
  refine ⟨fun i j x hx ↦ ?_, fun i j ↦ ?_, fun x hx i j k ↦ ?_⟩
  · rw [hsym i j x hx]
    exact hr.nonneg (1 - i) (1 - j) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  · obtain ⟨K, hK⟩ := hr.lipschitzOnWith (1 - i) (1 - j)
    exact ⟨K, fun x hx y hy ↦ by
      rw [hsym i j x hx, hsym i j y hy]; exact lipschitzOnWith_reflect_comp hK hx hy⟩
  · rw [coordPayoff_dualMatrix, coordPayoff_dualMatrix, hsym k i x hx, hsym i k x hx,
      hsym k j x hx, hsym j k x hx]
    exact hr.monotone_net ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩ (1 - i) (1 - j) (1 - k)

/-- Dual-game transfer for `IsInnovativeProtocol` under strategy reversal $x \mapsto 1 - x$. -/
theorem isInnovativeProtocol_dualMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ ρ_tilde : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    (hsym : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, ρ_tilde i j x = ρ (1 - i) (1 - j) (1 - x)) :
    IsInnovativeProtocol (dualMatrix M) ρ_tilde := by
  refine ⟨fun i j x hx ↦ ?_, fun i j ↦ ?_, fun x hx i j ↦ ?_⟩
  · rw [hsym i j x hx]
    exact hρ.nonneg (1 - i) (1 - j) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  · obtain ⟨K, hK⟩ := hρ.lipschitzOnWith (1 - i) (1 - j)
    exact ⟨K, fun x hx y hy ↦ by
      rw [hsym i j x hx, hsym i j y hy]; exact lipschitzOnWith_reflect_comp hK hx hy⟩
  · rw [hsym i j x hx, coordPayoff_dualMatrix, coordPayoff_dualMatrix]
    exact hρ.sign_eq ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩ (1 - i) (1 - j)

/-- Conditional imitation rate $r_{ij}(x) = [u_j(x) - u_i(x)]_+$ of the PPI protocol. -/
def ppiRate (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  max (coordPayoff M j x - coordPayoff M i x) 0

/-- Definitional equality for `GameTheory.ppiRate`. -/
theorem ppiRate_def (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) :
    ppiRate M i j x = max (coordPayoff M j x - coordPayoff M i x) 0 := rfl

/-- Pointwise evaluation of `GameTheory.ppiRate`. -/
@[simp, grind =]
theorem ppiRate_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) :
    ppiRate M i j x = max (coordPayoff M j x - coordPayoff M i x) 0 := rfl

private lemma lipschitzOnWith_max_payoff_diff (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun x ↦ max (coordPayoff M j x - coordPayoff M i x) 0) (Icc (0 : ℝ) 1) := by
  let slope : ℝ := (M j 0 - M j 1) - (M i 0 - M i 1)
  refine ⟨‖slope‖₊, fun x _ y _ ↦ ?_⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := coordPayoff M j x - coordPayoff M i x
  set b := coordPayoff M j y - coordPayoff M i y
  have hdiff : a - b = slope * (x - y) := by simp only [a, b, coordPayoff_eq_linear, slope]; ring
  have hmax : |max a 0 - max b 0| ≤ |a - b| := by
    rw [abs_le]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · simp only [max_eq_right ha, max_eq_left hb, zero_sub]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · simp only [max_eq_left ha, max_eq_right hb, sub_zero]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · simp only [max_eq_left ha, max_eq_left hb]
      exact ⟨neg_le.mp (neg_le_abs (a - b)), le_abs_self (a - b)⟩
  calc |max a 0 - max b 0| ≤ |a - b| := hmax
    _ = |slope * (x - y)| := by rw [hdiff]
    _ = (‖slope‖₊ : ℝ) * |x - y| := by rw [abs_mul]; rfl

/-- The PPI conditional imitation rates satisfy `IsImitativeProtocol M` for every $M$. -/
theorem isImitativeProtocol_ppiRate (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsImitativeProtocol M (ppiRate M) := by
  refine ⟨fun _ _ _ _ ↦ le_max_right _ _, fun i j ↦ lipschitzOnWith_max_payoff_diff M i j, ?_⟩
  intro x _ i j k
  have hnet (a b : Fin 2) : ppiRate M b a x - ppiRate M a b x =
      coordPayoff M a x - coordPayoff M b x := by
    simp only [ppiRate_apply]
    rcases le_total (coordPayoff M a x) (coordPayoff M b x) with h | h <;>
      simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
  rw [hnet i k, hnet j k]; constructor <;> intro h <;> linarith

/-- Conditional switch rate $\rho_{ij}(x) = [u_j(x) - u_i(x)]_+$ of the PC protocol. -/
def pcRate (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  max (coordPayoff M j x - coordPayoff M i x) 0

/-- Definitional equality for `GameTheory.pcRate`. -/
theorem pcRate_def (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) :
    pcRate M i j x = max (coordPayoff M j x - coordPayoff M i x) 0 := rfl

/-- Pointwise evaluation of `GameTheory.pcRate`. -/
@[simp, grind =]
theorem pcRate_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) :
    pcRate M i j x = max (coordPayoff M j x - coordPayoff M i x) 0 := rfl

/-- The PC conditional switch rates satisfy `IsInnovativeProtocol M` for every $M$. -/
theorem isInnovativeProtocol_pcRate (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsInnovativeProtocol M (pcRate M) :=
  ⟨fun _ _ _ _ ↦ le_max_right _ _, fun i j ↦ lipschitzOnWith_max_payoff_diff M i j,
    fun _ _ _ _ ↦ rfl⟩

/-- Discrete-time inflow-outflow step for strategy $i$ at simplex state $\sigma$. -/
def inflowOutflowStep (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  let x := σ.weights 0
  σ.weights i + δ * ((∑ j ∈ Finset.univ.erase i, σ.weights j * ρ j i x) -
    σ.weights i * ∑ j ∈ Finset.univ.erase i, ρ i j x)

/-- Definitional equality for `GameTheory.inflowOutflowStep`. -/
theorem inflowOutflowStep_def (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) : inflowOutflowStep ρ δ σ i =
    let x := σ.weights 0; σ.weights i + δ * ((∑ j ∈ Finset.univ.erase i, σ.weights j * ρ j i x) -
      σ.weights i * ∑ j ∈ Finset.univ.erase i, ρ i j x) := rfl

/-- One-dimensional discrete-time update map $F(x) = x + \delta ((1 - x)\rho_{BA}(x) -
x\rho_{AB}(x))$. -/
def updateMap (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ x : ℝ) : ℝ :=
  x + δ * ((1 - x) * ρ 1 0 x - x * ρ 0 1 x)

/-- Definitional equality for `GameTheory.updateMap`. -/
theorem updateMap_def (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ x : ℝ) :
    updateMap ρ δ x = x + δ * ((1 - x) * ρ 1 0 x - x * ρ 0 1 x) := rfl

/-- One-dimensional discrete-time imitative update map
$F(x) = x(1 + \delta(1 - x)(r_{BA}(x) - r_{AB}(x)))$. -/
def imitUpdateMap (r : Fin 2 → Fin 2 → ℝ → ℝ) (δ x : ℝ) : ℝ :=
  x * (1 + δ * (1 - x) * (r 1 0 x - r 0 1 x))

/-- Definitional equality for `GameTheory.imitUpdateMap`. -/
theorem imitUpdateMap_def (r : Fin 2 → Fin 2 → ℝ → ℝ) (δ x : ℝ) :
    imitUpdateMap r δ x = x * (1 + δ * (1 - x) * (r 1 0 x - r 0 1 x)) := rfl

/-- `updateMap` applied to `imitativeSwitchRate r` agrees identically with `imitUpdateMap r`. -/
@[simp]
theorem updateMap_imitativeSwitchRate (r : Fin 2 → Fin 2 → ℝ → ℝ) (δ x : ℝ) :
    updateMap (imitativeSwitchRate r) δ x = imitUpdateMap r δ x := by
  simp only [updateMap_def, imitativeSwitchRate_apply, imitUpdateMap_def, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, ↓reduceIte]
  ring

/-- The $0$-coordinate of `inflowOutflowStep` coincides with `updateMap ρ δ (σ.weights 0)`. -/
theorem inflowOutflowStep_zero_eq_updateMap (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    inflowOutflowStep ρ δ σ 0 = updateMap ρ δ (σ.weights 0) := by
  have hσ1 : σ.weights 1 = 1 - σ.weights 0 := by linarith [σ.total_fin_two]
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [inflowOutflowStep_def, herase]; simp [updateMap_def, hσ1]

/-- The $1$-coordinate of `inflowOutflowStep` equals `1 - updateMap ρ δ (σ.weights 0)`. -/
theorem inflowOutflowStep_one_eq_one_sub_updateMap (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    inflowOutflowStep ρ δ σ 1 = 1 - updateMap ρ δ (σ.weights 0) := by
  have hσ1 : σ.weights 1 = 1 - σ.weights 0 := by linarith [σ.total_fin_two]
  have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [inflowOutflowStep_def, herase]; simp [hσ1, updateMap_def]; ring

/-- Induced discrete-time self-map on `Convexity.StdSimplex ℝ (Fin 2)`. -/
noncomputable def simplexUpdateMap (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) : Convexity.StdSimplex ℝ (Fin 2) :=
  toSimplex (updateMap ρ δ (σ.weights 0))
    (hmaps ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩)

/-- Definitional equality for `GameTheory.simplexUpdateMap`. -/
theorem simplexUpdateMap_def (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) : simplexUpdateMap ρ δ hmaps σ =
    toSimplex (updateMap ρ δ (σ.weights 0))
      (hmaps ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩) := rfl

/-- The weights of `simplexUpdateMap` match `inflowOutflowStep` on both coordinates. -/
theorem simplexUpdateMap_weights (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    (simplexUpdateMap ρ δ hmaps σ).weights i = inflowOutflowStep ρ δ σ i := by
  revert i; rw [Fin.forall_fin_two]
  exact ⟨by rw [simplexUpdateMap_def, toSimplex_weights_zero, inflowOutflowStep_zero_eq_updateMap],
    by rw [simplexUpdateMap_def, toSimplex_weights_one, inflowOutflowStep_one_eq_one_sub_updateMap]⟩

/-- Conjugacy between `simplexUpdateMap` and `updateMap` via `simplexHomeomorphIcc`. -/
theorem simplexHomeomorphIcc_simplexUpdateMap (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphIcc (simplexUpdateMap ρ δ hmaps σ) : ℝ) =
      updateMap ρ δ (simplexHomeomorphIcc σ : ℝ) := by simp [simplexUpdateMap_def]

/-- Piecewise form of `updateMap` for an innovative protocol on an anti-coordination game. -/
theorem innovUpdateMap_eq_cases {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    updateMap ρ δ x =
      if x < antiCoordEqProb M then x + δ * (1 - x) * ρ 1 0 x else x * (1 - δ * ρ 0 1 x) := by
  rw [updateMap_def]
  split_ifs with hlt
  · rw [(hρ.eq_zero_and_pos_of_lt hM hx hlt).1]; ring
  · have h10 : ρ 1 0 x = 0 := by
      rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      exacts [(hρ.eq_zero_at_eq hM hx rfl).2, (hρ.pos_and_eq_zero_of_gt hM hx hgt).2]
    rw [h10]; ring

/-- **Unique fixed point of innovative dynamics**: for $\delta > 0$, fixed points in $[0, 1]$
are uniquely $p$. -/
theorem fixedPt_innovUpdateMap_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ) {δ : ℝ} (hδ : 0 < δ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    updateMap ρ δ x = x ↔ x = antiCoordEqProb M := by
  have hp := antiCoordEqProb_mem_Ioo hM
  rw [innovUpdateMap_eq_cases hM hρ δ hx]
  split_ifs with hlt
  · refine ⟨fun hfix ↦ ?_, fun heq ↦ absurd heq hlt.ne⟩
    have hpos : 0 < δ * (1 - x) * ρ 1 0 x :=
      mul_pos (mul_pos hδ (by linarith [hp.2])) (hρ.eq_zero_and_pos_of_lt hM hx hlt).2
    linarith
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · simp [(hρ.eq_zero_at_eq hM hx rfl).1]
    · refine ⟨fun hfix ↦ ?_, fun heq ↦ absurd heq hgt.ne'⟩
      have hpos : 0 < δ * x * ρ 0 1 x :=
        mul_pos (mul_pos hδ (lt_trans hp.1 hgt)) (hρ.pos_and_eq_zero_of_gt hM hx hgt).1
      linarith

/-- **Fixed points of imitative dynamics**: for $\delta > 0$, fixed points in $[0, 1]$ are
precisely $0$, $p$, and $1$. -/
theorem fixedPt_imitUpdateMap_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) {δ : ℝ} (hδ : 0 < δ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    imitUpdateMap r δ x = x ↔ x = 0 ∨ x = antiCoordEqProb M ∨ x = 1 := by
  rw [imitUpdateMap_def]
  constructor
  · intro hfix
    have h0 : δ * x * (1 - x) * (r 1 0 x - r 0 1 x) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h0' | hr_eq
    · rcases mul_eq_zero.mp h0' with h0'' | h1x
      · rcases mul_eq_zero.mp h0'' with hδ0 | hx0
        exacts [absurd hδ0 hδ.ne', Or.inl hx0]
      · exact Or.inr (Or.inr (by linarith))
    · refine Or.inr (Or.inl ?_)
      rcases lt_trichotomy x (antiCoordEqProb M) with hlt | heq | hgt
      · exact absurd (by linarith : r 1 0 x = r 0 1 x) (hr.r01_lt_r10_of_lt hM hx hlt).ne'
      · exact heq
      · exact absurd (by linarith : r 1 0 x = r 0 1 x) (hr.r10_lt_r01_of_gt hM hx hgt).ne
  · rintro (rfl | rfl | rfl) <;> [simp; (rw [hr.r10_eq_r01_at_eq hM hx rfl]; ring); ring]

end RevisionProtocolsAndDynamics

end GameTheory

namespace Dynamics

open _root_.Dynamics

/-! ### Section 3: Stability of fixed points, Li–Yorke chaos, Proposition 1, and conjugacy -/

section StabilityAndLiYorke

/-- A fixed point $p \in S$ of $f$ is **attracting on $S$** if some open neighborhood $U \ni p$
satisfies $f(S \cap U) \subseteq S \cap U$ and $f^{[n]}(y) \to p$ for all $y \in S \cap U$. -/
def IsAttractingFixedPtOn (f : ℝ → ℝ) (S : Set ℝ) (p : ℝ) : Prop :=
  p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
    MapsTo f (S ∩ U) (S ∩ U) ∧ ∀ y ∈ S ∩ U, Tendsto (fun n ↦ f^[n] y) atTop (𝓝 p)

/-- Definitional equality for `Dynamics.IsAttractingFixedPtOn`. -/
theorem isAttractingFixedPtOn_def (f : ℝ → ℝ) (S : Set ℝ) (p : ℝ) :
    IsAttractingFixedPtOn f S p =
      (p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
        MapsTo f (S ∩ U) (S ∩ U) ∧ ∀ y ∈ S ∩ U, Tendsto (fun n ↦ f^[n] y) atTop (𝓝 p)) := rfl

/-- Logical characterization of `Dynamics.IsAttractingFixedPtOn`. -/
@[grind =]
theorem isAttractingFixedPtOn_iff {f : ℝ → ℝ} {S : Set ℝ} {p : ℝ} :
    IsAttractingFixedPtOn f S p ↔
      p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
        MapsTo f (S ∩ U) (S ∩ U) ∧ ∀ y ∈ S ∩ U, Tendsto (fun n ↦ f^[n] y) atTop (𝓝 p) := Iff.rfl

/-- A fixed point $p \in S$ of $f$ is **repelling on $S$** if some open neighborhood $U \ni p$
has every $y \in (S \cap U) \setminus \{p\}$ eventually leaving $S \cap U$ under iteration. -/
def IsRepellingFixedPtOn (f : ℝ → ℝ) (S : Set ℝ) (p : ℝ) : Prop :=
  p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
    ∀ y ∈ S ∩ U, y ≠ p → ∃ n : ℕ, f^[n] y ∉ S ∩ U

/-- Definitional equality for `Dynamics.IsRepellingFixedPtOn`. -/
theorem isRepellingFixedPtOn_def (f : ℝ → ℝ) (S : Set ℝ) (p : ℝ) :
    IsRepellingFixedPtOn f S p =
      (p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
        ∀ y ∈ S ∩ U, y ≠ p → ∃ n : ℕ, f^[n] y ∉ S ∩ U) := rfl

/-- Logical characterization of `Dynamics.IsRepellingFixedPtOn`. -/
@[grind =]
theorem isRepellingFixedPtOn_iff {f : ℝ → ℝ} {S : Set ℝ} {p : ℝ} :
    IsRepellingFixedPtOn f S p ↔
      p ∈ S ∧ f p = p ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
        ∀ y ∈ S ∩ U, y ≠ p → ∃ n : ℕ, f^[n] y ∉ S ∩ U := Iff.rfl

private lemma exists_pos_abs_sub_le_within {f : ℝ → ℝ} {p L c : ℝ} {s : Set ℝ}
    (hp : f p = p) (hL : |L| < c) (hder : HasDerivWithinAt f L s p) :
    ∃ δ > 0, ∀ y ∈ Metric.ball p δ ∩ s, y ≠ p → |f y - p| ≤ c * |y - p| := by
  have hev := (Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hder))
    (c - |L|) (sub_pos.mpr hL)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun y hy hne ↦ ?_⟩
  have hlt : |slope f p y - L| < c - |L| := by simpa [Real.dist_eq] using hball ⟨hy.1, hy.2, hne⟩
  have hslope_abs : |slope f p y| ≤ c := by linarith [abs_sub_abs_le_abs_sub (slope f p y) L]
  rw [slope_def_field, hp, abs_div] at hslope_abs
  rwa [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hslope_abs

private lemma exists_pos_le_abs_sub_within {f : ℝ → ℝ} {p L c : ℝ} {s : Set ℝ}
    (hp : f p = p) (hc : c < |L|) (hder : HasDerivWithinAt f L s p) :
    ∃ δ > 0, ∀ y ∈ Metric.ball p δ ∩ s, y ≠ p → c * |y - p| ≤ |f y - p| := by
  have hev := (Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hder))
    (|L| - c) (sub_pos.mpr hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun y hy hne ↦ ?_⟩
  have hlt : |slope f p y - L| < |L| - c := by simpa [Real.dist_eq] using hball ⟨hy.1, hy.2, hne⟩
  have hslope_abs : c ≤ |slope f p y| := by
    have htri := abs_sub_abs_le_abs_sub L (slope f p y); rw [abs_sub_comm] at htri; linarith
  rw [slope_def_field, hp, abs_div] at hslope_abs
  rwa [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hslope_abs

/-- **One-sided derivative criterion for attracting fixed points** on $(0, 1) \subset [0, 1]$. -/
theorem isAttractingFixedPtOn_Icc_of_abs_derivWithin_lt_one {f : ℝ → ℝ} {p L₁ L₂ : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hL₁ : HasDerivWithinAt f L₁ (Iio p) p) (hL₂ : HasDerivWithinAt f L₂ (Ioi p) p)
    (habs₁ : |L₁| < 1) (habs₂ : |L₂| < 1) :
    IsAttractingFixedPtOn f (Icc (0 : ℝ) 1) p := by
  let c : ℝ := (max |L₁| |L₂| + 1) / 2
  have hc_def : c = (max |L₁| |L₂| + 1) / 2 := rfl
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by rw [hc_def]; linarith [max_lt habs₁ habs₂]
  have h1c : |L₁| < c := by rw [hc_def]; linarith [le_max_left |L₁| |L₂|, max_lt habs₁ habs₂]
  have h2c : |L₂| < c := by rw [hc_def]; linarith [le_max_right |L₁| |L₂|, max_lt habs₁ habs₂]
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := exists_pos_abs_sub_le_within hfp h1c hL₁
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := exists_pos_abs_sub_le_within hfp h2c hL₂
  let δ : ℝ := min (min δ₁ δ₂) (min p (1 - p))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hp_mem.1 (sub_pos.mpr hp_mem.2))
  have hδ_sub : ∀ y ∈ Metric.ball p δ, y ∈ Icc (0 : ℝ) 1 ∧ |f y - p| ≤ c * |y - p| := by
    intro y hy
    have hy_abs : |y - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hp0 : |y - p| < p := hy_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hp1 : |y - p| < 1 - p := hy_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hp0 hp1
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases lt_trichotomy y p with hlt | rfl | hgt
    · exact hbd₁ y ⟨by simpa [Metric.mem_ball, Real.dist_eq] using
        hy_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hlt⟩ hlt.ne
    · simp [hfp]
    · exact hbd₂ y ⟨by simpa [Metric.mem_ball, Real.dist_eq] using
        hy_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hgt⟩ hgt.ne'
  refine ⟨Ioo_subset_Icc_self hp_mem, hfp, Metric.ball p δ, Metric.isOpen_ball,
    Metric.mem_ball_self hδ_pos, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hyb : |y - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy.2
    have hfy : f y ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      calc |f y - p| ≤ c * |y - p| := (hδ_sub y hy.2).2
        _ ≤ 1 * |y - p| := mul_le_mul_of_nonneg_right hc_lt1.le (abs_nonneg _)
        _ < δ := by simpa using hyb
    exact ⟨(hδ_sub (f y) hfy).1, hfy⟩
  · have hiter : ∀ n : ℕ, f^[n] y ∈ Metric.ball p δ ∧ |f^[n] y - p| ≤ c ^ n * |y - p| := by
      intro n; induction n with
      | zero => simpa using hy.2
      | succ n ih =>
        have hcontr := (hδ_sub (f^[n] y) ih.1).2
        have hball_n : |f^[n] y - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ih.1
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', Metric.mem_ball, Real.dist_eq]
          calc |f (f^[n] y) - p| ≤ c * |f^[n] y - p| := hcontr
            _ ≤ 1 * |f^[n] y - p| := mul_le_mul_of_nonneg_right hc_lt1.le (abs_nonneg _)
            _ < δ := by simpa using hball_n
        · rw [Function.iterate_succ_apply']
          calc |f (f^[n] y) - p| ≤ c * |f^[n] y - p| := hcontr
            _ ≤ c * (c ^ n * |y - p|) := mul_le_mul_of_nonneg_left ih.2 hc_pos.le
            _ = c ^ (n + 1) * |y - p| := by ring
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n * |y - p|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt1).mul_const |y - p|
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ norm_nonneg _) (fun n ↦ (hiter n).2)

/-- Two-sided derivative criterion for attracting fixed points on $(0, 1) \subset [0, 1]$. -/
theorem isAttractingFixedPtOn_Icc_of_abs_deriv_lt_one {f : ℝ → ℝ} {p L : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hder : HasDerivAt f L p) (habs : |L| < 1) :
    IsAttractingFixedPtOn f (Icc (0 : ℝ) 1) p :=
  isAttractingFixedPtOn_Icc_of_abs_derivWithin_lt_one hp_mem hfp
    hder.hasDerivWithinAt hder.hasDerivWithinAt habs habs

/-- **One-sided derivative criterion for repelling fixed points** on $(0, 1) \subset [0, 1]$. -/
theorem isRepellingFixedPtOn_Icc_of_abs_derivWithin_gt_one {f : ℝ → ℝ} {p L₁ L₂ : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hL₁ : HasDerivWithinAt f L₁ (Iio p) p) (hL₂ : HasDerivWithinAt f L₂ (Ioi p) p)
    (habs₁ : 1 < |L₁|) (habs₂ : 1 < |L₂|) :
    IsRepellingFixedPtOn f (Icc (0 : ℝ) 1) p := by
  let c : ℝ := (1 + min |L₁| |L₂|) / 2
  have hc_def : c = (1 + min |L₁| |L₂|) / 2 := rfl
  have hc_gt1 : 1 < c := by rw [hc_def]; linarith [lt_min habs₁ habs₂]
  have hc1 : c < |L₁| := by rw [hc_def]; linarith [min_le_left |L₁| |L₂|, lt_min habs₁ habs₂]
  have hc2 : c < |L₂| := by rw [hc_def]; linarith [min_le_right |L₁| |L₂|, lt_min habs₁ habs₂]
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := exists_pos_le_abs_sub_within hfp hc1 hL₁
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := exists_pos_le_abs_sub_within hfp hc2 hL₂
  let δ : ℝ := min δ₁ δ₂
  have hstep : ∀ y ∈ Metric.ball p δ, c * |y - p| ≤ |f y - p| := fun y hy ↦ by
    have hy_abs : |y - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    rcases lt_trichotomy y p with hlt | rfl | hgt
    · exact hbd₁ y ⟨by simpa [Metric.mem_ball, Real.dist_eq] using
        hy_abs.trans_le (min_le_left _ _), hlt⟩ hlt.ne
    · simp [hfp]
    · exact hbd₂ y ⟨by simpa [Metric.mem_ball, Real.dist_eq] using
        hy_abs.trans_le (min_le_right _ _), hgt⟩ hgt.ne'
  refine ⟨Ioo_subset_Icc_self hp_mem, hfp, Metric.ball p δ, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hδ₁ hδ₂), fun y _ hne ↦ ?_⟩
  by_contra! hstay
  have hiter : ∀ n : ℕ, c ^ n * |y - p| ≤ |f^[n] y - p| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc c ^ (n + 1) * |y - p| = c * (c ^ n * |y - p|) := by ring
        _ ≤ c * |f^[n] y - p| := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ |f (f^[n] y) - p| := hstep (f^[n] y) (hstay n).2
  have hpow : Tendsto (fun n : ℕ ↦ c ^ n * |y - p|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc_gt1).atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpow δ
  have hlt_δ : |f^[N] y - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using (hstay N).2
  linarith [hiter N, hN N le_rfl]

/-- Negative-slope specialization of `isRepellingFixedPtOn_Icc_of_abs_derivWithin_gt_one`. -/
theorem isRepellingFixedPtOn_Icc_of_derivWithin_lt_neg_one {f : ℝ → ℝ} {p L₁ L₂ : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hL₁ : HasDerivWithinAt f L₁ (Iio p) p) (hL₂ : HasDerivWithinAt f L₂ (Ioi p) p)
    (hlt₁ : L₁ < -1) (hlt₂ : L₂ < -1) :
    IsRepellingFixedPtOn f (Icc (0 : ℝ) 1) p :=
  isRepellingFixedPtOn_Icc_of_abs_derivWithin_gt_one hp_mem hfp hL₁ hL₂
    (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)

/-- Two-sided derivative criterion for repelling fixed points on $(0, 1) \subset [0, 1]$. -/
theorem isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one {f : ℝ → ℝ} {p L : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hder : HasDerivAt f L p) (habs : 1 < |L|) :
    IsRepellingFixedPtOn f (Icc (0 : ℝ) 1) p :=
  isRepellingFixedPtOn_Icc_of_abs_derivWithin_gt_one hp_mem hfp
    hder.hasDerivWithinAt hder.hasDerivWithinAt habs habs

/-- Equivalence between `IsMetricLiYorkePair` and the $\liminf = 0$, $\limsup > 0$ formulation,
guarded by upper boundedness of the orbit distance sequence. -/
theorem isMetricLiYorkePair_iff_liminf_limsup {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {x y : X}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (f^[n] x) (f^[n] y))) :
    IsMetricLiYorkePair f x y ↔
      liminf (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop = 0 ∧
      0 < limsup (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop := by
  let d : ℕ → ℝ := fun n ↦ dist (f^[n] x) (f^[n] y)
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop d :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ dist_nonneg)⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop d := hbdd.isCoboundedUnder_ge
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop d := hbdd_ge.isCoboundedUnder_le
  rw [isMetricLiYorkePair_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hprox
      have h0 : 0 ≤ liminf d atTop :=
        le_liminf_of_le hcobdd_ge (Eventually.of_forall fun _ ↦ dist_nonneg)
      have hle : liminf d atTop ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) hbdd_ge
        obtain ⟨m, hm, hmlt⟩ := hprox ε hε N
        exact ⟨m, hm, hmlt.le⟩
      exact le_antisymm hle h0
    · intro hlim ε hε N
      exact (frequently_atTop.mp (frequently_lt_of_liminf_lt hcobdd_ge (hlim ▸ hε))) N
  · constructor
    · rintro ⟨δ, hδ, hsep⟩
      exact lt_of_lt_of_le hδ (le_limsup_of_frequently_le (frequently_atTop.mpr hsep) hbdd)
    · intro hlim
      let δ : ℝ := limsup d atTop / 2
      have hfreq := frequently_lt_of_lt_limsup hcobdd_le (half_lt_self hlim)
      refine ⟨δ, half_pos hlim, fun N ↦ ?_⟩
      obtain ⟨n, hn, hgt⟩ := (frequently_atTop.mp hfreq) N
      exact ⟨n, hn, hgt.le⟩

/-- Equivalence between `IsMetricLiYorkePair` and the $\liminf = 0$, $\limsup > 0$ formulation
for self-maps of $[0, 1]$. -/
theorem isMetricLiYorkePair_iff_liminf_limsup_of_mapsTo_Icc {f : ℝ → ℝ}
    (hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    IsMetricLiYorkePair f x y ↔
      liminf (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop = 0 ∧
      0 < limsup (fun n ↦ dist (f^[n] x) (f^[n] y)) atTop := by
  refine isMetricLiYorkePair_iff_liminf_limsup
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
  have hxn := (hmaps.iterate n) hx; have hyn := (hmaps.iterate n) hy
  dsimp only; rw [Real.dist_eq, abs_le]; constructor <;> linarith [hxn.1, hxn.2, hyn.1, hyn.2]

end StabilityAndLiYorke

/-! ### Section 3: Proposition 1, period-three forcing, and Li–Yorke chaos -/

section PropositionOneAndPeriodThree

/-- **Interval crossing period-three condition**: if $f$ is continuous on $[0, 1]$ and
$0 \le z_l < z_r \le 1$ satisfy $f^2(z_l) > z_r$ together with either ($f(z_r) < z_l$ and
$f(z_l) > z_r$) or ($f(z_r) > z_l$ and $f(z_l) < z_l$), then there exists $x \in (z_l, z_r)$ with
$f(x) < x < f^3(x)$. -/
theorem exists_apply_lt_self_lt_iterate_three_of_chaos_cond {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {z_l z_r : ℝ}
    (h0 : 0 ≤ z_l) (hz : z_l < z_r) (h1 : z_r ≤ 1) (hf2 : z_r < f^[2] z_l)
    (hcond : (f z_r < z_l ∧ z_r < f z_l) ∨ (z_l < f z_r ∧ f z_l < z_l)) :
    ∃ x ∈ Ioo z_l z_r, f x < x ∧ x < f^[3] x := by
  have hf_sub : ContinuousOn f (Icc z_l z_r) := hf.mono (Icc_subset_Icc h0 h1)
  have hex : ∃ x ∈ Ioo z_l z_r, f x = z_l := by
    rcases hcond with ⟨hr_lt, hl_gt⟩ | ⟨hr_gt, hl_lt⟩
    · obtain ⟨x, hx, hfx⟩ :=
        intermediate_value_Icc' hz.le hf_sub ⟨hr_lt.le, (hz.trans hl_gt).le⟩
      exact ⟨x, ⟨hx.1.lt_of_ne fun heq ↦ (hz.trans hl_gt).ne' (heq ▸ hfx),
        hx.2.lt_of_ne fun heq ↦ hr_lt.ne (heq ▸ hfx)⟩, hfx⟩
    · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hz.le hf_sub ⟨hl_lt.le, hr_gt.le⟩
      exact ⟨x, ⟨hx.1.lt_of_ne fun heq ↦ hl_lt.ne (heq ▸ hfx),
        hx.2.lt_of_ne fun heq ↦ hr_gt.ne' (heq ▸ hfx)⟩, hfx⟩
  obtain ⟨x, hx, hfx⟩ := hex
  have hf3 : f^[3] x = f^[2] z_l := by change f^[2] (f x) = f^[2] z_l; rw [hfx]
  exact ⟨x, hx, hfx ▸ hx.1, hf3 ▸ hx.2.trans hf2⟩

private lemma minimalPeriod_three_of_cycle {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (hsub : Icc a₀ b₀ ⊆ Icc (0 : ℝ) 1)
    (hc0 : ContinuousOn f (Icc a₀ b₀)) (hc1 : ContinuousOn f (Icc a₁ b₁))
    (hc2 : ContinuousOn f (Icc a₂ b₂))
    (hv0 : IntervalCovers f a₀ b₀ a₁ b₁) (hv1 : IntervalCovers f a₁ b₁ a₂ b₂)
    (hv2 : IntervalCovers f a₂ b₂ a₀ b₀)
    (hne : ∀ z ∈ Icc a₀ b₀, f z ∈ Icc a₁ b₁ → f^[2] z ∈ Icc a₂ b₂ → f z ≠ z) :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f x₀ = 3 := by
  let A : ℕ → ℝ := fun k ↦ if k % 3 = 0 then a₀ else if k % 3 = 1 then a₁ else a₂
  let B : ℕ → ℝ := fun k ↦ if k % 3 = 0 then b₀ else if k % 3 = 1 then b₁ else b₂
  have hcont : ∀ k < 3, ContinuousOn f (Icc (A k) (B k)) := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  have hcov : ∀ k < 3, IntervalCovers f (A k) (B k) (A (k + 1)) (B (k + 1)) := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
  obtain ⟨z, hz, hper, horb⟩ :=
    exists_periodic_orbit_of_cycle_intervalCovers (by decide) hcont hcov rfl rfl
  have hz_ne : f z ≠ z := hne z (by simpa [A, B] using hz)
    (by simpa [A, B, Function.iterate_one] using horb 1 (by decide))
    (by simpa [A, B] using horb 2 (by decide))
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨z, hsub (by simpa [A, B] using hz), Function.minimalPeriod_eq_prime_iff.mpr ⟨hper, hz_ne⟩⟩

/-- **Li–Misiurewicz–Pianigiani–Yorke period-3 lemma**: if $f$ is continuous on $[0, 1]$ with
$f([0, 1]) \subseteq [0, 1]$ and $x \in [0, 1]$ satisfies $f(x) < x < f^3(x)$, then $f$ admits a
point $x_0 \in [0, 1]$ of minimal period $3$. -/
theorem exists_minimalPeriod_three_of_apply_lt_self_lt_iterate_three {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hfx : f x < x) (hf3x : x < f^[3] x) :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f x₀ = 3 := by
  have hx1 := hmaps hx; have hx2 := (hmaps.iterate 2) hx
  have hf2_eq : f (f x) = f^[2] x := rfl
  have hf3_eq : f (f^[2] x) = f^[3] x := (Function.iterate_succ_apply' f 2 x).symm
  rcases lt_trichotomy (f^[2] x) x with h2_lt | h2_eq | h2_gt
  · rcases lt_trichotomy (f^[2] x) (f x) with h21_lt | h21_eq | h21_gt
    · have hc01 := hf.mono (Icc_subset_Icc hx1.1 hx.2)
      have hc21 := hf.mono (Icc_subset_Icc hx2.1 hx1.2)
      refine minimalPeriod_three_of_cycle (Icc_subset_Icc hx1.1 hx.2) hc01 hc21 hc21
        (intervalCovers_of_le_of_le hfx.le h21_lt.le hc01 hf2_eq.le le_rfl)
        (intervalCovers_of_ge_of_ge h21_lt.le h21_lt.le hc21 hf2_eq.le
          (hf3_eq ▸ (hfx.trans hf3x).le))
        (intervalCovers_of_ge_of_ge h21_lt.le hfx.le hc21 (hf2_eq ▸ h21_lt.le)
          (hf3_eq ▸ hf3x.le))
        fun z hz hfz _ hfix ↦ ?_
      have hz_eq : z = f x := le_antisymm (hfix ▸ hfz.2) hz.1
      have hfz2 : f (f x) = f x := calc
        f (f x) = f z := congrArg f hz_eq.symm
        _ = z := hfix
        _ = f x := hz_eq
      exact h21_lt.ne (hf2_eq.symm.trans hfz2)
    · exfalso; have h3 : f^[3] x = f x := by rw [← hf3_eq, h21_eq, hf2_eq, h21_eq]
      linarith
    · have hc20 := hf.mono (Icc_subset_Icc hx2.1 hx.2)
      have hc12 := hf.mono (Icc_subset_Icc hx1.1 hx2.2)
      refine minimalPeriod_three_of_cycle (Icc_subset_Icc hx2.1 hx.2) hc20 hc20 hc12
        (intervalCovers_of_ge_of_ge h2_lt.le h2_lt.le hc20 h21_gt.le (hf3_eq ▸ hf3x.le))
        (intervalCovers_of_ge_of_ge h2_lt.le h21_gt.le hc20 le_rfl (hf3_eq ▸ (h2_lt.trans hf3x).le))
        (intervalCovers_of_le_of_le h21_gt.le h2_lt.le hc12 hf2_eq.le (hf3_eq ▸ hf3x.le))
        fun z hz _ hf2z hfix ↦ ?_
      have h2z : f^[2] z = z := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hfix, hfix]
      have hz_eq : z = f^[2] x := le_antisymm (h2z ▸ hf2z.2) hz.1
      have hf3' : f^[3] x = f^[2] x := by rw [← hf3_eq, ← hz_eq, hfix]
      linarith
  · exfalso; have h3 : f^[3] x = f x := by rw [← hf3_eq, h2_eq]
    linarith
  · obtain ⟨p, hp, hfp⟩ := intermediate_value_Icc' hfx.le (hf.mono (Icc_subset_Icc hx1.1 hx.2))
      ⟨hfx.le, hf2_eq ▸ h2_gt.le⟩
    have hfx_p : f x < p := hp.1.lt_of_ne fun heq ↦ h2_gt.ne' (hf2_eq.symm.trans (heq ▸ hfp))
    have hp_x : p < x := hp.2.lt_of_ne fun heq ↦ hfx.ne (heq ▸ hfp)
    have hpx_sub := Icc_subset_Icc (hx1.1.trans hfx_p.le) hx.2
    have hfxp_sub := Icc_subset_Icc hx1.1 (hp_x.le.trans hx.2)
    have hx2_sub := Icc_subset_Icc hx.1 hx2.2
    refine minimalPeriod_three_of_cycle hpx_sub (hf.mono hpx_sub) (hf.mono hfxp_sub)
      (hf.mono hx2_sub)
      (intervalCovers_of_ge_of_ge hp_x.le hfx_p.le (hf.mono hpx_sub) le_rfl (hfp ▸ hp_x.le))
      (intervalCovers_of_ge_of_ge hfx_p.le h2_gt.le (hf.mono hfxp_sub) hfp.le hf2_eq.ge)
      (intervalCovers_of_le_of_le h2_gt.le hp_x.le (hf.mono hx2_sub) hfx_p.le (hf3_eq ▸ hf3x.le))
      fun z hz hfz _ hfix ↦ ?_
    have hz_eq : z = p := le_antisymm (hfix ▸ hfz.2) hz.1
    exact hp_x.ne' (hfp.symm.trans (hz_eq ▸ hfix))

/-- **Period-three / Sharkovskii / Li–Yorke bridge**: any continuous self-map of $[0, 1]$ admitting
$x \in [0, 1]$ with $f(x) < x < f^3(x)$ has periodic points of every minimal period $n \ge 1$,
is Li–Yorke chaotic on $[0, 1]$, and has entropy $\ge (\log 2) / 3$. -/
theorem exists_minimalPeriod_and_isLiYorkeChaoticOn_of_apply_lt_self_lt_iterate_three
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hex : ∃ x ∈ Icc (0 : ℝ) 1, f x < x ∧ x < f^[3] x) :
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f z = n) ∧
    IsLiYorkeChaoticOn f (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy f (Icc (0 : ℝ) 1) := by
  obtain ⟨x, hx, hfx, hf3x⟩ := hex
  obtain ⟨x₀, hx₀, hmp⟩ :=
    exists_minimalPeriod_three_of_apply_lt_self_lt_iterate_three hf hmaps hx hfx hf3x
  have hper_all : ∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f z = n :=
    fun n hn ↦ PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three hx₀ (hmaps hx₀)
      ((hmaps.iterate 2) hx₀) hf hmp hn
  obtain ⟨hent, _, hchaos⟩ :=
    le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo hf hmaps hx₀ hmp
  exact ⟨hper_all, hchaos, hent⟩

/-- **Chaos criterion (period-three forcing + Li–Yorke + Sharkovskii)**: if $f$ is continuous on
$[0, 1]$ with $f([0, 1]) \subseteq [0, 1]$ and $0 \le z_l < z_r \le 1$ satisfy the interval
crossing hypotheses ($f^2(z_l) > z_r$ and either ($f(z_r) < z_l$ and $f(z_l) > z_r$) or
($f(z_r) > z_l$ and $f(z_l) < z_l$)), then $f$ has all minimal periods $n \ge 1$, is Li–Yorke
chaotic on $[0, 1]$, and has topological entropy at least $(\log 2) / 3$. -/
theorem chaos_and_all_periods_of_chaos_cond {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    {z_l z_r : ℝ} (h0 : 0 ≤ z_l) (hz : z_l < z_r) (h1 : z_r ≤ 1) (hf2 : z_r < f^[2] z_l)
    (hcond : (f z_r < z_l ∧ z_r < f z_l) ∨ (z_l < f z_r ∧ f z_l < z_l)) :
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f z = n) ∧
    IsLiYorkeChaoticOn f (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy f (Icc (0 : ℝ) 1) := by
  obtain ⟨x, hx, hfx, hf3x⟩ :=
    exists_apply_lt_self_lt_iterate_three_of_chaos_cond hf h0 hz h1 hf2 hcond
  exact exists_minimalPeriod_and_isLiYorkeChaoticOn_of_apply_lt_self_lt_iterate_three hf hmaps
    ⟨x, ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩, hfx, hf3x⟩

end PropositionOneAndPeriodThree

/-! ### Conjugacy via x ↦ 1 - x on [0, 1] and Lemma 5 (`lem:symmetry`) -/

section SymmetryConjugacy

private def reflectIccHomeomorph : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨1 - x.1, sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩
  invFun x := ⟨1 - x.1, sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩
  left_inv x := Subtype.ext (by ring)
  right_inv x := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Reflection conjugacy transfers `MapsTo` on $[0, 1]$. -/
theorem reflect_mapsTo_Icc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x)) :
    MapsTo g (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx ↦ by
  rw [hconj x hx]
  have hf1x := hf_maps ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  exact ⟨sub_nonneg.mpr hf1x.2, sub_le_self 1 hf1x.1⟩

/-- Reflection conjugacy transfers `ContinuousOn` on $[0, 1]$. -/
theorem reflect_continuousOn_Icc {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x)) :
    ContinuousOn g (Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun x : ℝ ↦ 1 - x) (Icc 0 1) (Icc 0 1) :=
    fun _ hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  exact (continuousOn_const.sub (hf_cont.comp (continuousOn_const.sub continuousOn_id) hmaps)).congr
    hconj

/-- Iterates under reflection conjugacy on $[0, 1]$: $g^{[n]}(x) = 1 - f^{[n]}(1 - x)$. -/
theorem reflect_iterate_Icc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : g^[n] x = 1 - f^[n] (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hgn : g^[n] x ∈ Icc (0 : ℝ) 1 := ((reflect_mapsTo_Icc hf_maps hconj).iterate n) hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj (g^[n] x) hgn, ih]
    ring_nf

/-- Transfer of `IsAttractingFixedPtOn` under reflection conjugacy on $[0, 1]$. -/
theorem reflect_isAttractingFixedPtOn_Icc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x))
    {p : ℝ} (hp : IsAttractingFixedPtOn f (Icc (0 : ℝ) 1) p) :
    IsAttractingFixedPtOn g (Icc (0 : ℝ) 1) (1 - p) := by
  obtain ⟨hp_mem, hfp, U, hU, hpU, hUmaps, htend⟩ := hp
  have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp_mem.2, sub_le_self 1 hp_mem.1⟩
  let V : Set ℝ := (fun x : ℝ ↦ 1 - x) ⁻¹' U
  refine ⟨h1p, by rw [hconj (1 - p) h1p, sub_sub_cancel, hfp], V,
    hU.preimage (continuous_const.sub continuous_id), by simpa [V] using hpU, ?_, ?_⟩
  · intro y ⟨hy_mem, hyV⟩
    have hf1y := hUmaps ⟨⟨sub_nonneg.mpr hy_mem.2, sub_le_self 1 hy_mem.1⟩, hyV⟩
    refine ⟨reflect_mapsTo_Icc hf_maps hconj hy_mem, ?_⟩
    simp only [V, mem_preimage, hconj y hy_mem, sub_sub_cancel]; exact hf1y.2
  · intro y ⟨hy_mem, hyV⟩
    have hc : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
    have ht := hc.continuousAt.tendsto.comp
      (htend (1 - y) ⟨⟨sub_nonneg.mpr hy_mem.2, sub_le_self 1 hy_mem.1⟩, hyV⟩)
    exact ht.congr' (Eventually.of_forall fun n ↦ (reflect_iterate_Icc hf_maps hconj n hy_mem).symm)

/-- Transfer of `IsRepellingFixedPtOn` under reflection conjugacy on $[0, 1]$. -/
theorem reflect_isRepellingFixedPtOn_Icc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x))
    {p : ℝ} (hp : IsRepellingFixedPtOn f (Icc (0 : ℝ) 1) p) :
    IsRepellingFixedPtOn g (Icc (0 : ℝ) 1) (1 - p) := by
  obtain ⟨hp_mem, hfp, U, hU, hpU, hrep⟩ := hp
  have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp_mem.2, sub_le_self 1 hp_mem.1⟩
  let V : Set ℝ := (fun x : ℝ ↦ 1 - x) ⁻¹' U
  refine ⟨h1p, by rw [hconj (1 - p) h1p, sub_sub_cancel, hfp], V,
    hU.preimage (continuous_const.sub continuous_id), by simpa [V] using hpU, ?_⟩
  intro y ⟨hy_mem, hyV⟩ hne
  have h1y : 1 - y ∈ Icc (0 : ℝ) 1 ∩ U := ⟨⟨sub_nonneg.mpr hy_mem.2, sub_le_self 1 hy_mem.1⟩, hyV⟩
  obtain ⟨n, hn⟩ := hrep (1 - y) h1y (fun heq ↦ hne (by linarith))
  refine ⟨n, fun ⟨_, hgV⟩ ↦ hn ⟨(hf_maps.iterate n) h1y.1, ?_⟩⟩
  simp only [V, mem_preimage, reflect_iterate_Icc hf_maps hconj n hy_mem, sub_sub_cancel] at hgV
  exact hgV

/-- **Bundled reflection conjugacy on $[0, 1]$**: transfers self-mapping, continuity, Li–Yorke
chaos, all minimal periods $n \ge 1$, repelling fixed points, and unique fixed points. -/
theorem reflect_conjugacy_Icc {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x)) :
    MapsTo g (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    (ContinuousOn f (Icc (0 : ℝ) 1) → ContinuousOn g (Icc (0 : ℝ) 1)) ∧
    (IsLiYorkeChaoticOn f (Icc (0 : ℝ) 1) → IsLiYorkeChaoticOn g (Icc (0 : ℝ) 1)) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod f z = n) →
      ∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod g z = n) ∧
    (∀ p : ℝ, IsRepellingFixedPtOn f (Icc (0 : ℝ) 1) p →
      IsRepellingFixedPtOn g (Icc (0 : ℝ) 1) (1 - p)) ∧
    (∀ p : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, f x = x ↔ x = p) →
      ∀ x ∈ Icc (0 : ℝ) 1, g x = x ↔ x = 1 - p) := by
  refine ⟨reflect_mapsTo_Icc hf_maps hconj, fun hc ↦ reflect_continuousOn_Icc hc hconj,
    fun hch ↦ ?_, fun hper n hn ↦ ?_, fun _ hp ↦ reflect_isRepellingFixedPtOn_Icc hf_maps hconj hp,
    fun _ hu x hx ↦ ?_⟩
  · refine (isLiYorkeChaoticOn_iff_of_homeomorph_compact isCompact_Icc isCompact_Icc
      hf_maps (reflect_mapsTo_Icc hf_maps hconj) reflectIccHomeomorph fun x ↦ ?_).mp hch
    change (1 - f x.1 : ℝ) = g (1 - x.1)
    rw [hconj (1 - x.1) ⟨sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩, sub_sub_cancel]
  · obtain ⟨z, hz, hmp⟩ := hper n hn
    have h1z : 1 - z ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self 1 hz.1⟩
    refine ⟨1 - z, h1z, (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun m ↦ ?_).trans
      (by simpa using hmp)⟩
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, reflect_iterate_Icc hf_maps hconj m h1z,
      sub_sub_cancel]
    constructor <;> intro h <;> linarith
  · rw [hconj x hx, show (1 - f (1 - x) = x) ↔ (f (1 - x) = 1 - x) by constructor <;> intro <;>
      linarith, hu (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩]
    constructor <;> intro <;> linarith

/-- **Symmetry conjugacy for innovative game dynamics**: if $\widetilde{\rho}_{AB}(x) =
\rho_{BA}(1 - x)$ and $\widetilde{\rho}_{BA}(x) = \rho_{AB}(1 - x)$ on $[0, 1]$, then
`updateMap ρ_tilde δ` is conjugate to `updateMap ρ δ` via $x \mapsto 1 - x$. -/
theorem innov_symmetry_conjugacy {ρ ρ_tilde : Fin 2 → Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1,
      ρ_tilde 0 1 x = ρ 1 0 (1 - x) ∧ ρ_tilde 1 0 x = ρ 0 1 (1 - x))
    (hmaps : MapsTo (GameTheory.updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1)) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      GameTheory.updateMap ρ_tilde δ x = 1 - GameTheory.updateMap ρ δ (1 - x)) ∧
    MapsTo (GameTheory.updateMap ρ_tilde δ) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    (ContinuousOn (GameTheory.updateMap ρ δ) (Icc (0 : ℝ) 1) →
      ContinuousOn (GameTheory.updateMap ρ_tilde δ) (Icc (0 : ℝ) 1)) ∧
    (IsLiYorkeChaoticOn (GameTheory.updateMap ρ δ) (Icc (0 : ℝ) 1) →
      IsLiYorkeChaoticOn (GameTheory.updateMap ρ_tilde δ) (Icc (0 : ℝ) 1)) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (GameTheory.updateMap ρ δ) z = n) →
      ∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (GameTheory.updateMap ρ_tilde δ) z = n) ∧
    (∀ p : ℝ, IsRepellingFixedPtOn (GameTheory.updateMap ρ δ) (Icc (0 : ℝ) 1) p →
      IsRepellingFixedPtOn (GameTheory.updateMap ρ_tilde δ) (Icc (0 : ℝ) 1) (1 - p)) ∧
    (∀ p : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, GameTheory.updateMap ρ δ x = x ↔ x = p) →
      ∀ x ∈ Icc (0 : ℝ) 1, GameTheory.updateMap ρ_tilde δ x = x ↔ x = 1 - p) := by
  have hconj : ∀ x ∈ Icc (0 : ℝ) 1,
      GameTheory.updateMap ρ_tilde δ x = 1 - GameTheory.updateMap ρ δ (1 - x) := fun x hx ↦ by
    obtain ⟨h01, h10⟩ := hsym x hx; simp only [GameTheory.updateMap_def, h01, h10]; ring
  exact ⟨hconj, reflect_conjugacy_Icc hmaps hconj⟩

/-- **Symmetry conjugacy for imitative dynamics**: if
$\widetilde{r}_{BA}(x) - \widetilde{r}_{AB}(x) = r_{AB}(1 - x) - r_{BA}(1 - x)$ on $[0, 1]$,
then `imitUpdateMap r_tilde δ` is conjugate to `imitUpdateMap r δ` via $x \mapsto 1 - x$. -/
theorem imit_symmetry_conjugacy {r r_tilde : Fin 2 → Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1,
      r_tilde 1 0 x - r_tilde 0 1 x = r 0 1 (1 - x) - r 1 0 (1 - x))
    (hmaps : MapsTo (GameTheory.imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1)) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      GameTheory.imitUpdateMap r_tilde δ x = 1 - GameTheory.imitUpdateMap r δ (1 - x)) ∧
    MapsTo (GameTheory.imitUpdateMap r_tilde δ) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    (ContinuousOn (GameTheory.imitUpdateMap r δ) (Icc (0 : ℝ) 1) →
      ContinuousOn (GameTheory.imitUpdateMap r_tilde δ) (Icc (0 : ℝ) 1)) ∧
    (IsLiYorkeChaoticOn (GameTheory.imitUpdateMap r δ) (Icc (0 : ℝ) 1) →
      IsLiYorkeChaoticOn (GameTheory.imitUpdateMap r_tilde δ) (Icc (0 : ℝ) 1)) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (GameTheory.imitUpdateMap r δ) z = n) →
      ∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (GameTheory.imitUpdateMap r_tilde δ) z = n) ∧
    (∀ p : ℝ, IsRepellingFixedPtOn (GameTheory.imitUpdateMap r δ) (Icc (0 : ℝ) 1) p →
      IsRepellingFixedPtOn (GameTheory.imitUpdateMap r_tilde δ) (Icc (0 : ℝ) 1) (1 - p)) ∧
    (∀ p : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, GameTheory.imitUpdateMap r δ x = x ↔ x = p) →
      ∀ x ∈ Icc (0 : ℝ) 1, GameTheory.imitUpdateMap r_tilde δ x = x ↔ x = 1 - p) := by
  have hconj : ∀ x ∈ Icc (0 : ℝ) 1,
      GameTheory.imitUpdateMap r_tilde δ x = 1 - GameTheory.imitUpdateMap r δ (1 - x) := by
    intro x hx; have hdiff := hsym x hx
    simp only [GameTheory.imitUpdateMap_def]
    calc x * (1 + δ * (1 - x) * (r_tilde 1 0 x - r_tilde 0 1 x))
        = x * (1 + δ * (1 - x) * (r 0 1 (1 - x) - r 1 0 (1 - x))) := by rw [hdiff]
      _ = 1 - (1 - x) * (1 + δ * (1 - (1 - x)) * (r 1 0 (1 - x) - r 0 1 (1 - x))) := by ring
  exact ⟨hconj, reflect_conjugacy_Icc hmaps hconj⟩

end SymmetryConjugacy

end Dynamics

end Papers.arxiv_2412_06037
