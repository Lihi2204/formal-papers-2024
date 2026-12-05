module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.ConvectionDiffusionBVP
public import Papers.arxiv_2402_08912.FluxAdmissibility
public import Papers.arxiv_2402_08912.Projections

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit Counterexamples for Source Discrepancies

This module formalizes compiling real-carrier counterexamples for all mathematical discrepancies
in `arXiv:2402.08912v1` not already proved in `Projections.lean`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08912.not_admissible_ddgDiffusiveFluxLiteral`,
  `Papers.arxiv_2402_08912.not_coercive_ddgDiffusiveFluxLiteral`: admissibility and coercivity
  failures of the boundary-unpenalized flux `\eqref{eq:A-1}` (`lines 303–304`).
- `Papers.arxiv_2402_08912.not_isAdmissibleDDGFlux_hilbert_quarter_factor`: failure of the
  `1 / (4 * μ₁)` Hilbert-matrix criterion (`\label{PPPPPP}`, `line 397`) at `k = 1`, `N = 4`.
- `Papers.arxiv_2402_08912.not_ddgBilin_ge_one_mul_energyNormSq`: failure of energy-norm
  coercivity with constant `1` (`\eqref{eq:energy norm 1}`, `line 470`) on a Shishkin mesh.
- `Papers.arxiv_2402_08912.ddgBilin_neg_of_penaltyScheduleThm4Literal`,
  `Papers.arxiv_2402_08912.ddgBilin_neg_of_penaltyScheduleThm3Literal`,
  `Papers.arxiv_2402_08912.ddgBilin_neg_of_remark2_literal`,
  `Papers.arxiv_2402_08912.ddgBilin_neg_of_remark3_literal`: coercivity failures for small
  transition penalties (`\eqref{eq:Arrr-4}`, `\eqref{eq:A-4}`, `lines 1298–1318`, `1370–1378`).
- `Papers.arxiv_2402_08912.wLit`,
  `Papers.arxiv_2402_08912.not_uniform_bound_benchmark_literal_exact`: exponential blow-up of
  the literal benchmark formula `w(x) = x (1 - exp(2 (1 - x) / ε))` (`lines 1333–1335`).
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Shared Piecewise-Polynomial and Trace Helpers -/

private lemma degreeLE_zero (k : ℕ) : (0 : ℝ[X]) ∈ Polynomial.degreeLE ℝ k :=
  Submodule.zero_mem _

private lemma degreeLE_const (k : ℕ) (c : ℝ) : Polynomial.C c ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.degree_C_le.trans (by simp)

private lemma degreeLE_linear {k : ℕ} (hk : 1 ≤ k) (c d : ℝ) :
    Polynomial.C c * Polynomial.X + Polynomial.C d ∈ Polynomial.degreeLE ℝ k := by
  refine Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans ?_
  rw [Nat.cast_le]
  exact (Polynomial.natDegree_add_le _ _).trans <|
    max_le ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hk))
      (by simp)

private noncomputable def dgOfPoly {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) (hp : ∀ j : Fin N, p j ∈ Polynomial.degreeLE ℝ k) : dgSpace P k :=
  ⟨piecewisePoly P p, piecewisePoly_mem_dgSpace P hp⟩

private lemma dgOfPoly_coe {a b : ℝ} {N k : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) (hp : ∀ j : Fin N, p j ∈ Polynomial.degreeLE ℝ k) :
    ((dgOfPoly P p hp : dgSpace P k) : ℝ → ℝ) = piecewisePoly P p := rfl

private lemma rightLim_piecewisePoly_of_lt {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (piecewisePoly P p) (P.node j) = (p ⟨j.val, hj⟩).eval (P.node j) := by
  let jR : Fin N := ⟨j.val, hj⟩
  have hn : P.node j = P.node jR.castSucc := rfl
  conv_lhs => rw [hn]
  exact rightLim_piecewisePoly_castSucc P p jR

private lemma leftLim_piecewisePoly_of_pos {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (piecewisePoly P p) (P.node j) =
      (p ⟨j.val - 1, by omega⟩).eval (P.node j) := by
  let jL : Fin N := ⟨j.val - 1, by omega⟩
  have hn : P.node j = P.node jL.succ := congrArg P.node (Fin.ext (by dsimp [jL]; omega))
  conv_lhs => rw [hn]
  rw [leftLim_piecewisePoly_succ P p jL, ← hn]

private lemma rightLim_deriv_piecewisePoly_of_lt {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (deriv (piecewisePoly P p)) (P.node j) =
      (p ⟨j.val, hj⟩).derivative.eval (P.node j) := by
  let jR : Fin N := ⟨j.val, hj⟩
  have hn : P.node j = P.node jR.castSucc := rfl
  conv_lhs => rw [hn]
  exact rightLim_deriv_piecewisePoly_castSucc P p jR

private lemma leftLim_deriv_piecewisePoly_of_pos {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (deriv (piecewisePoly P p)) (P.node j) =
      (p ⟨j.val - 1, by omega⟩).derivative.eval (P.node j) := by
  let jL : Fin N := ⟨j.val - 1, by omega⟩
  have hn : P.node j = P.node jL.succ := congrArg P.node (Fin.ext (by dsimp [jL]; omega))
  conv_lhs => rw [hn]
  rw [leftLim_deriv_piecewisePoly_succ P p jL, ← hn]

private lemma nodeJump_piecewisePoly_zero {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) :
    nodeJump P (piecewisePoly P p) 0 = (p ⟨0, P.hN⟩).eval (P.node 0) := by
  rw [nodeJump_zero, show rightLim (piecewisePoly P p) a =
    rightLim (piecewisePoly P p) (P.node 0) by rw [P.node_zero_eq]]
  exact rightLim_piecewisePoly_of_lt P p (j := 0) P.pos_N

private lemma nodeJump_piecewisePoly_last {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) :
    nodeJump P (piecewisePoly P p) (Fin.last N) =
      -(p ⟨N - 1, Nat.sub_lt P.hN zero_lt_one⟩).eval (P.node (Fin.last N)) := by
  rw [nodeJump_last, show leftLim (piecewisePoly P p) b =
    leftLim (piecewisePoly P p) (P.node (Fin.last N)) by rw [P.node_last_eq]]
  rw [leftLim_piecewisePoly_of_pos P p (j := Fin.last N) (by simp [P.pos_N])]
  rfl

private lemma nodeJump_piecewisePoly_interior {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    nodeJump P (piecewisePoly P p) j =
      (p ⟨j.val, hjN⟩).eval (P.node j) - (p ⟨j.val - 1, by omega⟩).eval (P.node j) := by
  rw [nodeJump_interior P _ hj0 hjN, rightLim_piecewisePoly_of_lt P p hjN,
    leftLim_piecewisePoly_of_pos P p hj0]

private lemma nodeAvg_deriv_piecewisePoly_zero {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) :
    nodeAvg P (deriv (piecewisePoly P p)) 0 = (p ⟨0, P.hN⟩).derivative.eval (P.node 0) := by
  rw [nodeAvg_zero, show rightLim (deriv (piecewisePoly P p)) a =
    rightLim (deriv (piecewisePoly P p)) (P.node 0) by rw [P.node_zero_eq]]
  exact rightLim_deriv_piecewisePoly_of_lt P p (j := 0) P.pos_N

private lemma nodeAvg_deriv_piecewisePoly_last {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) :
    nodeAvg P (deriv (piecewisePoly P p)) (Fin.last N) =
      (p ⟨N - 1, Nat.sub_lt P.hN zero_lt_one⟩).derivative.eval (P.node (Fin.last N)) := by
  rw [nodeAvg_last, show leftLim (deriv (piecewisePoly P p)) b =
    leftLim (deriv (piecewisePoly P p)) (P.node (Fin.last N)) by rw [P.node_last_eq]]
  rw [leftLim_deriv_piecewisePoly_of_pos P p (j := Fin.last N) (by simp [P.pos_N])]
  rfl

private lemma nodeAvg_deriv_piecewisePoly_interior {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    nodeAvg P (deriv (piecewisePoly P p)) j =
      ((p ⟨j.val, hjN⟩).derivative.eval (P.node j) +
        (p ⟨j.val - 1, by omega⟩).derivative.eval (P.node j)) / 2 := by
  rw [nodeAvg_interior P _ hj0 hjN, rightLim_deriv_piecewisePoly_of_lt P p hjN,
    leftLim_deriv_piecewisePoly_of_pos P p hj0]

private lemma nodeJump_deriv_deriv_piecewisePoly_linear {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (p : Fin N → ℝ[X]) (hp : ∀ j : Fin N, (p j).natDegree ≤ 1) (j : Fin (N + 1)) :
    nodeJump P (deriv (deriv (piecewisePoly P p))) j = 0 := by
  have hd2 : ∀ i : Fin N, (p i).derivative.derivative = 0 := fun i ↦ by
    have h1 : (p i).derivative.natDegree ≤ 0 := (Polynomial.natDegree_derivative_le _).trans
      (by have := hp i; omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero h1, Polynomial.derivative_C]
  have hN := P.hN
  rw [nodeJump_def]
  split_ifs with hj0 hjN
  · have hcast : (⟨0, hN⟩ : Fin N).castSucc = j := Fin.ext (by simp [hj0])
    rw [← hcast, rightLim_deriv_deriv_piecewisePoly_castSucc, hd2, Polynomial.eval_zero]
  · let jL : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hsucc : jL.succ = j := Fin.ext (by simp [jL, hjN]; omega)
    rw [← hsucc, leftLim_deriv_deriv_piecewisePoly_succ, hd2, Polynomial.eval_zero, neg_zero]
  · have hj_lt : j.val < N := by have := j.isLt; omega
    have hj_pos : 0 < j.val := by omega
    let jR : Fin N := ⟨j.val, hj_lt⟩
    let jL : Fin N := ⟨j.val - 1, by omega⟩
    have hcast : jR.castSucc = j := Fin.ext rfl
    have hsucc : jL.succ = j := Fin.ext (by dsimp [jL]; omega)
    rw [← hcast, rightLim_deriv_deriv_piecewisePoly_castSucc, hcast,
      ← hsucc, leftLim_deriv_deriv_piecewisePoly_succ, hd2, hd2,
      Polynomial.eval_zero, sub_self]

private lemma abs_cellInner_le_cellLen_mul {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (j : Fin N) {u v g : ℝ → ℝ} (hg_c : ContinuousOn g (P.closedCell j))
    (heq : Set.EqOn (fun x ↦ u x * v x) g (P.cell j)) {M : ℝ}
    (hM : ∀ x ∈ P.cell j, |g x| ≤ M) :
    |cellInner P j u v| ≤ P.cellLen j * M := by
  rw [cellInner_def, setIntegral_congr_fun (P.measurableSet_cell j) heq]
  have hint_g : IntegrableOn (fun x ↦ |g x|) (P.cell j) :=
    (hg_c.abs.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (P.cell j) := by
    rw [Partition1D.cell_def]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  calc |∫ x in P.cell j, g x|
      ≤ ∫ x in P.cell j, |g x| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in P.cell j, M :=
        setIntegral_mono_on hint_g hint_M (P.measurableSet_cell j) hM
    _ = P.cellLen j * M := by
        rw [Partition1D.cell_def, setIntegral_const,
          Real.volume_real_Ioo_of_le (P.node_castSucc_le_succ j), smul_eq_mul,
          ← Partition1D.cellLen_def]

/-! ### 2. Boundary-Unpenalized Flux `\eqref{eq:A-1}` Counterexamples -/

/-- The boundary-unpenalized diffusive flux `\eqref{eq:A-1}` (`lines 303–304`) violates the
interface admissibility inequality on every partition, polynomial degree, and penalty parameters
`(β0, β1)`. -/
theorem not_admissible_ddgDiffusiveFluxLiteral {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (k : ℕ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) :
    ¬ ∃ μ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ₂ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ wh : dgSpace P k,
        μ₁ * (∑ j : Fin N, cellNormSq P j (deriv wh.1)) +
            (∑ j : Fin (N + 1),
              (ddgDiffusiveFluxLiteral P β0 β1 wh.1 j * nodeJump P wh.1 j +
                nodeJump P wh.1 j * nodeAvg P (deriv wh.1) j)) ≥
          μ₂ * ∑ j : Fin (N + 1), (nodeJump P wh.1 j) ^ 2 / P.minStep j := by
  rintro ⟨μ₁, _, μ₂, hμ₂, h⟩
  let p : Fin N → ℝ[X] := fun _ ↦ 1
  have hp_mem : ∀ j : Fin N, p j ∈ Polynomial.degreeLE ℝ k := fun _ ↦ by
    simpa [p] using degreeLE_const k 1
  let wh : dgSpace P k := dgOfPoly P p hp_mem
  have hwh := h wh
  have hwh_coe : wh.1 = piecewisePoly P p := rfl
  rw [hwh_coe] at hwh
  have hder0 : ∀ j : Fin N, cellNormSq P j (deriv (piecewisePoly P p)) = 0 := fun j ↦ by
    have heq : Set.EqOn (deriv (piecewisePoly P p)) 0 (P.cell j) := fun x hx ↦ by
      simpa [p] using eqOn_deriv_piecewisePoly_cell P p j hx
    rw [cellNormSq_congr_eqOn P j heq, cellNormSq_zero]
  have havg0 : ∀ j : Fin (N + 1), nodeAvg P (deriv (piecewisePoly P p)) j = 0 := fun j ↦ by
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, nodeAvg_deriv_piecewisePoly_zero]; simp [p]
    · by_cases hjN : j.val = N
      · rw [show j = Fin.last N from Fin.ext hjN, nodeAvg_deriv_piecewisePoly_last]; simp [p]
      · rw [nodeAvg_deriv_piecewisePoly_interior P p (by omega) (by have := j.isLt; omega)]
        simp [p]
  have hjmp : ∀ j : Fin (N + 1),
      nodeJump P (piecewisePoly P p) j = if j.val = 0 then 1 else if j.val = N then -1 else 0 :=
    fun j ↦ by
      by_cases hj0 : j.val = 0
      · rw [show j = 0 from Fin.ext hj0, nodeJump_piecewisePoly_zero]; simp [p]
      · by_cases hjN : j.val = N
        · rw [show j = Fin.last N from Fin.ext hjN, nodeJump_piecewisePoly_last]
          simp [p, P.ne_zero_N]
        · rw [nodeJump_piecewisePoly_interior P p (by omega) (by have := j.isLt; omega)]
          simp [p, hj0, hjN]
  have hflux_sum : (∑ j : Fin (N + 1),
      (ddgDiffusiveFluxLiteral P β0 β1 (piecewisePoly P p) j * nodeJump P (piecewisePoly P p) j +
        nodeJump P (piecewisePoly P p) j * nodeAvg P (deriv (piecewisePoly P p)) j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have hjeq : j = 0 := Fin.ext hj0
      have hr : rightLim (deriv (piecewisePoly P p)) a = 0 := by
        rw [show rightLim (deriv (piecewisePoly P p)) a =
          rightLim (deriv (piecewisePoly P p)) (P.node 0) by rw [P.node_zero_eq],
          rightLim_deriv_piecewisePoly_of_lt P p (j := 0) P.pos_N]
        simp [p]
      rw [hjeq, ddgDiffusiveFluxLiteral_zero, havg0 0, hr]; ring
    · by_cases hjN : j.val = N
      · have hjeq : j = Fin.last N := Fin.ext hjN
        have hl : leftLim (deriv (piecewisePoly P p)) b = 0 := by
          rw [show leftLim (deriv (piecewisePoly P p)) b =
            leftLim (deriv (piecewisePoly P p)) (P.node (Fin.last N)) by rw [P.node_last_eq],
            leftLim_deriv_piecewisePoly_of_pos P p (j := Fin.last N) (by simp [P.pos_N])]
          simp [p]
        rw [hjeq, ddgDiffusiveFluxLiteral_last, havg0 (Fin.last N), hl]; ring
      · rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjN)]; ring
  have hrhs_ge : μ₂ * (1 / P.minStep 0) ≤
      μ₂ * ∑ j : Fin (N + 1), (nodeJump P (piecewisePoly P p) j) ^ 2 / P.minStep j := by
    refine mul_le_mul_of_nonneg_left ?_ hμ₂.1.le
    have hle := Finset.single_le_sum (f := fun j : Fin (N + 1) ↦
        (nodeJump P (piecewisePoly P p) j) ^ 2 / P.minStep j)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (P.minStep_nonneg j))
      (Finset.mem_univ (0 : Fin (N + 1)))
    simpa [hjmp 0] using hle
  have hpos : 0 < μ₂ * (1 / P.minStep 0) :=
    mul_pos hμ₂.1 (one_div_pos.mpr (P.minStep_pos 0))
  simp only [hder0, Finset.sum_const_zero, mul_zero, hflux_sum, add_zero] at hwh
  linarith

/-- For `k = 1`, `ε = 1`, `θ = 2 / 3`, and the benchmark convection-reaction data on the uniform
4-cell partition, the bilinear form built with `ddgDiffusiveFluxLiteral` (`\eqref{eq:A-1}`,
`lines 303–304`) is non-coercive for every choice of `(β0, β1)`. -/
theorem not_coercive_ddgDiffusiveFluxLiteral (β0 : Fin 5 → ℝ) (β1 : ℝ) :
    let P := uniformUnitPartition 4 (by decide)
    ∃ vh : dgSpace P 1,
      ddgBilinLiteral P 1 benchmarkConvection benchmarkReaction β0 β1 (2 / 3) vh.1 vh.1 < 0 := by
  intro P
  let p : Fin 4 → ℝ[X] := fun j ↦ if j = 0 then Polynomial.C (-4) * Polynomial.X + 1 else 0
  have hp_mem : ∀ j : Fin 4, p j ∈ Polynomial.degreeLE ℝ 1 := fun j ↦ by
    dsimp [p]; split_ifs
    · exact degreeLE_linear le_rfl (-4) 1
    · exact degreeLE_zero 1
  refine ⟨dgOfPoly P p hp_mem, ?_⟩
  rw [dgOfPoly_coe]
  have hnode : ∀ i : Fin 5, P.node i = (i.val : ℝ) / 4 := fun i ↦ by
    rw [uniformUnitPartition_node]; norm_num
  have hp_nz : ∀ {j : Fin 4}, j ≠ 0 → p j = 0 := fun hj ↦ by simp [p, hj]
  have hp0 : p 0 = Polynomial.C (-4) * Polynomial.X + 1 := by simp [p]
  have hjmp : ∀ i : Fin 5, nodeJump P (piecewisePoly P p) i = if i = 0 then 1 else 0 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [nodeJump_piecewisePoly_zero, show (⟨0, P.hN⟩ : Fin 4) = 0 from rfl, hp0, hnode 0]
      simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(1 : Fin 5).val, by decide⟩ : Fin 4) = 1 from rfl,
        show (⟨(1 : Fin 5).val - 1, by decide⟩ : Fin 4) = 0 from rfl,
        hp_nz (by decide), hp0, hnode]; simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(2 : Fin 5).val, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨(2 : Fin 5).val - 1, by decide⟩ : Fin 4) = 1 from rfl,
        hp_nz (by decide), hp_nz (by decide)]; simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(3 : Fin 5).val, by decide⟩ : Fin 4) = 3 from rfl,
        show (⟨(3 : Fin 5).val - 1, by decide⟩ : Fin 4) = 2 from rfl,
        hp_nz (by decide), hp_nz (by decide)]; simp
    · rw [show (4 : Fin 5) = Fin.last 4 from rfl, nodeJump_piecewisePoly_last,
        show (⟨4 - 1, Nat.sub_lt P.hN zero_lt_one⟩ : Fin 4) = 3 from rfl,
        hp_nz (by decide)]; simp
  have hv_0 : Set.EqOn (piecewisePoly P p) (fun x ↦ -4 * x + 1) (P.cell 0) := fun x hx ↦ by
    have h1 := eqOn_piecewisePoly_cell P p 0 hx
    rw [hp0] at h1; rw [h1]; simp
  have hdv_0 : Set.EqOn (deriv (piecewisePoly P p)) (fun _ ↦ -4) (P.cell 0) := fun x hx ↦ by
    have h1 := eqOn_deriv_piecewisePoly_cell P p 0 hx
    rw [hp0] at h1; simpa using h1
  have hv_nz : ∀ j : Fin 4, j ≠ 0 → Set.EqOn (piecewisePoly P p) 0 (P.cell j) :=
    fun j hj x hx ↦ by simpa [hp_nz hj] using eqOn_piecewisePoly_cell P p j hx
  have hdv_nz : ∀ j : Fin 4, j ≠ 0 → Set.EqOn (deriv (piecewisePoly P p)) 0 (P.cell j) :=
    fun j hj x hx ↦ by simpa [hp_nz hj] using eqOn_deriv_piecewisePoly_cell P p j hx
  have hB1 : ddgB1Literal P 1 β0 β1 (piecewisePoly P p) (piecewisePoly P p) = -4 := by
    rw [ddgB1Literal_def]
    have hcell : (∑ j : Fin 4, (1 : ℝ) *
        cellInner P j (deriv (piecewisePoly P p)) (deriv (piecewisePoly P p))) = 4 := by
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [cellInner_congr_eqOn P 0 hdv_0 hdv_0, cellInner_eq_intervalIntegral]
        simp [hnode]
      · intro j _ hj0
        rw [cellInner_congr_eqOn P j (hdv_nz j hj0) (hdv_nz j hj0), cellInner_zero_left,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hnode_sum : (∑ j : Fin 5,
        (ddgDiffusiveFluxLiteral P β0 β1 (piecewisePoly P p) j *
            nodeJump P (piecewisePoly P p) j +
          nodeJump P (piecewisePoly P p) j * nodeAvg P (deriv (piecewisePoly P p)) j)) = -8 := by
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · have h_avg0 : nodeAvg P (deriv (piecewisePoly P p)) 0 = -4 := by
          rw [nodeAvg_deriv_piecewisePoly_zero, show (⟨0, P.hN⟩ : Fin 4) = 0 from rfl, hp0]
          simp
        have h_flux0 : ddgDiffusiveFluxLiteral P β0 β1 (piecewisePoly P p) 0 = -4 := by
          rw [ddgDiffusiveFluxLiteral_zero, show rightLim (deriv (piecewisePoly P p)) 0 =
            rightLim (deriv (piecewisePoly P p)) (P.node 0) by rw [P.node_zero_eq],
            rightLim_deriv_piecewisePoly_of_lt P p (j := 0) (by decide),
            show (⟨(0 : Fin 5).val, by decide⟩ : Fin 4) = 0 from rfl, hp0]
          simp
        rw [hjmp 0, h_flux0, h_avg0]; norm_num
      · intro j _ hj0; rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; ring
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hcell, hnode_sum]; ring
  have hda : ∀ x : ℝ, deriv benchmarkConvection x = -1 := fun x ↦ by
    rw [benchmarkConvection_def]; exact ((hasDerivAt_id x).const_sub 3).deriv
  have hB23 : ddgB2 P benchmarkConvection (2 / 3) (piecewisePoly P p) (piecewisePoly P p) +
      ddgB3 P benchmarkReaction (piecewisePoly P p) (piecewisePoly P p) = 13 / 8 := by
    rw [ddgB2_def, ddgB3_def]
    have hci1 : (∑ j : Fin 4, cellInner P j (fun x ↦ benchmarkConvection x * piecewisePoly P p x)
        (deriv (piecewisePoly P p))) = -35 / 24 := by
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · have heq0 : Set.EqOn (fun x ↦ benchmarkConvection x * piecewisePoly P p x)
            (fun x ↦ (3 - x) * (-4 * x + 1)) (P.cell 0) := fun x hx ↦ by
          dsimp; rw [benchmarkConvection_apply, hv_0 hx]
        rw [cellInner_congr_eqOn P 0 heq0 hdv_0, cellInner_eq_intervalIntegral]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hnode, Fin.val_zero, Nat.cast_zero,
          zero_div, Fin.val_one, Nat.cast_one]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 4),
            HasDerivAt (fun t ↦ -4 * (3 * t - 13 / 2 * t ^ 2 + 4 / 3 * t ^ 3))
              ((3 - x) * (-4 * x + 1) * -4) x := fun x _ ↦ by
          have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * t - 13 / 2 * t ^ 2 + 4 / 3 * t ^ 3)
              (3 * 1 - 13 / 2 * (2 * x ^ (2 - 1)) + 4 / 3 * (3 * x ^ (3 - 1))) x :=
            (((hasDerivAt_id x).const_mul 3).fun_sub
              ((hasDerivAt_pow 2 x).const_mul (13 / 2))).fun_add
              ((hasDerivAt_pow 3 x).const_mul (4 / 3))
          convert hd1.const_mul (-4 : ℝ) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((((continuous_const.sub continuous_id).mul
            ((continuous_const.mul continuous_id).add continuous_const)).mul
            continuous_const).intervalIntegrable _ _)]
        norm_num
      · intro j _ hj0
        exact (cellInner_congr_eqOn P j (fun x hx ↦ by simp [hv_nz j hj0 hx])
          (hdv_nz j hj0)).trans (cellInner_zero_left P j _)
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hci_v2 : (∑ j : Fin 4, cellInner P j (piecewisePoly P p) (piecewisePoly P p)) =
        1 / 12 := by
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [cellInner_congr_eqOn P 0 hv_0 hv_0, cellInner_eq_intervalIntegral]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hnode, Fin.val_zero, Nat.cast_zero,
          zero_div, Fin.val_one, Nat.cast_one]
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 4),
            HasDerivAt (fun t ↦ -1 / 12 * (-4 * t + 1) ^ 3)
              ((-4 * x + 1) * (-4 * x + 1)) x := fun x _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ -4 * t + 1) (-4) x := by
            simpa using ((hasDerivAt_id x).const_mul (-4 : ℝ)).add_const 1
          convert (hlin.pow 3).const_mul (-1 / 12 : ℝ) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((((continuous_const.mul continuous_id).add continuous_const).mul
            ((continuous_const.mul continuous_id).add
              continuous_const)).intervalIntegrable _ _)]
        norm_num
      · intro j _ hj0
        exact (cellInner_congr_eqOn P j (hv_nz j hj0) (hv_nz j hj0)).trans
          (cellInner_zero_left P j _)
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hci2 : (∑ j : Fin 4,
        cellInner P j (fun x ↦ deriv benchmarkConvection x * piecewisePoly P p x)
          (piecewisePoly P p)) = -(1 / 12) := by
      simp_rw [hda, show (fun x ↦ (-1 : ℝ) * piecewisePoly P p x) = -piecewisePoly P p by
        ext; simp, cellInner_neg_left, Finset.sum_neg_distrib, hci_v2]
    have hci3 : (∑ j : Fin 4,
        cellInner P j (fun x ↦ benchmarkReaction x * piecewisePoly P p x)
          (piecewisePoly P p)) = 1 / 12 := by
      simp_rw [benchmarkReaction_apply, one_mul]; exact hci_v2
    have hnode2 : (∑ j : Fin 5,
        benchmarkConvection (P.node j) * upwindFlux P (2 / 3) (piecewisePoly P p) j *
          nodeJump P (piecewisePoly P p) j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; rw [upwindFlux_zero]; ring
      · rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; ring
    rw [hci1, hci2, hci3, hnode2]; norm_num
  rw [ddgBilinLiteral_def, hB1, add_assoc, hB23]; norm_num

/-! ### 3. Hilbert-Matrix Factor Counterexample (`\label{PPPPPP}`, `line 397`) -/

/-- On the uniform 4-cell partition at degree `k = 1`, `μ₁ = 1 / 2`, `μ₂ = 1 / 2`, and
`β0 = fun _ ↦ 1`, the bound `β0 j ≥ μ₂ + (1 / (4 * μ₁)) * hilbertOnesRayleighMax 1` holds at
every node, yet `ddgDiffusiveFlux P β0 0` is not admissible (`\label{PPPPPP}`, `line 397`). -/
theorem not_isAdmissibleDDGFlux_hilbert_quarter_factor :
    let P := uniformUnitPartition 4 (by decide)
    let μ₁ : ℝ := 1 / 2
    let μ₂ : ℝ := 1 / 2
    let β0 : Fin 5 → ℝ := fun _ ↦ 1
    μ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ μ₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ j : Fin 5, β0 j ≥ μ₂ + (1 / (4 * μ₁)) * hilbertOnesRayleighMax 1) ∧
      ¬ IsAdmissibleDDGFlux P 1 β0 0 := by
  intro P μ₁ μ₂ β0
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num [hilbertOnesRayleighMax_eq_sq], ?_⟩
  rw [isAdmissibleDDGFlux_iff]
  rintro ⟨μ₁', hμ₁', μ₂', hμ₂', hadm⟩
  let p : Fin 4 → ℝ[X] := fun j ↦ Polynomial.X - Polynomial.C (P.cellMid j)
  have hp_mem : ∀ j : Fin 4, p j ∈ Polynomial.degreeLE ℝ 1 := fun j ↦ by
    simpa [p, sub_eq_add_neg] using degreeLE_linear le_rfl 1 (-P.cellMid j)
  have hwh := hadm (dgOfPoly P p hp_mem)
  rw [dgOfPoly_coe] at hwh
  have hlen : ∀ j : Fin 4, P.cellLen j = 1 / 4 := fun j ↦ by
    rw [uniformUnitPartition_cellLen]; norm_num
  have hmin : ∀ i : Fin 5, P.minStep i = 1 / 4 := fun i ↦ by
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext hi0, Partition1D.minStep_zero, hlen]
    · by_cases hi4 : i.val = 4
      · rw [show i = Fin.last 4 from Fin.ext hi4, Partition1D.minStep_last, hlen]
      · rw [Partition1D.minStep_interior P (by omega) (by omega), hlen, hlen, min_self]
  have hder_eq : ∀ j : Fin 4, Set.EqOn (deriv (piecewisePoly P p)) 1 (P.cell j) :=
    fun j x hx ↦ by simpa [p] using eqOn_deriv_piecewisePoly_cell P p j hx
  have hcell_sum : (∑ j : Fin 4, cellNormSq P j (deriv (piecewisePoly P p))) = 1 := by
    have hterm : ∀ j : Fin 4, cellNormSq P j (deriv (piecewisePoly P p)) = 1 / 4 := fun j ↦ by
      rw [cellNormSq_congr_eqOn P j (hder_eq j), cellNormSq_eq_intervalIntegral]
      simp [← Partition1D.cellLen_def, hlen j]
    simp [hterm]
  have havg : ∀ i : Fin 5, nodeAvg P (deriv (piecewisePoly P p)) i = 1 := fun i ↦ by
    have hp_d : ∀ j : Fin 4, (p j).derivative = 1 := fun j ↦ by simp [p]
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext hi0, nodeAvg_deriv_piecewisePoly_zero, hp_d]; simp
    · by_cases hi4 : i.val = 4
      · rw [show i = Fin.last 4 from Fin.ext hi4, nodeAvg_deriv_piecewisePoly_last, hp_d]; simp
      · rw [nodeAvg_deriv_piecewisePoly_interior P p (by omega) (by have := i.isLt; omega),
          hp_d, hp_d]
        norm_num
  have hjmp : ∀ i : Fin 5, nodeJump P (piecewisePoly P p) i =
      if i.val = 0 ∨ i.val = 4 then -(1 / 8) else -(1 / 4) := fun i ↦ by
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hi0) h),
        show i = 0 from Fin.ext hi0, nodeJump_piecewisePoly_zero,
        show (⟨0, P.hN⟩ : Fin 4) = 0 from rfl,
        show P.node 0 = P.node (0 : Fin 4).castSucc from rfl]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Partition1D.node_castSucc_sub_cellMid, hlen]
      norm_num
    · by_cases hi4 : i.val = 4
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hi4) h),
          show i = Fin.last 4 from Fin.ext hi4, nodeJump_piecewisePoly_last,
          show (⟨4 - 1, Nat.sub_lt P.hN zero_lt_one⟩ : Fin 4) = 3 from rfl,
          show P.node (Fin.last 4) = P.node (3 : Fin 4).succ from rfl]
        simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Partition1D.node_succ_sub_cellMid, hlen]
        norm_num
      · rw [nodeJump_piecewisePoly_interior P p (by omega) (by have := i.isLt; omega)]
        let iR : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩
        let iL : Fin 4 := ⟨i.val - 1, by omega⟩
        have hc : P.node i = P.node iR.castSucc := rfl
        have hs : P.node i = P.node iL.succ := congrArg P.node (Fin.ext (by simp [iL]; omega))
        simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hc, Partition1D.node_castSucc_sub_cellMid, hlen iR]
        conv_lhs => rhs; rw [← hc, hs, Partition1D.node_succ_sub_cellMid, hlen iL]
        simp [hi0, hi4]; norm_num
  have hflux_sum : (∑ i : Fin 5,
      (ddgDiffusiveFlux P β0 0 (piecewisePoly P p) i * nodeJump P (piecewisePoly P p) i +
        nodeJump P (piecewisePoly P p) i * nodeAvg P (deriv (piecewisePoly P p)) i)) =
      -(9 / 8) := by
    have hterm : ∀ i : Fin 5,
        ddgDiffusiveFlux P β0 0 (piecewisePoly P p) i * nodeJump P (piecewisePoly P p) i +
          nodeJump P (piecewisePoly P p) i * nodeAvg P (deriv (piecewisePoly P p)) i =
          if i.val = 0 ∨ i.val = 4 then -(3 / 16) else -(1 / 4) := fun i ↦ by
      rw [ddgDiffusiveFlux_def, havg i, hmin i, hjmp i]
      simp only [β0, zero_mul]
      split_ifs <;> norm_num
    simp_rw [hterm, Fin.sum_univ_five]
    norm_num
  rw [hcell_sum, hflux_sum] at hwh
  have hrhs_nn :
      0 ≤ μ₂' * ∑ j : Fin 5, (nodeJump P (piecewisePoly P p) j) ^ 2 / P.minStep j :=
    mul_nonneg hμ₂'.1.le
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (P.minStep_nonneg j))
  linarith [hμ₁'.2]

/-! ### 4. Energy-Norm Coercivity Constant Counterexample (`\eqref{eq:energy norm 1}`,
`line 470`) -/

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

/-- On the 4-cell Shishkin mesh with `ε = 1 / 16`, `α = 2`, `γ = 3 / 2`, `σ = 2`, `θ = 2 / 3`,
`k = 1`, `β1 = 0`, and `β0 = fun _ ↦ 64`, the diffusive flux is admissible and the benchmark data
is coercive, yet coercivity with constant `1` in the full energy norm (`\eqref{eq:energy norm 1}`,
`line 470`) fails. -/
theorem not_ddgBilin_ge_one_mul_energyNormSq :
    ∃ hτ : shishkinTau (1 / 16) 2 2 4 ≤ 1 / 2,
      let P := shishkinMesh (1 / 16) 2 2 4 (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) hτ
      let β0 : Fin 5 → ℝ := fun _ ↦ 64
      IsAdmissibleDDGFlux P 1 β0 0 ∧
        IsCoerciveConvDiffData 2 (3 / 2) benchmarkConvection benchmarkReaction ∧
        ∃ vh : dgSpace P 1,
          ddgBilin P (1 / 16) benchmarkConvection benchmarkReaction β0 0 (2 / 3) vh.1 vh.1 <
            ddgEnergyNormSq P (1 / 16) (3 / 2) β0 vh.1 := by
  have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hτ : shishkinTau (1 / 16) 2 2 4 ≤ 1 / 2 := by
    rw [shishkinTau_def]; linarith [log_four_lt_two]
  refine ⟨hτ, ?_⟩
  intro P β0
  have hadm : IsAdmissibleDDGFlux P 1 β0 0 :=
    isAdmissibleDDGFlux_of_four_mul_bound P fun _ ↦ by
      simp only [β0, ddgFluxBoundConst_def]; norm_num
  refine ⟨hadm, isCoerciveConvDiffData_benchmark, ?_⟩
  let hf : ℝ := P.cellLen ⟨3, by decide⟩
  have hhf_eq : hf = Real.log 4 / 32 := by
    dsimp [hf]
    rw [shishkinMesh_cellLen_fine (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hτ (by decide), shishkinTau_def]
    norm_num; ring
  have hhf_pos : 0 < hf := P.cellLen_pos _
  have hmin3 : P.minStep (3 : Fin 5) = hf := by
    dsimp [hf]
    rw [shishkinMesh_minStep_of_gt_half (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hτ (by decide),
      shishkinMesh_cellLen_fine (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hτ (j := (3 : Fin 4)) (by decide)]
  let p : Fin 4 → ℝ[X] :=
    fun j ↦ if j = 3 then Polynomial.C (-1 / hf) * Polynomial.X + Polynomial.C (1 / hf) else 0
  have hp_mem : ∀ j : Fin 4, p j ∈ Polynomial.degreeLE ℝ 1 := fun j ↦ by
    dsimp [p]; split_ifs
    · exact degreeLE_linear le_rfl (-1 / hf) (1 / hf)
    · exact degreeLE_zero 1
  refine ⟨dgOfPoly P p hp_mem, ?_⟩
  rw [dgOfPoly_coe]
  have hp_nz : ∀ {j : Fin 4}, j ≠ 3 → p j = 0 := fun hj ↦ by simp [p, hj]
  have hp3 : p 3 = Polynomial.C (-1 / hf) * Polynomial.X + Polynomial.C (1 / hf) := by simp [p]
  have hnode4 : P.node (Fin.last 4) = 1 := P.node_last_eq
  have hnode3 : P.node ⟨3, by decide⟩ = 1 - hf := by
    have hdef : hf = P.node (Fin.last 4) - P.node ⟨3, by decide⟩ := P.cellLen_def ⟨3, by decide⟩
    rw [hnode4] at hdef; linarith
  have hv_3 : Set.EqOn (piecewisePoly P p) (fun x ↦ (1 - x) / hf) (P.cell 3) := fun x hx ↦ by
    have h1 := eqOn_piecewisePoly_cell P p 3 hx
    rw [hp3] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h1
    rw [h1]; ring
  have hdv_3 : Set.EqOn (deriv (piecewisePoly P p)) (fun _ ↦ -1 / hf) (P.cell 3) :=
    fun x hx ↦ by simpa [hp3] using eqOn_deriv_piecewisePoly_cell P p 3 hx
  have hv_nz : ∀ j : Fin 4, j ≠ 3 → Set.EqOn (piecewisePoly P p) 0 (P.cell j) :=
    fun j hj x hx ↦ by simpa [hp_nz hj] using eqOn_piecewisePoly_cell P p j hx
  have hdv_nz : ∀ j : Fin 4, j ≠ 3 → Set.EqOn (deriv (piecewisePoly P p)) 0 (P.cell j) :=
    fun j hj x hx ↦ by simpa [hp_nz hj] using eqOn_deriv_piecewisePoly_cell P p j hx
  have hjmp : ∀ i : Fin 5, nodeJump P (piecewisePoly P p) i = if i = 3 then 1 else 0 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [nodeJump_piecewisePoly_zero, show (⟨0, P.hN⟩ : Fin 4) = 0 from rfl,
        hp_nz (by decide)]; simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(1 : Fin 5).val, by decide⟩ : Fin 4) = 1 from rfl,
        show (⟨(1 : Fin 5).val - 1, by decide⟩ : Fin 4) = 0 from rfl,
        hp_nz (by decide), hp_nz (by decide)]; simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(2 : Fin 5).val, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨(2 : Fin 5).val - 1, by decide⟩ : Fin 4) = 1 from rfl,
        hp_nz (by decide), hp_nz (by decide)]; simp
    · rw [nodeJump_piecewisePoly_interior P p (by decide) (by decide),
        show (⟨(3 : Fin 5).val, by decide⟩ : Fin 4) = 3 from rfl,
        show (⟨(3 : Fin 5).val - 1, by decide⟩ : Fin 4) = 2 from rfl, hp3, hp_nz (by decide)]
      simp only [Polynomial.eval_zero, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, show P.node 3 = 1 - hf from hnode3]
      field_simp [hhf_pos.ne']; ring
    · rw [show (4 : Fin 5) = Fin.last 4 from rfl, nodeJump_piecewisePoly_last,
        show (⟨4 - 1, Nat.sub_lt P.hN zero_lt_one⟩ : Fin 4) = 3 from rfl, hp3]
      simp only [hnode4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      field_simp [hhf_pos.ne']; ring
  have hdv_sq_sum : (∑ j : Fin 4, cellNormSq P j (deriv (piecewisePoly P p))) = 1 / hf := by
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · rw [cellNormSq_congr_eqOn P 3 hdv_3, cellNormSq_eq_intervalIntegral]
      simp only [intervalIntegral.integral_const, smul_eq_mul, ← Partition1D.cellLen_def]
      change (P.cellLen ⟨3, by decide⟩) * (-1 / hf) ^ 2 = 1 / hf
      field_simp [hhf_pos.ne']; ring
    · intro j _ hj3; rw [cellNormSq_congr_eqOn P j (hdv_nz j hj3), cellNormSq_zero]
    · intro h; exact absurd (Finset.mem_univ 3) h
  have hB1 : ddgB1 P (1 / 16) β0 0 (piecewisePoly P p) (piecewisePoly P p) =
      (1 / 16) * (64 / hf) := by
    rw [ddgB1_def]
    simp_rw [← cellNormSq_eq_cellInner_self, ← Finset.mul_sum, hdv_sq_sum]
    have hnode_sum : (∑ j : Fin 5,
        (ddgDiffusiveFlux P β0 0 (piecewisePoly P p) j * nodeJump P (piecewisePoly P p) j +
          nodeJump P (piecewisePoly P p) j * nodeAvg P (deriv (piecewisePoly P p)) j)) =
        64 / hf - 1 / hf := by
      rw [Finset.sum_eq_single (3 : Fin 5)]
      · have havg3 : nodeAvg P (deriv (piecewisePoly P p)) 3 = -(1 / (2 * hf)) := by
          rw [nodeAvg_deriv_piecewisePoly_interior P p (by decide) (by decide),
            show (⟨(3 : Fin 5).val, by decide⟩ : Fin 4) = 3 from rfl,
            show (⟨(3 : Fin 5).val - 1, by decide⟩ : Fin 4) = 2 from rfl,
            hp3, hp_nz (by decide)]
          simp; ring
        rw [ddgDiffusiveFlux_interior P β0 0 _ (by decide) (by decide), hjmp 3, havg3, hmin3]
        simp [β0]; ring
      · intro j _ hj3; rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj3)]; ring
      · intro h; exact absurd (Finset.mem_univ 3) h
    rw [hnode_sum]; ring
  have hda : ∀ x : ℝ, deriv benchmarkConvection x = -1 := fun x ↦ by
    rw [benchmarkConvection_def]; exact ((hasDerivAt_id x).const_sub 3).deriv
  have hB23 : ddgB2 P benchmarkConvection (2 / 3) (piecewisePoly P p) (piecewisePoly P p) +
      ddgB3 P benchmarkReaction (piecewisePoly P p) (piecewisePoly P p) =
      (1 / 6) * benchmarkConvection (P.node ⟨3, by decide⟩) +
        (3 / 2) * ∑ j : Fin 4, cellNormSq P j (piecewisePoly P p) := by
    rw [ddgB2_def, ddgB3_def]
    have hv_sq_3 : (∑ j : Fin 4, cellNormSq P j (piecewisePoly P p)) =
        cellNormSq P 3 (piecewisePoly P p) := by
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · intro j _ hj3; rw [cellNormSq_congr_eqOn P j (hv_nz j hj3), cellNormSq_zero]
      · intro h; exact absurd (Finset.mem_univ 3) h
    have hci1 : -(∑ j : Fin 4, cellInner P j (fun x ↦ benchmarkConvection x * piecewisePoly P p x)
        (deriv (piecewisePoly P p))) =
        (1 / 2) * benchmarkConvection (P.node ⟨3, by decide⟩) -
          (1 / 2) * cellNormSq P 3 (piecewisePoly P p) := by
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · have heq3 : Set.EqOn (fun x ↦ benchmarkConvection x * piecewisePoly P p x)
            (fun x ↦ (3 - x) * ((1 - x) / hf)) (P.cell 3) := fun x hx ↦ by
          dsimp; rw [benchmarkConvection_apply, hv_3 hx]
        rw [cellInner_congr_eqOn P 3 heq3 hdv_3, cellInner_eq_intervalIntegral,
          cellNormSq_congr_eqOn P 3 hv_3, cellNormSq_eq_intervalIntegral]
        have hnode_l : P.node (3 : Fin 4).castSucc = P.node ⟨3, by decide⟩ := rfl
        have hnode_r : P.node (3 : Fin 4).succ = 1 := hnode4
        rw [hnode_l, hnode_r, hnode3]
        let fA : ℝ → ℝ := fun x ↦ -((3 - x) * ((1 - x) / hf) * (-1 / hf))
        let fB : ℝ → ℝ := fun x ↦ (1 / 2) * ((1 - x) / hf) ^ 2
        have hint_A : IntervalIntegrable fA volume (1 - hf) 1 :=
          ((((continuous_const.sub continuous_id).mul
            ((continuous_const.sub continuous_id).div_const hf)).mul
            continuous_const).neg).intervalIntegrable _ _
        have hint_B : IntervalIntegrable fB volume (1 - hf) 1 :=
          ((((continuous_const.sub continuous_id).div_const hf).pow 2).const_mul
            (1 / 2)).intervalIntegrable _ _
        have hd : ∀ x ∈ Set.uIcc (1 - hf) 1,
            HasDerivAt (fun t ↦ -(1 / 2) * (3 - t) * ((1 - t) / hf) ^ 2) (fA x + fB x) x :=
          fun x _ ↦ by
            have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * (3 - t)) (1 / 2) x := by
              simpa using (((hasDerivAt_id x).const_sub 3).const_mul (-(1 / 2 : ℝ)))
            have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / hf) (-1 / hf) x := by
              simpa using ((hasDerivAt_id x).const_sub 1).div_const hf
            convert h1.mul (hlin.pow 2) using 1; dsimp [fA, fB]; ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_A.add hint_B)
        rw [intervalIntegral.integral_add hint_A hint_B] at hftc
        have hA_eq : ∫ x in (1 - hf)..1, fA x =
            -(∫ x in (1 - hf)..1, (3 - x) * ((1 - x) / hf) * (-1 / hf)) := by
          simp only [fA, intervalIntegral.integral_neg]
        have hB_eq : ∫ x in (1 - hf)..1, fB x =
            (1 / 2) * ∫ x in (1 - hf)..1, ((1 - x) / hf) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
        rw [benchmarkConvection_apply]
        have heval : -(1 / 2 : ℝ) * (3 - 1) * ((1 - 1) / hf) ^ 2 -
            -(1 / 2) * (3 - (1 - hf)) * ((1 - (1 - hf)) / hf) ^ 2 =
            (1 / 2) * (3 - (1 - hf)) := by
          field_simp [hhf_pos.ne']; ring
        linarith
      · intro j _ hj3
        exact (cellInner_congr_eqOn P j (fun x hx ↦ by simp [hv_nz j hj3 hx])
          (hdv_nz j hj3)).trans (cellInner_zero_left P j _)
      · intro h; exact absurd (Finset.mem_univ 3) h
    have hci2 : -(∑ j : Fin 4,
        cellInner P j (fun x ↦ deriv benchmarkConvection x * piecewisePoly P p x)
          (piecewisePoly P p)) = cellNormSq P 3 (piecewisePoly P p) := by
      simp_rw [hda, show (fun x ↦ (-1 : ℝ) * piecewisePoly P p x) = -piecewisePoly P p by
        ext; simp, cellInner_neg_left, Finset.sum_neg_distrib, neg_neg,
        ← cellNormSq_eq_cellInner_self, hv_sq_3]
    have hci3 : (∑ j : Fin 4,
        cellInner P j (fun x ↦ benchmarkReaction x * piecewisePoly P p x) (piecewisePoly P p)) =
        cellNormSq P 3 (piecewisePoly P p) := by
      simp_rw [benchmarkReaction_apply, one_mul, ← cellNormSq_eq_cellInner_self, hv_sq_3]
    have hnode2 : -(∑ j : Fin 5,
        benchmarkConvection (P.node j) * upwindFlux P (2 / 3) (piecewisePoly P p) j *
          nodeJump P (piecewisePoly P p) j) =
        -(1 / 3) * benchmarkConvection (P.node ⟨3, by decide⟩) := by
      rw [Finset.sum_eq_single (3 : Fin 5)]
      · have hup3 : upwindFlux P (2 / 3) (piecewisePoly P p) 3 = 1 / 3 := by
          rw [upwindFlux_interior P (2 / 3) _ (by decide) (by decide), upwindTrace_def,
            leftLim_piecewisePoly_of_pos P p (by decide),
            rightLim_piecewisePoly_of_lt P p (by decide),
            show (⟨(3 : Fin 5).val, by decide⟩ : Fin 4) = 3 from rfl,
            show (⟨(3 : Fin 5).val - 1, by decide⟩ : Fin 4) = 2 from rfl,
            hp3, hp_nz (by decide)]
          simp only [Polynomial.eval_zero, mul_zero, zero_add, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            show P.node 3 = 1 - hf from hnode3]
          field_simp [hhf_pos.ne']; ring
        rw [hup3, hjmp 3]; norm_num; ring
      · intro j _ hj3; rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj3)]; ring
      · intro h; exact absurd (Finset.mem_univ 3) h
    rw [hv_sq_3]; linarith
  have hE : ddgEnergyNormSq P (1 / 16) (3 / 2) β0 (piecewisePoly P p) =
      (1 / 16) / hf + (3 / 2) * (∑ j : Fin 4, cellNormSq P j (piecewisePoly P p)) +
        (1 / 16) * (64 / hf) := by
    rw [ddgEnergyNormSq_def, hdv_sq_sum]
    have hjmp_sum : (∑ j : Fin 5, (β0 j / P.minStep j) * (nodeJump P (piecewisePoly P p) j) ^ 2) =
        64 / hf := by
      rw [Finset.sum_eq_single (3 : Fin 5)]
      · rw [hjmp 3, hmin3]; simp [β0]
      · intro j _ hj3; rw [hjmp j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj3)]; ring
      · intro h; exact absurd (Finset.mem_univ 3) h
    rw [hjmp_sum]; ring
  have ha_bd : (1 / 6 : ℝ) * benchmarkConvection (P.node ⟨3, by decide⟩) ≤ 1 / 2 := by
    have h0 := P.left_le_node ⟨3, by decide⟩
    rw [benchmarkConvection_apply]; linarith
  have hdiff : 1 < (1 / 16 : ℝ) / hf := by
    rw [hhf_eq, show (1 / 16 : ℝ) / (Real.log 4 / 32) = 2 / Real.log 4 by ring,
      one_lt_div hlog_pos]
    exact log_four_lt_two
  rw [ddgBilin_def, hB1, add_assoc, hB23, hE]
  linarith

/-! ### 5. Shared Transition Tent and Literal Penalty-Schedule Failures -/

private lemma log_le_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ 2) := by rw [Real.sq_sqrt hN_pos.le]
    _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hs_pos
    _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith

private noncomputable def transTentPoly {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) :
    Fin N → ℝ[X] := fun j ↦
  let m : ℕ := N / 2
  let iL : Fin N := ⟨m - 1, by omega⟩
  let iR : Fin N := ⟨m, by omega⟩
  if j.val = m - 1 then
    Polynomial.C (-1 / P.cellLen iL) * Polynomial.X +
      Polynomial.C (P.node iL.castSucc / P.cellLen iL)
  else if j.val = m then
    Polynomial.C (-1 / P.cellLen iR) * Polynomial.X +
      Polynomial.C (P.node iR.succ / P.cellLen iR)
  else 0

private lemma natDegree_transTentPoly_le {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N)
    (j : Fin N) : (transTentPoly P hN j).natDegree ≤ 1 := by
  dsimp [transTentPoly]
  split_ifs
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  · simp

private noncomputable def transTent {N k : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N)
    (hk : 1 ≤ k) : dgSpace P k :=
  dgOfPoly P (transTentPoly P hN) fun j ↦
    Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr ((natDegree_transTentPoly_le P hN j).trans hk))

private lemma transTentPoly_eval_L_left {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) :
    let iL : Fin N := ⟨N / 2 - 1, by omega⟩
    (transTentPoly P hN iL).eval (P.node iL.castSucc) = 0 := by
  intro iL; simp [transTentPoly, iL]; ring

private lemma transTentPoly_eval_L_right {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) :
    let iL : Fin N := ⟨N / 2 - 1, by omega⟩
    (transTentPoly P hN iL).eval (P.node iL.succ) = -1 := by
  intro iL
  dsimp [transTentPoly, iL]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change (-1 / P.cellLen iL) * P.node iL.succ + P.node iL.castSucc / P.cellLen iL = -1
  have h1 : (-1 / P.cellLen iL) * P.node iL.succ + P.node iL.castSucc / P.cellLen iL =
      -(P.node iL.succ - P.node iL.castSucc) / P.cellLen iL := by ring
  rw [h1, ← P.cellLen_def iL, neg_div, div_self (P.cellLen_pos iL).ne']

private lemma transTentPoly_eval_R_left {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) :
    let iR : Fin N := ⟨N / 2, by omega⟩
    (transTentPoly P hN iR).eval (P.node iR.castSucc) = 1 := by
  intro iR
  have hne : N / 2 ≠ N / 2 - 1 := by omega
  dsimp [transTentPoly, iR]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change (-1 / P.cellLen iR) * P.node iR.castSucc + P.node iR.succ / P.cellLen iR = 1
  have h1 : (-1 / P.cellLen iR) * P.node iR.castSucc + P.node iR.succ / P.cellLen iR =
      (P.node iR.succ - P.node iR.castSucc) / P.cellLen iR := by ring
  rw [h1, ← P.cellLen_def iR, div_self (P.cellLen_pos iR).ne']

private lemma transTentPoly_eval_R_right {N : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) :
    let iR : Fin N := ⟨N / 2, by omega⟩
    (transTentPoly P hN iR).eval (P.node iR.succ) = 0 := by
  intro iR
  have hne : N / 2 ≠ N / 2 - 1 := by omega
  simp [transTentPoly, iR, hne]; ring

private lemma nodeJump_transTent {N k : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) (hk : 1 ≤ k)
    (j : Fin (N + 1)) :
    nodeJump P (transTent P hN hk).1 j = if j.val = N / 2 then 2 else 0 := by
  let m : ℕ := N / 2
  let iL : Fin N := ⟨m - 1, by omega⟩
  let iR : Fin N := ⟨m, by omega⟩
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmN : m + 1 < N := by dsimp [m]; omega
  have hp_other : ∀ {r : Fin N}, r.val ≠ m - 1 → r.val ≠ m → transTentPoly P hN r = 0 :=
    fun h1 h2 ↦ by simp [transTentPoly, m, h1, h2]
  rw [transTent, dgOfPoly_coe]
  by_cases hj0 : j.val = 0
  · have h0a : (⟨0, P.hN⟩ : Fin N).val ≠ m - 1 := by dsimp [m]; omega
    have h0b : (⟨0, P.hN⟩ : Fin N).val ≠ m := by dsimp [m]; omega
    have h0c : (0 : Fin (N + 1)).val ≠ N / 2 := by simp; omega
    rw [show j = 0 from Fin.ext hj0, nodeJump_piecewisePoly_zero,
      hp_other h0a h0b, Polynomial.eval_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h h0c)]
  · by_cases hjN : j.val = N
    · have hNa : (⟨N - 1, Nat.sub_lt P.hN zero_lt_one⟩ : Fin N).val ≠ m - 1 := by
        dsimp [m]; omega
      have hNb : (⟨N - 1, Nat.sub_lt P.hN zero_lt_one⟩ : Fin N).val ≠ m := by
        dsimp [m]; omega
      have hNc : (Fin.last N).val ≠ N / 2 := by simp; omega
      rw [show j = Fin.last N from Fin.ext hjN, nodeJump_piecewisePoly_last,
        hp_other hNa hNb, Polynomial.eval_zero, neg_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hNc)]
    · have hp : 0 < j.val := by omega
      have hl : j.val < N := by have := j.isLt; omega
      rw [nodeJump_piecewisePoly_interior P _ hp hl]
      by_cases hjm : j.val = m
      · have hjR : (⟨j.val, hl⟩ : Fin N) = iR := Fin.ext (by simp [iR, hjm])
        have hjL : (⟨j.val - 1, by omega⟩ : Fin N) = iL := Fin.ext (by simp [iL, hjm])
        have hnR : P.node j = P.node iR.castSucc := congrArg P.node (Fin.ext (by simp [iR, hjm]))
        have hnL : P.node j = P.node iL.succ :=
          congrArg P.node (Fin.ext (by simp [iL, hjm]; omega))
        rw [hjR, hjL, hnR, transTentPoly_eval_R_left P hN, ← hnR, hnL,
          transTentPoly_eval_L_right P hN, ite_eq_left_iff.mpr (fun h ↦ absurd hjm h)]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
        have hR0 : (transTentPoly P hN ⟨j.val, hl⟩).eval (P.node j) = 0 := by
          by_cases hjL : j.val = m - 1
          · rw [show (⟨j.val, hl⟩ : Fin N) = iL from Fin.ext (by simp [iL, hjL]),
              show P.node j = P.node iL.castSucc from
                congrArg P.node (Fin.ext (by simp [iL, hjL])),
              transTentPoly_eval_L_left P hN]
          · rw [hp_other (by dsimp; omega) (by dsimp; omega), Polynomial.eval_zero]
        have hL0 : (transTentPoly P hN ⟨j.val - 1, by omega⟩).eval (P.node j) = 0 := by
          by_cases hjR : j.val - 1 = m
          · rw [show (⟨j.val - 1, by omega⟩ : Fin N) = iR from Fin.ext (by simp [iR, hjR]),
              show P.node j = P.node iR.succ from
                congrArg P.node (Fin.ext (by simp [iR]; omega)),
              transTentPoly_eval_R_right P hN]
          · rw [hp_other (by dsimp; omega) (by dsimp; omega), Polynomial.eval_zero]
        rw [hR0, hL0, sub_zero]

private lemma ddgB1_transTent {N k : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N) (hk : 1 ≤ k)
    (hmin : P.minStep ⟨N / 2, by omega⟩ = P.cellLen ⟨N / 2, by omega⟩)
    (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) :
    ddgB1 P ε β0 β1 (transTent P hN hk).1 (transTent P hN hk).1 =
      ε * ((4 * β0 ⟨N / 2, by omega⟩ - 1) / P.cellLen ⟨N / 2, by omega⟩ -
        1 / P.cellLen ⟨N / 2 - 1, by omega⟩) := by
  let iL : Fin N := ⟨N / 2 - 1, by omega⟩
  let iR : Fin N := ⟨N / 2, by omega⟩
  let jM : Fin (N + 1) := ⟨N / 2, by omega⟩
  have hm2 : 2 ≤ N / 2 := by omega
  have hL_ne_R : iL ≠ iR := fun h ↦ by
    have := congrArg Fin.val h; simp [iL, iR] at this; omega
  have hdv_L : Set.EqOn (deriv (piecewisePoly P (transTentPoly P hN)))
      (fun _ ↦ -1 / P.cellLen iL) (P.cell iL) := fun x hx ↦ by
    simpa [transTentPoly, iL] using eqOn_deriv_piecewisePoly_cell P (transTentPoly P hN) iL hx
  have hdv_R : Set.EqOn (deriv (piecewisePoly P (transTentPoly P hN)))
      (fun _ ↦ -1 / P.cellLen iR) (P.cell iR) := fun x hx ↦ by
    have hne : N / 2 ≠ N / 2 - 1 := by omega
    simpa [transTentPoly, iR, hne] using
      eqOn_deriv_piecewisePoly_cell P (transTentPoly P hN) iR hx
  have hdv_other : ∀ j : Fin N, j ≠ iL → j ≠ iR →
      Set.EqOn (deriv (piecewisePoly P (transTentPoly P hN))) 0 (P.cell j) :=
    fun j hjL hjR x hx ↦ by
      have hne1 : j.val ≠ N / 2 - 1 := fun h ↦ hjL (Fin.ext (by simp [iL, h]))
      have hne2 : j.val ≠ N / 2 := fun h ↦ hjR (Fin.ext (by simp [iR, h]))
      simpa [transTentPoly, hne1, hne2] using
        eqOn_deriv_piecewisePoly_cell P (transTentPoly P hN) j hx
  have hcell_L : cellInner P iL (deriv (piecewisePoly P (transTentPoly P hN)))
      (deriv (piecewisePoly P (transTentPoly P hN))) = 1 / P.cellLen iL := by
    rw [cellInner_congr_eqOn P iL hdv_L hdv_L, cellInner_eq_intervalIntegral]
    simp only [intervalIntegral.integral_const, smul_eq_mul, ← Partition1D.cellLen_def]
    field_simp [(P.cellLen_pos iL).ne']
  have hcell_R : cellInner P iR (deriv (piecewisePoly P (transTentPoly P hN)))
      (deriv (piecewisePoly P (transTentPoly P hN))) = 1 / P.cellLen iR := by
    rw [cellInner_congr_eqOn P iR hdv_R hdv_R, cellInner_eq_intervalIntegral]
    simp only [intervalIntegral.integral_const, smul_eq_mul, ← Partition1D.cellLen_def]
    field_simp [(P.cellLen_pos iR).ne']
  have hcell_sum : (∑ j : Fin N, ε * cellInner P j (deriv (piecewisePoly P (transTentPoly P hN)))
      (deriv (piecewisePoly P (transTentPoly P hN)))) =
      ε * (1 / P.cellLen iL + 1 / P.cellLen iR) := by
    rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iL),
      ← Finset.add_sum_erase (Finset.univ.erase iL) _
        (Finset.mem_erase.mpr ⟨hL_ne_R.symm, Finset.mem_univ iR⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase iL).erase iR,
        cellInner P j (deriv (piecewisePoly P (transTentPoly P hN)))
          (deriv (piecewisePoly P (transTentPoly P hN)))) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hjR : j ≠ iR := (Finset.mem_erase.mp hj).1
      have hjL : j ≠ iL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact (cellInner_congr_eqOn P j (hdv_other j hjL hjR) (hdv_other j hjL hjR)).trans
        (cellInner_zero_left P j _)
    rw [hrest, add_zero, hcell_L, hcell_R]
  have hnode_sum : (∑ j : Fin (N + 1),
      (ddgDiffusiveFlux P β0 β1 (piecewisePoly P (transTentPoly P hN)) j *
          nodeJump P (piecewisePoly P (transTentPoly P hN)) j +
        nodeJump P (piecewisePoly P (transTentPoly P hN)) j *
          nodeAvg P (deriv (piecewisePoly P (transTentPoly P hN))) j)) =
      4 * β0 jM / P.cellLen iR - 2 / P.cellLen iR - 2 / P.cellLen iL := by
    rw [Finset.sum_eq_single jM]
    · have hp : 0 < jM.val := by dsimp [jM]; omega
      have hl : jM.val < N := by dsimp [jM]; omega
      have havg : nodeAvg P (deriv (piecewisePoly P (transTentPoly P hN))) jM =
          (-1 / P.cellLen iR + -1 / P.cellLen iL) / 2 := by
        rw [nodeAvg_deriv_piecewisePoly_interior P _ hp hl]
        have hR : (⟨jM.val, hl⟩ : Fin N) = iR := rfl
        have hL : (⟨jM.val - 1, by omega⟩ : Fin N) = iL := rfl
        have hne : N / 2 ≠ N / 2 - 1 := by omega
        rw [hR, hL]; simp [transTentPoly, iL, iR, hne]
      have hjmpM : nodeJump P (piecewisePoly P (transTentPoly P hN)) jM = 2 := by
        simpa [jM, transTent, dgOfPoly_coe] using nodeJump_transTent P hN hk jM
      have hjmp2 : nodeJump P (deriv (deriv (piecewisePoly P (transTentPoly P hN)))) jM = 0 :=
        nodeJump_deriv_deriv_piecewisePoly_linear P _ (natDegree_transTentPoly_le P hN) jM
      rw [ddgDiffusiveFlux_interior P β0 β1 _ hp hl, hjmpM, havg, hjmp2, hmin]
      ring
    · intro j _ hjM_ne
      have hval : j.val ≠ N / 2 := fun h ↦ hjM_ne (Fin.ext h)
      have hj0 := nodeJump_transTent P hN hk j
      rw [transTent, dgOfPoly_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hval)] at hj0
      rw [hj0]; ring
    · intro h; exact absurd (Finset.mem_univ jM) h
  rw [transTent, dgOfPoly_coe, ddgB1_def, hcell_sum, hnode_sum]
  dsimp only [iL, iR, jM]; ring

private lemma ddgB2_add_ddgB3_transTent_le {N k : ℕ} (P : Partition1D 0 1 N) (hN : 4 ≤ N)
    (hk : 1 ≤ k) {aFn bFn : ℝ → ℝ} (M_a M_a' M_b : ℝ)
    (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (hb_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x| ≤ M_b)
    (ha_c : ContinuousOn aFn (Set.Icc 0 1))
    (ha'_c : ContinuousOn (deriv aFn) (Set.Icc 0 1))
    (hb_c : ContinuousOn bFn (Set.Icc 0 1))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ddgB2 P aFn θ (transTent P hN hk).1 (transTent P hN hk).1 +
      ddgB3 P bFn (transTent P hN hk).1 (transTent P hN hk).1 ≤ 4 * M_a + M_a' + M_b := by
  let iL : Fin N := ⟨N / 2 - 1, by omega⟩
  let iR : Fin N := ⟨N / 2, by omega⟩
  let jM : Fin (N + 1) := ⟨N / 2, by omega⟩
  have hm2 : 2 ≤ N / 2 := by omega
  have hL_ne_R : iL ≠ iR := fun h ↦ by
    have := congrArg Fin.val h; simp [iL, iR] at this; omega
  have hMa : 0 ≤ M_a := (abs_nonneg _).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMa' : 0 ≤ M_a' := (abs_nonneg _).trans (ha'_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hMb : 0 ≤ M_b := (abs_nonneg _).trans (hb_bd 0 ⟨le_rfl, zero_le_one⟩)
  let v := piecewisePoly P (transTentPoly P hN)
  have hv_other : ∀ j : Fin N, j ≠ iL → j ≠ iR → Set.EqOn v 0 (P.cell j) :=
    fun j hjL hjR x hx ↦ by
      have hne1 : j.val ≠ N / 2 - 1 := fun h ↦ hjL (Fin.ext (by simp [iL, h]))
      have hne2 : j.val ≠ N / 2 := fun h ↦ hjR (Fin.ext (by simp [iR, h]))
      simpa [v, transTentPoly, hne1, hne2] using
        eqOn_piecewisePoly_cell P (transTentPoly P hN) j hx
  have hv_bd_L : ∀ x ∈ P.closedCell iL, |(transTentPoly P hN iL).eval x| ≤ 1 := fun x hx ↦ by
    have hpos := P.cellLen_pos iL
    rw [Partition1D.mem_closedCell] at hx
    have hlen := P.cellLen_def iL
    have hev : (transTentPoly P hN iL).eval x = -(x - P.node iL.castSucc) / P.cellLen iL := by
      simp [transTentPoly, iL]; ring
    rw [hev, abs_div, abs_of_pos hpos, div_le_one hpos, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have hv_bd_R : ∀ x ∈ P.closedCell iR, |(transTentPoly P hN iR).eval x| ≤ 1 := fun x hx ↦ by
    have hpos := P.cellLen_pos iR
    rw [Partition1D.mem_closedCell] at hx
    have hlen := P.cellLen_def iR
    have hne : N / 2 ≠ N / 2 - 1 := by omega
    have hev : (transTentPoly P hN iR).eval x = (P.node iR.succ - x) / P.cellLen iR := by
      simp [transTentPoly, iR, hne]; ring
    rw [hev, abs_div, abs_of_pos hpos, div_le_one hpos, abs_of_nonneg (by linarith)]
    linarith
  have hdv_L : Set.EqOn (deriv v) (fun _ ↦ -1 / P.cellLen iL) (P.cell iL) := fun x hx ↦ by
    simpa [v, transTentPoly, iL] using eqOn_deriv_piecewisePoly_cell P (transTentPoly P hN) iL hx
  have hdv_R : Set.EqOn (deriv v) (fun _ ↦ -1 / P.cellLen iR) (P.cell iR) := fun x hx ↦ by
    have hne : N / 2 ≠ N / 2 - 1 := by omega
    simpa [v, transTentPoly, iR, hne] using
      eqOn_deriv_piecewisePoly_cell P (transTentPoly P hN) iR hx
  have hterm1 : -(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * v x) (deriv v)) ≤ 2 * M_a := by
    refine (neg_le_abs _).trans ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iL),
      ← Finset.add_sum_erase (Finset.univ.erase iL) _
        (Finset.mem_erase.mpr ⟨hL_ne_R.symm, Finset.mem_univ iR⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase iL).erase iR,
        cellInner P j (fun x ↦ aFn x * v x) (deriv v)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjR : j ≠ iR := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ iL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact (cellInner_congr_eqOn P j (fun x hx ↦ by simp [hv_other j hjL hjR hx])
          (fun _ _ ↦ rfl)).trans (cellInner_zero_left P j _)
    rw [hrest, add_zero]
    have hb_deriv : ∀ (i : Fin N)
        (hdv : Set.EqOn (deriv v) (fun _ ↦ -1 / P.cellLen i) (P.cell i))
        (hbd : ∀ x ∈ P.closedCell i, |(transTentPoly P hN i).eval x| ≤ 1),
        |cellInner P i (fun x ↦ aFn x * v x) (deriv v)| ≤ M_a := fun i hdv hbd ↦ by
      let g : ℝ → ℝ := fun x ↦ aFn x * (transTentPoly P hN i).eval x * (-1 / P.cellLen i)
      have hgc : ContinuousOn g (P.closedCell i) :=
        ((ha_c.mono (P.closedCell_subset_Icc i)).mul
          (transTentPoly P hN i).continuous.continuousOn).mul continuousOn_const
      have hge : Set.EqOn (fun x ↦ aFn x * v x * deriv v x) g (P.cell i) := fun x hx ↦ by
        dsimp [v, g]; rw [eqOn_piecewisePoly_cell P (transTentPoly P hN) i hx, hdv hx]
      have hgb : ∀ x ∈ P.cell i, |g x| ≤ M_a / P.cellLen i := fun x hx ↦ by
        have hxcl := P.cell_subset_closedCell i hx
        have hpos := P.cellLen_pos i
        calc |g x| = |aFn x| * |(transTentPoly P hN i).eval x| * (1 / P.cellLen i) := by
              simp only [g, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hpos]
          _ ≤ M_a * 1 * (1 / P.cellLen i) := by
              gcongr
              · exact ha_bd x (P.closedCell_subset_Icc i hxcl)
              · exact hbd x hxcl
          _ = M_a / P.cellLen i := by ring
      exact (abs_cellInner_le_cellLen_mul P i hgc hge hgb).trans_eq <| by
        field_simp [(P.cellLen_pos i).ne']
    exact (abs_add_le _ _).trans <| by
      linarith [hb_deriv iL hdv_L hv_bd_L, hb_deriv iR hdv_R hv_bd_R]
  have hlen_sum : P.cellLen iL + P.cellLen iR ≤ 1 := by
    have hsub :=
      Finset.add_sum_erase (Finset.univ : Finset (Fin N)) P.cellLen (Finset.mem_univ iL)
    have hsub2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin N)).erase iL) P.cellLen
      (Finset.mem_erase.mpr ⟨hL_ne_R.symm, Finset.mem_univ iR⟩)
    have hnn : 0 ≤ ∑ j ∈ (Finset.univ.erase iL).erase iR, P.cellLen j :=
      Finset.sum_nonneg fun j _ ↦ P.cellLen_nonneg j
    have htot : (∑ j : Fin N, P.cellLen j) = 1 := by simp
    linarith
  have hcell_quad : ∀ {ψ : ℝ → ℝ} {M : ℝ} (hψ_c : ContinuousOn ψ (Set.Icc 0 1))
      (hψ_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |ψ x| ≤ M) (hM : 0 ≤ M),
      |∑ j : Fin N, cellInner P j (fun x ↦ ψ x * v x) v| ≤ M := by
    intro ψ M hψ_c hψ_bd hM
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iL),
      ← Finset.add_sum_erase (Finset.univ.erase iL) _
        (Finset.mem_erase.mpr ⟨hL_ne_R.symm, Finset.mem_univ iR⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase iL).erase iR,
        cellInner P j (fun x ↦ ψ x * v x) v) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjR : j ≠ iR := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ iL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact (cellInner_congr_eqOn P j (fun x hx ↦ by simp [hv_other j hjL hjR hx])
          (hv_other j hjL hjR)).trans (cellInner_zero_left P j _)
    rw [hrest, add_zero]
    have hb_cell : ∀ (i : Fin N)
        (hbd : ∀ x ∈ P.closedCell i, |(transTentPoly P hN i).eval x| ≤ 1),
        |cellInner P i (fun x ↦ ψ x * v x) v| ≤ P.cellLen i * M := fun i hbd ↦ by
      let g : ℝ → ℝ :=
        fun x ↦ ψ x * (transTentPoly P hN i).eval x * (transTentPoly P hN i).eval x
      have hgc : ContinuousOn g (P.closedCell i) :=
        ((hψ_c.mono (P.closedCell_subset_Icc i)).mul
          (transTentPoly P hN i).continuous.continuousOn).mul
          (transTentPoly P hN i).continuous.continuousOn
      have hge : Set.EqOn (fun x ↦ ψ x * v x * v x) g (P.cell i) := fun x hx ↦ by
        dsimp [v, g]; rw [eqOn_piecewisePoly_cell P (transTentPoly P hN) i hx]
      refine abs_cellInner_le_cellLen_mul P i hgc hge fun x hx ↦ ?_
      have hxcl := P.cell_subset_closedCell i hx
      calc |g x| =
            |ψ x| * |(transTentPoly P hN i).eval x| * |(transTentPoly P hN i).eval x| := by
            simp only [g, abs_mul]
        _ ≤ M * 1 * 1 := by
            gcongr
            · exact hψ_bd x (P.closedCell_subset_Icc i hxcl)
            · exact hbd x hxcl
            · exact hbd x hxcl
        _ = M := by ring
    calc |cellInner P iL _ _ + cellInner P iR _ _|
        ≤ |cellInner P iL _ _| + |cellInner P iR _ _| := abs_add_le _ _
      _ ≤ P.cellLen iL * M + P.cellLen iR * M :=
          add_le_add (hb_cell iL hv_bd_L) (hb_cell iR hv_bd_R)
      _ = (P.cellLen iL + P.cellLen iR) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hlen_sum hM
      _ = M := one_mul M
  have hterm2 : -(∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * v x) v) ≤ M_a' :=
    (neg_le_abs _).trans (hcell_quad ha'_c ha'_bd hMa')
  have hterm4 : (∑ j : Fin N, cellInner P j (fun x ↦ bFn x * v x) v) ≤ M_b :=
    (le_abs_self _).trans (hcell_quad hb_c hb_bd hMb)
  have hterm3 : -(∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ v j * nodeJump P v j) ≤
      2 * M_a := by
    rw [Finset.sum_eq_single jM]
    · have hp : 0 < jM.val := by dsimp [jM]; omega
      have hl : jM.val < N := by dsimp [jM]; omega
      have hjmpM : nodeJump P v jM = 2 := by
        simpa [jM, v, transTent, dgOfPoly_coe] using nodeJump_transTent P hN hk jM
      have hupM : upwindFlux P θ v jM = 1 - 2 * θ := by
        rw [upwindFlux_interior P θ v hp hl, upwindTrace_def,
          leftLim_piecewisePoly_of_pos P _ hp, rightLim_piecewisePoly_of_lt P _ hl]
        have hR : (⟨jM.val, hl⟩ : Fin N) = iR := rfl
        have hL : (⟨jM.val - 1, by omega⟩ : Fin N) = iL := rfl
        have hnodeR : P.node jM = P.node iR.castSucc := rfl
        have hnodeL : P.node jM = P.node iL.succ :=
          congrArg P.node (Fin.ext (by simp [jM, iL]; omega))
        rw [hR, hL, hnodeR, transTentPoly_eval_R_left P hN, ← hnodeR, hnodeL,
          transTentPoly_eval_L_right P hN]
        ring
      rw [hjmpM, hupM]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h12θ : |1 - 2 * θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      calc |aFn (P.node jM)| * |1 - 2 * θ| * 2 ≤ M_a * 1 * 2 := by
            gcongr; exact ha_bd (P.node jM) (P.node_mem_Icc jM)
        _ = 2 * M_a := by ring
    · intro j _ hjM_ne
      have hval : j.val ≠ N / 2 := fun h ↦ hjM_ne (Fin.ext h)
      have hj0 := nodeJump_transTent P hN hk j
      rw [transTent, dgOfPoly_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hval)] at hj0
      rw [hj0]; ring
    · intro h; exact absurd (Finset.mem_univ jM) h
  rw [transTent, dgOfPoly_coe, ddgB2_def, ddgB3_def]
  linarith

private lemma ddgBilin_transTent_neg_forall {N k : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    (hk : 1 ≤ k) {ε α σ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (β1 : ℝ) (hN_big : 112 * σ < α * Real.sqrt (N : ℝ)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    ∃ vh : dgSpace P k, ∀ β0 : Fin (N + 1) → ℝ, β0 ⟨N / 2, by omega⟩ ≤ 1 / 8 →
      ddgBilin P ε benchmarkConvection benchmarkReaction β0 β1 (2 / 3) vh.1 vh.1 < 0 := by
  intro P
  let vh : dgSpace P k := transTent P hN hk
  refine ⟨vh, fun β0 hβ0 ↦ ?_⟩
  have hm_ge : N / 2 ≤ (⟨N / 2, by omega⟩ : Fin N).val := le_rfl
  have hmin : P.minStep ⟨N / 2, by omega⟩ = P.cellLen ⟨N / 2, by omega⟩ := by
    rw [shishkinMesh_minStep_half hN hEven hε hα hσ hτ,
      shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ hm_ge]
  have hB1 : ddgB1 P ε β0 β1 vh.1 vh.1 =
      ε * ((4 * β0 ⟨N / 2, by omega⟩ - 1) / P.cellLen ⟨N / 2, by omega⟩ -
        1 / P.cellLen ⟨N / 2 - 1, by omega⟩) :=
    ddgB1_transTent P hN hk hmin ε β0 β1
  have hda : ∀ x : ℝ, deriv benchmarkConvection x = -1 := fun x ↦ by
    rw [benchmarkConvection_def]; exact ((hasDerivAt_id x).const_sub 3).deriv
  have hB23 : ddgB2 P benchmarkConvection (2 / 3) vh.1 vh.1 +
      ddgB3 P benchmarkReaction vh.1 vh.1 ≤ 14 := by
    have hda_eq : deriv benchmarkConvection = fun _ ↦ (-1 : ℝ) := funext hda
    have hbr_eq : benchmarkReaction = fun _ ↦ (1 : ℝ) := funext benchmarkReaction_apply
    have hbc_eq : benchmarkConvection = fun x ↦ 3 - x := funext benchmarkConvection_apply
    have h := ddgB2_add_ddgB3_transTent_le P hN hk (aFn := benchmarkConvection)
      (bFn := benchmarkReaction) 3 1 1
      (fun x hx ↦ by
        rw [benchmarkConvection_apply, abs_le]; constructor <;> linarith [hx.1, hx.2])
      (fun x _ ↦ by rw [hda]; norm_num)
      (fun x _ ↦ by rw [benchmarkReaction_apply]; norm_num)
      (by rw [hbc_eq]; exact (continuous_const.sub continuous_id).continuousOn)
      (by rw [hda_eq]; exact continuousOn_const)
      (by rw [hbr_eq]; exact continuousOn_const) (θ := 2 / 3) (by norm_num)
    linarith
  have hhf_eq : P.cellLen ⟨N / 2, by omega⟩ =
      2 * σ * ε / (α * (N : ℝ)) * Real.log (N : ℝ) :=
    shishkinMesh_cellLen_fine_eq_log hN hEven hε hα hσ hτ hm_ge
  have hhf_pos : 0 < P.cellLen ⟨N / 2, by omega⟩ := P.cellLen_pos _
  have hhc_pos : 0 < P.cellLen ⟨N / 2 - 1, by omega⟩ := P.cellLen_pos _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have heps_hf : α * Real.sqrt (N : ℝ) / (4 * σ) ≤ ε / P.cellLen ⟨N / 2, by omega⟩ := by
    rw [hhf_eq]
    have hlog_bd := log_le_two_mul_sqrt (by omega : 1 ≤ N)
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hden_pos : 0 < 2 * σ * ε / (α * (N : ℝ)) * Real.log (N : ℝ) := by positivity
    have h1 : α * Real.sqrt (N : ℝ) * (2 * σ * ε / (α * (N : ℝ)) * Real.log (N : ℝ)) =
        (2 * σ * ε) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
      field_simp [hα.ne', hs_pos.ne', hN_pos.ne']
      rw [Real.sq_sqrt hN_pos.le]
    have h2 : Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ 2 := (div_le_iff₀ hs_pos).mpr hlog_bd
    have hmul_le : α * Real.sqrt (N : ℝ) * (2 * σ * ε / (α * (N : ℝ)) * Real.log (N : ℝ)) ≤
        ε * (4 * σ) := by
      rw [h1]; nlinarith [mul_nonneg hσ.le hε.le]
    exact (div_le_div_iff₀ (by positivity) hden_pos).mpr hmul_le
  have hB1_bd : ddgB1 P ε β0 β1 vh.1 vh.1 ≤ -(α * Real.sqrt (N : ℝ) / (8 * σ)) := by
    rw [hB1]
    have h4β : 4 * β0 ⟨N / 2, by omega⟩ - 1 ≤ -(1 / 2 : ℝ) := by linarith
    have hstep1 : (4 * β0 ⟨N / 2, by omega⟩ - 1) / P.cellLen ⟨N / 2, by omega⟩ -
        1 / P.cellLen ⟨N / 2 - 1, by omega⟩ ≤ -(1 / 2 : ℝ) / P.cellLen ⟨N / 2, by omega⟩ := by
      have h1 := div_le_div_of_nonneg_right h4β hhf_pos.le
      have h2 : 0 < 1 / P.cellLen ⟨N / 2 - 1, by omega⟩ := one_div_pos.mpr hhc_pos
      linarith
    have hstep2 : ε * ((4 * β0 ⟨N / 2, by omega⟩ - 1) / P.cellLen ⟨N / 2, by omega⟩ -
        1 / P.cellLen ⟨N / 2 - 1, by omega⟩) ≤ -(1 / 2 : ℝ) * (ε / P.cellLen ⟨N / 2, by omega⟩) :=
      (mul_le_mul_of_nonneg_left hstep1 hε.le).trans_eq (by ring)
    have hstep3 : -(1 / 2 : ℝ) * (ε / P.cellLen ⟨N / 2, by omega⟩) ≤
        -(1 / 2 : ℝ) * (α * Real.sqrt (N : ℝ) / (4 * σ)) :=
      mul_le_mul_of_nonpos_left heps_hf (by norm_num)
    linarith [show -(1 / 2 : ℝ) * (α * Real.sqrt (N : ℝ) / (4 * σ)) =
      -(α * Real.sqrt (N : ℝ) / (8 * σ)) by ring]
  rw [ddgBilin_def, add_assoc]
  have hneg : -(α * Real.sqrt (N : ℝ) / (8 * σ)) + 14 < 0 := by
    rw [neg_add_lt_iff_lt_add, add_zero, lt_div_iff₀ (by positivity)]; linarith
  linarith

private lemma shishkin_eps_small {N : ℕ} (hN : 4 ≤ N) {σ : ℝ} (hσ : 1 ≤ σ) :
    let ε : ℝ := 1 / (2 * σ * (N : ℝ) ^ 2)
    0 < ε ∧ ε * (N : ℝ) ^ 2 ≤ 1 ∧ ε * (N : ℝ) ≤ 1 ∧ shishkinTau ε 2 σ N ≤ 1 / 2 := by
  intro ε
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hεN2 : ε * (N : ℝ) ^ 2 ≤ 1 := by
    dsimp [ε]
    rw [show 1 / (2 * σ * (N : ℝ) ^ 2) * (N : ℝ) ^ 2 = 1 / (2 * σ) by field_simp [hN_pos.ne']]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hεN : ε * (N : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2) hε_pos.le).trans hεN2
  have hτ : shishkinTau ε 2 σ N ≤ 1 / 2 := by
    rw [shishkinTau_def]
    have hlog : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    have hcalc : σ * ε / 2 * Real.log (N : ℝ) = Real.log (N : ℝ) / (4 * (N : ℝ) ^ 2) := by
      dsimp [ε]; field_simp [show σ ≠ 0 by linarith, hN_pos.ne']; ring
    rw [hcalc, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hε_pos, hεN2, hεN, hτ⟩

private lemma two_sqrt_gt_of_ceil_le {σ : ℝ} (hσ : 0 < σ) {N : ℕ}
    (hN : Nat.ceil ((56 * σ) ^ 2) + 1 ≤ N) : 112 * σ < 2 * Real.sqrt (N : ℝ) := by
  have hsq : (56 * σ) ^ 2 < (N : ℝ) := (Nat.le_ceil _).trans_lt (by
    exact_mod_cast (by omega : Nat.ceil ((56 * σ) ^ 2) < N))
  have hrt : 56 * σ < Real.sqrt (N : ℝ) := (Real.lt_sqrt (by positivity)).mpr hsq
  linarith

/-- For every degree `k ≥ 1` and parameter `β1 : ℝ`, the literal transition-decaying penalty
schedule `\eqref{eq:Arrr-4}` (`line 1261`) loses coercivity for sufficiently large even `N` and
`ε * N^2 ≤ 1`. -/
theorem ddgBilin_neg_of_penaltyScheduleThm4Literal {k : ℕ} (hk : 1 ≤ k) (β1 : ℝ) :
    ∃ (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) (ε : ℝ) (hε : 0 < ε), ε * (N : ℝ) ^ 2 ≤ 1 ∧
      ∃ hτ : shishkinTau ε 2 ((k : ℝ) + 2) N ≤ 1 / 2,
      let P := shishkinMesh ε 2 ((k : ℝ) + 2) N hN hEven hε (by norm_num) (by positivity) hτ
      ∃ vh : dgSpace P k,
        ddgBilin P ε benchmarkConvection benchmarkReaction
          (penaltyScheduleThm4Literal β1 N) β1 (2 / 3) vh.1 vh.1 < 0 := by
  let σ : ℝ := (k : ℝ) + 2
  have hσ1 : 1 ≤ σ := by dsimp [σ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let N₀ : ℕ := max 8 (max (Nat.ceil (8 * β1 ^ 2)) (Nat.ceil ((56 * σ) ^ 2) + 1))
  let N : ℕ := 2 * N₀
  have hN4 : 4 ≤ N := by dsimp [N, N₀]; omega
  have hEven : Even N := ⟨N₀, by ring⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hε_pos, hεN2, _, hτ⟩ := shishkin_eps_small hN4 hσ1
  refine ⟨N, hN4, hEven, 1 / (2 * σ * (N : ℝ) ^ 2), hε_pos, hεN2, hτ, ?_⟩
  intro P
  obtain ⟨vh, hvh⟩ := ddgBilin_transTent_neg_forall hN4 hEven hk hε_pos (by norm_num)
    (by positivity) hτ β1 (two_sqrt_gt_of_ceil_le (by positivity) (by dsimp [N, N₀]; omega))
  refine ⟨vh, hvh _ ?_⟩
  rw [penaltyScheduleThm4Literal_def]
  simp only [lt_self_iff_false, ↓reduceIte]
  have hceil : 8 * β1 ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (by dsimp [N, N₀]; omega : Nat.ceil (8 * β1 ^ 2) ≤ N))
  rw [← div_eq_mul_inv, div_le_iff₀ hN_pos]
  linarith

/-- For every degree `k ≥ 1` and `β1 = 1 / (2 * k^2 + 2 * k)`, the literal penalty schedule
`\eqref{eq:A-4}` (`line 453`, `lines 1338–1346`) loses coercivity for sufficiently large even `N`
and `ε * N ≤ 1`. -/
theorem ddgBilin_neg_of_penaltyScheduleThm3Literal {k : ℕ} (hk : 1 ≤ k) :
    let β1 : ℝ := 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ))
    ∃ (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) (ε : ℝ) (hε : 0 < ε), ε * (N : ℝ) ≤ 1 ∧
      ∃ hτ : shishkinTau ε 2 ((k : ℝ) + 1) N ≤ 1 / 2,
      let P := shishkinMesh ε 2 ((k : ℝ) + 1) N hN hEven hε (by norm_num) (by positivity) hτ
      ∃ vh : dgSpace P k,
        ddgBilin P ε benchmarkConvection benchmarkReaction
          (penaltyScheduleThm3 ε (β1 ^ 2) N) β1 (2 / 3) vh.1 vh.1 < 0 := by
  intro β1
  let σ : ℝ := (k : ℝ) + 1
  have hσ1 : 1 ≤ σ := by dsimp [σ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let N₀ : ℕ := max 8 (Nat.ceil ((56 * σ) ^ 2) + 1)
  let N : ℕ := 2 * N₀
  have hN4 : 4 ≤ N := by dsimp [N, N₀]; omega
  have hEven : Even N := ⟨N₀, by ring⟩
  obtain ⟨hε_pos, _, hεN, hτ⟩ := shishkin_eps_small hN4 hσ1
  refine ⟨N, hN4, hEven, 1 / (2 * σ * (N : ℝ) ^ 2), hε_pos, hεN, hτ, ?_⟩
  intro P
  obtain ⟨vh, hvh⟩ := ddgBilin_transTent_neg_forall hN4 hEven hk hε_pos (by norm_num)
    (by positivity) hτ β1 (two_sqrt_gt_of_ceil_le (by positivity) (by dsimp [N, N₀]; omega))
  refine ⟨vh, hvh _ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ1_bd : β1 ≤ 1 / 4 := by
    dsimp [β1]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hβ1_nn : 0 ≤ β1 := by dsimp [β1]; positivity
  rw [penaltyScheduleThm3_def]
  simp only [lt_self_iff_false, ↓reduceIte]
  nlinarith [sq_nonneg (β1 - 1 / 4)]

/-- For every degree `k ≥ 2` and `β1 = 1 / (2 * k^2 + 2 * k)`, both the `j ≤ N / 2 ↦ β1^2`
schedule (`line 1298`, with `σ = k + 1`, `ε * N ≤ 1`) and the `j < N / 2 ↦ β1^2`,
`j = N / 2 ↦ β1^2 N⁻¹`, `j > N / 2 ↦ β1^2 N^2` schedule (`line 1303`, with `σ = k + 2`,
`ε * N^2 ≤ 1`) yield negative bilinear values for all sufficiently large even `N`. -/
theorem ddgBilin_neg_of_remark2_literal {k : ℕ} (hk : 2 ≤ k) :
    let β1 : ℝ := 1 / (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ))
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N : ℕ) (_hN : N₀ ≤ N) (hEven : Even N),
      (∃ (hN4 : 4 ≤ N) (ε : ℝ) (hε : 0 < ε), ε * (N : ℝ) ≤ 1 ∧
        ∃ hτ : shishkinTau ε 2 ((k : ℝ) + 1) N ≤ 1 / 2,
        let P := shishkinMesh ε 2 ((k : ℝ) + 1) N hN4 hEven hε
          (by norm_num) (by positivity) hτ
        ∃ vh : dgSpace P k, ∀ β0 : Fin (N + 1) → ℝ,
          (∀ j : Fin (N + 1), j.val ≤ N / 2 → β0 j = β1 ^ 2) →
          ddgBilin P ε benchmarkConvection benchmarkReaction β0 β1 (2 / 3) vh.1 vh.1 < 0) ∧
      (∃ (hN4 : 4 ≤ N) (ε : ℝ) (hε : 0 < ε), ε * (N : ℝ) ^ 2 ≤ 1 ∧
        ∃ hτ : shishkinTau ε 2 ((k : ℝ) + 2) N ≤ 1 / 2,
        let P := shishkinMesh ε 2 ((k : ℝ) + 2) N hN4 hEven hε
          (by norm_num) (by positivity) hτ
        ∃ vh : dgSpace P k,
          ddgBilin P ε benchmarkConvection benchmarkReaction
            (penaltyScheduleThm4Literal β1 N) β1 (2 / 3) vh.1 vh.1 < 0) := by
  intro β1
  let σ₁ : ℝ := (k : ℝ) + 1
  let σ₂ : ℝ := (k : ℝ) + 2
  have hσ₁ : 1 ≤ σ₁ := by dsimp [σ₁]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hσ₂ : 1 ≤ σ₂ := by dsimp [σ₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let N₀ : ℕ := max 8 (Nat.ceil ((56 * σ₂) ^ 2) + 1)
  refine ⟨N₀, by dsimp [N₀]; omega, fun N hN hEven ↦ ?_⟩
  have hN4 : 4 ≤ N := by dsimp [N₀] at hN; omega
  have hk1 : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hβ1_bd : β1 ≤ 1 / 4 := by
    dsimp [β1]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hβ1_nn : 0 ≤ β1 := by dsimp [β1]; positivity
  have hβ1_sq : β1 ^ 2 ≤ 1 / 8 := by nlinarith
  have hbig₂ : 112 * σ₂ < 2 * Real.sqrt (N : ℝ) :=
    two_sqrt_gt_of_ceil_le (by positivity) (by dsimp [N₀] at hN; omega)
  have hbig₁ : 112 * σ₁ < 2 * Real.sqrt (N : ℝ) := by
    have : σ₁ ≤ σ₂ := by dsimp [σ₁, σ₂]; linarith
    linarith
  constructor
  · obtain ⟨hε_pos, _, hεN, hτ⟩ := shishkin_eps_small hN4 hσ₁
    refine ⟨hN4, 1 / (2 * σ₁ * (N : ℝ) ^ 2), hε_pos, hεN, hτ, ?_⟩
    intro P
    obtain ⟨vh, hvh⟩ := ddgBilin_transTent_neg_forall hN4 hEven hk1 hε_pos (by norm_num)
      (by positivity) hτ β1 hbig₁
    exact ⟨vh, fun β0 hβ0_eq ↦ hvh β0 (by rw [hβ0_eq ⟨N / 2, by omega⟩ le_rfl]; exact hβ1_sq)⟩
  · obtain ⟨hε_pos, hεN2, _, hτ⟩ := shishkin_eps_small hN4 hσ₂
    refine ⟨hN4, 1 / (2 * σ₂ * (N : ℝ) ^ 2), hε_pos, hεN2, hτ, ?_⟩
    intro P
    obtain ⟨vh, hvh⟩ := ddgBilin_transTent_neg_forall hN4 hEven hk1 hε_pos (by norm_num)
      (by positivity) hτ β1 hbig₂
    refine ⟨vh, hvh _ ?_⟩
    rw [penaltyScheduleThm4Literal_def]
    simp only [lt_self_iff_false, ↓reduceIte]
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
    nlinarith

/-- For `k = 1`, `β1 = 0`, `σ = 3`, and `ε * N^2 ≤ 1`, the literal penalty schedule with values
`2` on `j < N / 2`, `N⁻¹` at `j = N / 2`, and `N^2` on `j > N / 2` (`lines 1318`, `1370–1378`)
loses coercivity for all sufficiently large even `N`. -/
theorem ddgBilin_neg_of_remark3_literal :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N : ℕ) (_hN : N₀ ≤ N) (hEven : Even N),
      ∃ (hN4 : 4 ≤ N) (ε : ℝ) (hε : 0 < ε), ε * (N : ℝ) ^ 2 ≤ 1 ∧
        ∃ hτ : shishkinTau ε 2 3 N ≤ 1 / 2,
        let P := shishkinMesh ε 2 3 N hN4 hEven hε (by norm_num) (by norm_num) hτ
        let β0 : Fin (N + 1) → ℝ :=
          fun j ↦ if j.val < N / 2 then 2 else if j.val = N / 2 then (N : ℝ)⁻¹ else (N : ℝ) ^ 2
        ∃ vh : dgSpace P 1,
          ddgBilin P ε benchmarkConvection benchmarkReaction β0 0 (2 / 3) vh.1 vh.1 < 0 := by
  let N₀ : ℕ := max 8 (Nat.ceil ((56 * 3 : ℝ) ^ 2) + 1)
  refine ⟨N₀, by dsimp [N₀]; omega, fun N hN hEven ↦ ?_⟩
  have hN4 : 4 ≤ N := by dsimp [N₀] at hN; omega
  have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [N₀] at hN; omega : 8 ≤ N)
  obtain ⟨hε_pos, hεN2, _, hτ⟩ := shishkin_eps_small hN4 (σ := 3) (by norm_num)
  refine ⟨hN4, 1 / (2 * 3 * (N : ℝ) ^ 2), hε_pos, hεN2, hτ, ?_⟩
  intro P β0
  obtain ⟨vh, hvh⟩ := ddgBilin_transTent_neg_forall hN4 hEven le_rfl hε_pos (by norm_num)
    (by norm_num) hτ 0 (two_sqrt_gt_of_ceil_le (by norm_num) (by dsimp [N₀] at hN; omega))
  refine ⟨vh, hvh _ ?_⟩
  dsimp [β0]
  simp only [lt_self_iff_false, ↓reduceIte]
  rw [inv_eq_one_div, one_div_le_one_div (by linarith) (by norm_num)]
  exact hN8

/-! ### 6. Literal Benchmark Formula Blow-Up (`\eqref{eq:KK-2}`, `lines 1333–1335`) -/

/-- Literal exact-solution formula `w(x) = x (1 - exp(2 (1 - x) / ε))` from the numerical
experiment (`lines 1333–1335`). -/
noncomputable def wLit (ε x : ℝ) : ℝ := x * (1 - Real.exp (2 * (1 - x) / ε))

/-- Unfolded function-level definition of `wLit`. -/
theorem wLit_def (ε : ℝ) :
    wLit ε = fun x ↦ x * (1 - Real.exp (2 * (1 - x) / ε)) := by rfl

/-- Pointwise evaluation formula for `wLit`. -/
@[simp, grind =]
theorem wLit_apply (ε x : ℝ) :
    wLit ε x = x * (1 - Real.exp (2 * (1 - x) / ε)) := by rfl

/-- Under the `+` exponent sign in `wLit` (`lines 1333–1335`), `wLit ε` vanishes at `0` and `1`
and is globally `C^∞`, yet for `0 < ε ≤ 1 / 2` both its midpoint amplitude and the resulting
benchmark source `convDiffOp ε benchmarkConvection benchmarkReaction (wLit ε) (1 / 2)` blow up
at rate `ε⁻¹` as `ε → 0⁺`. -/
theorem not_uniform_bound_benchmark_literal_exact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    wLit ε 0 = 0 ∧ wLit ε 1 = 0 ∧ ContDiff ℝ ∞ (wLit ε) ∧
      1 / (2 * ε) ≤ |wLit ε (1 / 2)| ∧
      2 / ε ≤ convDiffOp ε benchmarkConvection benchmarkReaction (wLit ε) (1 / 2) := by
  have hcd : ContDiff ℝ ∞ (wLit ε) := by
    rw [wLit_def]
    exact contDiff_id.mul (contDiff_const.sub
      (Real.contDiff_exp.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε)))
  have hinv_ge : 2 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hexp_ge : 1 + 1 / ε ≤ Real.exp (1 / ε) := by linarith [Real.add_one_le_exp (1 / ε)]
  have hmid : wLit ε (1 / 2) = (1 / 2) * (1 - Real.exp (1 / ε)) := by
    rw [wLit_apply, show 2 * (1 - (1 / 2 : ℝ)) / ε = 1 / ε by ring]
  have hamp : 1 / (2 * ε) ≤ |wLit ε (1 / 2)| := by
    rw [hmid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonpos (by linarith)]
    linarith [show 1 / (2 * ε) = (1 / 2) * (1 / ε) by ring]
  have hd_exp : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (2 * (1 - t) / ε))
      ((-2 / ε) * Real.exp (2 * (1 - x) / ε)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t) / ε) (-2 / ε) x := by
      simpa using (((hasDerivAt_id x).const_sub 1).const_mul (2 : ℝ)).div_const ε
    convert hlin.exp using 1; ring
  have hd1 : deriv (wLit ε) =
      fun x ↦ 1 + (2 * x / ε - 1) * Real.exp (2 * (1 - x) / ε) := funext fun x ↦ by
    rw [wLit_def]
    have hd : HasDerivAt (fun t ↦ t * (1 - Real.exp (2 * (1 - t) / ε)))
        (1 * (1 - Real.exp (2 * (1 - x) / ε)) +
          x * (0 - (-2 / ε) * Real.exp (2 * (1 - x) / ε))) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hd_exp x))
    convert hd.deriv using 1; ring
  have hd2 : deriv (deriv (wLit ε)) (1 / 2) =
      (2 / ε + (1 / ε - 1) * (-2 / ε)) * Real.exp (1 / ε) := by
    rw [hd1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / ε - 1) (2 / ε) (1 / 2) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).div_const ε).sub_const 1
    convert ((hlin.mul (hd_exp (1 / 2))).const_add 1).deriv using 1
    rw [show 2 * (1 - (1 / 2 : ℝ)) / ε = 1 / ε by ring]; ring
  have hOp : convDiffOp ε benchmarkConvection benchmarkReaction (wLit ε) (1 / 2) =
      3 + (9 / (2 * ε) - 7) * Real.exp (1 / ε) := by
    rw [convDiffOp_apply, hd2, congrFun hd1 (1 / 2), hmid, benchmarkConvection_apply,
      benchmarkReaction_apply, show 2 * (1 - (1 / 2 : ℝ)) / ε = 1 / ε by ring]
    field_simp [hε0.ne']; ring
  have hOp_ge : 2 / ε ≤ convDiffOp ε benchmarkConvection benchmarkReaction (wLit ε) (1 / 2) := by
    rw [hOp]
    have h12 : 1 ≤ 1 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    have hcoeff : 1 / ε ≤ 9 / (2 * ε) - 7 := by
      linarith [show 7 / (2 * ε) = 7 * (1 / (2 * ε)) by ring,
        show 9 / (2 * ε) - 7 / (2 * ε) = 1 / ε by ring]
    have hmul : 3 / ε ≤ (9 / (2 * ε) - 7) * Real.exp (1 / ε) :=
      calc 3 / ε = (1 / ε) * 3 := by ring
        _ ≤ (9 / (2 * ε) - 7) * Real.exp (1 / ε) :=
            mul_le_mul hcoeff (by linarith) (by norm_num)
              (by linarith [show 0 < 1 / ε by positivity])
    linarith [div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hε0.le]
  exact ⟨by simp [wLit_apply], by simp [wLit_apply], hcd, hamp, hOp_ge⟩

end Papers.arxiv_2402_08912
