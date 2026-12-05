module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Relation
public import CslibFrontier.Algorithms.ShortestPaths.Power
public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.GeneralMatMul
public import Papers.arxiv_2412_14441.RingMatMul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Corollaries 3 & 4): Graph and Path Problems in 3-Space

This module formalizes **Corollary 3** (`cor:3dsquaring`) and **Corollary 4**
(`cor:transclosure`) from Quentin F. Stout, "Fine-Grained Computation in 3-Space: Matrix
Multiplication and Graph Problems" (`arXiv:2412.14441`):

* **Corollary 3 (`cor:3dsquaring`)**: Using repeated squaring via Algorithm A
  (`algAMatMulForN`), for any `2 ≤ α ≤ 9 / 4` on a 3-D mesh of size `Θ(n^α)`, both the
  all-pairs shortest path (APSP) problem (certified via
  `Cslib.Algorithms.ShortestPaths.IsShortestDistances`) and the all-pairs bottleneck path
  (APBP / widest path) problem are solved in `Θ(n^(3 - α) log n)` steps (`Θ(n^(3/4) log n)`
  when `α = 9 / 4`).
* **Corollary 4 (`cor:transclosure`)**: Using repeated squaring via Algorithm B (`algBForN`)
  over `ℤ` with 1-step `{0, 1}` clamping after each squaring, on a 3-D mesh of size `Θ(n^2)`
  both reflexive-transitive closure (`Relation.ReflTransGen`) and strict transitive closure
  (`Relation.TransGen`) of an `n`-vertex directed graph are computed in `Θ(n^(2/3) log n)` steps.

## Main definitions

* `Papers.arxiv_2412_14441.algASquareRounds`, `Papers.arxiv_2412_14441.algARepeatSquare`:
  repeated-squaring `AlgebraicMesh3D` program on Algorithm A's `Θ(n^α)` mesh.
* `Papers.arxiv_2412_14441.walkBottleneck`, `Papers.arxiv_2412_14441.IsBottleneckDistances`,
  `Papers.arxiv_2412_14441.withTopDiag`: bottleneck (widest-path) graph semantics.
* `Papers.arxiv_2412_14441.tcMesh3D`, `Papers.arxiv_2412_14441.strictTcMesh3D`:
  repeated-squaring `Mesh3D` programs for reflexive-transitive and strict transitive closure on
  Algorithm B's `Θ(n^2)` mesh.

## Main results

* `Papers.arxiv_2412_14441.corollary_3_apsp_3d`: Corollary 3 (APSP, general `2 ≤ α ≤ 9/4` and
  `α = 9/4` specialization) certified via `Cslib.Algorithms.ShortestPaths.IsShortestDistances`.
* `Papers.arxiv_2412_14441.corollary_3_apbp_3d`: Corollary 3 (APBP / widest path, general
  `2 ≤ α ≤ 9/4` and `α = 9/4` specialization).
* `Papers.arxiv_2412_14441.corollary_4_transitive_closure_3d`: Corollary 4 (both
  reflexive-transitive and strict transitive closure in `Θ(n^(2/3) log n)` on a `Θ(n^2)` mesh).
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Repeated Squaring Combinator on Algorithm A (`Θ(n^(3 - α) log n)`) -/

private def copy0To012Alg3D (L : ℕ) : AlgebraicMesh3D L 60 9 where
  steps := 1
  prog := fun _ _ r =>
    if r = 1 ∨ r = 2 then .load (.self 0) else .load (.self r)
  mul_budget := fun _ _ => by
    have h0 : Finset.filter (fun r : Fin 60 =>
        (if r = 1 ∨ r = 2 then (AlgOp.load (Dir := Dir3D) (SrcLoc.self (0 : Fin 60)))
          else (AlgOp.load (Dir := Dir3D) (SrcLoc.self r))).isMul) Finset.univ = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      split_ifs <;> simp
    simp [h0]

private def copy2To01Alg3D (L : ℕ) : AlgebraicMesh3D L 60 9 where
  steps := 1
  prog := fun _ _ r =>
    if r = 0 ∨ r = 1 then .load (.self 2) else .load (.self r)
  mul_budget := fun _ _ => by
    have h0 : Finset.filter (fun r : Fin 60 =>
        (if r = 0 ∨ r = 1 then (AlgOp.load (Dir := Dir3D) (SrcLoc.self (2 : Fin 60)))
          else (AlgOp.load (Dir := Dir3D) (SrcLoc.self r))).isMul) Finset.univ = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      split_ifs <;> simp
    simp [h0]

private theorem steps_copy0To012Alg3D (L : ℕ) : (copy0To012Alg3D L).steps = 1 := rfl

private theorem steps_copy2To01Alg3D (L : ℕ) : (copy2To01Alg3D L).steps = 1 := rfl

private theorem run_copy0To012Alg3D {L : ℕ} {β : Type*} (opAdd opMul : β → β → β)
    (cfg : Coord3D L → Fin 60 → Option β) (p : Coord3D L) (r : Fin 60) :
    ((copy0To012Alg3D L).toMesh3D opAdd opMul).run cfg p r =
      if r = 1 ∨ r = 2 then cfg p 0 else cfg p r := by
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D, steps_copy0To012Alg3D,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
  change evalAlgOp opAdd opMul (cfg p) (fun d => (neighbor3D p d).map cfg)
    (if r = 1 ∨ r = 2 then .load (.self 0) else .load (.self r)) = _
  split_ifs <;> rfl

private theorem run_copy2To01Alg3D {L : ℕ} {β : Type*} (opAdd opMul : β → β → β)
    (cfg : Coord3D L → Fin 60 → Option β) (p : Coord3D L) (r : Fin 60) :
    ((copy2To01Alg3D L).toMesh3D opAdd opMul).run cfg p r =
      if r = 0 ∨ r = 1 then cfg p 2 else cfg p r := by
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D, steps_copy2To01Alg3D,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
  change evalAlgOp opAdd opMul (cfg p) (fun d => (neighbor3D p d).map cfg)
    (if r = 0 ∨ r = 1 then .load (.self 2) else .load (.self r)) = _
  split_ifs <;> rfl

/-- Number of repeated-squaring rounds `max 1 ⌈log₂ n⌉` ensuring `n ≤ 2^(algASquareRounds n)` and
`algASquareRounds n = Θ(log n)`. -/
def algASquareRounds (n : ℕ) : ℕ := max 1 (Nat.clog 2 n)

/-- `n ≤ 2 ^ (algASquareRounds n)` for every `n : ℕ`. -/
theorem le_two_pow_algASquareRounds (n : ℕ) : n ≤ 2 ^ algASquareRounds n := by
  calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    _ ≤ 2 ^ algASquareRounds n := Nat.pow_le_pow_right (by decide) (le_max_right 1 _)

/-- Exact logarithmic bounds `log n / log 2 ≤ algASquareRounds n ≤ (2 / log 2) * log n` for
`n ≥ 2`. -/
theorem algASquareRounds_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 ≤ (algASquareRounds n : ℝ) ∧
      (algASquareRounds n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2leR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2leR
  constructor
  · have hle : (n : ℝ) ≤ (2 : ℝ) ^ algASquareRounds n := by
      exact_mod_cast le_two_pow_algASquareRounds n
    have hlog := Real.log_le_log hnPos hle
    rw [Real.log_pow] at hlog
    exact (div_le_iff₀ hlog2).mpr hlog
  · have hclog1 : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hz : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [hz, pow_zero] at hle
      omega
    have heq : algASquareRounds n = Nat.clog 2 n := max_eq_right hclog1
    rw [heq]
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hge
      have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hge)
      omega
    have hltR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1)) hltR
    rw [Real.log_pow, Nat.cast_sub hclog1, Nat.cast_one] at hlog
    have hmul : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by linarith
    have hdiv : (Nat.clog 2 n : ℝ) ≤ (2 * Real.log (n : ℝ)) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hmul
    linarith [show (2 * Real.log (n : ℝ)) / Real.log 2 =
      (2 / Real.log 2) * Real.log (n : ℝ) by ring]

/-- Auxiliary `k`-round repeated squaring loop on Algorithm A. -/
noncomputable def repeatSquareAlgAAux (α : ℝ) (n : ℕ) :
    ℕ → AlgebraicMesh3D (algASide α n) 60 9
  | 0 => AlgebraicMesh3D.noop (algASide α n) 60 9
  | k + 1 =>
    (repeatSquareAlgAAux α n k).seq
      ((algAMatMulForN α n).seq (copy2To01Alg3D (algASide α n)))

/-- Repeated squaring program on Algorithm A's `Θ(n^α)` 3-D mesh, computing the
`2^(algASquareRounds n)`-th `(⊕, ⊗)` matrix power of the input matrix stored in register `0` at
`algAPos α n`, writing the result to register `2` at `algAPos α n`. -/
noncomputable def algARepeatSquare (α : ℝ) (n : ℕ) : AlgebraicMesh3D (algASide α n) 60 9 :=
  (copy0To012Alg3D (algASide α n)).seq (repeatSquareAlgAAux α n (algASquareRounds n))

private theorem steps_repeatSquareAlgAAux (α : ℝ) (n k : ℕ) :
    (repeatSquareAlgAAux α n k).steps = k * ((algAMatMulForN α n).steps + 1) := by
  induction k with
  | zero => simp [repeatSquareAlgAAux]
  | succ k ih =>
    simp only [repeatSquareAlgAAux, AlgebraicMesh3D.steps_seq, steps_copy2To01Alg3D, ih]
    ring

/-- Exact step count of `algARepeatSquare α n`. -/
theorem steps_algARepeatSquare (α : ℝ) (n : ℕ) :
    (algARepeatSquare α n).steps = 1 + algASquareRounds n * ((algAMatMulForN α n).steps + 1) := by
  simp only [algARepeatSquare, AlgebraicMesh3D.steps_seq, steps_copy0To012Alg3D,
    steps_repeatSquareAlgAAux]

/-- Explicit `Θ(n^(3 - α) log n)` step bounds for `algARepeatSquare α n`
(`2 ≤ α ≤ 9/4`, `2 ≤ n`). -/
theorem steps_algARepeatSquare_bounds {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) ≤
        ((algARepeatSquare α n).steps : ℝ) ∧
      ((algARepeatSquare α n).steps : ℝ) ≤
        (30604 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (3 - α) := Real.one_le_rpow hnR (by linarith)
  have ⟨hTlo, hThi⟩ := steps_algAMatMulForN_bounds hα2 hα94 hn1
  have ⟨hklo, hkhi⟩ := algASquareRounds_bounds hn
  have hstepsR : ((algARepeatSquare α n).steps : ℝ) =
      1 + (algASquareRounds n : ℝ) * (((algAMatMulForN α n).steps : ℝ) + 1) := by
    rw [steps_algARepeatSquare]
    push_cast
    ring
  rw [hstepsR]
  have hk_nn : (0 : ℝ) ≤ (algASquareRounds n : ℝ) := Nat.cast_nonneg _
  have hlog_nn : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hdiv_ge : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
  have hprod_ge : (1 : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) := by
    have h1 : (1 : ℝ) * 1 ≤ (n : ℝ) ^ (3 - α) * (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul hrpow_ge hdiv_ge (by norm_num) (by linarith)
    linarith [show (1 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) =
      (n : ℝ) ^ (3 - α) * (Real.log (n : ℝ) / Real.log 2) by ring]
  constructor
  · have hmul : (Real.log (n : ℝ) / Real.log 2) * ((1 / 6561 : ℝ) * (n : ℝ) ^ (3 - α)) ≤
        (algASquareRounds n : ℝ) * (((algAMatMulForN α n).steps : ℝ) + 1) :=
      mul_le_mul hklo (by linarith) (by positivity) hk_nn
    linarith [show (Real.log (n : ℝ) / Real.log 2) * ((1 / 6561 : ℝ) * (n : ℝ) ^ (3 - α)) =
      (1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) by ring]
  · have hT1 : ((algAMatMulForN α n).steps : ℝ) + 1 ≤ 15301 * (n : ℝ) ^ (3 - α) := by linarith
    have hmul : (algASquareRounds n : ℝ) * (((algAMatMulForN α n).steps : ℝ) + 1) ≤
        ((2 / Real.log 2) * Real.log (n : ℝ)) * (15301 * (n : ℝ) ^ (3 - α)) :=
      mul_le_mul hkhi hT1 (by positivity) (by positivity)
    linarith [show ((2 / Real.log 2) * Real.log (n : ℝ)) * (15301 * (n : ℝ) ^ (3 - α)) =
      (30602 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) by ring,
      show (30604 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) =
        (30602 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) +
        2 * ((1 / Real.log 2) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ))) by ring]

/-- Asymptotic step complexity `(algARepeatSquare α n).steps = Θ(n^(3 - α) log n)`. -/
theorem steps_algARepeatSquare_isTheta {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4) :
    (fun n : ℕ => ((algARepeatSquare α n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨30604 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 - α) * Real.log (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
    exact (steps_algARepeatSquare_bounds hα2 hα94 hn).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6561 * Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 - α) * Real.log (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nn
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlo := (steps_algARepeatSquare_bounds hα2 hα94 hn).1
    have hcancel : (6561 * Real.log 2) * (1 / (6561 * Real.log 2)) = 1 := by field_simp
    calc (n : ℝ) ^ (3 - α) * Real.log (n : ℝ)
        = (6561 * Real.log 2) *
            ((1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (3 - α) * Real.log (n : ℝ))) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (6561 * Real.log 2) * ((algARepeatSquare α n).steps : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Generic repeated-squaring exactness over any `[Semiring S]` (such as `MinTropical R`):
starting with `M` in register `0` at `algAPos α n`, `algARepeatSquare α n` computes
`M ^ (2 ^ algASquareRounds n)` in register `2`. -/
theorem run_algARepeatSquare_semiring (α : ℝ) {n : ℕ} (hn : 0 < n) {S : Type*} [Semiring S]
    (M : Matrix (Fin n) (Fin n) S) (cfg : Coord3D (algASide α n) → Fin 60 → Option S)
    (hM : ∀ i j, cfg (algAPos α n (i, j)) 0 = some (M i j)) (i j : Fin n) :
    ((algARepeatSquare α n).toMesh3D (· + ·) (· * ·)).run cfg (algAPos α n (i, j)) 2 =
      some ((M ^ (2 ^ algASquareRounds n)) i j) := by
  have hloop : ∀ (k : ℕ) (c : Coord3D (algASide α n) → Fin 60 → Option S),
      (∀ r s, c (algAPos α n (r, s)) 0 = some (M r s)) →
      (∀ r s, c (algAPos α n (r, s)) 1 = some (M r s)) →
      (∀ r s, c (algAPos α n (r, s)) 2 = some (M r s)) →
      ∀ r s,
        ((repeatSquareAlgAAux α n k).toMesh3D (· + ·) (· * ·)).run c (algAPos α n (r, s)) 0 =
          some ((M ^ (2 ^ k)) r s) ∧
        ((repeatSquareAlgAAux α n k).toMesh3D (· + ·) (· * ·)).run c (algAPos α n (r, s)) 1 =
          some ((M ^ (2 ^ k)) r s) ∧
        ((repeatSquareAlgAAux α n k).toMesh3D (· + ·) (· * ·)).run c (algAPos α n (r, s)) 2 =
          some ((M ^ (2 ^ k)) r s) := by
    intro k
    induction k with
    | zero =>
      intro c h0 h1 h2 r s
      simp only [repeatSquareAlgAAux, AlgebraicMesh3D.run_noop, pow_zero, pow_one, h0, h1, h2,
        and_self]
    | succ k ih =>
      intro c h0 h1 h2 r s
      have hk := ih c h0 h1 h2
      dsimp only [repeatSquareAlgAAux]
      simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
      set ck := ((repeatSquareAlgAAux α n k).toMesh3D (· + ·) (· * ·)).run c
      have hmul : ∀ u v, ((algAMatMulForN α n).toMesh3D (· + ·) (· * ·)).run ck
          (algAPos α n (u, v)) 2 = some ((M ^ (2 ^ (k + 1))) u v) := by
        intro u v
        rw [run_algAMatMulForN α n (· + ·) (· * ·) add_assoc (M ^ (2 ^ k)) (M ^ (2 ^ k)) ck
          (fun a b => (hk a b).1) (fun a b => (hk a b).2.1) u v,
          generalMatMulOpt_eq_matrix_mul hn, ← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
      refine ⟨?_, ?_, ?_⟩
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
  dsimp only [algARepeatSquare]
  rw [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set c0 := ((copy0To012Alg3D (algASide α n)).toMesh3D (· + ·) (· * ·)).run cfg
  have hc0 : ∀ r s, c0 (algAPos α n (r, s)) 0 = some (M r s) ∧
      c0 (algAPos α n (r, s)) 1 = some (M r s) ∧
      c0 (algAPos α n (r, s)) 2 = some (M r s) := fun r s => by
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [c0]; rw [run_copy0To012Alg3D]; simp [hM r s])
  exact (hloop (algASquareRounds n) c0 (fun r s => (hc0 r s).1) (fun r s => (hc0 r s).2.1)
    (fun r s => (hc0 r s).2.2) i j).2.2

/-! ### Corollary 3 (Part 1): All-Pairs Shortest Paths (APSP) via `CslibFrontier` -/

/-- **Corollary 3 (`cor:3dsquaring`, APSP)**: For any `2 ≤ α ≤ 9 / 4`, given an `n`-vertex
weighted directed graph over `MinTropical R` (`[LinearOrderedAddCommMonoidWithTop R]`) with no
negative cycles, repeated squaring (`algARepeatSquare α n`) on a 3-D mesh of size `Θ(n^α)`
computes the exact all-pairs shortest-distance matrix
(`Cslib.Algorithms.ShortestPaths.IsShortestDistances`) in `Θ(n^(3 - α) log n)` steps
(`Θ(n^(3/4) log n)` when `α = 9 / 4`). -/
theorem corollary_3_apsp_3d {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4) :
    (∀ (n : ℕ) {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
      (W : Matrix (Fin n) (Fin n) (MinTropical R)),
      Cslib.Algorithms.ShortestPaths.NoNegCycle W →
      ∀ (cfg : Coord3D (algASide α n) → Fin 60 → Option (MinTropical R)),
        (∀ i j, cfg (algAPos α n (i, j)) 0 =
          some (Cslib.Algorithms.ShortestPaths.withOneDiag W i j)) →
        ∃ D : Matrix (Fin n) (Fin n) (MinTropical R),
          Cslib.Algorithms.ShortestPaths.IsShortestDistances W D ∧
          ∀ i j, ((algARepeatSquare α n).toMesh3D (· + ·) (· * ·)).run cfg
            (algAPos α n (i, j)) 2 = some (D i j)) ∧
    (fun n : ℕ => ((algASide α n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ α) ∧
    (fun n : ℕ => ((algARepeatSquare α n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) := by
  refine ⟨fun n {R} _ W hW cfg hcfg => ?_,
    (theorem_1_general_matmul_3d.{0} hα2 hα94).2.2.1,
    steps_algARepeatSquare_isTheta hα2 hα94⟩
  refine ⟨Cslib.Algorithms.ShortestPaths.withOneDiag W ^ (2 ^ algASquareRounds n), ?_, ?_⟩
  · have hcard : Fintype.card (Fin n) - 1 ≤ 2 ^ algASquareRounds n := by
      rw [Fintype.card_fin]
      exact le_trans (Nat.sub_le n 1) (le_two_pow_algASquareRounds n)
    exact Cslib.Algorithms.ShortestPaths.isShortestDistances_withOneDiag_pow hW hcard
  · intro i j
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
    exact run_algARepeatSquare_semiring α hn (Cslib.Algorithms.ShortestPaths.withOneDiag W)
      cfg hcfg i j

/-- **Corollary 3 (`cor:3dsquaring`, APSP at `α = 9/4`)**: At `α = 9/4`, APSP runs in
`Θ(n^(3/4) log n)` steps on a `Θ(n^(9/4))` 3-D mesh. -/
theorem corollary_3_apsp_three_fourths :
    (fun n : ℕ => ((algASide (9 / 4) n : ℝ) ^ 3)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    (fun n : ℕ => ((algARepeatSquare (9 / 4) n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) := by
  have h := corollary_3_apsp_3d.{0} (α := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  have h34 : (3 : ℝ) - (9 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
  exact ⟨h.2.1, by simpa only [h34] using h.2.2⟩

/-! ### Corollary 3 (Part 2): All-Pairs Bottleneck Paths (APBP / Widest Path) -/

/-- Bottleneck capacity of a directed walk `i → l[0] → ⋯ → l.getLastD i` in a weighted graph `A`
over a bounded linear order `W`: the minimum edge weight along the walk (`⊤` for the empty walk). -/
@[expose] def walkBottleneck {V W : Type*} [LinearOrder W] [OrderTop W]
    (A : Matrix V V W) : V → List V → W
  | _, [] => ⊤
  | i, v :: l => min (A i v) (walkBottleneck A v l)

@[simp] theorem walkBottleneck_nil {V W : Type*} [LinearOrder W] [OrderTop W]
    (A : Matrix V V W) (i : V) : walkBottleneck A i [] = ⊤ := rfl

@[simp] theorem walkBottleneck_cons {V W : Type*} [LinearOrder W] [OrderTop W]
    (A : Matrix V V W) (i v : V) (l : List V) :
    walkBottleneck A i (v :: l) = min (A i v) (walkBottleneck A v l) := rfl

private theorem walkBottleneck_append {V W : Type*} [LinearOrder W] [OrderTop W]
    (A : Matrix V V W) : ∀ (i : V) (l₁ l₂ : List V),
    walkBottleneck A i (l₁ ++ l₂) =
      min (walkBottleneck A i l₁) (walkBottleneck A (l₁.getLastD i) l₂)
  | i, [], l₂ => by simp [walkBottleneck]
  | i, v :: l₁, l₂ => by
    simp only [List.cons_append, walkBottleneck, List.getLastD_cons]
    rw [walkBottleneck_append A v l₁ l₂, min_assoc]

/-- `D` is the all-pairs bottleneck (widest-path) distance matrix of weighted graph `A`: `D i j`
is the exact maximum over all walks from `i` to `j` of the walk's minimum edge weight. -/
@[expose] def IsBottleneckDistances {V W : Type*} [LinearOrder W] [OrderTop W]
    (A D : Matrix V V W) : Prop :=
  ∀ i j,
    (∀ l : List V, l.getLastD i = j → walkBottleneck A i l ≤ D i j) ∧
    (∃ l : List V, l.getLastD i = j ∧ walkBottleneck A i l = D i j)

private theorem getLastD_eq_getLast {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLastD d = l.getLast h := by
  induction l generalizing d with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.getLastD_cons, ih (by simp) a]
      symm
      exact List.getLast_cons (by simp)

private theorem getLastD_append_cons {α : Type*} (l₁ l₂ : List α) (a b : α) :
    (l₁ ++ b :: l₂).getLastD a = l₂.getLastD b := by
  induction l₁ generalizing a with
  | nil => exact List.getLastD_cons
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-- `A` with every diagonal entry set to `⊤` (unlimited self-loop capacity). -/
@[expose] def withTopDiag {V W : Type*} [DecidableEq V] [LE W] [OrderTop W]
    (A : Matrix V V W) : Matrix V V W :=
  fun i j => if i = j then ⊤ else A i j

private theorem walkBottleneck_withTopDiag_le {V W : Type*} [DecidableEq V] [LinearOrder W]
    [OrderTop W] (A : Matrix V V W) : ∀ (i : V) (l : List V),
    ∃ l' : List V, l'.length ≤ l.length ∧ l'.getLastD i = l.getLastD i ∧
      walkBottleneck (withTopDiag A) i l ≤ walkBottleneck A i l'
  | i, [] => ⟨[], le_rfl, rfl, le_rfl⟩
  | i, v :: l => by
    obtain ⟨l', hlen, hlast, hle⟩ := walkBottleneck_withTopDiag_le A v l
    by_cases hiv : i = v
    · subst hiv
      refine ⟨l', by simp; omega, by rw [List.getLastD_cons]; exact hlast, ?_⟩
      simp only [walkBottleneck, withTopDiag, ite_true, min_eq_right le_top]
      exact hle
    · refine ⟨v :: l', by simp [hlen], by simp only [List.getLastD_cons]; exact hlast, ?_⟩
      simp only [walkBottleneck, withTopDiag, hiv, ite_false]
      exact min_le_min_left (A i v) hle

private theorem walkBottleneck_le_withTopDiag {V W : Type*} [DecidableEq V] [LinearOrder W]
    [OrderTop W] (A : Matrix V V W) : ∀ (i : V) (l : List V),
    walkBottleneck A i l ≤ walkBottleneck (withTopDiag A) i l
  | _, [] => le_rfl
  | i, v :: l => by
    simp only [walkBottleneck]
    have h1 : A i v ≤ withTopDiag A i v := by
      dsimp only [withTopDiag]
      split_ifs
      · exact le_top
      · exact le_rfl
    exact min_le_min h1 (walkBottleneck_le_withTopDiag A v l)

private theorem exists_nodup_walk_bottleneck {V W : Type*} [LinearOrder W] [OrderTop W]
    (A : Matrix V V W) : ∀ (m : ℕ) (i : V) (l : List V), l.length ≤ m →
    ∃ l' : List V, (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      walkBottleneck A i l ≤ walkBottleneck A i l'
  | 0, i, l, hlen => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    exact ⟨[], by simp, rfl, le_rfl⟩
  | m + 1, i, l, hlen => by
    by_cases hnd : (i :: l).Nodup
    · exact ⟨l, hnd, rfl, le_rfl⟩
    · rw [List.nodup_cons] at hnd
      by_cases hi : i ∈ l
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
        have hlen2 : l₂.length ≤ m := by simp at hlen; omega
        obtain ⟨l', hnd', hlast', hle'⟩ := exists_nodup_walk_bottleneck A m i l₂ hlen2
        refine ⟨l', hnd', ?_, ?_⟩
        · rw [hlast', getLastD_append_cons]
        · have hmid : (l₁ ++ [i]).getLastD i = i := by simp
          have hsplit : l₁ ++ i :: l₂ = (l₁ ++ [i]) ++ l₂ := by simp
          rw [hsplit, walkBottleneck_append, hmid]
          exact le_trans (min_le_right _ _) hle'
      · cases l with
        | nil => exact absurd (by simp) hnd
        | cons v tl =>
          have hnt : ¬ tl.Nodup ∨ v ∈ tl := by
            simp only [hi, not_false_eq_true, true_and, List.nodup_cons, not_and_or,
              not_not] at hnd
            tauto
          have htl_len : tl.length ≤ m := by simp at hlen; omega
          obtain ⟨tl', hnd', hlast', hle'⟩ := exists_nodup_walk_bottleneck A m v tl htl_len
          by_cases hi' : i ∈ tl'
          · obtain ⟨a, b, hab⟩ := List.append_of_mem hi'
            have hnd_b : (i :: b).Nodup := by
              rw [hab, List.nodup_cons] at hnd'
              exact (List.nodup_append.mp hnd'.2).2.1
            refine ⟨b, hnd_b, ?_, ?_⟩
            · rw [List.getLastD_cons, ← hlast', hab, getLastD_append_cons]
            · have hmid : (a ++ [i]).getLastD v = i := by simp
              have hsplit : a ++ i :: b = (a ++ [i]) ++ b := by simp
              have hle2 : walkBottleneck A v tl' ≤ walkBottleneck A i b := by
                rw [hab, hsplit, walkBottleneck_append, hmid]
                exact min_le_right _ _
              exact le_trans (min_le_right _ _) (le_trans hle' hle2)
          · have hiv : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
            refine ⟨v :: tl', List.nodup_cons.mpr ⟨by simp [hiv, hi'], hnd'⟩,
              by simp only [List.getLastD_cons]; exact hlast', ?_⟩
            simp only [walkBottleneck]
            exact min_le_min_left (A i v) hle'

/-- `(max, min)` matrix product for nonempty finite index sets (`n > 0`). -/
@[expose] def maxMinMul {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W]
    (A B : Matrix (Fin n) (Fin n) W) : Matrix (Fin n) (Fin n) W :=
  fun i j =>
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k => min (A i k) (B k j)

/-- `(max, min)` matrix powers `A^k` for `n > 0` (`A^0` has `⊤` on diagonal and `⊥` off it). -/
@[expose] def maxMinPow {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W] [BoundedOrder W]
    (A : Matrix (Fin n) (Fin n) W) : ℕ → Matrix (Fin n) (Fin n) W
  | 0 => fun i j => if i = j then ⊤ else ⊥
  | k + 1 => maxMinMul hn (maxMinPow hn A k) A

private theorem maxMinMul_assoc {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W]
    (A B C : Matrix (Fin n) (Fin n) W) :
    maxMinMul hn (maxMinMul hn A B) C = maxMinMul hn A (maxMinMul hn B C) := by
  ext i j
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ => ?_
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun m => min (A i m) (B m k))
    dsimp only [maxMinMul]
    rw [hm, min_assoc]
    refine le_trans (min_le_min_left (A i m) ?_)
      (Finset.le_sup' (f := fun m' => min (A i m') (maxMinMul hn B C m' j)) (Finset.mem_univ m))
    exact Finset.le_sup' (f := fun k' => min (B m k') (C k' j)) (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun m _ => ?_
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun k => min (B m k) (C k j))
    dsimp only [maxMinMul]
    rw [hk, ← min_assoc]
    refine le_trans (min_le_min_right (C k j) ?_)
      (Finset.le_sup' (f := fun k' => min (maxMinMul hn A B i k') (C k' j)) (Finset.mem_univ k))
    exact Finset.le_sup' (f := fun m' => min (A i m') (B m' k)) (Finset.mem_univ m)

private theorem maxMinMul_one_left {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W]
    [BoundedOrder W] (A : Matrix (Fin n) (Fin n) W) :
    maxMinMul hn (maxMinPow hn A 0) A = A := by
  ext i j
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ => ?_
    dsimp only [maxMinPow]
    split_ifs with h
    · subst h; simp
    · simp
  · refine le_trans ?_
      (Finset.le_sup' (f := fun k => min (maxMinPow hn A 0 i k) (A k j)) (Finset.mem_univ i))
    simp [maxMinPow]

private theorem maxMinPow_add {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W] [BoundedOrder W]
    (A : Matrix (Fin n) (Fin n) W) (a b : ℕ) :
    maxMinPow hn A (a + b) = maxMinMul hn (maxMinPow hn A a) (maxMinPow hn A b) := by
  induction b with
  | zero =>
    ext i j
    apply le_antisymm
    · refine le_trans ?_
        (Finset.le_sup' (f := fun k => min (maxMinPow hn A a i k) (maxMinPow hn A 0 k j))
          (Finset.mem_univ j))
      simp [maxMinPow]
    · refine Finset.sup'_le _ _ fun k _ => ?_
      dsimp only [maxMinPow]
      split_ifs with h
      · subst h; simp
      · simp
  | succ b ih =>
    rw [← Nat.add_assoc, maxMinPow, ih, maxMinPow, maxMinMul_assoc]

private theorem generalMatMulOpt_max_min {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W]
    (A B : Matrix (Fin n) (Fin n) W) (i j : Fin n) :
    generalMatMulOpt (max : W → W → W) (min : W → W → W) A B i j =
      some (maxMinMul hn A B i j) := by
  have hfold : ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → W),
      foldOpt (max : W → W → W) (fun k => some (f k)) =
        some (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) f) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ f
      cases m with
      | zero =>
        rw [foldOpt_one]
        congr 1
      | succ m =>
        rw [foldOpt_succ, ih (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc),
          optAdd_some_some]
        congr 1
        apply le_antisymm
        · refine max_le ?_ (Finset.le_sup' f (Finset.mem_univ (Fin.last (m + 1))))
          exact Finset.sup'_le _ _ fun k _ => Finset.le_sup' f (Finset.mem_univ k.castSucc)
        · refine Finset.sup'_le _ _ fun k _ => ?_
          refine Fin.lastCases (le_max_right _ _) (fun k' => ?_) k
          exact le_trans
            (Finset.le_sup' (f := fun x : Fin (m + 1) => f x.castSucc) (Finset.mem_univ k'))
            (le_max_left _ _)
  rw [generalMatMulOpt_apply]
  simpa only [maxMinMul] using hfold hn (fun k => min (A i k) (B k j))

private theorem maxMinPow_spec {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W] [BoundedOrder W]
    (A : Matrix (Fin n) (Fin n) W) : ∀ (k : ℕ) (i j : Fin n),
    (∀ l : List (Fin n), l.length = k → l.getLastD i = j →
      walkBottleneck A i l ≤ maxMinPow hn A k i j) ∧
    (∃ l : List (Fin n), l.length = k ∧ l.getLastD i = j ∧
      walkBottleneck A i l = maxMinPow hn A k i j ∨ maxMinPow hn A k i j = ⊥) := by
  intro k
  induction k with
  | zero =>
    intro i j
    constructor
    · intro l hlen hlast
      have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hl
      simp only [List.getLastD_nil] at hlast
      subst hlast
      simp [walkBottleneck, maxMinPow]
    · by_cases hij : i = j
      · subst hij
        exact ⟨[], Or.inl ⟨rfl, rfl, by simp [walkBottleneck, maxMinPow]⟩⟩
      · exact ⟨[], Or.inr (by simp [maxMinPow, hij])⟩
  | succ k ih =>
    intro i j
    constructor
    · intro l hlen hlast
      have hne : l ≠ [] := fun h => by subst h; simp at hlen
      have hdrop : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast_eq : l.getLast hne = j := by
        rw [← hlast, getLastD_eq_getLast hne]
      let u := l.dropLast.getLastD i
      have hdl_len : l.dropLast.length = k := by simp [hlen]
      rw [hdrop, walkBottleneck_append, hlast_eq]
      have h1 := (ih i u).1 l.dropLast hdl_len rfl
      have h2 : walkBottleneck A u [j] = A u j := by simp [walkBottleneck]
      rw [h2]
      exact le_trans (min_le_min_right (A u j) h1)
        (Finset.le_sup' (f := fun m => min (maxMinPow hn A k i m) (A m j)) (Finset.mem_univ u))
    · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun u => min (maxMinPow hn A k i u) (A u j))
      obtain ⟨l₀, hl₀⟩ := (ih i u).2
      rcases hl₀ with ⟨hlen₀, hlast₀, hw₀⟩ | hbot
      · refine ⟨l₀ ++ [j], Or.inl ⟨by simp [hlen₀], by simp, ?_⟩⟩
        rw [walkBottleneck_append, hlast₀, hw₀, show walkBottleneck A u [j] = A u j by
          simp [walkBottleneck]]
        exact hu.symm
      · refine ⟨[], Or.inr ?_⟩
        change maxMinMul hn (maxMinPow hn A k) A i j = ⊥
        rw [maxMinMul, hu, hbot, min_eq_left bot_le]

private theorem isBottleneckDistances_maxMinPow_withTopDiag {n : ℕ} (hn : 0 < n) {W : Type*}
    [LinearOrder W] [BoundedOrder W] (A : Matrix (Fin n) (Fin n) W) {k : ℕ}
    (hk : n - 1 ≤ k) : IsBottleneckDistances A (maxMinPow hn (withTopDiag A) k) := by
  intro i j
  have hwalk_pad : ∀ (m : ℕ) (l : List (Fin n)), l.length ≤ m →
      ∃ l₂ : List (Fin n), l₂.length = m ∧ l₂.getLastD i = l.getLastD i ∧
        walkBottleneck (withTopDiag A) i l = walkBottleneck (withTopDiag A) i l₂ := by
    intro m l hlen
    have hrep_w : ∀ d : ℕ, walkBottleneck (withTopDiag A) i (List.replicate d i) = ⊤ ∧
        (List.replicate d i).getLastD i = i := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        simp only [List.replicate_succ, walkBottleneck, withTopDiag, ite_true,
          min_eq_right le_top, List.getLastD_cons]
        exact ihd
    refine ⟨List.replicate (m - l.length) i ++ l, by simp; omega, ?_, ?_⟩
    · cases l with
      | nil => simpa using (hrep_w (m - 0)).2
      | cons v tl => rw [getLastD_append_cons, List.getLastD_cons]
    · rw [walkBottleneck_append, (hrep_w (m - l.length)).1, (hrep_w (m - l.length)).2,
        min_eq_right le_top]
  constructor
  · intro l hlast
    obtain ⟨l', hnd, hlast', hle'⟩ := exists_nodup_walk_bottleneck A l.length i l le_rfl
    have hcard : (i :: l').length ≤ n := by
      have := hnd.length_le_card
      simpa using this
    have hlen' : l'.length ≤ k := by simp at hcard; omega
    obtain ⟨l₂, hlen₂, hlast₂, hw₂⟩ := hwalk_pad k l' hlen'
    have hle1 : walkBottleneck A i l' ≤ walkBottleneck (withTopDiag A) i l' :=
      walkBottleneck_le_withTopDiag A i l'
    have hle2 := (maxMinPow_spec hn (withTopDiag A) k i j).1 l₂ hlen₂
      (hlast₂.trans (hlast'.trans hlast))
    exact le_trans hle' (le_trans hle1 (hw₂.symm ▸ hle2))
  · obtain ⟨l, hl⟩ := (maxMinPow_spec hn (withTopDiag A) k i j).2
    rcases hl with ⟨_, hlast, hw⟩ | hbot
    · obtain ⟨l', _, hlast', hle'⟩ := walkBottleneck_withTopDiag_le A i l
      refine ⟨l', hlast'.trans hlast, le_antisymm ?_ (hw ▸ hle')⟩
      obtain ⟨l'', hnd, hlast'', hle''⟩ := exists_nodup_walk_bottleneck A l'.length i l' le_rfl
      have hcard : (i :: l'').length ≤ n := by have := hnd.length_le_card; simpa using this
      have hlen'' : l''.length ≤ k := by simp at hcard; omega
      obtain ⟨l₂, hlen₂, hlast₂, hw₂⟩ := hwalk_pad k l'' hlen''
      exact le_trans hle'' (le_trans (walkBottleneck_le_withTopDiag A i l'')
        (hw₂.symm ▸ (maxMinPow_spec hn (withTopDiag A) k i j).1 l₂ hlen₂
          (hlast₂.trans (hlast''.trans (hlast'.trans hlast)))))
    · have hk1 : 1 ≤ k ∨ n = 1 := by omega
      rcases hk1 with hk1 | hn1
      · refine ⟨[j], by simp, le_antisymm ?_ (hbot ▸ bot_le)⟩
        obtain ⟨l₂, hlen₂, hlast₂, hw₂⟩ := hwalk_pad k [j] (by simpa using hk1)
        exact le_trans (walkBottleneck_le_withTopDiag A i [j])
          (hw₂.symm ▸ (maxMinPow_spec hn (withTopDiag A) k i j).1 l₂ hlen₂ (by simpa using hlast₂))
      · have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst hij
        refine ⟨[], rfl, ?_⟩
        have htop : (⊤ : W) ≤ maxMinPow hn (withTopDiag A) k i i := by
          obtain ⟨l₂, hlen₂, hlast₂, hw₂⟩ := hwalk_pad k [] (Nat.zero_le k)
          have h1 := (maxMinPow_spec hn (withTopDiag A) k i i).1 l₂ hlen₂ (by simpa using hlast₂)
          simpa [walkBottleneck, ← hw₂] using h1
        exact le_antisymm (le_top.trans htop) (hbot ▸ bot_le)

/-- Exactness of `algARepeatSquare α n` with `(max, min)` for APBP. -/
theorem run_algARepeatSquare_apbp (α : ℝ) {n : ℕ} (hn : 0 < n) {W : Type*} [LinearOrder W]
    [BoundedOrder W] (A : Matrix (Fin n) (Fin n) W)
    (cfg : Coord3D (algASide α n) → Fin 60 → Option W)
    (hA : ∀ i j, cfg (algAPos α n (i, j)) 0 = some (withTopDiag A i j)) (i j : Fin n) :
    ((algARepeatSquare α n).toMesh3D max min).run cfg (algAPos α n (i, j)) 2 =
      some (maxMinPow hn (withTopDiag A) (2 ^ algASquareRounds n) i j) := by
  let M := withTopDiag A
  have hloop : ∀ (k : ℕ) (c : Coord3D (algASide α n) → Fin 60 → Option W),
      (∀ r s, c (algAPos α n (r, s)) 0 = some (M r s)) →
      (∀ r s, c (algAPos α n (r, s)) 1 = some (M r s)) →
      (∀ r s, c (algAPos α n (r, s)) 2 = some (M r s)) →
      ∀ r s,
        ((repeatSquareAlgAAux α n k).toMesh3D max min).run c (algAPos α n (r, s)) 0 =
          some (maxMinPow hn M (2 ^ k) r s) ∧
        ((repeatSquareAlgAAux α n k).toMesh3D max min).run c (algAPos α n (r, s)) 1 =
          some (maxMinPow hn M (2 ^ k) r s) ∧
        ((repeatSquareAlgAAux α n k).toMesh3D max min).run c (algAPos α n (r, s)) 2 =
          some (maxMinPow hn M (2 ^ k) r s) := by
    intro k
    induction k with
    | zero =>
      intro c h0 h1 h2 r s
      have hm1 : maxMinPow hn M (2 ^ 0) = M := by
        change maxMinMul hn (maxMinPow hn M 0) M = M
        exact maxMinMul_one_left hn M
      simp only [repeatSquareAlgAAux, AlgebraicMesh3D.run_noop, hm1, h0, h1, h2, and_self]
    | succ k ih =>
      intro c h0 h1 h2 r s
      have hk := ih c h0 h1 h2
      dsimp only [repeatSquareAlgAAux]
      simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
      set ck := ((repeatSquareAlgAAux α n k).toMesh3D max min).run c
      have hmul : ∀ u v, ((algAMatMulForN α n).toMesh3D max min).run ck
          (algAPos α n (u, v)) 2 = some (maxMinPow hn M (2 ^ (k + 1)) u v) := by
        intro u v
        rw [run_algAMatMulForN α n max min max_assoc (maxMinPow hn M (2 ^ k))
          (maxMinPow hn M (2 ^ k)) ck (fun a b => (hk a b).1) (fun a b => (hk a b).2.1) u v,
          generalMatMulOpt_max_min hn, ← maxMinPow_add hn M (2 ^ k) (2 ^ k),
          show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
      refine ⟨?_, ?_, ?_⟩
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
      · rw [run_copy2To01Alg3D]; simp [hmul r s]
  dsimp only [algARepeatSquare]
  rw [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set c0 := ((copy0To012Alg3D (algASide α n)).toMesh3D max min).run cfg
  have hc0 : ∀ r s, c0 (algAPos α n (r, s)) 0 = some (M r s) ∧
      c0 (algAPos α n (r, s)) 1 = some (M r s) ∧
      c0 (algAPos α n (r, s)) 2 = some (M r s) := fun r s => by
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [c0]; rw [run_copy0To012Alg3D]; simp [hA r s, M])
  exact (hloop (algASquareRounds n) c0 (fun r s => (hc0 r s).1) (fun r s => (hc0 r s).2.1)
    (fun r s => (hc0 r s).2.2) i j).2.2

/-- **Corollary 3 (`cor:3dsquaring`, APBP / widest path)**: For any `2 ≤ α ≤ 9 / 4`, given an
`n`-vertex directed graph with edge capacities in any bounded linear order `W`, repeated squaring
(`algARepeatSquare α n`) with `(max, min)` on a 3-D mesh of size `Θ(n^α)` computes the exact
all-pairs bottleneck distance matrix (`IsBottleneckDistances`) in `Θ(n^(3 - α) log n)` steps
(`Θ(n^(3/4) log n)` when `α = 9 / 4`). -/
theorem corollary_3_apbp_3d {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4) :
    (∀ (n : ℕ) {W : Type*} [LinearOrder W] [BoundedOrder W]
      (A : Matrix (Fin n) (Fin n) W)
      (cfg : Coord3D (algASide α n) → Fin 60 → Option W),
      (∀ i j, cfg (algAPos α n (i, j)) 0 = some (withTopDiag A i j)) →
      ∃ D : Matrix (Fin n) (Fin n) W,
        IsBottleneckDistances A D ∧
        ∀ i j, ((algARepeatSquare α n).toMesh3D max min).run cfg
          (algAPos α n (i, j)) 2 = some (D i j)) ∧
    (fun n : ℕ => ((algASide α n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ α) ∧
    (fun n : ℕ => ((algARepeatSquare α n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - α) * Real.log (n : ℝ)) := by
  refine ⟨fun n {W} _ _ A cfg hcfg => ?_,
    (theorem_1_general_matmul_3d.{0} hα2 hα94).2.2.1,
    steps_algARepeatSquare_isTheta hα2 hα94⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun i _ => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    refine ⟨maxMinPow hn (withTopDiag A) (2 ^ algASquareRounds n), ?_, ?_⟩
    · exact isBottleneckDistances_maxMinPow_withTopDiag hn A
        (le_trans (Nat.sub_le n 1) (le_two_pow_algASquareRounds n))
    · intro i j
      exact run_algARepeatSquare_apbp α hn A cfg hcfg i j

/-! ### Corollary 4: Transitive Closure in `Θ(n^(2/3) log n)` on a `Θ(n^2)` 3-D Mesh -/

private def hasWalkLe {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ m, hasWalkLe adj k i m ∧ (m = j ∨ adj m j = true)

private theorem hasWalkLe_add {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : ℕ) (i j : Fin n) :
    hasWalkLe adj (a + b) i j ↔ ∃ m, hasWalkLe adj a i m ∧ hasWalkLe adj b m j := by
  induction b generalizing j with
  | zero =>
    simp only [Nat.add_zero, hasWalkLe]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨m, hm, hmj⟩ => hmj ▸ hm⟩
  | succ b ih =>
    constructor
    · rintro ⟨u, hu, huj⟩
      obtain ⟨m, hm1, hm2⟩ := (ih u).mp hu
      exact ⟨m, hm1, ⟨u, hm2, huj⟩⟩
    · rintro ⟨m, hm1, ⟨u, hu, huj⟩⟩
      exact ⟨u, (ih u).mpr ⟨m, hm1, hu⟩, huj⟩

private theorem hasWalkLe_imp_reflTransGen {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ k i j, hasWalkLe adj k i j → Relation.ReflTransGen (fun u v => adj u v = true) i j
  | 0, _, _, h => h ▸ Relation.ReflTransGen.refl
  | k + 1, i, j, ⟨m, hm, hmj⟩ => by
    have h1 := hasWalkLe_imp_reflTransGen adj k i m hm
    rcases hmj with rfl | hedge
    · exact h1
    · exact Relation.ReflTransGen.tail h1 hedge

private theorem reflTransGen_imp_hasWalkLe {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n)
    (h : Relation.ReflTransGen (fun u v => adj u v = true) i j) :
    ∃ k ≤ n - 1, hasWalkLe adj k i j := by
  classical
  have hex_list : ∀ a b, Relation.ReflTransGen (fun u v => adj u v = true) a b →
      ∃ l : List (Fin n), l.getLastD a = b ∧
        ∀ t (ht : t < l.length),
          adj (if ht0 : t = 0 then a else l[t - 1]'(by omega)) l[t] = true := by
    intro a b hab
    induction hab with
    | refl => exact ⟨[], rfl, fun _ ht => by simp at ht⟩
    | @tail c d _ hcd ih =>
      obtain ⟨l, hlast, hedge⟩ := ih
      refine ⟨l ++ [d], by simp, fun t ht => ?_⟩
      simp only [List.length_append, List.length_singleton] at ht
      by_cases hlt : t < l.length
      · have h1 : (l ++ [d])[t] = l[t] := List.getElem_append_left hlt
        rw [h1]
        by_cases ht0 : t = 0
        · simpa [ht0] using hedge t hlt
        · have h2 : (l ++ [d])[t - 1]'(by omega) = l[t - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa [ht0, h2] using hedge t hlt
      · have hteq : t = l.length := by omega
        subst hteq
        have h1 : (l ++ [d])[l.length] = d := by simp
        rw [h1]
        cases l with
        | nil =>
          simp only [List.getLastD_nil] at hlast
          subst hlast
          simpa using hcd
        | cons x xs =>
          have hne : (x :: xs).length ≠ 0 := by simp
          simp only [hne, dite_false]
          have h2 : ((x :: xs) ++ [d])[(x :: xs).length - 1]'(by omega) =
              (x :: xs)[(x :: xs).length - 1]'(by simp) :=
            List.getElem_append_left (by simp)
          rw [h2]
          have hlast_eq : (x :: xs)[(x :: xs).length - 1]'(by simp) = (x :: xs).getLastD a := by
            rw [getLastD_eq_getLast (by simp), List.getLast_eq_getElem]
          rw [hlast_eq, hlast]
          exact hcd
  -- Build a `Nodup` vertex list by minimal length.
  obtain ⟨l₀, hlast₀, hedge₀⟩ := hex_list i j h
  have hex_len : ∃ m : ℕ, ∃ l : List (Fin n), l.length = m ∧ l.getLastD i = j ∧
      ∀ t (ht : t < l.length),
        adj (if ht0 : t = 0 then i else l[t - 1]'(by omega)) l[t] = true :=
    ⟨l₀.length, l₀, rfl, hlast₀, hedge₀⟩
  let m := Nat.find hex_len
  obtain ⟨l, hlen, hlast, hedge⟩ := Nat.find_spec hex_len
  have hnd : (i :: l).Nodup := by
    by_contra hdup
    have hex_short : ∃ l' : List (Fin n), l'.length < l.length ∧ l'.getLastD i = j ∧
        ∀ t (ht : t < l'.length),
          adj (if ht0 : t = 0 then i else l'[t - 1]'(by omega)) l'[t] = true := by
      rw [List.nodup_iff_injective_getElem] at hdup
      unfold Function.Injective at hdup
      push Not at hdup
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq_val, hpq_ne⟩ := hdup
      have hpq_ne' : p ≠ q := fun h => hpq_ne (Fin.ext h)
      clear hpq_ne
      rename' hpq_ne' => hpq_ne
      wlog hlt : p < q generalizing p q
      · exact this q hq p hp hpq_val.symm hpq_ne.symm (by omega)
      -- Drop indices `p + 1 .. q` from `i :: l`.
      let l' : List (Fin n) := l.take p ++ l.drop q
      have hlen' : l'.length < l.length := by
        simp only [l', List.length_append, List.length_take, List.length_drop]
        simp only [List.length_cons] at hp hq
        omega
      refine ⟨l', hlen', ?_, ?_⟩
      · cases hdrop : l.drop q with
        | nil =>
          have hq_ge : l.length ≤ q := List.drop_eq_nil_iff.mp hdrop
          simp only [List.length_cons] at hq
          have hq_eq : q = l.length := by omega
          subst hq_eq
          have hlast_q : (i :: l)[l.length]'(by omega) = j := by
            cases l with
            | nil => simp at hlt
            | cons x xs =>
              rw [← hlast, getLastD_eq_getLast (by simp), List.getLast_eq_getElem]
              simp
          have hp_eq : (i :: l)[p] = j := hpq_val.trans hlast_q
          simp only [l', hdrop, List.append_nil]
          cases p with
          | zero => simpa using hp_eq
          | succ p' =>
            have hltp : p' < l.length := by simp at hp; omega
            rw [getLastD_eq_getLast (by
              intro hnil; have hlen0 := congrArg List.length hnil
              simp only [List.length_take, List.length_nil] at hlen0; omega),
              List.getLast_eq_getElem]
            have hidx : (l.take (p' + 1)).length - 1 = p' := by simp; omega
            simp only [hidx, List.getElem_take]
            simpa using hp_eq
        | cons y ys =>
          have hne_d : l.drop q ≠ [] := by rw [hdrop]; simp
          rw [getLastD_eq_getLast (by simp [l', hne_d]),
            List.getLast_append_of_ne_nil _ hne_d, List.getLast_drop hne_d,
            ← getLastD_eq_getLast (by intro h0; subst h0; simp at hne_d)]
          exact hlast
      · intro t ht
        simp only [l', List.length_append, List.length_take, List.length_drop] at ht
        simp only [List.length_cons] at hp hq
        have hp_le : p ≤ l.length := by omega
        have htp_len : (l.take p).length = p := by simp [hp_le]
        by_cases htlt : t < p
        · have hcur : l'[t] = l[t] := by
            dsimp only [l']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [hcur]
          by_cases ht0 : t = 0
          · simpa [ht0] using hedge t (by omega)
          · have hprev : l'[t - 1]'(by omega) = l[t - 1]'(by omega) := by
              dsimp only [l']
              rw [List.getElem_append_left (by omega), List.getElem_take]
            simpa [ht0, hprev] using hedge t (by omega)
        · have hcur : l'[t] = l[q + (t - p)]'(by omega) := by
            dsimp only [l']
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          rw [hcur]
          by_cases hteq : t = p
          · subst hteq
            have hprev_eq : (if ht0 : t = 0 then i else l'[t - 1]'(by omega)) =
                (i :: l)[t]'(by omega) := by
              cases t with
              | zero => simp
              | succ t' =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
                dsimp only [l']
                rw [List.getElem_append_left (by omega), List.getElem_take]
                simp
            rw [hprev_eq, hpq_val]
            have hq_pos : q ≠ 0 := by omega
            have hq_prev : (i :: l)[q]'(by omega) = l[q - 1]'(by omega) := by
              cases q with
              | zero => omega
              | succ q' => simp
            rw [hq_prev]
            have h := hedge q (by omega)
            simpa [hq_pos] using h
          · have hprev : l'[t - 1]'(by omega) = l[q + (t - p) - 1]'(by omega) := by
              dsimp only [l']
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
            have ht0 : t ≠ 0 := by omega
            have hq0 : q + (t - p) ≠ 0 := by omega
            simp only [ht0, dite_false, hprev]
            have h := hedge (q + (t - p)) (by omega)
            simpa only [hq0, dite_false] using h
    obtain ⟨l', hlt', hlast', hedge'⟩ := hex_short
    exact Nat.find_min hex_len (hlen ▸ hlt') ⟨l', rfl, hlast', hedge'⟩
  have hm_le : l.length ≤ n - 1 := by
    have := hnd.length_le_card
    simp at this
    omega
  have hwalk : ∀ (k : ℕ) (hk : k ≤ l.length),
      hasWalkLe adj k i (if hk0 : k = 0 then i else l[k - 1]'(by omega)) := by
    intro k
    induction k with
    | zero => intro _; simp [hasWalkLe]
    | succ k ih =>
      intro hk
      refine ⟨if hk0 : k = 0 then i else l[k - 1]'(by omega), ih (by omega), Or.inr ?_⟩
      exact hedge k (by omega)
  refine ⟨l.length, hm_le, ?_⟩
  have hw := hwalk l.length le_rfl
  cases l with
  | nil =>
    simp only [List.getLastD_nil] at hlast
    subst hlast
    simpa using hw
  | cons x xs =>
    have hne : (x :: xs).length ≠ 0 := by simp
    simp only [hne, dite_false] at hw
    have hlast_eq : (x :: xs)[(x :: xs).length - 1]'(by simp) = j := by
      rw [← hlast, getLastD_eq_getLast (by simp), List.getLast_eq_getElem]
    rwa [hlast_eq] at hw

private theorem hasWalkLe_mono {n : ℕ} (adj : Fin n → Fin n → Bool) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {i j : Fin n} (h : hasWalkLe adj k₁ i j) : hasWalkLe adj k₂ i j := by
  induction hle with
  | refl => exact h
  | @step m _ ih => exact ⟨j, ih, Or.inl rfl⟩

private theorem reflTransGen_iff_hasWalkLe {n : ℕ} (adj : Fin n → Fin n → Bool) {k : ℕ}
    (hk : n - 1 ≤ k) (i j : Fin n) :
    Relation.ReflTransGen (fun u v => adj u v = true) i j ↔ hasWalkLe adj k i j := by
  constructor
  · intro h
    obtain ⟨m, hm, hwm⟩ := reflTransGen_imp_hasWalkLe adj i j h
    exact hasWalkLe_mono adj (le_trans hm hk) hwm
  · exact hasWalkLe_imp_reflTransGen adj k i j

/-- Single-step initialization for transitive closure on `Mesh3D (ringSide n) (Fin 6 → ℤ)`:
adds self-loops on the diagonal (`i = j`), clamps register `0` to `{0, 1}`, and copies to
registers `0, 1, 2`. -/
noncomputable def tcInitStep (n : ℕ) : Mesh3D (ringSide n) (Fin 6 → ℤ) where
  steps := 1
  trans := fun _ p s _ r =>
    if r = 0 ∨ r = 1 ∨ r = 2 then
      if ∃ i : Fin n, ringPos n (i, i) = p then 1
      else if 0 < s 0 then 1 else 0
    else s r

/-- Single-step `{0, 1}` clamping after each integer matrix squaring, copying the clamped result
from register `2` into registers `0, 1, 2`. -/
def tcClampStep (L : ℕ) : Mesh3D L (Fin 6 → ℤ) where
  steps := 1
  trans := fun _ _ s _ r =>
    if r = 0 ∨ r = 1 ∨ r = 2 then (if 0 < s 2 then 1 else 0) else s r

/-- Repeated-squaring 3-D mesh program (`Mesh3D (ringSide n) (Fin 6 → ℤ)`) computing the
reflexive-transitive closure of an `n`-vertex directed graph in `Θ(n^(2/3) log n)` steps on a
`Θ(n^2)` 3-D mesh. -/
noncomputable def tcMesh3D (n : ℕ) : Mesh3D (ringSide n) (Fin 6 → ℤ) :=
  (tcInitStep n).seq
    ((((algBForN n).toMesh3D ℤ).seq (tcClampStep (ringSide n))).repeatProg (algASquareRounds n))

/-- Exact step count of `tcMesh3D n`. -/
theorem steps_tcMesh3D (n : ℕ) :
    (tcMesh3D n).steps = 1 + algASquareRounds n * ((algBForN n).steps + 1) := by
  simp only [tcMesh3D, Mesh3D.steps_seq, Mesh3D.steps_repeatProg, RingMesh3D.steps_toMesh3D]
  have h1 : (tcInitStep n).steps = 1 := rfl
  have h2 : (tcClampStep (ringSide n)).steps = 1 := rfl
  rw [h1, h2]

private theorem mul_indicator_pos_iff {n : ℕ} (P Q : Fin n → Fin n → Prop)
    [∀ i j, Decidable (P i j)] [∀ i j, Decidable (Q i j)] (i j : Fin n) :
    (0 : ℤ) <
      ((Matrix.of fun r c : Fin n => if P r c then (1 : ℤ) else 0) *
       (Matrix.of fun r c : Fin n => if Q r c then (1 : ℤ) else 0)) i j ↔
      ∃ m : Fin n, P i m ∧ Q m j := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ m : Fin n, (if P i m then (1 : ℤ) else 0) *
        (if Q m j then (1 : ℤ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hp : P i m
      · have hq : ¬ Q m j := hnone m hp
        simp [hp, hq]
      · simp [hp]
    omega
  · rintro ⟨m, hpm, hqm⟩
    have hnn : ∀ t : Fin n,
        (0 : ℤ) ≤ (if P i t then (1 : ℤ) else 0) * (if Q t j then (1 : ℤ) else 0) := fun t => by
      split_ifs <;> norm_num
    have h1 : (1 : ℤ) ≤ (if P i m then (1 : ℤ) else 0) * (if Q m j then (1 : ℤ) else 0) := by
      simp [hpm, hqm]
    have hle : (if P i m then (1 : ℤ) else 0) * (if Q m j then (1 : ℤ) else 0) ≤
        ∑ t : Fin n, (if P i t then (1 : ℤ) else 0) * (if Q t j then (1 : ℤ) else 0) :=
      Finset.single_le_sum (fun t _ => hnn t) (Finset.mem_univ m)
    omega

/-- Exactness of `tcMesh3D n`: given the `0`/`1` adjacency matrix of `adj` in register `0` at
`ringPos n`, register `2` outputs `1` iff `j` is reachable from `i` (`Relation.ReflTransGen`),
and `0` otherwise. -/
theorem run_tcMesh3D (n : ℕ) (adj : Fin n → Fin n → Bool)
    (cfg : Coord3D (ringSide n) → Fin 6 → ℤ)
    (hadj : ∀ i j, cfg (ringPos n (i, j)) 0 = if adj i j then 1 else 0) (i j : Fin n) :
    ((tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 1 ↔
        Relation.ReflTransGen (fun u v => adj u v = true) i j) ∧
      ((tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 0 ∨
        (tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 1) := by
  classical
  dsimp only [tcMesh3D]
  rw [Mesh3D.run_seq, Mesh3D.run_repeatProg]
  set c0 := (tcInitStep n).run cfg
  have hc0 : ∀ u v (r : Fin 6), r = 0 ∨ r = 1 ∨ r = 2 →
      c0 (ringPos n (u, v)) r = if hasWalkLe adj 1 u v then 1 else 0 := by
    intro u v r hr
    dsimp only [c0]
    rw [Mesh3D.run_eq_runSteps, show (tcInitStep n).steps = 1 by rfl, Mesh3D.runSteps_succ,
      Mesh3D.runSteps_zero, Mesh3D.step_apply]
    dsimp only [tcInitStep]
    simp only [hr, ite_true]
    have hw1 : hasWalkLe adj 1 u v ↔ u = v ∨ adj u v = true := by
      simp [hasWalkLe]
    by_cases huv : u = v
    · subst huv
      have hex : ∃ t : Fin n, ringPos n (t, t) = ringPos n (u, u) := ⟨u, rfl⟩
      simp [hex, hw1]
    · have hnex : ¬ ∃ t : Fin n, ringPos n (t, t) = ringPos n (u, v) := by
        rintro ⟨t, ht⟩
        have h := ringPos_injective n ht
        exact huv ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      simp only [hnex, ite_false, hadj u v, hw1, huv, false_or]
      cases adj u v <;> simp
  set stepP := ((algBForN n).toMesh3D ℤ).seq (tcClampStep (ringSide n))
  have hloop : ∀ k, ∀ u v (r : Fin 6), r = 0 ∨ r = 1 ∨ r = 2 →
      (stepP.run^[k] c0) (ringPos n (u, v)) r = if hasWalkLe adj (2 ^ k) u v then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro u v r hr
      simp only [Function.iterate_zero_apply, pow_zero]
      exact hc0 u v r hr
    | succ k ih =>
      intro u v r hr
      rw [Function.iterate_succ_apply']
      dsimp only [stepP]
      rw [Mesh3D.run_seq]
      set ck := stepP.run^[k] c0
      let Mk : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of fun a b => if hasWalkLe adj (2 ^ k) a b then 1 else 0
      have hmul : ((algBForN n).toMesh3D ℤ).run ck (ringPos n (u, v)) 2 = (Mk * Mk) u v :=
        run_algBForN n ℤ Mk Mk ck (fun a b => ih a b 0 (Or.inl rfl))
          (fun a b => ih a b 1 (Or.inr (Or.inl rfl))) u v
      rw [Mesh3D.run_eq_runSteps, show (tcClampStep (ringSide n)).steps = 1 by rfl,
        Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply]
      dsimp only [tcClampStep]
      simp only [hr, ite_true, hmul]
      have hiff : (0 : ℤ) < (Mk * Mk) u v ↔ hasWalkLe adj (2 ^ (k + 1)) u v := by
        rw [mul_indicator_pos_iff, ← hasWalkLe_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
      by_cases hreach : hasWalkLe adj (2 ^ (k + 1)) u v
      · simp [hiff.mpr hreach, hreach]
      · simp [mt hiff.mp hreach, hreach]
  have hfinal := hloop (algASquareRounds n) i j 2 (Or.inr (Or.inr rfl))
  rw [hfinal]
  have hiff := reflTransGen_iff_hasWalkLe adj
    (le_trans (Nat.sub_le n 1) (le_two_pow_algASquareRounds n)) i j
  by_cases hreach : Relation.ReflTransGen (fun u v => adj u v = true) i j
  · simp [hiff.mp hreach, hreach]
  · simp [mt hiff.mpr hreach, hreach]

/-- Lift a `Mesh3D L S₁` program to `Mesh3D L (S₁ × S₂)` leaving the auxiliary second register
completely unchanged at every step. -/
def liftMesh3DProd {L : ℕ} {S₁ S₂ : Type*} (P : Mesh3D L S₁) : Mesh3D L (S₁ × S₂) where
  steps := P.steps
  trans := fun t p s nbr =>
    (P.trans t p s.1 (fun d => (nbr d).map Prod.fst), s.2)

private theorem runSteps_liftMesh3DProd {L : ℕ} {S₁ S₂ : Type*} (P : Mesh3D L S₁) (t : ℕ)
    (cfg : Coord3D L → S₁ × S₂) (p : Coord3D L) :
    Mesh3D.runSteps (liftMesh3DProd P).trans t cfg p =
      (Mesh3D.runSteps P.trans t (fun q => (cfg q).1) p, (cfg p).2) := by
  induction t generalizing p with
  | zero => simp [Mesh3D.runSteps_zero]
  | succ t ih =>
    rw [Mesh3D.runSteps_succ, Mesh3D.runSteps_succ, Mesh3D.step_apply, Mesh3D.step_apply]
    change (P.trans t p (Mesh3D.runSteps (liftMesh3DProd P).trans t cfg p).1
      (fun d => ((neighbor3D p d).map (Mesh3D.runSteps (liftMesh3DProd P).trans t cfg)).map
        Prod.fst),
      (Mesh3D.runSteps (liftMesh3DProd P).trans t cfg p).2) = _
    rw [ih p]
    dsimp only
    refine Prod.ext (congrArg (P.trans t p _) (funext fun d => ?_)) rfl
    cases hd : neighbor3D p d with
    | none => rfl
    | some q => simp only [Option.map_some, ih q]

private theorem run_liftMesh3DProd {L : ℕ} {S₁ S₂ : Type*} (P : Mesh3D L S₁)
    (cfg : Coord3D L → S₁ × S₂) (p : Coord3D L) :
    (liftMesh3DProd P).run cfg p = (P.run (fun q => (cfg q).1) p, (cfg p).2) :=
  runSteps_liftMesh3DProd P P.steps cfg p

/-- Strict transitive closure (`Relation.TransGen`) 3-D mesh program on `Mesh3D (ringSide n)
((Fin 6 → ℤ) × ℤ)`: saves the original adjacency matrix in the auxiliary register, runs `tcMesh3D n`
to compute reflexive-transitive closure, multiplies once more by the saved adjacency matrix via
Algorithm B, and clamps to `{0, 1}`. -/
noncomputable def strictTcMesh3D (n : ℕ) : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ) :=
  let saveAdj : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ) :=
    { steps := 1
      trans := fun _ _ s _ => (s.1, if 0 < s.1 0 then 1 else 0) }
  let loadSaved : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ) :=
    { steps := 1
      trans := fun _ _ s _ =>
        (fun r => if r = 0 then s.2 else if r = 1 then s.1 2 else s.1 r, s.2) }
  let clampFinal : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ) :=
    { steps := 1
      trans := fun _ _ s _ =>
        (fun r => if r = 2 then (if 0 < s.1 2 then 1 else 0) else s.1 r, s.2) }
  (((saveAdj.seq (liftMesh3DProd (tcMesh3D n))).seq loadSaved).seq
    (liftMesh3DProd ((algBForN n).toMesh3D ℤ))).seq clampFinal

/-- Exact step count of `strictTcMesh3D n`. -/
theorem steps_strictTcMesh3D (n : ℕ) :
    (strictTcMesh3D n).steps =
      4 + (algASquareRounds n + 1) * (algBForN n).steps + algASquareRounds n := by
  dsimp only [strictTcMesh3D]
  simp only [Mesh3D.steps_seq]
  have h1 : (liftMesh3DProd (S₂ := ℤ) (tcMesh3D n)).steps = (tcMesh3D n).steps := rfl
  have h2 : (liftMesh3DProd (S₂ := ℤ) ((algBForN n).toMesh3D ℤ)).steps = (algBForN n).steps := by
    exact RingMesh3D.steps_toMesh3D (algBForN n) ℤ
  rw [h1, h2, steps_tcMesh3D]
  ring

/-- Exactness of `strictTcMesh3D n`: given the `0`/`1` adjacency matrix of `adj` in register `0`
at `ringPos n`, register `2` outputs `1` iff there is a nonempty directed path from `i` to `j`
(`Relation.TransGen`), and `0` otherwise. -/
theorem run_strictTcMesh3D (n : ℕ) (adj : Fin n → Fin n → Bool)
    (cfg : Coord3D (ringSide n) → (Fin 6 → ℤ) × ℤ)
    (hadj : ∀ i j, (cfg (ringPos n (i, j))).1 0 = if adj i j then 1 else 0) (i j : Fin n) :
    (((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 1 ↔
        Relation.TransGen (fun u v => adj u v = true) i j) ∧
      (((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 0 ∨
        ((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 1) := by
  classical
  dsimp only [strictTcMesh3D]
  simp only [Mesh3D.run_seq]
  set c1 := ({ steps := 1, trans := fun _ _ (s : (Fin 6 → ℤ) × ℤ) _ =>
    (s.1, if 0 < s.1 0 then 1 else 0) } : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).run cfg
  have hc1 : ∀ p, c1 p = ((cfg p).1, if 0 < (cfg p).1 0 then 1 else 0) := fun p => by
    dsimp only [c1]
    rw [Mesh3D.run_eq_runSteps,
      show ({ steps := 1, trans := _ } : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).steps = 1 by rfl,
      Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply]
  have hc1_adj : ∀ u v, (c1 (ringPos n (u, v))).2 = if adj u v then 1 else 0 := fun u v => by
    rw [hc1, hadj u v]
    cases adj u v <;> simp
  set c2 := (liftMesh3DProd (tcMesh3D n)).run c1
  have hc2_1 : ∀ u v, (c2 (ringPos n (u, v))).1 2 =
      if Relation.ReflTransGen (fun a b => adj a b = true) u v then 1 else 0 := fun u v => by
    dsimp only [c2]
    rw [run_liftMesh3DProd]
    have htc := run_tcMesh3D n adj (fun q => (c1 q).1) (fun a b => by rw [hc1, hadj a b]) u v
    by_cases hr : Relation.ReflTransGen (fun a b => adj a b = true) u v
    · simp only [hr, ite_true]
      exact htc.1.mpr hr
    · simp only [hr, ite_false]
      rcases htc.2 with h0 | h1
      · exact h0
      · exact absurd (htc.1.mp h1) hr
  have hc2_2 : ∀ u v, (c2 (ringPos n (u, v))).2 = if adj u v then 1 else 0 := fun u v => by
    dsimp only [c2]
    rw [run_liftMesh3DProd, hc1_adj u v]
  set c3 := ({ steps := 1, trans := fun _ _ (s : (Fin 6 → ℤ) × ℤ) _ =>
    (fun r => if r = 0 then s.2 else if r = 1 then s.1 2 else s.1 r, s.2) } :
    Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).run c2
  have hc3_0 : ∀ u v, (c3 (ringPos n (u, v))).1 0 = if adj u v then 1 else 0 := fun u v => by
    dsimp only [c3]
    rw [Mesh3D.run_eq_runSteps,
      show ({ steps := 1, trans := _ } : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).steps = 1 by rfl,
      Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply]
    simp [hc2_2 u v]
  have hc3_1 : ∀ u v, (c3 (ringPos n (u, v))).1 1 =
      if Relation.ReflTransGen (fun a b => adj a b = true) u v then 1 else 0 := fun u v => by
    dsimp only [c3]
    rw [Mesh3D.run_eq_runSteps,
      show ({ steps := 1, trans := _ } : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).steps = 1 by rfl,
      Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply]
    simp [hc2_1 u v]
  set c4 := (liftMesh3DProd ((algBForN n).toMesh3D ℤ)).run c3
  let Madj : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if adj a b = true then 1 else 0
  let Mrtc : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun a b => if Relation.ReflTransGen (fun x y => adj x y = true) a b then 1 else 0
  have hc4 : (c4 (ringPos n (i, j))).1 2 = (Madj * Mrtc) i j := by
    dsimp only [c4]
    rw [run_liftMesh3DProd]
    exact run_algBForN n ℤ Madj Mrtc (fun q => (c3 q).1)
      (fun a b => by simpa [Madj] using hc3_0 a b)
      (fun a b => by simpa [Mrtc] using hc3_1 a b) i j
  rw [Mesh3D.run_eq_runSteps,
    show ({ steps := 1, trans := _ } : Mesh3D (ringSide n) ((Fin 6 → ℤ) × ℤ)).steps = 1 by rfl,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply]
  simp only [ite_true, hc4]
  have hiff : (0 : ℤ) < (Madj * Mrtc) i j ↔ Relation.TransGen (fun u v => adj u v = true) i j := by
    rw [mul_indicator_pos_iff]
    constructor
    · rintro ⟨m, him, hmj⟩
      exact Relation.TransGen.head' him hmj
    · intro h
      cases h with
      | single hij => exact ⟨j, hij, Relation.ReflTransGen.refl⟩
      | @tail m _ him hmj =>
        obtain ⟨u, hiu, hum⟩ := Relation.TransGen.head'_iff.mp him
        exact ⟨u, hiu, Relation.ReflTransGen.tail hum hmj⟩
  by_cases ht : Relation.TransGen (fun u v => adj u v = true) i j
  · simp [hiff.mpr ht, ht]
  · simp [mt hiff.mp ht, ht]

private theorem steps_tcMesh3D_isTheta :
    (fun n : ℕ => ((tcMesh3D n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : (0 : ℝ) < (ringB : ℝ) := by exact_mod_cast ringB_pos
  let C : ℝ := (2 * ringStepConstK + 1 : ℝ) * (ringB : ℝ) ^ ((2 : ℝ) / 3)
  have hCpos : 0 < C := by
    dsimp only [C]
    have hK : 0 ≤ (ringStepConstK : ℝ) := Nat.cast_nonneg _
    have hBr : 0 < (ringB : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hBpos _
    positivity
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(2 * (C + 2)) / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hn1 : 1 ≤ n := by omega
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) :=
      mul_nonneg (by linarith) hlog_nn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
    have hstepsR : ((tcMesh3D n).steps : ℝ) =
        1 + (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1) := by
      rw [steps_tcMesh3D]; push_cast; ring
    rw [hstepsR]
    have ⟨_, hThi⟩ := steps_algBForN_bounds hn1
    have ⟨_, hkhi⟩ := algASquareRounds_bounds hn
    have hT1 : ((algBForN n).steps : ℝ) + 1 ≤ (C + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [C]; linarith
    have hmul : (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1) ≤
        ((2 / Real.log 2) * Real.log (n : ℝ)) * ((C + 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul hkhi hT1 (by positivity) (by positivity)
    have hdiv_ge : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    have h1le : (1 : ℝ) ≤ (2 / Real.log 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) := by
      have h1 : (1 : ℝ) * 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (n : ℝ) / Real.log 2) :=
        mul_le_mul hrpow_ge hdiv_ge (by norm_num) (by linarith)
      linarith [show (2 / Real.log 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) =
        2 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (n : ℝ) / Real.log 2)) by ring]
    linarith [show ((2 / Real.log 2) * Real.log (n : ℝ)) * ((C + 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) =
      (2 * (C + 1) / Real.log 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) by ring,
      show (2 * (C + 2)) / Real.log 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) =
        (2 * (C + 1) / Real.log 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) +
        (2 / Real.log 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) by ring]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5 * Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hn1 : 1 ≤ n := by omega
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nn
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hstepsR : ((tcMesh3D n).steps : ℝ) =
        1 + (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1) := by
      rw [steps_tcMesh3D]; push_cast; ring
    rw [hstepsR]
    have ⟨hTlo, _⟩ := steps_algBForN_bounds hn1
    have ⟨hklo, _⟩ := algASquareRounds_bounds hn
    have hmul : (Real.log (n : ℝ) / Real.log 2) * ((1 / 5 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1) :=
      mul_le_mul hklo (by linarith) (by positivity) (Nat.cast_nonneg _)
    have hle : (1 / (5 * Real.log 2)) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) ≤
        1 + (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1) := by
      linarith [show (Real.log (n : ℝ) / Real.log 2) * ((1 / 5 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) =
        (1 / (5 * Real.log 2)) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) by ring]
    have hcancel : (5 * Real.log 2) * (1 / (5 * Real.log 2)) = 1 := by field_simp
    calc (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)
        = (5 * Real.log 2) *
            ((1 / (5 * Real.log 2)) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ))) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (5 * Real.log 2) * (1 + (algASquareRounds n : ℝ) * (((algBForN n).steps : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)

private theorem steps_strictTcMesh3D_isTheta :
    (fun n : ℕ => ((strictTcMesh3D n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) := by
  have htc := steps_tcMesh3D_isTheta
  have hequiv : (fun n : ℕ => ((strictTcMesh3D n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => ((tcMesh3D n).steps : ℝ)) := by
    constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h1 : (strictTcMesh3D n).steps ≤ 4 * (tcMesh3D n).steps := by
        rw [steps_strictTcMesh3D, steps_tcMesh3D]
        have hk : 1 ≤ algASquareRounds n := le_max_left 1 _
        have hmul : (algBForN n).steps ≤ algASquareRounds n * (algBForN n).steps :=
          Nat.le_mul_of_pos_left _ hk
        nlinarith
      exact_mod_cast h1
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
      have h1 : (tcMesh3D n).steps ≤ (strictTcMesh3D n).steps := by
        rw [steps_strictTcMesh3D, steps_tcMesh3D]
        nlinarith
      exact_mod_cast h1
  exact hequiv.trans htc

/-- **Corollary 4 (`cor:transclosure`)**: Given the `0`/`1` adjacency matrix of an `n`-vertex
directed graph in a 3-D mesh of volume `L(n)^3 = Θ(n^2)`, both its reflexive-transitive closure
(`tcMesh3D`, certifying `Relation.ReflTransGen`) and its strict transitive closure
(`strictTcMesh3D`, certifying `Relation.TransGen`) are computed in `Θ(n^(2/3) log n)` steps. -/
theorem corollary_4_transitive_closure_3d :
    (∀ n, Function.Injective (ringPos n)) ∧
    (fun n : ℕ => ((ringSide n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) ∧
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (cfg : Coord3D (ringSide n) → Fin 6 → ℤ),
      (∀ i j, cfg (ringPos n (i, j)) 0 = if adj i j then 1 else 0) →
      ∀ i j,
        ((tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 1 ↔
          Relation.ReflTransGen (fun u v => adj u v = true) i j) ∧
        ((tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 0 ∨
          (tcMesh3D n).run cfg (ringPos n (i, j)) 2 = 1)) ∧
    (fun n : ℕ => ((tcMesh3D n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) ∧
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (cfg : Coord3D (ringSide n) → (Fin 6 → ℤ) × ℤ),
      (∀ i j, (cfg (ringPos n (i, j))).1 0 = if adj i j then 1 else 0) →
      ∀ i j,
        (((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 1 ↔
          Relation.TransGen (fun u v => adj u v = true) i j) ∧
        (((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 0 ∨
          ((strictTcMesh3D n).run cfg (ringPos n (i, j))).1 2 = 1)) ∧
    (fun n : ℕ => ((strictTcMesh3D n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) :=
  ⟨ringPos_injective, theorem_2_ring_matmul_3d.{0}.2.2.1, run_tcMesh3D, steps_tcMesh3D_isTheta,
   run_strictTcMesh3D, steps_strictTcMesh3D_isTheta⟩

end Papers.arxiv_2412_14441
