module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.HalfRelaxedLimit
public import Papers.arxiv_2403_00358.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Game Rules, Concentric Strategies, and Dynamic Programming Value Functions

Deterministic two-player zero-sum game definitions, concentric and reversed concentric
strategies (`dfn:const0`, Section 4.1, Appendix A), dynamic programming value functions
`u^ε(x, t)` (`\eqref{eq:DPP_ob}`), half-relaxed limits `barU` / `underU`, exterior plateau
preservation, and Paul/Carol invariant-family payoff bounds for `arXiv:2403.00358`.

## Main declarations

* `numRounds`, `playerStep`, `playerStep2`: horizon round count `⌈t / ε²⌉` and single-round
  displacement.
* `IsPaulConcentric`, `IsCarolConcentric`, `IsCarolRevConcentric`: concentric and reversed
  concentric strategy predicates (`dfn:const0`, Section 4.1, Appendix A).
* `gameValueRounds`, `gameValue`, `gameValue_dpp_nonneg`, `gameValue_dpp_neg`: inductive
  Bellman value functions and dynamic programming principle (`\eqref{eq:DPP_ob}`).
* `barU`, `underU`: upper and lower half-relaxed limits along `𝓝[>] (0 : ℝ)`.
* `le_gameValueRounds_of_paul_invariant`, `gameValueRounds_le_of_carol_invariant`: inductive
  payoff bounds along round-indexed invariant sets.

## Source correspondence

* `0_main.tex`:
  - Section 1 (`\label{subsec:gi}`, `\eqref{trajectory2}`), Section 2,
  - Section 4.1 (concentric strategy with drift), Appendix A (`\label{app_ginp}`, reversed
    concentric strategy).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Boolean Signs, Horizon Round Counts, and Single-Round Game Displacements -/

/-- Sign `±1` associated with a Boolean choice (`true ↦ 1`, `false ↦ -1`). -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

theorem signReal_def (b : Bool) : signReal b = if b then 1 else -1 := by rw [signReal]

@[simp]
theorem signReal_true : signReal true = 1 := by rw [signReal_def]; simp

@[simp]
theorem signReal_false : signReal false = -1 := by rw [signReal_def]; simp

@[simp]
theorem abs_signReal (b : Bool) : |signReal b| = 1 := by
  cases b <;> simp

@[simp]
theorem signReal_sq (b : Bool) : signReal b ^ 2 = 1 := by
  cases b <;> simp

theorem signReal_eq_one_or_neg_one (b : Bool) : signReal b = 1 ∨ signReal b = -1 := by
  cases b <;> simp

/-- Total number of rounds `N = ⌈t ε⁻²⌉`. Returns `0` for `t ≤ 0` or `ε = 0`. -/
def numRounds (t ε : ℝ) : ℕ := Nat.ceil (t / ε ^ 2)

theorem numRounds_def (t ε : ℝ) : numRounds t ε = Nat.ceil (t / ε ^ 2) := by rw [numRounds]

theorem numRounds_zero_of_nonpos {t ε : ℝ} (ht : t ≤ 0) : numRounds t ε = 0 := by
  rw [numRounds_def, Nat.ceil_eq_zero]
  exact div_nonpos_of_nonpos_of_nonneg ht (sq_nonneg ε)

theorem numRounds_pos_of_pos {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) : 0 < numRounds t ε := by
  rw [numRounds_def, Nat.lt_ceil, Nat.cast_zero]
  exact div_pos ht (sq_pos_of_pos hε)

theorem numRounds_eq_zero_iff {t ε : ℝ} (hε : 0 < ε) : numRounds t ε = 0 ↔ t ≤ 0 := by
  rw [numRounds_def, Nat.ceil_eq_zero, div_le_iff₀ (sq_pos_of_pos hε), zero_mul]

theorem numRounds_sub_sq {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    numRounds (t - ε ^ 2) ε + 1 = numRounds t ε := by
  rw [numRounds_def, numRounds_def]
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hdiv : (t - ε ^ 2) / ε ^ 2 = t / ε ^ 2 - 1 := by
    field_simp [hsq.ne']
  rw [hdiv]
  have hpos : 0 < t / ε ^ 2 := div_pos ht hsq
  have hceil_pos : 1 ≤ Nat.ceil (t / ε ^ 2) := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa))
  rcases le_total (t / ε ^ 2) 1 with hle | hgt
  · have hc1 : Nat.ceil (t / ε ^ 2) = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa)) hceil_pos
    have hc2 : Nat.ceil (t / ε ^ 2 - 1) = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    rw [hc1, hc2]
  · have hsub_nonneg : 0 ≤ t / ε ^ 2 - 1 := by linarith
    have h1 : (Nat.ceil (t / ε ^ 2 - 1) : ℝ) < t / ε ^ 2 := by
      linarith [Nat.ceil_lt_add_one hsub_nonneg]
    have h2 : t / ε ^ 2 - 1 ≤ (Nat.ceil (t / ε ^ 2 - 1) : ℝ) := Nat.le_ceil _
    refine Nat.le_antisymm ?_ ?_
    · refine Nat.add_le_of_le_sub hceil_pos (Nat.ceil_le.mpr ?_)
      have h3 : t / ε ^ 2 ≤ (Nat.ceil (t / ε ^ 2) : ℝ) := Nat.le_ceil _
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith
    · exact Nat.ceil_le.mpr (by rw [Nat.cast_add, Nat.cast_one]; linarith)

theorem le_numRounds_mul_sq {t ε : ℝ} (hε : 0 < ε) :
    t ≤ (numRounds t ε : ℝ) * ε ^ 2 := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [numRounds_def]
  exact (div_le_iff₀ hsq).mp (Nat.le_ceil _)

theorem numRounds_mul_sq_lt {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (numRounds t ε : ℝ) * ε ^ 2 < t + ε ^ 2 := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [numRounds_def]
  have h1 := Nat.ceil_lt_add_one (div_nonneg ht hsq.le)
  have h2 : (Nat.ceil (t / ε ^ 2) : ℝ) * ε ^ 2 < (t / ε ^ 2 + 1) * ε ^ 2 :=
    mul_lt_mul_of_pos_right h1 hsq
  have h3 : (t / ε ^ 2 + 1) * ε ^ 2 = t + ε ^ 2 := by field_simp [hsq.ne']
  linarith

/-- Single-round displacement
`√2 ε ∑ j, b_j v_j + ν ε² w` in `ℝ^d` (`\eqref{trajectory2}`, `\eqref{trajectory3}`). -/
def playerStep {d : ℕ} (ε ν : ℝ) (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (b : Fin (d - 1) → Bool) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt 2 * ε) • (∑ j : Fin (d - 1), signReal (b j) • v j) + (ν * ε ^ 2) • w

theorem playerStep_def {d : ℕ} (ε ν : ℝ) (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (b : Fin (d - 1) → Bool) :
    playerStep ε ν v w b =
      (Real.sqrt 2 * ε) • (∑ j : Fin (d - 1), signReal (b j) • v j) + (ν * ε ^ 2) • w := by
  rw [playerStep]

/-- Planar (`d = 2`) specialization `√2 ε b v + ν ε² w` of `playerStep`. -/
def playerStep2 (ε ν : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 2 * ε * signReal b) • v + (ν * ε ^ 2) • w

theorem playerStep2_def (ε ν : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    playerStep2 ε ν v w b = (Real.sqrt 2 * ε * signReal b) • v + (ν * ε ^ 2) • w := by
  rw [playerStep2]

theorem playerStep2_eq_playerStep (ε ν : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    playerStep2 ε ν v w b = playerStep ε ν (fun _ ↦ v) w (fun _ ↦ b) := by
  rw [playerStep2_def, playerStep_def]
  simp [smul_smul]

private lemma norm_sq_sum_sign_orthonormal {d : ℕ}
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) (b : Fin (d - 1) → Bool) :
    ‖∑ j : Fin (d - 1), signReal (b j) • v j‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc ∑ j : Fin (d - 1), ⟪signReal (b j) • v j, ∑ k : Fin (d - 1), signReal (b k) • v k⟫
      = ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
          (signReal (b j) * signReal (b k)) * ⟪v j, v k⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_left, inner_smul_right]
          simp only [starRingEnd_apply, star_trivial]
          ring
    _ = ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
          (signReal (b j) * signReal (b k)) * (if j = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [orthonormal_iff_ite.mp hv j k]
    _ = ∑ j : Fin (d - 1), signReal (b j) * signReal (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Finset.sum_ite_eq]
    _ = ∑ _j : Fin (d - 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have := signReal_sq (b j); linarith
    _ = ((d - 1 : ℕ) : ℝ) := by simp

theorem norm_playerStep_le {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ν : ℝ)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (b : Fin (d - 1) → Bool) :
    ‖playerStep ε ν v w b‖ ≤ Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2 := by
  rw [playerStep_def]
  have hsum_sq := norm_sq_sum_sign_orthonormal hv b
  have hsum_norm : ‖∑ j : Fin (d - 1), signReal (b j) • v j‖ =
      Real.sqrt ((d - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  have hterm1 : ‖(Real.sqrt 2 * ε) • (∑ j : Fin (d - 1), signReal (b j) • v j)‖ =
      Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε := by
    rw [norm_smul, hsum_norm, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε),
      Real.sqrt_mul (by norm_num)]
    ring
  have hterm2 : ‖(ν * ε ^ 2) • w‖ = |ν| * ε ^ 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  calc ‖(Real.sqrt 2 * ε) • (∑ j : Fin (d - 1), signReal (b j) • v j) + (ν * ε ^ 2) • w‖
      ≤ ‖(Real.sqrt 2 * ε) • (∑ j : Fin (d - 1), signReal (b j) • v j)‖ + ‖(ν * ε ^ 2) • w‖ :=
        norm_add_le _ _
    _ = Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2 := by rw [hterm1, hterm2]

/-! ### Concentric and Reversed Concentric Strategies (`dfn:const0`, Section 4.1, Appendix A) -/

/-- Paul's `z`-concentric strategy at position `x` (`dfn:const0` part 1 for `ν = 0`,
Section 4.1 for `ν > 0`): `v` is orthonormal, `‖w‖ = 1`, `∀ j, ⟪v j, w⟫ = 0`, and when `x ≠ z`,
`w = (z - x) / ‖z - x‖` (which forces `⟪v j, x - z⟫ = 0`). -/
def IsPaulConcentric {d : ℕ} (x z : EuclideanSpace ℝ (Fin d))
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ (∀ j, ⟪v j, w⟫ = 0) ∧
    (x ≠ z → w = ‖z - x‖⁻¹ • (z - x))

theorem isPaulConcentric_def {d : ℕ} (x z : EuclideanSpace ℝ (Fin d))
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    IsPaulConcentric x z v w =
      (Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ (∀ j, ⟪v j, w⟫ = 0) ∧
        (x ≠ z → w = ‖z - x‖⁻¹ • (z - x))) := by
  rw [IsPaulConcentric]

theorem IsPaulConcentric.inner_sub_eq_zero {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (h : IsPaulConcentric x z v w) (j : Fin (d - 1)) : ⟪v j, x - z⟫ = 0 := by
  by_cases hxz : x = z
  · subst hxz; simp
  · have hw := h.2.2.2 hxz
    have hzx : x - z = -(‖z - x‖ • w) := by
      have hne : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxz))
      rw [hw, smul_smul, mul_inv_cancel₀ hne, one_smul, neg_sub]
    rw [hzx, inner_neg_right, inner_smul_right, h.2.2.1 j, mul_zero, neg_zero]

theorem exists_isPaulConcentric {d : ℕ} (hd : 1 ≤ d) (x z : EuclideanSpace ℝ (Fin d)) :
    ∃ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
      IsPaulConcentric x z v w := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let w : EuclideanSpace ℝ (Fin d) := if x = z then e₀ else ‖z - x‖⁻¹ • (z - x)
  have hw : ‖w‖ = 1 := by
    by_cases hxz : x = z
    · simp [w, hxz, he₀]
    · have hne : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxz))
      simp [w, hxz, norm_smul, norm_inv, hne]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ w)ᗮ
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw; norm_num at hw
  have hfin : d - 1 ≤ Module.finrank ℝ K := by
    have hsum : Module.finrank ℝ (ℝ ∙ w) + Module.finrank ℝ K =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
      finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw0
    omega
  let B := stdOrthonormalBasis ℝ K
  let v : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (B (Fin.castLE hfin j) : _)
  refine ⟨v, w, ?_, hw, ?_, fun hxz ↦ by simp [w, hxz]⟩
  · have hsub : Orthonormal ℝ (fun j : Fin (d - 1) ↦ B (Fin.castLE hfin j)) :=
      B.orthonormal.comp _ (Fin.castLE_injective hfin)
    rw [orthonormal_iff_ite] at hsub ⊢
    intro i j
    simpa [v] using hsub i j
  · intro j
    have hj : v j ∈ (ℝ ∙ w)ᗮ := (B _).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hj
    exact hj

/-- Carol's `z`-concentric strategy against Paul's choice `(v, w)` at `x`
(`dfn:const0` part 2 for `ν = 0`, Section 4.1 for `ν > 0`). -/
def IsCarolConcentric {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (b : Fin (d - 1) → Bool) : Prop :=
  ∀ j, 0 ≤ ⟪signReal (b j) • v j, x + (ν * ε ^ 2) • w - z⟫

theorem isCarolConcentric_def {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (b : Fin (d - 1) → Bool) :
    IsCarolConcentric x z ν ε v w b =
      ∀ j, 0 ≤ ⟪signReal (b j) • v j, x + (ν * ε ^ 2) • w - z⟫ := by
  rw [IsCarolConcentric]

/-- Carol's reversed `z`-concentric strategy against `(v, w)` at `x` (Appendix A). -/
def IsCarolRevConcentric {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (b : Fin (d - 1) → Bool) : Prop :=
  ∀ j, ⟪signReal (b j) • v j, x + (ν * ε ^ 2) • w - z⟫ ≤ 0

theorem isCarolRevConcentric_def {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (b : Fin (d - 1) → Bool) :
    IsCarolRevConcentric x z ν ε v w b =
      ∀ j, ⟪signReal (b j) • v j, x + (ν * ε ^ 2) • w - z⟫ ≤ 0 := by
  rw [IsCarolRevConcentric]

theorem exists_isCarolConcentric {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ b : Fin (d - 1) → Bool, IsCarolConcentric x z ν ε v w b := by
  classical
  refine ⟨fun j ↦ decide (0 ≤ ⟪v j, x + (ν * ε ^ 2) • w - z⟫), fun j ↦ ?_⟩
  rw [inner_smul_left, starRingEnd_apply, star_trivial]
  by_cases h : 0 ≤ ⟪v j, x + (ν * ε ^ 2) • w - z⟫
  · simp [h]
  · simp only [decide_eq_false h, signReal_false, neg_mul, one_mul, Left.nonneg_neg_iff]
    exact (not_le.mp h).le

theorem exists_isCarolRevConcentric {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) (ν ε : ℝ)
    (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ b : Fin (d - 1) → Bool, IsCarolRevConcentric x z ν ε v w b := by
  classical
  refine ⟨fun j ↦ decide (⟪v j, x + (ν * ε ^ 2) • w - z⟫ ≤ 0), fun j ↦ ?_⟩
  rw [inner_smul_left, starRingEnd_apply, star_trivial]
  by_cases h : ⟪v j, x + (ν * ε ^ 2) • w - z⟫ ≤ 0
  · simp [h]
  · simp only [decide_eq_false h, signReal_false, neg_mul, one_mul, Left.neg_nonpos_iff]
    exact (not_le.mp h).le

/-- Exact one-step distance formula when Paul plays a `z`-concentric strategy
(`\eqref{seq:12}`, `\eqref{seq:2}`). -/
theorem norm_sq_paulConcentric_step {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {ε ν : ℝ} {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hp : IsPaulConcentric x z v w) (b : Fin (d - 1) → Bool) :
    ‖x + playerStep ε ν v w b - z‖ ^ 2 =
      (‖x - z‖ - ν * ε ^ 2) ^ 2 + 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
  set S : EuclideanSpace ℝ (Fin d) := ∑ j : Fin (d - 1), signReal (b j) • v j
  have hS_sq : ‖S‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := norm_sq_sum_sign_orthonormal hp.1 b
  have hS_ortho_w : ⟪S, w⟫ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hp.2.2.1 j, mul_zero]
  have hS_ortho_xz : ⟪S, x - z⟫ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hp.inner_sub_eq_zero j, mul_zero]
  have hsplit : x + playerStep ε ν v w b - z =
      (Real.sqrt 2 * ε) • S + ((x - z) + (ν * ε ^ 2) • w) := by
    rw [playerStep_def]; abel
  have hcross : ⟪(Real.sqrt 2 * ε) • S, (x - z) + (ν * ε ^ 2) • w⟫ = 0 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_add_right,
      inner_smul_right, hS_ortho_xz, hS_ortho_w, mul_zero, add_zero, mul_zero]
  have hrad : ‖(x - z) + (ν * ε ^ 2) • w‖ ^ 2 = (‖x - z‖ - ν * ε ^ 2) ^ 2 := by
    by_cases hxz : x = z
    · subst hxz
      simp [norm_smul, hp.2.1, Real.norm_eq_abs, mul_pow, sq_abs]
    · have hw := hp.2.2.2 hxz
      have hne : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxz))
      have hzx : x - z = -(‖x - z‖ • w) := by
        rw [hw, norm_sub_rev, smul_smul, mul_inv_cancel₀ hne, one_smul, neg_sub]
      have heq : (x - z) + (ν * ε ^ 2) • w = (ν * ε ^ 2 - ‖x - z‖) • w := by
        conv_lhs => rw [hzx]
        rw [sub_smul, neg_add_eq_sub]
      rw [heq, norm_smul, hp.2.1, mul_one, Real.norm_eq_abs, sq_abs]
      ring
  have hS_norm_sq : ‖(Real.sqrt 2 * ε) • S‖ ^ 2 = 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hS_sq]
    ring
  rw [hsplit, norm_add_sq_real, hcross, hS_norm_sq, hrad]
  ring

/-- One-step lower bound when Carol plays a `z`-concentric strategy (`0 ≤ ν` or general `ν`). -/
theorem norm_sq_carolConcentric_step {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {ε ν : ℝ} (hε : 0 ≤ ε) {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) {b : Fin (d - 1) → Bool}
    (hc : IsCarolConcentric x z ν ε v w b) :
    (‖x - z‖ - |ν| * ε ^ 2) ^ 2 + 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 ≤
      ‖x + playerStep ε ν v w b - z‖ ^ 2 := by
  set y := x + (ν * ε ^ 2) • w - z
  set S : EuclideanSpace ℝ (Fin d) := ∑ j : Fin (d - 1), signReal (b j) • v j
  have hS_sq : ‖S‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := norm_sq_sum_sign_orthonormal hv b
  have hsplit : x + playerStep ε ν v w b - z = y + (Real.sqrt 2 * ε) • S := by
    rw [playerStep_def]; dsimp only [y]; abel
  have hcross : 0 ≤ ⟪y, (Real.sqrt 2 * ε) • S⟫ := by
    rw [inner_smul_right, real_inner_comm]
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε) ?_
    rw [sum_inner]
    exact Finset.sum_nonneg fun j _ ↦ hc j
  have hy_lb : (‖x - z‖ - |ν| * ε ^ 2) ^ 2 ≤ ‖y‖ ^ 2 := by
    have hnw : ‖-((ν * ε ^ 2) • w)‖ = |ν| * ε ^ 2 := by
      rw [norm_neg, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have htri := abs_norm_sub_norm_le (x - z) (-((ν * ε ^ 2) • w))
    have hy_eq : (x - z) - (-((ν * ε ^ 2) • w)) = y := by dsimp only [y]; abel
    rw [hnw, hy_eq] at htri
    have hsq : |‖x - z‖ - |ν| * ε ^ 2| ^ 2 ≤ ‖y‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg y)] using htri)
    rwa [sq_abs] at hsq
  have hS_norm_sq : ‖(Real.sqrt 2 * ε) • S‖ ^ 2 = 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hS_sq]
    ring
  rw [hsplit, norm_add_sq_real, hS_norm_sq]
  linarith

/-- One-step upper bound when Carol plays a reversed `z`-concentric strategy (`\eqref{seq:3}`). -/
theorem norm_sq_carolRevConcentric_step {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {ε ν : ℝ} (hε : 0 ≤ ε) {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) {b : Fin (d - 1) → Bool}
    (hc : IsCarolRevConcentric x z ν ε v w b) :
    ‖x + playerStep ε ν v w b - z‖ ^ 2 ≤
      (‖x - z‖ + |ν| * ε ^ 2) ^ 2 + 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
  set y := x + (ν * ε ^ 2) • w - z
  set S : EuclideanSpace ℝ (Fin d) := ∑ j : Fin (d - 1), signReal (b j) • v j
  have hS_sq : ‖S‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := norm_sq_sum_sign_orthonormal hv b
  have hsplit : x + playerStep ε ν v w b - z = y + (Real.sqrt 2 * ε) • S := by
    rw [playerStep_def]; dsimp only [y]; abel
  have hcross : ⟪y, (Real.sqrt 2 * ε) • S⟫ ≤ 0 := by
    rw [inner_smul_right, real_inner_comm]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.sqrt_nonneg 2) hε) ?_
    rw [sum_inner]
    exact Finset.sum_nonpos fun j _ ↦ hc j
  have hy_ub : ‖y‖ ≤ ‖x - z‖ + |ν| * ε ^ 2 := by
    have hy_eq : y = (x - z) + (ν * ε ^ 2) • w := by dsimp only [y]; abel
    have hnw : ‖(ν * ε ^ 2) • w‖ = |ν| * ε ^ 2 := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    rw [hy_eq, ← hnw]
    exact norm_add_le _ _
  have hy_sq : ‖y‖ ^ 2 ≤ (‖x - z‖ + |ν| * ε ^ 2) ^ 2 := by
    nlinarith [norm_nonneg y, norm_nonneg (x - z), abs_nonneg ν, sq_nonneg ε]
  have hS_norm_sq : ‖(Real.sqrt 2 * ε) • S‖ ^ 2 = 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hS_sq]
    ring
  rw [hsplit, norm_add_sq_real, hS_norm_sq]
  linarith

/-! ### Dynamic Programming Principle and Value Functions (`\eqref{eq:DPP_ob}`) -/

/-- Valid `(v, w)` move pairs for Paul when `ν ≥ 0`: `d - 1` orthonormal vectors `v` and unit
drift direction `w`. -/
abbrev PaulDriftMove (d : ℕ) :=
  {p : (Fin (d - 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) //
    Orthonormal ℝ p.1 ∧ ‖p.2‖ = 1}

/-- Valid orthonormal `(d - 1)`-frame choices `v` for Paul. -/
abbrev PaulOrthoFrame (d : ℕ) :=
  {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d) // Orthonormal ℝ v}

/-- Unit drift direction `w ∈ S^{d-1}`. -/
abbrev UnitDir (d : ℕ) :=
  {w : EuclideanSpace ℝ (Fin d) // ‖w‖ = 1}

/-- One-round dynamic programming operator `\eqref{eq:DPP_ob}` (with `ν ≥ 0` and Appendix A
Remark 2 `ν < 0` conventions). -/
def bellmanStep {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ ν then
    max (ψMinus x) (min (ψPlus x)
      (⨆ p : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        u (x + playerStep ε ν p.1.1 p.1.2 b) + ε ^ 2 * f x))
  else
    max (ψMinus x) (min (ψPlus x)
      (⨆ v : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        u (x + playerStep ε ν v.1 wb.1.1 wb.2) + ε ^ 2 * f x))

theorem bellmanStep_def {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bellmanStep ν ψMinus ψPlus f ε u x =
      if 0 ≤ ν then
        max (ψMinus x) (min (ψPlus x)
          (⨆ p : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
            u (x + playerStep ε ν p.1.1 p.1.2 b) + ε ^ 2 * f x))
      else
        max (ψMinus x) (min (ψPlus x)
          (⨆ v : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
            u (x + playerStep ε ν v.1 wb.1.1 wb.2) + ε ^ 2 * f x)) := by
  rw [bellmanStep]

/-- Inductive game value function after `n` rounds (`N = ⌈t / ε²⌉`). -/
def gameValueRounds {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, x => u0 x
  | n + 1, x => bellmanStep ν ψMinus ψPlus f ε
      (gameValueRounds ν ψMinus ψPlus u0 f ε n) x

@[simp]
theorem gameValueRounds_zero {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gameValueRounds ν ψMinus ψPlus u0 f ε 0 x = u0 x := by
  rw [gameValueRounds]

theorem gameValueRounds_succ {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gameValueRounds ν ψMinus ψPlus u0 f ε (n + 1) x =
      bellmanStep ν ψMinus ψPlus f ε (gameValueRounds ν ψMinus ψPlus u0 f ε n) x := by
  rw [gameValueRounds]

/-- Game value function `u^ε(x, t)` (`\eqref{eq:DPP_ob}`, Appendix A). -/
def gameValue {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t ε : ℝ) : ℝ :=
  gameValueRounds ν ψMinus ψPlus u0 f ε (numRounds t ε) x

theorem gameValue_def {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t ε : ℝ) :
    gameValue ν ψMinus ψPlus u0 f x t ε =
      gameValueRounds ν ψMinus ψPlus u0 f ε (numRounds t ε) x := by
  rw [gameValue]

theorem gameValue_nonpos_time {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≤ 0) (ε : ℝ) :
    gameValue ν ψMinus ψPlus u0 f x t ε = u0 x := by
  rw [gameValue_def, numRounds_zero_of_nonpos ht, gameValueRounds_zero]

theorem gameValue_dpp_nonneg {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    gameValue ν ψMinus ψPlus u0 f x t ε =
      max (ψMinus x) (min (ψPlus x)
        (⨆ p : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
          gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν p.1.1 p.1.2 b) (t - ε ^ 2) ε +
            ε ^ 2 * f x)) := by
  rw [gameValue_def, ← numRounds_sub_sq ht hε, gameValueRounds_succ, bellmanStep_def,
    ite_eq_left_iff.mpr (fun h ↦ (h hν).elim)]
  simp only [gameValue_def]

theorem gameValue_dpp_neg {d : ℕ} {ν : ℝ} (hν : ν < 0)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    gameValue ν ψMinus ψPlus u0 f x t ε =
      max (ψMinus x) (min (ψPlus x)
        (⨆ v : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
          gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν v.1 wb.1.1 wb.2) (t - ε ^ 2) ε +
            ε ^ 2 * f x)) := by
  rw [gameValue_def, ← numRounds_sub_sq ht hε, gameValueRounds_succ, bellmanStep_def,
    ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hν h).elim)]
  simp only [gameValue_def]

/-! ### Boundedness on Closed Balls, Obstacle Bounds, and Monotonicity -/

lemma nonempty_paulDriftMove {d : ℕ} (hd : 1 ≤ d) : Nonempty (PaulDriftMove d) := by
  obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric hd 0 0
  exact ⟨⟨(v, w), hvw.1, hvw.2.1⟩⟩

lemma nonempty_paulOrthoFrame {d : ℕ} (hd : 1 ≤ d) : Nonempty (PaulOrthoFrame d) := by
  obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric hd 0 0
  exact ⟨⟨v, hvw.1⟩⟩

lemma nonempty_unitDir {d : ℕ} (hd : 1 ≤ d) : Nonempty (UnitDir d) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩⟩

theorem gameValueRounds_abs_bound {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |u0 y| ≤ M)
    (hf_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |f y| ≤ M)
    (n : ℕ) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |gameValueRounds ν ψMinus ψPlus u0 f ε n y| ≤ M := by
  have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
  have : Nonempty (PaulOrthoFrame d) := nonempty_paulOrthoFrame hd
  have : Nonempty (UnitDir d) := nonempty_unitDir hd
  let stepBd : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2
  induction n with
  | zero =>
    intro R
    simpa [gameValueRounds_zero] using hu_loc R
  | succ n ih =>
    intro R
    obtain ⟨M_n, hM_n⟩ := ih (R + stepBd)
    obtain ⟨M_ψ, hM_ψ⟩ := hψ_loc R
    obtain ⟨M_f, hM_f⟩ := hf_loc R
    let M : ℝ := max (max M_ψ 0) (M_n + ε ^ 2 * M_f)
    have hM_nonneg : 0 ≤ M := (le_max_right M_ψ 0).trans (le_max_left _ _)
    refine ⟨M, fun y hy ↦ ?_⟩
    have hball_step : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
        {w : EuclideanSpace ℝ (Fin d)}, Orthonormal ℝ v → ‖w‖ = 1 →
        ∀ (b : Fin (d - 1) → Bool),
        y + playerStep ε ν v w b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + stepBd) :=
      fun {v w} hv hw b ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
        exact (norm_add_le _ _).trans (add_le_add hy (norm_playerStep_le hε ν hv hw b))
    have hval_bd : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
        {w : EuclideanSpace ℝ (Fin d)}, Orthonormal ℝ v → ‖w‖ = 1 →
        ∀ (b : Fin (d - 1) → Bool),
        |gameValueRounds ν ψMinus ψPlus u0 f ε n (y + playerStep ε ν v w b) + ε ^ 2 * f y| ≤
          M_n + ε ^ 2 * M_f := fun {v w} hv hw b ↦ by
      have h1 := hM_n _ (hball_step hv hw b)
      have h2 := hM_f y hy
      calc |gameValueRounds ν ψMinus ψPlus u0 f ε n (y + playerStep ε ν v w b) + ε ^ 2 * f y|
          ≤ |gameValueRounds ν ψMinus ψPlus u0 f ε n (y + playerStep ε ν v w b)| +
              |ε ^ 2 * f y| := abs_add_le _ _
        _ ≤ M_n + ε ^ 2 * M_f := by
            gcongr
            rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
            exact mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    have hψm : |ψMinus y| ≤ M := (hM_ψ y hy).1.trans ((le_max_left _ 0).trans (le_max_left _ _))
    have hψp : |ψPlus y| ≤ M := (hM_ψ y hy).2.trans ((le_max_left _ 0).trans (le_max_left _ _))
    have hMnf : M_n + ε ^ 2 * M_f ≤ M := le_max_right _ _
    rw [gameValueRounds_succ, bellmanStep_def]
    split_ifs with hν
    · set Q := ⨆ p : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        gameValueRounds ν ψMinus ψPlus u0 f ε n (y + playerStep ε ν p.1.1 p.1.2 b) + ε ^ 2 * f y
      have hQ_ub : Q ≤ M_n + ε ^ 2 * M_f := by
        refine ciSup_le fun p ↦ ?_
        exact ciInf_le_of_le (Finite.bddBelow_range _) (fun _ ↦ true)
          ((le_abs_self _).trans (hval_bd p.2.1 p.2.2 _))
      have hQ_lb : -(M_n + ε ^ 2 * M_f) ≤ Q := by
        obtain ⟨p₀⟩ := ‹Nonempty (PaulDriftMove d)›
        refine le_ciSup_of_le ?_ p₀ (le_ciInf fun b ↦ ?_)
        · refine ⟨M_n + ε ^ 2 * M_f, ?_⟩
          rintro r ⟨p, rfl⟩
          exact ciInf_le_of_le (Finite.bddBelow_range _) (fun _ ↦ true)
            ((le_abs_self _).trans (hval_bd p.2.1 p.2.2 _))
        · linarith [(abs_le.mp (hval_bd p₀.2.1 p₀.2.2 b)).1]
      have hQ_abs : |Q| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
      exact abs_le.mpr ⟨le_max_of_le_left (abs_le.mp hψm).1,
        max_le (abs_le.mp hψm).2 (min_le_of_left_le (abs_le.mp hψp).2)⟩
    · set Q := ⨆ v : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        gameValueRounds ν ψMinus ψPlus u0 f ε n (y + playerStep ε ν v.1 wb.1.1 wb.2) +
          ε ^ 2 * f y
      have hQ_ub : Q ≤ M_n + ε ^ 2 * M_f := by
        refine ciSup_le fun v ↦ ?_
        obtain ⟨w₀⟩ := ‹Nonempty (UnitDir d)›
        refine ciInf_le_of_le ?_ (w₀, fun _ ↦ true)
          ((le_abs_self _).trans (hval_bd v.2 w₀.2 _))
        refine ⟨-(M_n + ε ^ 2 * M_f), ?_⟩
        rintro r ⟨wb, rfl⟩
        linarith [(abs_le.mp (hval_bd v.2 wb.1.2 wb.2)).1]
      have hQ_lb : -(M_n + ε ^ 2 * M_f) ≤ Q := by
        obtain ⟨v₀⟩ := ‹Nonempty (PaulOrthoFrame d)›
        refine le_ciSup_of_le ?_ v₀ (le_ciInf fun wb ↦ ?_)
        · refine ⟨M_n + ε ^ 2 * M_f, ?_⟩
          rintro r ⟨v, rfl⟩
          obtain ⟨w₀⟩ := ‹Nonempty (UnitDir d)›
          refine ciInf_le_of_le ?_ (w₀, fun _ ↦ true)
            ((le_abs_self _).trans (hval_bd v.2 w₀.2 _))
          refine ⟨-(M_n + ε ^ 2 * M_f), ?_⟩
          rintro r ⟨wb, rfl⟩
          linarith [(abs_le.mp (hval_bd v.2 wb.1.2 wb.2)).1]
        · linarith [(abs_le.mp (hval_bd v₀.2 wb.1.2 wb.2)).1]
      have hQ_abs : |Q| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
      exact abs_le.mpr ⟨le_max_of_le_left (abs_le.mp hψm).1,
        max_le (abs_le.mp hψm).2 (min_le_of_left_le (abs_le.mp hψp).2)⟩

theorem psiMinus_le_gameValueRounds_succ {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ψMinus x ≤ gameValueRounds ν ψMinus ψPlus u0 f ε (n + 1) x := by
  rw [gameValueRounds_succ, bellmanStep_def]
  split_ifs <;> exact le_max_left _ _

theorem gameValueRounds_succ_le_psiPlus {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ∀ x, ψMinus x ≤ ψPlus x)
    (u0 f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gameValueRounds ν ψMinus ψPlus u0 f ε (n + 1) x ≤ ψPlus x := by
  rw [gameValueRounds_succ, bellmanStep_def]
  split_ifs <;> exact max_le (hψ x) (min_le_left _ _)

theorem psiMinus_le_gameValue_of_pos {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ψMinus x ≤ gameValue ν ψMinus ψPlus u0 f x t ε := by
  rw [gameValue_def, ← numRounds_sub_sq ht hε]
  exact psiMinus_le_gameValueRounds_succ ν ψMinus ψPlus u0 f ε _ x

theorem gameValue_le_psiPlus_of_pos {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ∀ x, ψMinus x ≤ ψPlus x)
    (u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    gameValue ν ψMinus ψPlus u0 f x t ε ≤ ψPlus x := by
  rw [gameValue_def, ← numRounds_sub_sq ht hε]
  exact gameValueRounds_succ_le_psiPlus ν hψ u0 f ε _ x

theorem gameValue_eq_plateau_outside_ball {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    (ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ) {a R : ℝ}
    (hu0 : ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → u0 y = a)
    (hψm : ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → ψMinus y ≤ a)
    (hψp : ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → a ≤ ψPlus y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      R + (n : ℝ) * (Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2) ≤ ‖x‖ →
      gameValueRounds ν ψMinus ψPlus u0 0 ε n x = a := by
  have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
  have : Nonempty (PaulOrthoFrame d) := nonempty_paulOrthoFrame hd
  have : Nonempty (UnitDir d) := nonempty_unitDir hd
  let stepBd : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2
  have hstep_nonneg : 0 ≤ stepBd := by positivity
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [gameValueRounds_zero]
    refine hu0 x ?_
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    exact hx
  | succ n ih =>
    intro x hx
    have hx_out : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * stepBd := mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      dsimp only [stepBd] at this
      linarith
    have hstep_val : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
        {w : EuclideanSpace ℝ (Fin d)}, Orthonormal ℝ v → ‖w‖ = 1 →
        ∀ (b : Fin (d - 1) → Bool),
        gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν v w b) = a := by
      intro v w hv hw b
      refine ih (x + playerStep ε ν v w b) ?_
      have htri := norm_add_le (x + playerStep ε ν v w b) (-playerStep ε ν v w b)
      rw [add_neg_cancel_right, norm_neg] at htri
      have hbd := norm_playerStep_le hε ν hv hw b
      rw [Nat.cast_succ, add_mul, one_mul] at hx
      change ‖playerStep ε ν v w b‖ ≤ stepBd at hbd
      linarith
    rw [gameValueRounds_succ, bellmanStep_def]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    split_ifs with hν
    · have hconst : ∀ p : PaulDriftMove d,
          (⨅ b : Fin (d - 1) → Bool,
            gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν p.1.1 p.1.2 b)) = a :=
        fun p ↦ by
          have hfn : (fun b : Fin (d - 1) → Bool ↦
              gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν p.1.1 p.1.2 b)) =
              fun _ ↦ a := funext fun b ↦ hstep_val p.2.1 p.2.2 b
          rw [hfn, ciInf_const]
      have hsup : (⨆ p : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
          gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν p.1.1 p.1.2 b)) = a := by
        simp_rw [hconst]; exact ciSup_const
      rw [hsup, min_eq_right (hψp x hx_out), max_eq_right (hψm x hx_out)]
    · have hconst : ∀ v : PaulOrthoFrame d,
          (⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
            gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν v.1 wb.1.1 wb.2)) = a :=
        fun v ↦ by
          have hfn : (fun wb : UnitDir d × (Fin (d - 1) → Bool) ↦
              gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν v.1 wb.1.1 wb.2)) =
              fun _ ↦ a := funext fun wb ↦ hstep_val v.2 wb.1.2 wb.2
          rw [hfn, ciInf_const]
      have hsup : (⨆ v : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
          gameValueRounds ν ψMinus ψPlus u0 0 ε n (x + playerStep ε ν v.1 wb.1.1 wb.2)) = a := by
        simp_rw [hconst]; exact ciSup_const
      rw [hsup, min_eq_right (hψp x hx_out), max_eq_right (hψm x hx_out)]

/-- Barles–Perthame upper half-relaxed semilimit `ū` of `u^ε` along `ε → 0⁺`. -/
def barU {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  upperHalfRelaxedLimit (𝓝[>] (0 : ℝ))
    (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) (x, t)

/-- Barles–Perthame lower half-relaxed semilimit `u̲` of `u^ε` along `ε → 0⁺`. -/
def underU {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
    (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) (x, t)

theorem barU_def {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    barU ν ψMinus ψPlus u0 f x t =
      upperHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) (x, t) := by
  rw [barU]

theorem underU_def {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    underU ν ψMinus ψPlus u0 f x t =
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) (x, t) := by
  rw [underU]

theorem gameValue_locallyBoundedAlong {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_c : Continuous ψMinus) (hψp_c : Continuous ψPlus) (hu0_c : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) Set.univ
      (fun ε (q : EuclideanSpace ℝ (Fin d) × ℝ) ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) := by
  intro ⟨x₀, t₀⟩ _
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    hu0_c.continuousOn
  obtain ⟨Mψm, hMψm⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    hψm_c.continuousOn
  obtain ⟨Mψp, hMψp⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    hψp_c.continuousOn
  refine ⟨Metric.ball x₀ 1 ×ˢ Metric.ball t₀ 1,
    (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds x₀ one_pos)
        (Metric.ball_mem_nhds t₀ one_pos)),
    Set.Ioo 0 1, Ioo_mem_nhdsGT one_pos, max (max M₀ 0) (max Mψm Mψp), ?_⟩
  rintro ε ⟨hε0, hε1⟩ ⟨y, s⟩ ⟨hy, _⟩
  dsimp only
  by_cases hs : s ≤ 0
  · rw [gameValue_nonpos_time ν ψMinus ψPlus u0 f y hs ε]
    have hyc : y ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hy
    have hm0 : |u0 y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ y hyc
    exact hm0.trans ((le_max_left M₀ 0).trans (le_max_left _ _))
  · push Not at hs
    have h1 := psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 f y hs hε0
    have h2 := gameValue_le_psiPlus_of_pos ν hψ u0 f y hs hε0
    have hyc : y ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hy
    have hm : |ψMinus y| ≤ Mψm := by simpa [Real.norm_eq_abs] using hMψm y hyc
    have hp : |ψPlus y| ≤ Mψp := by simpa [Real.norm_eq_abs] using hMψp y hyc
    have hlo : -max (max M₀ 0) (max Mψm Mψp) ≤ ψMinus y := by
      linarith [(abs_le.mp hm).1, le_max_left Mψm Mψp, le_max_right (max M₀ 0) (max Mψm Mψp)]
    have hhi : ψPlus y ≤ max (max M₀ 0) (max Mψm Mψp) := by
      linarith [(abs_le.mp hp).2, le_max_right Mψm Mψp, le_max_right (max M₀ 0) (max Mψm Mψp)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Round-Indexed Strategy Invariants for Payoff Bounds -/

/-- If `S : ℕ → Set ℝ^d` satisfies Paul's survival/quit invariant (`c ≤ ψMinus x` or
`c ≤ ψPlus x` and some valid `(v, w)` keeps all Carol replies in `S k`, plus `c ≤ u0 x` on
`S 0`), then `c ≤ gameValueRounds` on `S k` (for `ν ≥ 0`). -/
theorem le_gameValueRounds_of_paul_invariant {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (hd : 1 ≤ d) {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |u0 y| ≤ M)
    {ε c : ℝ} (hε : 0 ≤ ε)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hS0 : ∀ x ∈ S 0, c ≤ u0 x)
    (hS_step : ∀ k : ℕ, ∀ x ∈ S (k + 1), c ≤ ψMinus x ∨
      (c ≤ ψPlus x ∧ ∃ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
        (w : EuclideanSpace ℝ (Fin d)), Orthonormal ℝ v ∧ ‖w‖ = 1 ∧
        ∀ b : Fin (d - 1) → Bool, x + playerStep ε ν v w b ∈ S k)) :
    ∀ k : ℕ, ∀ x ∈ S k, c ≤ gameValueRounds ν ψMinus ψPlus u0 0 ε k x := by
  have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [gameValueRounds_zero]
    exact hS0 x hx
  | succ k ih =>
    intro x hx
    rw [gameValueRounds_succ, bellmanStep_def, ite_eq_left_iff.mpr (fun h ↦ (h hν).elim)]
    rcases hS_step k x hx with hquit | ⟨hplus, v, w, hv, hw, hstay⟩
    · exact hquit.trans (le_max_left _ _)
    · refine le_trans (le_min hplus ?_) (le_max_right _ _)
      have hBdd : BddAbove (Set.range fun p : PaulDriftMove d ↦ ⨅ b : Fin (d - 1) → Bool,
          gameValueRounds ν ψMinus ψPlus u0 0 ε k (x + playerStep ε ν p.1.1 p.1.2 b) +
            ε ^ 2 * 0) := by
        obtain ⟨M, hM⟩ := gameValueRounds_abs_bound hd ν ψMinus ψPlus u0 0 hε hψ_loc hu_loc
          (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) k
          (‖x‖ + (Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2))
        refine ⟨M, ?_⟩
        rintro r ⟨p, rfl⟩
        refine ciInf_le_of_le (Finite.bddBelow_range _) (fun _ ↦ true) ?_
        have hxmem : x + playerStep ε ν p.1.1 p.1.2 (fun _ ↦ true) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
              (‖x‖ + (Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_playerStep_le hε ν p.2.1 p.2.2 _))
        simpa using (le_abs_self _).trans (hM _ hxmem)
      refine le_ciSup_of_le hBdd ⟨(v, w), hv, hw⟩ (le_ciInf fun b ↦ ?_)
      simpa using ih _ (hstay b)

/-- Dual round-indexed invariant bound for Carol (`gameValueRounds ≤ c`, for `ν ≥ 0`). -/
theorem gameValueRounds_le_of_carol_invariant {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (hd : 1 ≤ d) {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε c : ℝ} (S : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hS0 : ∀ x ∈ S 0, u0 x ≤ c)
    (hS_step : ∀ k : ℕ, ∀ x ∈ S (k + 1), ψMinus x ≤ c ∧
      (ψPlus x ≤ c ∨ ∀ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
        (w : EuclideanSpace ℝ (Fin d)), Orthonormal ℝ v → ‖w‖ = 1 →
        ∃ b : Fin (d - 1) → Bool, x + playerStep ε ν v w b ∈ S k)) :
    ∀ k : ℕ, ∀ x ∈ S k, gameValueRounds ν ψMinus ψPlus u0 0 ε k x ≤ c := by
  have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [gameValueRounds_zero]
    exact hS0 x hx
  | succ k ih =>
    intro x hx
    rw [gameValueRounds_succ, bellmanStep_def, ite_eq_left_iff.mpr (fun h ↦ (h hν).elim)]
    obtain ⟨hm, hrest⟩ := hS_step k x hx
    refine max_le hm ?_
    rcases hrest with hp | hreply
    · exact min_le_of_left_le hp
    · refine min_le_of_right_le (ciSup_le fun p ↦ ?_)
      obtain ⟨b, hb⟩ := hreply p.1.1 p.1.2 p.2.1 p.2.2
      refine ciInf_le_of_le (Finite.bddBelow_range _) b ?_
      simpa using ih _ hb

end Papers.arxiv_2403_00358
