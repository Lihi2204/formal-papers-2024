module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wedad Alharbi, Daniel Freeman, Dorsa
   Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony, "Declipping and the recovery of vectors
   from saturated measurements", arXiv:2402.03237 (arXiv:2402.03237v1),
   https://arxiv.org/abs/2402.03237, DOI: https://doi.org/10.1007/s00041-025-10194-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_03237.Defs

import Mathlib.Analysis.SpecificLimits.Basic
public import PaperLib.Analysis.InnerProductSpace.FrameAlgorithmExt

/-!
# The Linear and Saturated Frame Algorithms

Operator-theoretic formulation and convergence analysis of the linear frame algorithm and the
nonlinear `λ`-saturated frame algorithm on real Hilbert spaces, proved under standard Lean axioms.

## Main declarations

- Linear frame algorithm: `linearFrameAlgRate`, `linearFrameAlgSeq`,
  `linearFrameAlgSeq_succ_fintype`, `norm_sub_linearFrameAlgSeq_succ_le`,
  `norm_sub_linearFrameAlgSeq_le`, `tendsto_linearFrameAlgSeq`, `linearFrameAlgRate_opt`,
  `isLeast_linearFrameAlgRate`, `exists_not_tendsto_linearFrameAlgSeq_lt_half_upperBound`.
- Saturated coordinate partitions: `posSatSet`, `negSatSet`, `activePosSatSet`, `activeNegSatSet`,
  `activeUsedSet`, `finite_posSatSet`, `finite_negSatSet`, `finite_activePosSatSet`,
  `finite_activeNegSatSet`.
- `λ`-saturated frame algorithm: `saturatedFrameAlgStep`, `saturatedFrameAlgSeq`,
  `saturatedFrameAlgSeq_succ_fintype`, `saturatedFrameAlgSeq_succ_eq_activeUsedSet`,
  `saturatedFrameAlgSeq_beta_zero`.
- Strict one-step outperformance over the unsaturated linear frame algorithm:
  `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le`,
  `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le_of_isFrame`,
  `exists_nonoptimal_bounds_saturatedFrameAlg_worse`.
- Exponential convergence for Parseval frames under `C`-stable `λ`-saturation recovery:
  `norm_sub_saturatedFrameAlgSeq_succ_sq_le`, `norm_sub_saturatedFrameAlgSeq_le`,
  `tendsto_saturatedFrameAlgSeq`, `norm_saturatedFrameAlgSeq_one_le`.

## Source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`):

- `\label{T:FA}`, `\label{E:FA}` (Section 5): `linearFrameAlgRate`, `linearFrameAlgSeq`,
  `linearFrameAlgSeq_succ_fintype`, `norm_sub_linearFrameAlgSeq_succ_le`,
  `norm_sub_linearFrameAlgSeq_le`, `tendsto_linearFrameAlgSeq`, `linearFrameAlgRate_opt`,
  `isLeast_linearFrameAlgRate`.
- `\label{E:SFA}`, `\label{E:Pnp1}` (Section 5 & Section 6): `posSatSet`, `negSatSet`,
  `activePosSatSet`, `activeNegSatSet`, `activeUsedSet`, `saturatedFrameAlgStep`,
  `saturatedFrameAlgSeq`, `saturatedFrameAlgSeq_succ_fintype`,
  `saturatedFrameAlgSeq_succ_eq_activeUsedSet`, `saturatedFrameAlgSeq_beta_zero`.
- `\label{T:satfa}` (Section 5): `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le`,
  `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le_of_isFrame`.
- `\label{T:FA_P}` and first-step norm estimate (Section 5):
  `norm_sub_saturatedFrameAlgSeq_succ_sq_le`, `norm_sub_saturatedFrameAlgSeq_le`,
  `tendsto_saturatedFrameAlgSeq`, `norm_saturatedFrameAlgSeq_one_le`.

## Formalization Notes

- **Erratum 3a (`\label{T:FA}`, line 480)**: The statement of `\label{T:FA}` writes
  `0 < α < B / 2` instead of `0 < α < 2 / B` (given correctly on line 476). We prove convergence
  under `0 < α < 2 / B` (`tendsto_linearFrameAlgSeq`) and refute the literal `0 < α < B / 2`
  condition via `exists_not_tendsto_linearFrameAlgSeq_lt_half_upperBound`.
- **Erratum 3b (`\label{T:satfa}`, lines 524–538)**: The proof of `\label{T:satfa}` uses
  `A'' ≤ A` on line 537, where `A''` is the optimal lower frame bound of the weighted union
  sub-family; this holds when `A` is the optimal lower frame bound of `x`, as motivated on line
  519, but fails for valid non-optimal lower bounds `A < optimalLowerBound ℝ x`. We prove the
  theorem with `A = optimalLowerBound ℝ x` (`exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le`)
  and refute the unquantified non-optimal statement via
  `exists_nonoptimal_bounds_saturatedFrameAlg_worse`.
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal Pointwise

/-! ### Linear frame algorithm and step-size sharpness -/

/-- Spectral contraction factor `max |1 - α * A| |1 - α * B|` of the linear frame algorithm. -/
noncomputable def linearFrameAlgRate (A B α : ℝ) : ℝ :=
  InnerProductSpace.frameAlgRate A B α

/-- Definitional bridge from `linearFrameAlgRate` to `InnerProductSpace.frameAlgRate`. -/
theorem linearFrameAlgRate_def (A B α : ℝ) :
    linearFrameAlgRate A B α = InnerProductSpace.frameAlgRate A B α := by rfl

/-- Explicit `max`-of-absolute-values formula for `linearFrameAlgRate`. -/
theorem linearFrameAlgRate_eq_max (A B α : ℝ) :
    linearFrameAlgRate A B α = max |1 - α * A| |1 - α * B| := by
  rw [linearFrameAlgRate_def, InnerProductSpace.frameAlgRate_def]

@[simp, grind =]
theorem linearFrameAlgRate_zero_right (A B : ℝ) : linearFrameAlgRate A B 0 = 1 := by
  rw [linearFrameAlgRate_def, InnerProductSpace.frameAlgRate_zero_right]

/-- Nonnegativity of `linearFrameAlgRate`. -/
theorem linearFrameAlgRate_nonneg (A B α : ℝ) : 0 ≤ linearFrameAlgRate A B α := by
  rw [linearFrameAlgRate_def]
  exact InnerProductSpace.frameAlgRate_nonneg A B α

/-- Strict contraction `linearFrameAlgRate A B α < 1` holds for `0 < A ≤ B` if and only if
`0 < α < 2 / B`. -/
theorem linearFrameAlgRate_lt_one_iff {A B α : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    linearFrameAlgRate A B α < 1 ↔ 0 < α ∧ α < 2 / B := by
  rw [linearFrameAlgRate_def]
  exact InnerProductSpace.frameAlgRate_lt_one_iff hA hAB

/-- Optimal contraction factor `(B - A) / (B + A)` attained at `α = 2 / (A + B)`. -/
theorem linearFrameAlgRate_opt {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    linearFrameAlgRate A B (2 / (A + B)) = (B - A) / (B + A) := by
  rw [linearFrameAlgRate_def]
  exact InnerProductSpace.frameAlgRate_opt hA hAB

/-- Minimality of `(B - A) / (B + A)` over all step sizes `α : ℝ` when `0 < A ≤ B`. -/
theorem isLeast_linearFrameAlgRate {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IsLeast (Set.range (linearFrameAlgRate A B)) ((B - A) / (B + A)) := by
  have heq : linearFrameAlgRate A B = InnerProductSpace.frameAlgRate A B :=
    funext (linearFrameAlgRate_def A B)
  rw [heq]
  exact InnerProductSpace.isLeast_frameAlgRate hA hAB

section LinearFrameAlgorithm

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sequence of iterates of the linear frame algorithm reconstructing `u : H` with step size
`α : ℝ` from a Bessel family `x : J → H`: `y 0 = 0` and `y (k + 1) = y k + α • S_x (u - y k)`. -/
noncomputable def linearFrameAlgSeq {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) : ℕ → H :=
  hv.frameAlgSeq α u

/-- Definitional bridge from `linearFrameAlgSeq` to
`InnerProductSpace.IsBesselFamily.frameAlgSeq`. -/
theorem linearFrameAlgSeq_def {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) :
    linearFrameAlgSeq hv α u = hv.frameAlgSeq α u := by rfl

@[simp, grind =]
theorem linearFrameAlgSeq_zero {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) :
    linearFrameAlgSeq hv α u 0 = 0 := by
  rw [linearFrameAlgSeq_def, hv.frameAlgSeq_zero]

@[simp, grind =]
theorem linearFrameAlgSeq_succ {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) (k : ℕ) :
    linearFrameAlgSeq hv α u (k + 1) =
      linearFrameAlgSeq hv α u k + α • hv.frameCLM (u - linearFrameAlgSeq hv α u k) := by
  rw [linearFrameAlgSeq_def, hv.frameAlgSeq_succ]
  rfl

/-- Synthesis–analysis representation `y_{k+1} = y_k + α • Θ^* (Θ u - Θ y_k)` of the linear
frame algorithm update. -/
theorem linearFrameAlgSeq_succ_eq_synthesisCLM {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) (k : ℕ) :
    linearFrameAlgSeq hv α u (k + 1) =
      linearFrameAlgSeq hv α u k +
        α • hv.synthesisCLM (hv.analysisCLM u - hv.analysisCLM (linearFrameAlgSeq hv α u k)) := by
  rw [linearFrameAlgSeq_def, hv.frameAlgSeq_succ_eq_synthesisCLM]
  rfl

/-- Unconditional series expansion of the one-step increment `y_{k+1} - y_k` in `H`. -/
theorem hasSum_linearFrameAlgSeq_succ {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) (k : ℕ) :
    HasSum (fun j ↦ (α * ⟪u - linearFrameAlgSeq hv α u k, x j⟫_ℝ) • x j)
      (linearFrameAlgSeq hv α u (k + 1) - linearFrameAlgSeq hv α u k) := by
  rw [linearFrameAlgSeq_def]
  simpa [real_inner_comm] using hv.hasSum_frameAlgSeq_succ α u k

/-- Explicit finite-sum recursion `y_{k+1} = y_k + α • ∑ j, ⟪u - y_k, x j⟫_ℝ • x j` when `J` is
finite. -/
theorem linearFrameAlgSeq_succ_fintype [Fintype J] {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (α : ℝ) (u : H) (k : ℕ) :
    linearFrameAlgSeq hv α u (k + 1) =
      linearFrameAlgSeq hv α u k +
        α • ∑ j : J, ⟪u - linearFrameAlgSeq hv α u k, x j⟫_ℝ • x j := by
  rw [linearFrameAlgSeq_def, hv.frameAlgSeq_succ_fintype, Finset.smul_sum]
  simp_rw [smul_smul, real_inner_comm]
  rfl

/-- One-step residual contraction `‖u - y_{k+1}‖ ≤ linearFrameAlgRate A B α * ‖u - y_k‖` for an
`(A, B)`-Hilbert frame. -/
theorem norm_sub_linearFrameAlgSeq_succ_le {x : J → H} {A B : ℝ}
    (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) (α : ℝ) (u : H) (k : ℕ) :
    ‖u - linearFrameAlgSeq hx.isBesselFamily α u (k + 1)‖ ≤
      linearFrameAlgRate A B α * ‖u - linearFrameAlgSeq hx.isBesselFamily α u k‖ := by
  rw [linearFrameAlgSeq_def, linearFrameAlgRate_def]
  exact hx.norm_sub_frameAlgSeq_succ_le α u k

/-- Geometric residual bound `‖u - y_k‖ ≤ linearFrameAlgRate A B α ^ k * ‖u‖` for an
`(A, B)`-Hilbert frame. -/
theorem norm_sub_linearFrameAlgSeq_le {x : J → H} {A B : ℝ}
    (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) (α : ℝ) (u : H) (k : ℕ) :
    ‖u - linearFrameAlgSeq hx.isBesselFamily α u k‖ ≤ linearFrameAlgRate A B α ^ k * ‖u‖ := by
  rw [linearFrameAlgSeq_def, linearFrameAlgRate_def]
  exact hx.norm_sub_frameAlgSeq_le α u k

/-- Strong convergence `y_k → u` of the linear frame algorithm for step sizes `0 < α < 2 / B`. -/
theorem tendsto_linearFrameAlgSeq {x : J → H} {A B α : ℝ}
    (hx : InnerProductSpace.IsHilbertFrame ℝ x A B) (hα₀ : 0 < α) (hαB : α < 2 / B) (u : H) :
    Tendsto (linearFrameAlgSeq hx.isBesselFamily α u) atTop (nhds u) := by
  rw [linearFrameAlgSeq_def]
  exact hx.tendsto_frameAlgSeq hα₀ hαB u

/-- Counterexample refuting the reciprocal step-size bound `0 < α < B / 2`: on the real Hilbert
space `ℝ` with tight frame `x : Unit → ℝ` of norm `√6` (`A = B = 6`), `α = 1 / 2` satisfies
`0 < α < B / 2 = 3`, yet `linearFrameAlgSeq` diverges for `u = 1 ≠ 0`. -/
theorem exists_not_tendsto_linearFrameAlgSeq_lt_half_upperBound :
    ∃ (x : Unit → ℝ) (A B α : ℝ) (u : ℝ) (hx : InnerProductSpace.IsHilbertFrame ℝ x A B),
      0 < α ∧ α < B / 2 ∧ u ≠ 0 ∧
        ¬ Tendsto (linearFrameAlgSeq hx.isBesselFamily α u) atTop (nhds u) := by
  refine ⟨fun _ ↦ √6, 6, 6, 1 / 2, 1, InnerProductSpace.isHilbertFrame_unit_sqrtSix,
    by norm_num, by norm_num, one_ne_zero, ?_⟩
  rw [linearFrameAlgSeq_def]
  exact InnerProductSpace.not_tendsto_frameAlgSeq_unit_sqrtSix

end LinearFrameAlgorithm

/-! ### Saturated coordinate sets -/

section SaturatedCoordinateSets

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set `J_λ^+(u) = {j ∈ J | lam < ⟪u, x j⟫_ℝ}` of positively saturated coordinates at `u`. -/
def posSatSet (x : J → H) (lam : ℝ) (u : H) : Set J :=
  {j : J | lam < ⟪u, x j⟫_ℝ}

/-- Definitional unfolding of `posSatSet`. -/
theorem posSatSet_def (x : J → H) (lam : ℝ) (u : H) :
    posSatSet x lam u = {j : J | lam < ⟪u, x j⟫_ℝ} := by rfl

@[simp, grind =]
theorem mem_posSatSet_iff {x : J → H} {lam : ℝ} {u : H} {j : J} :
    j ∈ posSatSet x lam u ↔ lam < ⟪u, x j⟫_ℝ := by rfl

/-- The set `J_λ^-(u) = {j ∈ J | ⟪u, x j⟫_ℝ < -lam}` of negatively saturated coordinates at
`u`. -/
def negSatSet (x : J → H) (lam : ℝ) (u : H) : Set J :=
  {j : J | ⟪u, x j⟫_ℝ < -lam}

/-- Definitional unfolding of `negSatSet`. -/
theorem negSatSet_def (x : J → H) (lam : ℝ) (u : H) :
    negSatSet x lam u = {j : J | ⟪u, x j⟫_ℝ < -lam} := by rfl

@[simp, grind =]
theorem mem_negSatSet_iff {x : J → H} {lam : ℝ} {u : H} {j : J} :
    j ∈ negSatSet x lam u ↔ ⟪u, x j⟫_ℝ < -lam := by rfl

/-- The active positively saturated coordinate set
`J_λ^+(u, y) = {j ∈ posSatSet x lam u | ⟪y, x j⟫_ℝ < lam}`. -/
def activePosSatSet (x : J → H) (lam : ℝ) (u y : H) : Set J :=
  {j ∈ posSatSet x lam u | ⟪y, x j⟫_ℝ < lam}

/-- Definitional unfolding of `activePosSatSet`. -/
theorem activePosSatSet_def (x : J → H) (lam : ℝ) (u y : H) :
    activePosSatSet x lam u y = {j ∈ posSatSet x lam u | ⟪y, x j⟫_ℝ < lam} := by rfl

@[simp, grind =]
theorem mem_activePosSatSet_iff {x : J → H} {lam : ℝ} {u y : H} {j : J} :
    j ∈ activePosSatSet x lam u y ↔ lam < ⟪u, x j⟫_ℝ ∧ ⟪y, x j⟫_ℝ < lam := by rfl

/-- The active negatively saturated coordinate set
`J_λ^-(u, y) = {j ∈ negSatSet x lam u | -lam < ⟪y, x j⟫_ℝ}`. -/
def activeNegSatSet (x : J → H) (lam : ℝ) (u y : H) : Set J :=
  {j ∈ negSatSet x lam u | -lam < ⟪y, x j⟫_ℝ}

/-- Definitional unfolding of `activeNegSatSet`. -/
theorem activeNegSatSet_def (x : J → H) (lam : ℝ) (u y : H) :
    activeNegSatSet x lam u y = {j ∈ negSatSet x lam u | -lam < ⟪y, x j⟫_ℝ} := by rfl

@[simp, grind =]
theorem mem_activeNegSatSet_iff {x : J → H} {lam : ℝ} {u y : H} {j : J} :
    j ∈ activeNegSatSet x lam u y ↔ ⟪u, x j⟫_ℝ < -lam ∧ -lam < ⟪y, x j⟫_ℝ := by rfl

/-- The set `J_F = unsatSet x lam u ∪ (activePosSatSet x lam u y ∪ activeNegSatSet x lam u y)` of
all coordinates used in an iteration of the `λ`-saturated frame algorithm. -/
def activeUsedSet (x : J → H) (lam : ℝ) (u y : H) : Set J :=
  unsatSet x lam u ∪ (activePosSatSet x lam u y ∪ activeNegSatSet x lam u y)

/-- Definitional unfolding of `activeUsedSet`. -/
theorem activeUsedSet_def (x : J → H) (lam : ℝ) (u y : H) :
    activeUsedSet x lam u y =
      unsatSet x lam u ∪ (activePosSatSet x lam u y ∪ activeNegSatSet x lam u y) := by rfl

@[simp, grind =]
theorem mem_activeUsedSet_iff {x : J → H} {lam : ℝ} {u y : H} {j : J} :
    j ∈ activeUsedSet x lam u y ↔
      j ∈ unsatSet x lam u ∨ j ∈ activePosSatSet x lam u y ∨ j ∈ activeNegSatSet x lam u y := by
  rfl

/-- Inclusion `activePosSatSet x lam u y ⊆ posSatSet x lam u`. -/
theorem activePosSatSet_subset_posSatSet (x : J → H) (lam : ℝ) (u y : H) :
    activePosSatSet x lam u y ⊆ posSatSet x lam u :=
  fun _ hj ↦ (mem_activePosSatSet_iff.mp hj).1

/-- Inclusion `activeNegSatSet x lam u y ⊆ negSatSet x lam u`. -/
theorem activeNegSatSet_subset_negSatSet (x : J → H) (lam : ℝ) (u y : H) :
    activeNegSatSet x lam u y ⊆ negSatSet x lam u :=
  fun _ hj ↦ (mem_activeNegSatSet_iff.mp hj).1

/-- Inclusion `unsatSet x lam u ⊆ activeUsedSet x lam u y`. -/
theorem unsatSet_subset_activeUsedSet (x : J → H) (lam : ℝ) (u y : H) :
    unsatSet x lam u ⊆ activeUsedSet x lam u y :=
  Set.subset_union_left

/-- Exact complement identity `posSatSet x lam u ∪ negSatSet x lam u = (unsatSet x lam u)ᶜ`. -/
theorem posSatSet_union_negSatSet_eq_compl_unsatSet (x : J → H) (lam : ℝ) (u : H) :
    posSatSet x lam u ∪ negSatSet x lam u = (unsatSet x lam u)ᶜ := by
  ext j
  simp only [Set.mem_union, mem_posSatSet_iff, mem_negSatSet_iff, Set.mem_compl_iff,
    mem_unsatSet_iff, not_le, lt_abs]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (by linarith),
    fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (by linarith)⟩

/-- Partition of the index set `J` into `unsatSet`, `posSatSet`, and `negSatSet`. -/
theorem unsatSet_union_posSatSet_union_negSatSet (x : J → H) (lam : ℝ) (u : H) :
    unsatSet x lam u ∪ (posSatSet x lam u ∪ negSatSet x lam u) = Set.univ := by
  rw [posSatSet_union_negSatSet_eq_compl_unsatSet, Set.union_compl_self]

/-- Disjointness of `unsatSet x lam u` and `posSatSet x lam u`. -/
theorem disjoint_unsatSet_posSatSet (x : J → H) (lam : ℝ) (u : H) :
    Disjoint (unsatSet x lam u) (posSatSet x lam u) := by
  rw [Set.disjoint_left]
  intro j h₁ h₂
  linarith [le_abs_self ⟪u, x j⟫_ℝ, mem_unsatSet_iff.mp h₁, mem_posSatSet_iff.mp h₂]

/-- Disjointness of `unsatSet x lam u` and `negSatSet x lam u`. -/
theorem disjoint_unsatSet_negSatSet (x : J → H) (lam : ℝ) (u : H) :
    Disjoint (unsatSet x lam u) (negSatSet x lam u) := by
  rw [Set.disjoint_left]
  intro j h₁ h₂
  linarith [neg_abs_le ⟪u, x j⟫_ℝ, mem_unsatSet_iff.mp h₁, mem_negSatSet_iff.mp h₂]

/-- Disjointness of `posSatSet x lam u` and `negSatSet x lam u` for `0 ≤ lam`. -/
theorem disjoint_posSatSet_negSatSet (x : J → H) {lam : ℝ} (hlam : 0 ≤ lam) (u : H) :
    Disjoint (posSatSet x lam u) (negSatSet x lam u) := by
  rw [Set.disjoint_left]
  intro _ h₁ h₂
  linarith [mem_posSatSet_iff.mp h₁, mem_negSatSet_iff.mp h₂]

/-- Disjointness of `unsatSet` and `activePosSatSet`. -/
theorem disjoint_unsatSet_activePosSatSet (x : J → H) (lam : ℝ) (u y : H) :
    Disjoint (unsatSet x lam u) (activePosSatSet x lam u y) :=
  (disjoint_unsatSet_posSatSet x lam u).mono_right (activePosSatSet_subset_posSatSet x lam u y)

/-- Disjointness of `unsatSet` and `activeNegSatSet`. -/
theorem disjoint_unsatSet_activeNegSatSet (x : J → H) (lam : ℝ) (u y : H) :
    Disjoint (unsatSet x lam u) (activeNegSatSet x lam u y) :=
  (disjoint_unsatSet_negSatSet x lam u).mono_right (activeNegSatSet_subset_negSatSet x lam u y)

/-- Disjointness of `activePosSatSet` and `activeNegSatSet` for `0 ≤ lam`. -/
theorem disjoint_activePosSatSet_activeNegSatSet (x : J → H) {lam : ℝ} (hlam : 0 ≤ lam)
    (u y : H) : Disjoint (activePosSatSet x lam u y) (activeNegSatSet x lam u y) :=
  (disjoint_posSatSet_negSatSet x hlam u).mono
    (activePosSatSet_subset_posSatSet x lam u y)
    (activeNegSatSet_subset_negSatSet x lam u y)

/-- Disjointness of `unsatSet` from `activePosSatSet ∪ activeNegSatSet`. -/
theorem disjoint_unsatSet_activeSat_union (x : J → H) (lam : ℝ) (u y : H) :
    Disjoint (unsatSet x lam u) (activePosSatSet x lam u y ∪ activeNegSatSet x lam u y) :=
  (disjoint_unsatSet_activePosSatSet x lam u y).union_right
    (disjoint_unsatSet_activeNegSatSet x lam u y)

/-- At `y = 0` with `0 < lam`, every positively saturated coordinate is active. -/
theorem activePosSatSet_zero_right (x : J → H) {lam : ℝ} (hlam : 0 < lam) (u : H) :
    activePosSatSet x lam u 0 = posSatSet x lam u := by
  ext j; simp [hlam]

/-- At `y = 0` with `0 < lam`, every negatively saturated coordinate is active. -/
theorem activeNegSatSet_zero_right (x : J → H) {lam : ℝ} (hlam : 0 < lam) (u : H) :
    activeNegSatSet x lam u 0 = negSatSet x lam u := by
  ext j; simp [hlam]

/-- At `y = 0` with `0 < lam`, the used coordinate set `activeUsedSet` is all of `J`. -/
theorem activeUsedSet_zero_right (x : J → H) {lam : ℝ} (hlam : 0 < lam) (u : H) :
    activeUsedSet x lam u 0 = Set.univ := by
  rw [activeUsedSet_def, activePosSatSet_zero_right x hlam u,
    activeNegSatSet_zero_right x hlam u, unsatSet_union_posSatSet_union_negSatSet]

/-- Finiteness of `posSatSet x lam u` for any Bessel family when `0 < lam`. -/
theorem finite_posSatSet {x : J → H} {B : ℝ} (hv : InnerProductSpace.IsBesselFamily ℝ x B)
    {lam : ℝ} (hlam : 0 < lam) (u : H) : (posSatSet x lam u).Finite := by
  refine (finite_compl_unsatSet hv hlam u).subset ?_
  rw [← posSatSet_union_negSatSet_eq_compl_unsatSet]
  exact Set.subset_union_left

/-- Finiteness of `negSatSet x lam u` for any Bessel family when `0 < lam`. -/
theorem finite_negSatSet {x : J → H} {B : ℝ} (hv : InnerProductSpace.IsBesselFamily ℝ x B)
    {lam : ℝ} (hlam : 0 < lam) (u : H) : (negSatSet x lam u).Finite := by
  refine (finite_compl_unsatSet hv hlam u).subset ?_
  rw [← posSatSet_union_negSatSet_eq_compl_unsatSet]
  exact Set.subset_union_right

/-- Finiteness of `activePosSatSet x lam u y` for any Bessel family when `0 < lam`. -/
theorem finite_activePosSatSet {x : J → H} {B : ℝ} (hv : InnerProductSpace.IsBesselFamily ℝ x B)
    {lam : ℝ} (hlam : 0 < lam) (u y : H) : (activePosSatSet x lam u y).Finite :=
  (finite_posSatSet hv hlam u).subset (activePosSatSet_subset_posSatSet x lam u y)

/-- Finiteness of `activeNegSatSet x lam u y` for any Bessel family when `0 < lam`. -/
theorem finite_activeNegSatSet {x : J → H} {B : ℝ} (hv : InnerProductSpace.IsBesselFamily ℝ x B)
    {lam : ℝ} (hlam : 0 < lam) (u y : H) : (activeNegSatSet x lam u y).Finite :=
  (finite_negSatSet hv hlam u).subset (activeNegSatSet_subset_negSatSet x lam u y)

/-- Finiteness of `activePosSatSet x lam u y ∪ activeNegSatSet x lam u y` when `0 < lam`. -/
theorem finite_activePosSatSet_union_activeNegSatSet {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 < lam) (u y : H) :
    (activePosSatSet x lam u y ∪ activeNegSatSet x lam u y).Finite :=
  (finite_activePosSatSet hv hlam u y).union (finite_activeNegSatSet hv hlam u y)

private lemma activeUsed_coeff_eq_unsat {x : J → H} {lam : ℝ} {u y : H} {j : J}
    (hj : j ∈ unsatSet x lam u) :
    saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ = ⟪u - y, x j⟫_ℝ := by
  rw [saturate_of_abs_le (mem_unsatSet_iff.mp hj), inner_sub_left]

private lemma activeUsed_coeff_eq_pos {x : J → H} {lam : ℝ} (hlam : 0 ≤ lam) {u y : H} {j : J}
    (hj : j ∈ activePosSatSet x lam u y) :
    saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ = lam - ⟪y, x j⟫_ℝ := by
  rw [saturate_of_ge hlam (mem_activePosSatSet_iff.mp hj).1.le]

private lemma activeUsed_coeff_eq_neg {x : J → H} {lam : ℝ} (hlam : 0 ≤ lam) {u y : H} {j : J}
    (hj : j ∈ activeNegSatSet x lam u y) :
    saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ = -lam - ⟪y, x j⟫_ℝ := by
  rw [saturate_of_le_neg hlam (mem_activeNegSatSet_iff.mp hj).1.le]

private lemma activeUsed_mul_diff_nonneg {x : J → H} {lam : ℝ} (hlam : 0 ≤ lam) {u y : H} {j : J}
    (hj : j ∈ activeUsedSet x lam u y) :
    0 ≤ (saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ) *
      (⟪u - y, x j⟫_ℝ - (saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ)) := by
  rcases mem_activeUsedSet_iff.mp hj with hj_un | hj_pos | hj_neg
  · rw [activeUsed_coeff_eq_unsat hj_un, sub_self, mul_zero]
  · obtain ⟨hu_gt, hy_lt⟩ := mem_activePosSatSet_iff.mp hj_pos
    rw [activeUsed_coeff_eq_pos hlam hj_pos, inner_sub_left]
    exact mul_nonneg (by linarith) (by linarith)
  · obtain ⟨hu_lt, hy_gt⟩ := mem_activeNegSatSet_iff.mp hj_neg
    rw [activeUsed_coeff_eq_neg hlam hj_neg, inner_sub_left]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma abs_activeUsed_coeff_le {x : J → H} {lam : ℝ} (hlam : 0 ≤ lam) {u y : H} {j : J}
    (hj : j ∈ activeUsedSet x lam u y) :
    |saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ| ≤ |⟪u - y, x j⟫_ℝ| := by
  have hprod := activeUsed_mul_diff_nonneg hlam hj
  set a := ⟪u - y, x j⟫_ℝ
  set b := saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ
  exact sq_le_sq.mp (by nlinarith [sq_nonneg (a - b)])

private lemma memℓp_indicator_activeUsed {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) {u y : H}
    (S : Set J) (hS : S ⊆ activeUsedSet x lam u y) :
    Memℓp (S.indicator fun j ↦ saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) (hv.summable (u - y))
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_comm (u - y) (x j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_activeUsed_coeff_le hlam (hS hj)) 2
  · rw [Set.indicator_of_notMem hj, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma optimalLowerBound_subtype_le_ambient [Nontrivial H] {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (S : Set J) :
    InnerProductSpace.optimalLowerBound ℝ (fun j : S ↦ x j) ≤
      InnerProductSpace.optimalLowerBound ℝ x := by
  classical
  rw [InnerProductSpace.optimalLowerBound_def ℝ x]
  refine le_csInf ((InnerProductSpace.nonempty_sphere_zero_one ℝ (H := H)).image
    (fun z : H ↦ ∑' j : J, ‖⟪x j, z⟫_ℝ‖ ^ 2)) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hlow : InnerProductSpace.optimalLowerBound ℝ (fun j : S ↦ x j) ≤
      ∑' j : S, ‖⟪x j, z⟫_ℝ‖ ^ 2 := by
    rw [InnerProductSpace.optimalLowerBound_def]
    exact csInf_le (InnerProductSpace.bddBelow_image_sphere_tsum ℝ _) ⟨z, hz, rfl⟩
  have hsub : (∑' j : S, ‖⟪x j, z⟫_ℝ‖ ^ 2) ≤ ∑' j : J, ‖⟪x j, z⟫_ℝ‖ ^ 2 := by
    rw [tsum_subtype S fun j ↦ ‖⟪x j, z⟫_ℝ‖ ^ 2]
    exact ((hv.summable z).indicator S).tsum_le_tsum
      (fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, sq_nonneg _]) (hv.summable z)
  exact hlow.trans hsub

private lemma activeSat_weight_bounds {x : J → H} {lam : ℝ} (hlam : 0 < lam) {u y : H} {j : J}
    (hj : j ∈ activePosSatSet x lam u y ∪ activeNegSatSet x lam u y) :
    let γ := (saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ) / ⟪u - y, x j⟫_ℝ
    0 < γ ∧ γ < 1 ∧ x j ≠ 0 ∧
      γ * ⟪u - y, x j⟫_ℝ = saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ := by
  rcases hj with hj_pos | hj_neg
  · obtain ⟨hu_gt, hy_lt⟩ := mem_activePosSatSet_iff.mp hj_pos
    have hxj : x j ≠ 0 := fun h0 ↦ by simp only [h0, inner_zero_right] at hu_gt; linarith
    have hden : 0 < ⟪u - y, x j⟫_ℝ := by rw [inner_sub_left]; linarith
    have hnum : 0 < saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ := by
      rw [activeUsed_coeff_eq_pos hlam.le hj_pos]; linarith
    have hlt : saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ < ⟪u - y, x j⟫_ℝ := by
      rw [activeUsed_coeff_eq_pos hlam.le hj_pos, inner_sub_left]; linarith
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt, hxj, div_mul_cancel₀ _ hden.ne'⟩
  · obtain ⟨hu_lt, hy_gt⟩ := mem_activeNegSatSet_iff.mp hj_neg
    have hxj : x j ≠ 0 := fun h0 ↦ by simp only [h0, inner_zero_right] at hu_lt; linarith
    have hden : ⟪u - y, x j⟫_ℝ < 0 := by rw [inner_sub_left]; linarith
    have hnum : saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ < 0 := by
      rw [activeUsed_coeff_eq_neg hlam.le hj_neg]; linarith
    have hgt : ⟪u - y, x j⟫_ℝ < saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ := by
      rw [activeUsed_coeff_eq_neg hlam.le hj_neg, inner_sub_left]; linarith
    refine ⟨div_pos_of_neg_of_neg hnum hden, ?_, hxj, div_mul_cancel₀ _ hden.ne⟩
    rw [div_lt_iff_of_neg hden, one_mul]
    exact hgt

private lemma saturate_eq_outside_activeUsedSet {x : J → H} {lam : ℝ} (hlam : 0 ≤ lam) {u y : H}
    {j : J} (hj : j ∉ activeUsedSet x lam u y) :
    saturate lam ⟪u, x j⟫_ℝ = saturate lam ⟪y, x j⟫_ℝ := by
  have hj_not_un : j ∉ unsatSet x lam u := fun h ↦ hj (Or.inl h)
  have hmem : j ∈ posSatSet x lam u ∪ negSatSet x lam u := by
    rwa [posSatSet_union_negSatSet_eq_compl_unsatSet]
  rcases hmem with hj_pos | hj_neg
  · have hy_ge : lam ≤ ⟪y, x j⟫_ℝ :=
      not_lt.mp fun hlt ↦ hj (Or.inr (Or.inl ⟨hj_pos, hlt⟩))
    rw [saturate_of_ge hlam (mem_posSatSet_iff.mp hj_pos).le, saturate_of_ge hlam hy_ge]
  · have hy_le : ⟪y, x j⟫_ℝ ≤ -lam :=
      not_lt.mp fun hgt ↦ hj (Or.inr (Or.inr ⟨hj_neg, hgt⟩))
    rw [saturate_of_le_neg hlam (mem_negSatSet_iff.mp hj_neg).le, saturate_of_le_neg hlam hy_le]

end SaturatedCoordinateSets

/-! ### The `λ`-saturated frame algorithm -/

section SaturatedFrameAlgorithm

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single update step of the `λ`-saturated frame algorithm with unsaturated weight `α` and
saturated weight `β`. -/
noncomputable def saturatedFrameAlgStep {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam α β : ℝ) (u y : H) : H :=
  y + α • (hv.subtype (unsatSet x lam u)).frameCLM (u - y) +
    β • (∑' j : activePosSatSet x lam u y, (lam - ⟪y, x j⟫_ℝ) • x j) +
    β • (∑' j : activeNegSatSet x lam u y, (-lam - ⟪y, x j⟫_ℝ) • x j)

/-- Definitional unfolding of `saturatedFrameAlgStep`. -/
theorem saturatedFrameAlgStep_def {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam α β : ℝ) (u y : H) :
    saturatedFrameAlgStep hv lam α β u y =
      y + α • (hv.subtype (unsatSet x lam u)).frameCLM (u - y) +
        β • (∑' j : activePosSatSet x lam u y, (lam - ⟪y, x j⟫_ℝ) • x j) +
        β • (∑' j : activeNegSatSet x lam u y, (-lam - ⟪y, x j⟫_ℝ) • x j) := by rfl

/-- Sequence of iterates of the `λ`-saturated frame algorithm reconstructing `u : H` with
step-size sequences `α, β : ℕ → ℝ` from saturated frame measurements. -/
noncomputable def saturatedFrameAlgSeq {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) : ℕ → H
  | 0 => 0
  | k + 1 =>
      let yk := saturatedFrameAlgSeq hv lam α β u k
      saturatedFrameAlgStep hv lam (α k) (β k) u yk

@[simp, grind =]
theorem saturatedFrameAlgSeq_zero {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) :
    saturatedFrameAlgSeq hv lam α β u 0 = 0 := by rfl

@[simp, grind =]
theorem saturatedFrameAlgSeq_succ {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) (k : ℕ) :
    saturatedFrameAlgSeq hv lam α β u (k + 1) =
      saturatedFrameAlgStep hv lam (α k) (β k) u (saturatedFrameAlgSeq hv lam α β u k) := by rfl

/-- Expanded recursive equation for `saturatedFrameAlgSeq hv lam α β u (k + 1)`. -/
theorem saturatedFrameAlgSeq_succ_expand {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) (k : ℕ) :
    saturatedFrameAlgSeq hv lam α β u (k + 1) =
      let yk := saturatedFrameAlgSeq hv lam α β u k
      yk + α k • (hv.subtype (unsatSet x lam u)).frameCLM (u - yk) +
        β k • (∑' j : activePosSatSet x lam u yk, (lam - ⟪yk, x j⟫_ℝ) • x j) +
        β k • (∑' j : activeNegSatSet x lam u yk, (-lam - ⟪yk, x j⟫_ℝ) • x j) := by rfl

/-- Independence of `saturatedFrameAlgStep` from the Bessel-bound witness `B`. -/
theorem saturatedFrameAlgStep_irrel {x : J → H} {B₁ B₂ : ℝ}
    (hv₁ : InnerProductSpace.IsBesselFamily ℝ x B₁)
    (hv₂ : InnerProductSpace.IsBesselFamily ℝ x B₂) (lam α β : ℝ) (u y : H) :
    saturatedFrameAlgStep hv₁ lam α β u y = saturatedFrameAlgStep hv₂ lam α β u y := by
  have hclm : (hv₁.subtype (unsatSet x lam u)).frameCLM (u - y) =
      (hv₂.subtype (unsatSet x lam u)).frameCLM (u - y) := by
    have hs₁ := (hv₁.subtype (unsatSet x lam u)).hasSum_synthesisCLM
      ((hv₁.subtype (unsatSet x lam u)).analysisCLM (u - y))
    have hs₂ := (hv₂.subtype (unsatSet x lam u)).hasSum_synthesisCLM
      ((hv₂.subtype (unsatSet x lam u)).analysisCLM (u - y))
    simp_rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs₁ hs₂
    rw [(hv₁.subtype _).frameCLM_apply, (hv₂.subtype _).frameCLM_apply]
    exact hs₁.unique hs₂
  rw [saturatedFrameAlgStep_def, saturatedFrameAlgStep_def, hclm]

/-- Independence of `saturatedFrameAlgSeq` from the Bessel-bound witness `B`. -/
theorem saturatedFrameAlgSeq_irrel {x : J → H} {B₁ B₂ : ℝ}
    (hv₁ : InnerProductSpace.IsBesselFamily ℝ x B₁)
    (hv₂ : InnerProductSpace.IsBesselFamily ℝ x B₂) (lam : ℝ) (α β : ℕ → ℝ) (u : H) :
    saturatedFrameAlgSeq hv₁ lam α β u = saturatedFrameAlgSeq hv₂ lam α β u := by
  ext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [saturatedFrameAlgSeq_succ, saturatedFrameAlgSeq_succ, ih,
      saturatedFrameAlgStep_irrel hv₁ hv₂]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma tsum_subtype_eq_sum_toFinset [Finite J] (S : Set J) (f : J → H) :
    (∑' j : S, f j) = ∑ j ∈ (Set.toFinite S).toFinset, f j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  rw [tsum_fintype]
  exact Finset.sum_bij (fun (j : S) _ ↦ (j : J))
    (fun j _ ↦ (Set.toFinite S).mem_toFinset.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Set.toFinite S).mem_toFinset.mp hj⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Explicit subset `toFinset` finite-sum recursion for `saturatedFrameAlgSeq` when `J` is finite.
-/
theorem saturatedFrameAlgSeq_succ_finite [Finite J] {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) (k : ℕ) :
    saturatedFrameAlgSeq hv lam α β u (k + 1) =
      let yk := saturatedFrameAlgSeq hv lam α β u k
      yk +
        α k • (∑ j ∈ (Set.toFinite (unsatSet x lam u)).toFinset,
          (⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j) +
        β k • (∑ j ∈ (Set.toFinite (activePosSatSet x lam u yk)).toFinset,
          (lam - ⟪yk, x j⟫_ℝ) • x j) +
        β k • (∑ j ∈ (Set.toFinite (activeNegSatSet x lam u yk)).toFinset,
          (-lam - ⟪yk, x j⟫_ℝ) • x j) := by
  dsimp only
  rw [saturatedFrameAlgSeq_succ, saturatedFrameAlgStep_def]
  set yk := saturatedFrameAlgSeq hv lam α β u k
  have hclm : (hv.subtype (unsatSet x lam u)).frameCLM (u - yk) =
      ∑ j ∈ (Set.toFinite (unsatSet x lam u)).toFinset, (⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j := by
    have hs := (hv.subtype (unsatSet x lam u)).hasSum_synthesisCLM
      ((hv.subtype (unsatSet x lam u)).analysisCLM (u - yk))
    simp_rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs
    rw [(hv.subtype (unsatSet x lam u)).frameCLM_apply, ← hs.tsum_eq,
      tsum_subtype_eq_sum_toFinset (unsatSet x lam u) (fun j ↦ ⟪x j, u - yk⟫_ℝ • x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, inner_sub_left]
  rw [hclm,
    tsum_subtype_eq_sum_toFinset (activePosSatSet x lam u yk)
      (fun j ↦ (lam - ⟪yk, x j⟫_ℝ) • x j),
    tsum_subtype_eq_sum_toFinset (activeNegSatSet x lam u yk)
      (fun j ↦ (-lam - ⟪yk, x j⟫_ℝ) • x j)]

/-- Explicit `Fintype` finite-sum recursion for `saturatedFrameAlgSeq` over `J`. -/
theorem saturatedFrameAlgSeq_succ_fintype [Fintype J] {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (α β : ℕ → ℝ) (u : H) (k : ℕ) :
    saturatedFrameAlgSeq hv lam α β u (k + 1) =
      let yk := saturatedFrameAlgSeq hv lam α β u k
      yk +
        α k • (∑ j : J, (unsatSet x lam u).indicator
          (fun j ↦ (⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j) j) +
        β k • (∑ j : J, (activePosSatSet x lam u yk).indicator
          (fun j ↦ (lam - ⟪yk, x j⟫_ℝ) • x j) j) +
        β k • (∑ j : J, (activeNegSatSet x lam u yk).indicator
          (fun j ↦ (-lam - ⟪yk, x j⟫_ℝ) • x j) j) := by
  classical
  rw [saturatedFrameAlgSeq_succ_finite]
  dsimp only
  have hind : ∀ (S : Set J) (f : J → H),
      (∑ j ∈ (Set.toFinite S).toFinset, f j) = ∑ j : J, S.indicator f j := by
    intro S f
    rw [← Finset.sum_indicator_subset f (Finset.subset_univ (Set.toFinite S).toFinset)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [hj]
  rw [hind, hind, hind]

/-- When `β = 0` and `α` is a constant step size `α₀`, `saturatedFrameAlgSeq` reduces identically
to the linear frame algorithm applied to `(x j)_{j ∈ unsatSet x lam u}`. -/
theorem saturatedFrameAlgSeq_beta_zero {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam α₀ : ℝ) {α β : ℕ → ℝ}
    (hα : ∀ k, α k = α₀) (hβ : ∀ k, β k = 0) (u : H) :
    saturatedFrameAlgSeq hv lam α β u = (hv.subtype (unsatSet x lam u)).frameAlgSeq α₀ u := by
  ext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [saturatedFrameAlgSeq_succ, saturatedFrameAlgStep_def, hα k, hβ k, zero_smul, zero_smul,
      add_zero, add_zero, ih, (hv.subtype (unsatSet x lam u)).frameAlgSeq_succ]
    rfl

private lemma hasSum_subtype_of_memℓp_indicator {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (S : Set J) (c : J → ℝ)
    (hc : Memℓp (S.indicator c) 2) :
    HasSum (fun j : S ↦ c j • x j) (hv.synthesisCLM ⟨S.indicator c, hc⟩) := by
  classical
  have hs := hv.hasSum_synthesisCLM ⟨S.indicator c, hc⟩
  have hind : S.indicator (fun i ↦ c i • x i) = fun i ↦ S.indicator c i • x i := by
    ext i; by_cases hi : i ∈ S <;> simp [hi]
  exact hasSum_subtype_iff_indicator.mpr (hind ▸ hs)

/-- Unified `activeUsedSet` series formula for `saturatedFrameAlgStep` when the unsaturated and
saturated weights coincide (`α = β = γ`) and `0 ≤ lam`. -/
theorem saturatedFrameAlgStep_eq_activeUsedSet {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℝ) (u y : H) :
    saturatedFrameAlgStep hv lam γ γ u y =
      y + γ • ∑' j : activeUsedSet x lam u y, (saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ) • x j := by
  set c : J → ℝ := fun j ↦ saturate lam ⟪u, x j⟫_ℝ - ⟪y, x j⟫_ℝ
  set S₀ := unsatSet x lam u
  set Sp := activePosSatSet x lam u y
  set Sn := activeNegSatSet x lam u y
  set SF := activeUsedSet x lam u y
  have hc₀ := memℓp_indicator_activeUsed hv hlam S₀ (unsatSet_subset_activeUsedSet x lam u y)
  have hcp := memℓp_indicator_activeUsed hv hlam Sp
    (Set.subset_union_left.trans Set.subset_union_right)
  have hcn := memℓp_indicator_activeUsed hv hlam Sn
    (Set.subset_union_right.trans Set.subset_union_right)
  have hcF := memℓp_indicator_activeUsed hv hlam SF Subset.rfl
  have hclm : (hv.subtype S₀).frameCLM (u - y) = hv.synthesisCLM ⟨S₀.indicator c, hc₀⟩ := by
    have hs₁ := (hv.subtype S₀).hasSum_synthesisCLM ((hv.subtype S₀).analysisCLM (u - y))
    have hs₂ := hasSum_subtype_of_memℓp_indicator hv S₀ c hc₀
    have heq : (fun j : S₀ ↦ ((hv.subtype S₀).analysisCLM (u - y) j) • x j) =
        fun j : S₀ ↦ c j • x j := by
      ext j
      rw [(hv.subtype S₀).analysisCLM_apply]
      dsimp only [c]
      rw [activeUsed_coeff_eq_unsat j.2, real_inner_comm]
    rw [heq] at hs₁
    rw [(hv.subtype S₀).frameCLM_apply]
    exact hs₁.unique hs₂
  have hpos : (∑' j : Sp, (lam - ⟪y, x j⟫_ℝ) • x j) = hv.synthesisCLM ⟨Sp.indicator c, hcp⟩ := by
    have hs := hasSum_subtype_of_memℓp_indicator hv Sp c hcp
    have heq : (fun j : Sp ↦ c j • x j) = fun j : Sp ↦ (lam - ⟪y, x j⟫_ℝ) • x j := by
      ext j; dsimp only [c]; rw [activeUsed_coeff_eq_pos hlam j.2]
    rw [heq] at hs; exact hs.tsum_eq
  have hneg : (∑' j : Sn, (-lam - ⟪y, x j⟫_ℝ) • x j) = hv.synthesisCLM ⟨Sn.indicator c, hcn⟩ := by
    have hs := hasSum_subtype_of_memℓp_indicator hv Sn c hcn
    have heq : (fun j : Sn ↦ c j • x j) = fun j : Sn ↦ (-lam - ⟪y, x j⟫_ℝ) • x j := by
      ext j; dsimp only [c]; rw [activeUsed_coeff_eq_neg hlam j.2]
    rw [heq] at hs; exact hs.tsum_eq
  have hF : (∑' j : SF, c j • x j) = hv.synthesisCLM ⟨SF.indicator c, hcF⟩ :=
    (hasSum_subtype_of_memℓp_indicator hv SF c hcF).tsum_eq
  have hlp_eq : (⟨SF.indicator c, hcF⟩ : lp (fun _ : J ↦ ℝ) 2) =
      ⟨S₀.indicator c, hc₀⟩ + ⟨Sp.indicator c, hcp⟩ + ⟨Sn.indicator c, hcn⟩ := by
    ext j
    change SF.indicator c j = S₀.indicator c j + Sp.indicator c j + Sn.indicator c j
    have hd₁ : Disjoint S₀ (Sp ∪ Sn) := disjoint_unsatSet_activeSat_union x lam u y
    have hd₂ : Disjoint Sp Sn := disjoint_activePosSatSet_activeNegSatSet x hlam u y
    have h1 := congr_fun (Set.indicator_union_of_disjoint hd₁ c) j
    have h2 := congr_fun (Set.indicator_union_of_disjoint hd₂ c) j
    rw [show SF = S₀ ∪ (Sp ∪ Sn) from rfl, h1, h2, add_assoc]
  rw [saturatedFrameAlgStep_def, hclm, hpos, hneg, hF, hlp_eq, map_add, map_add, smul_add,
    smul_add]
  abel

/-- Unified `activeUsedSet` formula for `saturatedFrameAlgSeq hv lam α β u (k + 1)` when
`α k = β k` and `0 ≤ lam`. -/
theorem saturatedFrameAlgSeq_succ_eq_activeUsedSet {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) {α β : ℕ → ℝ}
    {k : ℕ} (hαβ : α k = β k) (u : H) :
    saturatedFrameAlgSeq hv lam α β u (k + 1) =
      let yk := saturatedFrameAlgSeq hv lam α β u k
      yk + α k • ∑' j : activeUsedSet x lam u yk,
        (saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j := by
  rw [saturatedFrameAlgSeq_succ, ← hαβ, saturatedFrameAlgStep_eq_activeUsedSet hv hlam]

/-- Residual identity subtracting the unified `activeUsedSet` series when `α k = β k = 1` and
`0 ≤ lam`. -/
theorem sub_saturatedFrameAlgSeq_succ_eq_activeUsedSet {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) {α β : ℕ → ℝ}
    {k : ℕ} (hα : α k = 1) (hβ : β k = 1) (u : H) :
    u - saturatedFrameAlgSeq hv lam α β u (k + 1) =
      let yk := saturatedFrameAlgSeq hv lam α β u k
      u - yk - ∑' j : activeUsedSet x lam u yk,
        (saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j := by
  rw [saturatedFrameAlgSeq_succ_eq_activeUsedSet hv hlam (hα.trans hβ.symm) u]
  dsimp only
  rw [hα, one_smul, sub_add_eq_sub_sub]

/-- At `u = 0` with `0 < lam`, all iterates of `saturatedFrameAlgSeq` vanish. -/
theorem saturatedFrameAlgSeq_zero_target {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 < lam) (α β : ℕ → ℝ)
    (k : ℕ) : saturatedFrameAlgSeq hv lam α β (0 : H) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos_emp : activePosSatSet x lam (0 : H) 0 = ∅ := by ext j; simp [hlam.not_gt]
    have hneg_emp : activeNegSatSet x lam (0 : H) 0 = ∅ := by ext j; simp [hlam.not_gt]
    rw [saturatedFrameAlgSeq_succ, ih, saturatedFrameAlgStep_def, sub_self, map_zero, smul_zero,
      hpos_emp, hneg_emp]
    simp

end SaturatedFrameAlgorithm

/-! ### Strict one-step outperformance over the unsaturated linear frame algorithm -/

section OutperformanceTheorem

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma nontrivial_of_optimalLowerBound_lt {ι₁ ι₂ : Type*} {v₁ : ι₁ → H} {v₂ : ι₂ → H}
    (hlt : InnerProductSpace.optimalLowerBound ℝ v₁ <
      InnerProductSpace.optimalLowerBound ℝ v₂) : Nontrivial H := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exfalso
    have hemp : Metric.sphere (0 : H) 1 = ∅ := by
      ext z; rw [hsub.elim z 0]; simp
    simp [InnerProductSpace.optimalLowerBound_def, hemp] at hlt
  · exact hnt

/-- Strict one-step outperformance of the `λ`-saturated frame algorithm with ambient step size
`2 / (A + B)` (where `A` is the optimal lower frame bound of `x`) over the linear frame algorithm
restricted to `unsatSet x lam u`, whenever including the active saturated coordinates strictly
increases the optimal lower frame bound. -/
theorem exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le {x : J → H} {A B lam : ℝ}
    (hx : InnerProductSpace.IsHilbertFrame ℝ x A B)
    (hA_opt : A = InnerProductSpace.optimalLowerBound ℝ x) (hlam : 0 < lam) (u : H) (k : ℕ)
    (hlt : InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam u ↦ x j) <
      InnerProductSpace.optimalLowerBound ℝ
        (fun j : activeUsedSet x lam u
          (saturatedFrameAlgSeq hx.isBesselFamily lam (fun _ ↦ 2 / (A + B))
            (fun _ ↦ 2 / (A + B)) u k) ↦ x j)) :
    let y := saturatedFrameAlgSeq hx.isBesselFamily lam
      (fun _ ↦ 2 / (A + B)) (fun _ ↦ 2 / (A + B)) u
    let A' := InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam u ↦ x j)
    let B' := InnerProductSpace.optimalUpperBound ℝ (fun j : unsatSet x lam u ↦ x j)
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ‖u - y (k + 1)‖ ≤ (1 - ε) * linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y k‖ := by
  dsimp only
  have _ : Nontrivial H := nontrivial_of_optimalLowerBound_lt hlt
  rw [activeUsedSet_def] at hlt
  set hv := hx.isBesselFamily
  set α₀ : ℝ := 2 / (A + B)
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) u
  set yk := y k
  set S₀ := unsatSet x lam u
  set S₁ := activePosSatSet x lam u yk ∪ activeNegSatSet x lam u yk
  set A' := InnerProductSpace.optimalLowerBound ℝ (fun j : S₀ ↦ x j)
  set B' := InnerProductSpace.optimalUpperBound ℝ (fun j : S₀ ↦ x j)
  obtain ⟨hA_pos, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hx
  have hAB_pos : 0 < A + B := by linarith
  have hdisj : Disjoint S₀ S₁ := disjoint_unsatSet_activeSat_union x lam u yk
  have hfin : S₁.Finite := finite_activePosSatSet_union_activeNegSatSet hv hlam u yk
  let γ : J → ℝ := fun j ↦ (saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) / ⟪u - yk, x j⟫_ℝ
  have hγ_pos : ∀ j ∈ S₁, 0 < γ j := fun j hj ↦ (activeSat_weight_bounds hlam hj).1
  have hγ_lt : ∀ j ∈ S₁, γ j < 1 := fun j hj ↦ (activeSat_weight_bounds hlam hj).2.1
  have hγ_le : ∀ j ∈ S₁, γ j ≤ 1 := fun j hj ↦ (hγ_lt j hj).le
  have hS₁_ne : S₁.Nonempty := by
    rcases S₁.eq_empty_or_nonempty with hemp | hne
    · exfalso
      have hlt' : InnerProductSpace.optimalLowerBound ℝ (fun j : S₀ ↦ x j) <
          InnerProductSpace.optimalLowerBound ℝ (fun j : ↥(S₀ ∪ S₁) ↦ x j) := hlt
      rw [hemp, Set.union_empty] at hlt'
      exact lt_irrefl _ hlt'
    · exact hne
  obtain ⟨j₀, hj₀⟩ := hS₁_ne
  set w := InnerProductSpace.weightedUnionFamily ℝ x S₀ S₁ γ
  have hw : InnerProductSpace.IsBesselFamily ℝ w B :=
    hv.isBesselFamily_weightedUnionFamily hdisj (fun j hj ↦ (hγ_pos j hj).le) hγ_le
  set A'' := InnerProductSpace.optimalLowerBound ℝ w
  set B'' := InnerProductSpace.optimalUpperBound ℝ w
  have hA'_lt_A'' : A' < A'' :=
    hv.optimalLowerBound_lt_weightedUnionFamily hdisj hfin hγ_pos hγ_le hlt
  have hA''_le_A : A'' ≤ A := by
    rw [hA_opt]
    exact (hv.optimalLowerBound_weightedUnionFamily_le hdisj
      (fun j hj ↦ (hγ_pos j hj).le) hγ_le).trans (optimalLowerBound_subtype_le_ambient hv _)
  have hA''_lt_B : A'' < B :=
    (hv.optimalLowerBound_weightedUnionFamily_lt_optimalUpperBound hdisj
      (fun j hj ↦ (hγ_pos j hj).le) hγ_le
      ⟨j₀, hj₀, hγ_lt j₀ hj₀, (activeSat_weight_bounds hlam hj₀).2.2.1⟩).trans_le
      hv.optimalUpperBound_le
  have hB'_le_B : B' ≤ B := (hv.optimalUpperBound_subtype_le S₀).trans hv.optimalUpperBound_le
  have hB''_le_B : B'' ≤ B :=
    (hv.optimalUpperBound_weightedUnionFamily_le_ambient hdisj
      (fun j hj ↦ (hγ_pos j hj).le) hγ_le).trans hv.optimalUpperBound_le
  have hr' : linearFrameAlgRate A' B' α₀ = 1 - 2 * A' / (A + B) := by
    rw [linearFrameAlgRate_def]
    exact InnerProductSpace.frameAlgRate_two_div_add_of_le
      (hv.subtype S₀).optimalLowerBound_le_optimalUpperBound (hA'_lt_A''.le.trans hA''_le_A)
      hB'_le_B hAB_pos
  have hr'' : InnerProductSpace.frameAlgRate A'' B'' α₀ = 1 - 2 * A'' / (A + B) :=
    InnerProductSpace.frameAlgRate_two_div_add_of_le
      hw.optimalLowerBound_le_optimalUpperBound hA''_le_A hB''_le_B hAB_pos
  have hr''_pos : 0 < 1 - 2 * A'' / (A + B) :=
    sub_pos.mpr ((div_lt_one hAB_pos).mpr (by linarith))
  have hr''_lt_r' : 1 - 2 * A'' / (A + B) < 1 - 2 * A' / (A + B) := by
    linarith [div_lt_div_of_pos_right (by linarith : 2 * A' < 2 * A'') hAB_pos]
  have hr'_pos : 0 < 1 - 2 * A' / (A + B) := hr''_pos.trans hr''_lt_r'
  let ε : ℝ := 1 - (1 - 2 * A'' / (A + B)) / (1 - 2 * A' / (A + B))
  have hε_pos : 0 < ε := sub_pos.mpr ((div_lt_one hr'_pos).mpr hr''_lt_r')
  have hε_lt_one : ε < 1 := sub_lt_self 1 (div_pos hr''_pos hr'_pos)
  have hε_mul : (1 - ε) * linearFrameAlgRate A' B' α₀ =
      InnerProductSpace.frameAlgRate A'' B'' α₀ := by
    rw [hr', hr'']; dsimp only [ε]; rw [sub_sub_cancel, div_mul_cancel₀ _ hr'_pos.ne']
  have hstep_eq : u - y (k + 1) = ((1 : H →L[ℝ] H) - α₀ • hw.frameCLM) (u - yk) := by
    have hw_clm : hw.frameCLM (u - yk) =
        ∑' j : ↥(S₀ ∪ S₁), (saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j := by
      have hs₁ := hw.hasSum_synthesisCLM (hw.analysisCLM (u - yk))
      have hterm : (fun j : ↥(S₀ ∪ S₁) ↦ (hw.analysisCLM (u - yk) j) • w j) =
          fun j : ↥(S₀ ∪ S₁) ↦ (saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ) • x j := by
        ext j
        rw [hw.analysisCLM_apply]
        have hwj : w j = InnerProductSpace.weightedUnionFamily ℝ x S₀ S₁ γ j := rfl
        rcases j.2 with hj₀ | hj₁
        · have hj₀' : (j : J) ∈ S₀ := hj₀
          rw [hwj, InnerProductSpace.weightedUnionFamily_of_mem_left x γ hj₀',
            activeUsed_coeff_eq_unsat hj₀', real_inner_comm]
        · have hj₁' : (j : J) ∈ S₁ := hj₁
          have hγj := activeSat_weight_bounds hlam hj₁'
          have hγ_eq : γ j * ⟪u - yk, x j⟫_ℝ = saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ :=
            hγj.2.2.2
          rw [hwj, InnerProductSpace.weightedUnionFamily_of_mem_right x hdisj γ hj₁',
            inner_smul_left, RCLike.conj_to_real]
          dsimp only [RCLike.ofReal_real_eq_id, id_eq]
          rw [smul_smul, mul_right_comm, Real.mul_self_sqrt (hγ_pos (j : J) hj₁').le,
            real_inner_comm (u - yk) (x j), hγ_eq]
      rw [hterm] at hs₁
      rw [hw.frameCLM_apply, hs₁.tsum_eq]
    have hseq := saturatedFrameAlgSeq_succ_eq_activeUsedSet hv hlam.le
      (α := fun _ ↦ α₀) (β := fun _ ↦ α₀) (k := k) rfl u
    dsimp only at hseq
    rw [activeUsedSet_def] at hseq
    change u - saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) u (k + 1) = _
    rw [hseq, ← hw_clm, sub_add_eq_sub_sub, sub_apply, one_apply_eq_self, smul_apply]
  have hop_le : ‖(1 : H →L[ℝ] H) - α₀ • hw.frameCLM‖ ≤
      InnerProductSpace.frameAlgRate A'' B'' α₀ :=
    hw.norm_one_sub_smul_frameCLM_le (InnerProductSpace.optimalLowerBound_mul_norm_sq_le ℝ w)
      hw.tsum_le_optimalUpperBound_mul_norm_sq α₀
  refine ⟨ε, hε_pos, hε_lt_one, ?_⟩
  rw [hstep_eq, hε_mul]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop_le (norm_nonneg _))

/-- Specialization of `exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le` directly to
`hx : IsFrame x` using its canonical optimal frame bounds `optimalLowerBound ℝ x` and
`optimalUpperBound ℝ x`. -/
theorem exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le_of_isFrame {x : J → H}
    (hx : IsFrame x) {lam : ℝ} (hlam : 0 < lam) (u : H) (k : ℕ) :
    let A := InnerProductSpace.optimalLowerBound ℝ x
    let B := InnerProductSpace.optimalUpperBound ℝ x
    let hAB := Classical.choose_spec (Classical.choose_spec (isFrame_iff.mp hx))
    let y := saturatedFrameAlgSeq hAB.isBesselFamily lam
      (fun _ ↦ 2 / (A + B)) (fun _ ↦ 2 / (A + B)) u
    let A' := InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam u ↦ x j)
    let B' := InnerProductSpace.optimalUpperBound ℝ (fun j : unsatSet x lam u ↦ x j)
    A' < InnerProductSpace.optimalLowerBound ℝ (fun j : activeUsedSet x lam u (y k) ↦ x j) →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ‖u - y (k + 1)‖ ≤ (1 - ε) * linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y k‖ := by
  dsimp only
  intro hlt
  have _ : Nontrivial H := nontrivial_of_optimalLowerBound_lt hlt
  have hAB := Classical.choose_spec (Classical.choose_spec (isFrame_iff.mp hx))
  have hopt := hAB.isHilbertFrame_optimalBounds'
  rw [saturatedFrameAlgSeq_irrel hAB.isBesselFamily hopt.isBesselFamily] at hlt ⊢
  exact exists_pos_norm_sub_saturatedFrameAlgSeq_succ_le hopt rfl hlam u k hlt

private lemma optimalBounds_real_fintype {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    InnerProductSpace.optimalLowerBound ℝ v = (∑ j : ι, v j ^ 2) ∧
      InnerProductSpace.optimalUpperBound ℝ v = ∑ j : ι, v j ^ 2 := by
  have himg : ((fun z : ℝ ↦ ∑' j : ι, ‖⟪v j, z⟫_ℝ‖ ^ 2) '' Metric.sphere (0 : ℝ) 1) =
      {∑ j : ι, v j ^ 2} := by
    ext r
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨1, by simp, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      have hz2 : z ^ 2 = 1 := by
        rw [Real.norm_eq_abs] at hz
        rw [← sq_abs, hz, one_pow]
      rw [tsum_fintype]
      have heq : ∀ j : ι, ‖⟪v j, z⟫_ℝ‖ ^ 2 = v j ^ 2 := fun j ↦ by
        simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hz2, one_mul]
      simp_rw [heq]
    · rw [hr, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, sq_abs]
  rw [InnerProductSpace.optimalLowerBound_def, InnerProductSpace.optimalUpperBound_def, himg,
    csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

/-- Counterexample showing that if `A` is a valid non-optimal lower frame bound
(`A < optimalLowerBound ℝ x`), the `λ`-saturated frame algorithm with `α = β = 2 / (A + B)` can
strictly underperform the unsaturated linear frame algorithm rate
`linearFrameAlgRate A' B' (2 / (A + B))`: on `H = ℝ` with `x = ![10, 1]`, `A = 1 / 10`,
`B = 101`, `lam = 999 / 100`, `u = 1`, and `k = 0`, we have `A' = 1 < 101`,
`linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y 0‖ = 991 / 1011`, yet
`‖u - y 1‖ = 1007 / 1011 > 991 / 1011`. -/
theorem exists_nonoptimal_bounds_saturatedFrameAlg_worse :
    ∃ (x : Fin 2 → ℝ) (A B lam u : ℝ) (hx : InnerProductSpace.IsHilbertFrame ℝ x A B),
      0 < lam ∧
      (let y := saturatedFrameAlgSeq hx.isBesselFamily lam
        (fun _ ↦ 2 / (A + B)) (fun _ ↦ 2 / (A + B)) u
      let A' := InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam u ↦ x j)
      let B' := InnerProductSpace.optimalUpperBound ℝ (fun j : unsatSet x lam u ↦ x j)
      A' < InnerProductSpace.optimalLowerBound ℝ (fun j : activeUsedSet x lam u (y 0) ↦ x j) ∧
        linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y 0‖ < ‖u - y 1‖ ∧
        ¬ ∃ ε : ℝ, 0 < ε ∧
          ‖u - y 1‖ ≤ (1 - ε) * linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y 0‖) := by
  classical
  let x : Fin 2 → ℝ := ![10, 1]
  have hx : InnerProductSpace.IsHilbertFrame ℝ x (1 / 10) 101 := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun z ↦ ?_⟩
    have hsum : (∑' j : Fin 2, ‖⟪x j, z⟫_ℝ‖ ^ 2) = 101 * ‖z‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      ring
    exact ⟨Summable.of_finite, by rw [hsum]; nlinarith [sq_nonneg ‖z‖], hsum.le⟩
  refine ⟨x, 1 / 10, 101, 999 / 100, 1, hx, by norm_num, ?_⟩
  dsimp only
  set hv := hx.isBesselFamily
  set lam : ℝ := 999 / 100
  set α₀ : ℝ := 2 / (1 / 10 + 101)
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) 1
  have hunsat : unsatSet x lam 1 = {(1 : Fin 2)} := by
    ext j; fin_cases j <;> simp [x, lam, RCLike.inner_apply] <;> norm_num
  have hpos_act : activePosSatSet x lam 1 (y 0) = {(0 : Fin 2)} := by
    ext j; fin_cases j <;> simp [y, x, lam, RCLike.inner_apply] <;> norm_num
  have hneg_act : activeNegSatSet x lam 1 (y 0) = ∅ := by
    ext j; fin_cases j <;> simp [y, x, lam, RCLike.inner_apply] <;> norm_num
  have hused : activeUsedSet x lam 1 (y 0) = Set.univ :=
    activeUsedSet_zero_right x (by norm_num : (0 : ℝ) < 999 / 100) 1
  have hA' : InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam 1 ↦ x j) = 1 := by
    rw [hunsat, (optimalBounds_real_fintype _).1, Fintype.sum_unique]; norm_num [x]
  have hB' : InnerProductSpace.optimalUpperBound ℝ (fun j : unsatSet x lam 1 ↦ x j) = 1 := by
    rw [hunsat, (optimalBounds_real_fintype _).2, Fintype.sum_unique]; norm_num [x]
  have hA_used :
      InnerProductSpace.optimalLowerBound ℝ (fun j : activeUsedSet x lam 1 (y 0) ↦ x j) =
        101 := by
    rw [hused, (optimalBounds_real_fintype _).1]
    have hbij : (∑ j : (Set.univ : Set (Fin 2)), x j ^ 2) = ∑ j : Fin 2, x j ^ 2 :=
      Finset.sum_bij (fun j _ ↦ j.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun j _ ↦ ⟨⟨j, trivial⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Fin.sum_univ_two]; norm_num [x]
  have hy1 : y 1 = 2018 / 1011 := by
    have hstep := saturatedFrameAlgSeq_succ_finite hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) 1 0
    dsimp only at hstep
    have hfs_un : (Set.toFinite (unsatSet x lam 1)).toFinset = {1} := by ext j; simp [hunsat]
    have hfs_pos : (Set.toFinite (activePosSatSet x lam 1 (y 0))).toFinset = {0} := by
      ext j; simp [hpos_act]
    have hfs_neg : (Set.toFinite (activeNegSatSet x lam 1 (y 0))).toFinset = ∅ := by
      ext j; simp [hneg_act]
    rw [show saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) 1 = y from rfl,
      hfs_un, hfs_pos, hfs_neg, show y 0 = 0 from rfl, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty] at hstep
    simp only [x, α₀, lam, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial, smul_eq_mul] at hstep
    linarith
  have hrate : linearFrameAlgRate 1 1 α₀ = 991 / 1011 := by
    rw [linearFrameAlgRate_eq_max]; norm_num [α₀]
  have hnorm0 : ‖(1 : ℝ) - y 0‖ = 1 := by simp [y]
  have hnorm1 : ‖(1 : ℝ) - y 1‖ = 1007 / 1011 := by rw [hy1, Real.norm_eq_abs]; norm_num
  rw [hA', hB', hA_used, hrate, hnorm0, hnorm1]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨ε, hε, hle⟩
  linarith

end OutperformanceTheorem

/-! ### Exponential convergence on Parseval frames under `C`-stable `λ`-saturation recovery -/

section ParsevalFrameConvergence

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma frameCLM_eq_one_of_isParsevalFrame {x : J → H} {B : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) :
    hv.frameCLM = 1 := by
  obtain ⟨_, _, hbounds⟩ :=
    InnerProductSpace.isHilbertFrame_iff.mp (InnerProductSpace.isParsevalFrame_iff.mp hx)
  have hnorm : ‖(1 : H →L[ℝ] H) - (1 : ℝ) • hv.frameCLM‖ ≤
      InnerProductSpace.frameAlgRate 1 1 1 :=
    hv.norm_one_sub_smul_frameCLM_le (fun u ↦ (hbounds u).2.1) (fun u ↦ (hbounds u).2.2) 1
  rw [InnerProductSpace.frameAlgRate_def] at hnorm
  have hzero : ‖(1 : H →L[ℝ] H) - hv.frameCLM‖ ≤ 0 := by simpa using hnorm
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

/-- For any Bessel family and `0 < lam`, the first iterate `y 1` of the `λ`-saturated frame
algorithm with `α 0 = β 0 = 1` equals `hv.synthesisCLM (saturatedMeasurement x lam u)`. -/
theorem saturatedFrameAlgSeq_one_eq_synthesisCLM_saturatedMeasurement {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 < lam) {α β : ℕ → ℝ}
    (hα : α 0 = 1) (hβ : β 0 = 1) (u : H) :
    saturatedFrameAlgSeq hv lam α β u 1 = hv.synthesisCLM (saturatedMeasurement x lam u) := by
  rw [saturatedFrameAlgSeq_succ_eq_activeUsedSet hv hlam.le (hα.trans hβ.symm) u]
  dsimp only
  rw [saturatedFrameAlgSeq_zero, zero_add, hα, one_smul]
  have hcF := memℓp_indicator_activeUsed hv hlam.le (activeUsedSet x lam u 0) Subset.rfl
  rw [(hasSum_subtype_of_memℓp_indicator hv (activeUsedSet x lam u 0)
    (fun j ↦ saturate lam ⟪u, x j⟫_ℝ - ⟪(0 : H), x j⟫_ℝ) hcF).tsum_eq]
  congr 1
  ext j
  rw [saturatedMeasurement_apply hv hlam.le u j]
  change (activeUsedSet x lam u 0).indicator
    (fun i ↦ saturate lam ⟪u, x i⟫_ℝ - ⟪(0 : H), x i⟫_ℝ) j = saturate lam ⟪u, x j⟫_ℝ
  rw [activeUsedSet_zero_right x hlam u, Set.indicator_univ, inner_zero_left, sub_zero]

/-- Unconditional first-step norm bound `‖y 1‖ ≤ ‖u‖` for the `λ`-saturated frame algorithm with
unit step sizes on any Parseval frame when `0 < lam`. -/
theorem norm_saturatedFrameAlgSeq_one_le {x : J → H} {B : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 < lam) (u : H) :
    ‖saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 1‖ ≤ ‖u‖ := by
  set hv₁ := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
  have hsyn_le : ‖hv₁.synthesisCLM‖ ≤ 1 := hv₁.norm_synthesisCLM_le.trans_eq Real.sqrt_one
  have hana_le : ‖hv₁.analysisCLM‖ ≤ 1 := hv₁.norm_analysisCLM_le.trans_eq Real.sqrt_one
  rw [saturatedFrameAlgSeq_irrel hv hv₁,
    saturatedFrameAlgSeq_one_eq_synthesisCLM_saturatedMeasurement hv₁ hlam rfl rfl u,
    saturatedMeasurement_eq_saturateLp_analysisCLM hv₁]
  calc ‖hv₁.synthesisCLM (saturateLp lam (hv₁.analysisCLM u))‖
      ≤ ‖hv₁.synthesisCLM‖ * ‖saturateLp lam (hv₁.analysisCLM u)‖ :=
        hv₁.synthesisCLM.le_opNorm _
    _ ≤ ‖saturateLp lam (hv₁.analysisCLM u) - saturateLp lam 0‖ := by
        rw [saturateLp_zero_right, sub_zero]
        exact mul_le_of_le_one_left (norm_nonneg _) hsyn_le
    _ ≤ ‖hv₁.analysisCLM u - 0‖ := norm_saturateLp_sub_le lam (hv₁.analysisCLM u) 0
    _ ≤ ‖hv₁.analysisCLM‖ * ‖u‖ := by rw [sub_zero]; exact hv₁.analysisCLM.le_opNorm u
    _ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg u) hana_le

private lemma one_step_sq_contraction_of_mem {x : J → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) {C lam : ℝ} (hlam : 0 < lam) {X : Set H}
    (hstab : DoesStableSaturationRecovery x C lam X) {u : H} (hu : u ∈ X) {k : ℕ}
    (hyk : saturatedFrameAlgSeq (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily lam
      (fun _ ↦ 1) (fun _ ↦ 1) u k ∈ X) :
    let hv := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
    let y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
    ‖u - y (k + 1)‖ ^ 2 ≤ (1 - C⁻¹ ^ 2) * ‖u - y k‖ ^ 2 := by
  set hv := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
  set yk := y k
  set SF := activeUsedSet x lam u yk
  set c : J → ℝ := fun j ↦ saturate lam ⟪u, x j⟫_ℝ - ⟪yk, x j⟫_ℝ
  have hcF := memℓp_indicator_activeUsed hv hlam.le SF Subset.rfl
  let g : lp (fun _ : J ↦ ℝ) 2 := ⟨SF.indicator c, hcF⟩
  let f : lp (fun _ : J ↦ ℝ) 2 := hv.analysisCLM (u - yk) - g
  have hsyn_f : hv.synthesisCLM f = u - y (k + 1) := by
    rw [map_sub, ← hv.frameCLM_apply, frameCLM_eq_one_of_isParsevalFrame hx hv,
      one_apply_eq_self, ← (hasSum_subtype_of_memℓp_indicator hv SF c hcF).tsum_eq,
      sub_saturatedFrameAlgSeq_succ_eq_activeUsedSet hv hlam.le rfl rfl u]
  have hnorm_syn : ‖u - y (k + 1)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← hsyn_f]
    have h1 : ‖hv.synthesisCLM‖ ≤ 1 := hv.norm_synthesisCLM_le.trans_eq Real.sqrt_one
    have hle : ‖hv.synthesisCLM f‖ ≤ ‖f‖ :=
      (hv.synthesisCLM.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) h1)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hf_tsum : ‖f‖ ^ 2 = ∑' j : J, |(f : J → ℝ) j| ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
    rw [h2] at h; simpa [Real.rpow_two, Real.norm_eq_abs] using h
  have hf_sum : Summable (fun j : J ↦ |(f : J → ℝ) j| ^ 2) := by
    have h := f.prop.summable (by rw [h2]; positivity)
    rw [h2] at h; simpa [Real.rpow_two, Real.norm_eq_abs] using h
  have hsat_sum :
      Summable (fun j : J ↦ |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ| ^ 2) := by
    have h := summable_saturate_sub_sq hlam.le (hv.analysisCLM u) (hv.analysisCLM yk)
    simpa [hv.analysisCLM_apply, real_inner_comm] using h
  have hparseval_eq : (∑' j : J, ‖⟪x j, u - yk⟫_ℝ‖ ^ 2) = ‖u - yk‖ ^ 2 := by
    obtain ⟨_, _, hbounds⟩ :=
      InnerProductSpace.isHilbertFrame_iff.mp (InnerProductSpace.isParsevalFrame_iff.mp hx)
    linarith [(hbounds (u - yk)).2.1, (hbounds (u - yk)).2.2]
  have hterm : ∀ j : J,
      |(f : J → ℝ) j| ^ 2 + |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ| ^ 2 ≤
        ‖⟪x j, u - yk⟫_ℝ‖ ^ 2 := by
    intro j
    have hfj : (f : J → ℝ) j = ⟪u - yk, x j⟫_ℝ - SF.indicator c j := by
      change (hv.analysisCLM (u - yk) : J → ℝ) j - SF.indicator c j = _
      rw [hv.analysisCLM_apply, real_inner_comm]
    rw [hfj, Real.norm_eq_abs, real_inner_comm (u - yk) (x j), sq_abs, sq_abs, sq_abs]
    by_cases hj : j ∈ SF
    · rw [Set.indicator_of_mem hj]
      have hprod := activeUsed_mul_diff_nonneg hlam.le hj
      have hsat_idem : saturate lam (saturate lam ⟪u, x j⟫_ℝ) = saturate lam ⟪u, x j⟫_ℝ :=
        saturate_of_abs_le (abs_saturate_le hlam.le _)
      have hlip : |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ| ≤ |c j| := by
        dsimp only [c]; conv_lhs => rw [← hsat_idem]
        exact abs_saturate_sub_saturate_le hlam.le _ _
      have hsq_lip : (saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ) ^ 2 ≤ c j ^ 2 := by
        rw [← sq_abs, ← sq_abs (c j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      dsimp only [c] at hsq_lip ⊢
      nlinarith
    · rw [Set.indicator_of_notMem hj, sub_zero, saturate_eq_outside_activeUsedSet hlam.le hj,
        sub_self]
      ring_nf; exact le_rfl
  have hsum_le : ‖f‖ ^ 2 +
      (∑' j : J, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ| ^ 2) ≤ ‖u - yk‖ ^ 2 := by
    rw [hf_tsum, ← hf_sum.tsum_add hsat_sum, ← hparseval_eq]
    exact (hf_sum.add hsat_sum).tsum_le_tsum hterm (hv.summable (u - yk))
  have hinv_le : C⁻¹ ^ 2 * ‖u - yk‖ ^ 2 ≤
      ∑' j : J, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪yk, x j⟫_ℝ| ^ 2 := by
    rw [inv_pow]
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hstab.pos)).mpr
      (hstab.norm_sub_sq_le_tsum hv hlam.le hu hyk)
  linarith

omit [CompleteSpace H] in
private lemma one_le_const_of_parseval_stable {x : J → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) {C lam : ℝ} {u : H}
    (hu0 : u ≠ 0)
    (hstab : DoesStableSaturationRecovery x C lam ((2 * ‖u‖) • Metric.closedBall (0 : H) 1)) :
    1 ≤ C := by
  set hv := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hball_eq : (2 * ‖u‖) • Metric.closedBall (0 : H) 1 = Metric.closedBall (0 : H) (2 * ‖u‖) :=
    smul_closedBall_zero_one (by positivity)
  have hu_mem : u ∈ (2 * ‖u‖) • Metric.closedBall (0 : H) 1 := by
    rw [hball_eq, Metric.mem_closedBall, dist_zero_right]; linarith
  have h0_mem : (0 : H) ∈ (2 * ‖u‖) • Metric.closedBall (0 : H) 1 := by
    rw [hball_eq, Metric.mem_closedBall, dist_zero_right, norm_zero]; positivity
  have hle := hstab.norm_sub_le hu_mem h0_mem
  rw [sub_zero, saturatedMeasurement_eq_saturateLp_analysisCLM hv,
    saturatedMeasurement_eq_saturateLp_analysisCLM hv, map_zero] at hle
  have hana_le : ‖hv.analysisCLM‖ ≤ 1 := hv.norm_analysisCLM_le.trans_eq Real.sqrt_one
  have hsat_le : ‖saturateLp lam (hv.analysisCLM u) - saturateLp lam 0‖ ≤ ‖u‖ :=
    (norm_saturateLp_sub_le lam (hv.analysisCLM u) 0).trans
      (by
        rw [sub_zero]
        exact (hv.analysisCLM.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hana_le))
  have hmul : ‖u‖ ≤ C * ‖u‖ := hle.trans (mul_le_mul_of_nonneg_left hsat_le hstab.pos.le)
  exact (le_mul_iff_one_le_left hu_pos).mp hmul

private lemma parseval_joint_contraction_and_bound {x : J → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) {C lam : ℝ} (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam ((2 * ‖u‖) • Metric.closedBall (0 : H) 1))
    (k : ℕ) :
    let hv := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
    let y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
    ‖u - y k‖ ≤ (1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2) * ‖u‖ ∧
      ‖u - y (k + 1)‖ ^ 2 ≤ (1 - C⁻¹ ^ 2) * ‖u - y k‖ ^ 2 := by
  dsimp only
  set hv := (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
  rcases eq_or_ne u 0 with rfl | hu0
  · have hyk : y k = 0 := saturatedFrameAlgSeq_zero_target hv hlam _ _ k
    have hyk1 : y (k + 1) = 0 := saturatedFrameAlgSeq_zero_target hv hlam _ _ (k + 1)
    rw [hyk, hyk1]
    simp
  · have h1C : 1 ≤ C := one_le_const_of_parseval_stable hx hu0 hstab
    have hC_pos : 0 < C := zero_lt_one.trans_le h1C
    have hr_nonneg : 0 ≤ 1 - C⁻¹ ^ 2 := by
      have hinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1C
      nlinarith [inv_nonneg.mpr hC_pos.le]
    have hr_lt_one : 1 - C⁻¹ ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos (inv_pos.mpr hC_pos))
    have hball_eq : (2 * ‖u‖) • Metric.closedBall (0 : H) 1 =
        Metric.closedBall (0 : H) (2 * ‖u‖) := smul_closedBall_zero_one (by positivity)
    have hu_mem : u ∈ (2 * ‖u‖) • Metric.closedBall (0 : H) 1 := by
      rw [hball_eq, Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg u]
    induction k with
    | zero =>
      have hy0_mem : y 0 ∈ (2 * ‖u‖) • Metric.closedBall (0 : H) 1 := by
        rw [hball_eq, Metric.mem_closedBall, dist_zero_right]; simp [y, norm_nonneg u]
      have hy0 : y 0 = 0 := rfl
      exact ⟨by rw [hy0]; simp, one_step_sq_contraction_of_mem hx hlam hstab hu_mem hy0_mem⟩
    | succ k ih =>
      obtain ⟨hbound_k, hstep_k⟩ := ih
      have hrpow_le_one : (1 - C⁻¹ ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one hr_nonneg hr_lt_one.le (by positivity)
      have hbound_k1 : ‖u - y (k + 1)‖ ≤ (1 - C⁻¹ ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) * ‖u‖ := by
        rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
        · rw [← hr0] at hstep_k ⊢
          rw [zero_mul] at hstep_k
          have hnorm0 : ‖u - y (k + 1)‖ = 0 := sq_eq_zero_iff.mp
            (le_antisymm hstep_k (sq_nonneg _))
          have hexp_ne : (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
          rw [hnorm0, Real.zero_rpow hexp_ne, zero_mul]
        · have hsqrt_step : ‖u - y (k + 1)‖ ≤ (1 - C⁻¹ ^ 2) ^ (1 / 2 : ℝ) * ‖u - y k‖ := by
            have h1 := Real.sqrt_le_sqrt hstep_k
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hr_nonneg,
              Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow] at h1
            exact h1
          calc ‖u - y (k + 1)‖
              ≤ (1 - C⁻¹ ^ 2) ^ (1 / 2 : ℝ) * ‖u - y k‖ := hsqrt_step
            _ ≤ (1 - C⁻¹ ^ 2) ^ (1 / 2 : ℝ) * ((1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2) * ‖u‖) :=
                mul_le_mul_of_nonneg_left hbound_k (Real.rpow_nonneg hr_nonneg _)
            _ = ((1 - C⁻¹ ^ 2) ^ (1 / 2 : ℝ) * (1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2)) * ‖u‖ := by ring
            _ = (1 - C⁻¹ ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) * ‖u‖ := by
                rw [← Real.rpow_add hr_pos]; congr 2; push_cast; ring
      have hyk1_mem : y (k + 1) ∈ (2 * ‖u‖) • Metric.closedBall (0 : H) 1 := by
        rw [hball_eq, Metric.mem_closedBall, dist_zero_right]
        have hle_u : ‖u - y (k + 1)‖ ≤ ‖u‖ :=
          hbound_k1.trans (mul_le_of_le_one_left (norm_nonneg u) hrpow_le_one)
        have htri : ‖y (k + 1)‖ ≤ ‖u‖ + ‖u - y (k + 1)‖ := by
          simpa [sub_sub_cancel] using norm_sub_le u (u - y (k + 1))
        linarith
      exact ⟨hbound_k1, one_step_sq_contraction_of_mem hx hlam hstab hu_mem hyk1_mem⟩

/-- One-step squared residual contraction `‖u - y_{k+1}‖ ^ 2 ≤ (1 - C⁻¹ ^ 2) * ‖u - y_k‖ ^ 2`
for the `λ`-saturated frame algorithm with unit step sizes on a Parseval frame doing `C`-stable
`λ`-saturation recovery on `(2 * ‖u‖) • Metric.closedBall (0 : H) 1`. -/
theorem norm_sub_saturatedFrameAlgSeq_succ_sq_le {x : J → H} {B C lam : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam ((2 * ‖u‖) • Metric.closedBall (0 : H) 1))
    (k : ℕ) :
    let y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
    ‖u - y (k + 1)‖ ^ 2 ≤ (1 - C⁻¹ ^ 2) * ‖u - y k‖ ^ 2 := by
  dsimp only
  rw [saturatedFrameAlgSeq_irrel hv (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily]
  exact (parseval_joint_contraction_and_bound hx hlam u hstab k).2

/-- Exponential residual bound `‖u - y_k‖ ≤ (1 - C⁻¹ ^ 2) ^ (k / 2) * ‖u‖` for the `λ`-saturated
frame algorithm with unit step sizes on a Parseval frame doing `C`-stable `λ`-saturation recovery
on `(2 * ‖u‖) • Metric.closedBall (0 : H) 1`. -/
theorem norm_sub_saturatedFrameAlgSeq_le {x : J → H} {B C lam : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam ((2 * ‖u‖) • Metric.closedBall (0 : H) 1))
    (k : ℕ) :
    ‖u - saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u k‖ ≤
      (1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2) * ‖u‖ := by
  rw [saturatedFrameAlgSeq_irrel hv (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily]
  exact (parseval_joint_contraction_and_bound hx hlam u hstab k).1

/-- Wrapper for `norm_sub_saturatedFrameAlgSeq_le` stated on
`Metric.closedBall (0 : H) (2 * ‖u‖)`. -/
theorem norm_sub_saturatedFrameAlgSeq_le_closedBall {x : J → H} {B C lam : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam (Metric.closedBall (0 : H) (2 * ‖u‖)))
    (k : ℕ) :
    ‖u - saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u k‖ ≤
      (1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2) * ‖u‖ := by
  rw [← smul_closedBall_zero_one (by positivity : 0 ≤ 2 * ‖u‖)] at hstab
  exact norm_sub_saturatedFrameAlgSeq_le hx hv hlam u hstab k

/-- Strong convergence `y_k → u` of the `λ`-saturated frame algorithm with unit step sizes on a
Parseval frame doing `C`-stable `λ`-saturation recovery on
`(2 * ‖u‖) • Metric.closedBall (0 : H) 1`. -/
theorem tendsto_saturatedFrameAlgSeq {x : J → H} {B C lam : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam ((2 * ‖u‖) • Metric.closedBall (0 : H) 1)) :
    Tendsto (saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u) atTop (nhds u) := by
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
  rcases eq_or_ne u 0 with rfl | hu0
  · have heq : y = fun _ ↦ (0 : H) :=
      funext (saturatedFrameAlgSeq_zero_target hv hlam _ _)
    rw [heq]
    exact tendsto_const_nhds
  · have h1C : 1 ≤ C := one_le_const_of_parseval_stable hx hu0 hstab
    have hC_pos : 0 < C := zero_lt_one.trans_le h1C
    have hr_nonneg : 0 ≤ 1 - C⁻¹ ^ 2 := by
      have hinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1C
      nlinarith [inv_nonneg.mpr hC_pos.le]
    have hr_lt_one : 1 - C⁻¹ ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos (inv_pos.mpr hC_pos))
    set q : ℝ := √(1 - C⁻¹ ^ 2)
    have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
    have hq_lt_one : q < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr_nonneg hr_lt_one
    have hpow_tend : Tendsto (fun k : ℕ ↦ q ^ k * ‖u‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ‖u‖
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow_tend)
    rw [norm_sub_rev]
    refine (norm_sub_saturatedFrameAlgSeq_le hx hv hlam u hstab k).trans_eq ?_
    congr 1
    have hq_pow : q ^ k = (1 - C⁻¹ ^ 2) ^ ((k : ℝ) / 2) := by
      rw [show q = (1 - C⁻¹ ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_natCast, ← Real.rpow_mul hr_nonneg]
      congr 1; ring
    exact hq_pow.symm

/-- Wrapper for `tendsto_saturatedFrameAlgSeq` stated on `Metric.closedBall (0 : H) (2 * ‖u‖)`. -/
theorem tendsto_saturatedFrameAlgSeq_closedBall {x : J → H} {B C lam : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (hlam : 0 < lam) (u : H)
    (hstab : DoesStableSaturationRecovery x C lam (Metric.closedBall (0 : H) (2 * ‖u‖))) :
    Tendsto (saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u) atTop (nhds u) := by
  rw [← smul_closedBall_zero_one (by positivity : 0 ≤ 2 * ‖u‖)] at hstab
  exact tendsto_saturatedFrameAlgSeq hx hv hlam u hstab

end ParsevalFrameConvergence

end Papers.arxiv_2402_03237
