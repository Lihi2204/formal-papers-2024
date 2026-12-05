module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_14811.SetInterpolationSuff

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Separating Hyperplane Algorithms as an SDP and Minimax Optimal Stopping Time

Formalization of Section 4 and Appendix B of
`arXiv:2410.14811`: the separating hyperplane oracle `SH_C(x)`, general lower-triangular
(`Eqn:SH-general-step`) and constant-stepsize (`Eqn:SH-constant-step`) separating hyperplane
methods, exact and slack-sandwiched QCQP reformulations (`Eqn:OptSH-QCQP`), Gram-matrix SDP
reformulations (`Eqn:SDP_SH`), and minimax optimal stopping guarantees and lower bounds
(`Thm:SH-minimax-optimal`).

## Main declarations

- `Papers.arxiv_2410_14811.sepHyperplaneSet_nonempty_of_notMem`,
  `Papers.arxiv_2410_14811.sepHyperplaneSet_nonempty_iff_notMem_interior`
- `Papers.arxiv_2410_14811.shIterates`, `Papers.arxiv_2410_14811.constStepMatrix`,
  `Papers.arxiv_2410_14811.shOracleIterates`
- `Papers.arxiv_2410_14811.SHStoppingPEP`, `Papers.arxiv_2410_14811.SHInterpQCQP`,
  `Papers.arxiv_2410_14811.SHSquaredQCQP`,
  `Papers.arxiv_2410_14811.shStoppingPEP_iff_shInterpQCQP_of_noSlack`,
  `Papers.arxiv_2410_14811.shStoppingPEP_top_iff_shSquaredQCQP`
- `Papers.arxiv_2410_14811.SHSDP`, `Papers.arxiv_2410_14811.SHUnifiedSDP`,
  `Papers.arxiv_2410_14811.shStoppingPEP_top_iff_exists_shUnifiedSDP`,
  `Papers.arxiv_2410_14811.shStoppingPEP_top_iff_exists_shSDP`
- `Papers.arxiv_2410_14811.shOptStepsize`, `Papers.arxiv_2410_14811.shMaxIter`,
  `Papers.arxiv_2410_14811.sh_const_step_halts_le_shMaxIter`,
  `Papers.arxiv_2410_14811.sh_minimax_lower_bound`,
  `Papers.arxiv_2410_14811.thm_sh_minimax_optimal`

## Source correspondence

- `SeparatingHyperplane.tex`:
  `SH_C(x)`, `\label{Thm:SH-minimax-optimal}`.
- `Appendix.tex`:
  `\label{App:SH-SDP-reformulation}`, `\label{App:SH-minimax-optimal-proof}`.

## Formalization Notes

None in this module.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2410_14811

section SeparatingHyperplaneOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any point admitting a unit separating hyperplane direction lies outside `interior C`. -/
theorem notMem_interior_of_mem_sepHyperplaneSet {C : Set E} {x n : E}
    (hn : n ∈ sepHyperplaneSet C x) : x ∉ interior C := by
  intro hx; rw [mem_sepHyperplaneSet_iff] at hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hy : x + (ε / 2) • n ∈ C := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le, hn.1, mul_one]
    exact half_lt_self hε
  have hineq := hn.2 _ hy
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1] at hineq
  linarith

/-- At every interior point `x ∈ interior C`, `sepHyperplaneSet C x` is empty. -/
@[simp] theorem sepHyperplaneSet_eq_empty_of_mem_interior {C : Set E} {x : E}
    (hx : x ∈ interior C) : sepHyperplaneSet C x = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hn ↦ notMem_interior_of_mem_sepHyperplaneSet hn hx

/-- For nonempty closed convex `C` and `x ∉ C`, `unitVec (x - metricProj C x) ∈ SH_C(x)`. -/
theorem unitVec_sub_metricProj_mem_sepHyperplaneSet [CompleteSpace E] {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) {x : E} (hx : x ∉ C) :
    unitVec (x - Optimization.metricProj C x) ∈ sepHyperplaneSet C x := by
  set p : E := Optimization.metricProj C x
  have hp : p ∈ C := Optimization.metricProj_mem hne hcl hcv x
  have hne_zero : x - p ≠ 0 := fun h ↦ hx (sub_eq_zero.1 h ▸ hp)
  refine mem_sepHyperplaneSet_iff.2 ⟨norm_unitVec hne_zero, fun y hy ↦ ?_⟩
  rw [unitVec_def, real_inner_smul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) ?_
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hcl hcv x hy
  rw [show y - x = (y - p) - (x - p) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (x - p)]

/-- If `C` is nonempty, closed, and convex in a Hilbert space `E` and `x ∉ C`, then
`sepHyperplaneSet C x` is nonempty. -/
theorem sepHyperplaneSet_nonempty_of_notMem [CompleteSpace E] {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) {x : E} (hx : x ∉ C) :
    (sepHyperplaneSet C x).Nonempty :=
  ⟨unitVec (x - Optimization.metricProj C x),
    unitVec_sub_metricProj_mem_sepHyperplaneSet hne hcl hcv hx⟩

/-- In a nontrivial finite-dimensional space, `SH_C(x).Nonempty ↔ x ∉ interior C` for closed
convex `C` (`SeparatingHyperplane.tex`, Section 4). -/
theorem sepHyperplaneSet_nonempty_iff_notMem_interior [FiniteDimensional ℝ E] [Nontrivial E]
    {C : Set E} (hcl : IsClosed C) (hcv : Convex ℝ C) {x : E} :
    (sepHyperplaneSet C x).Nonempty ↔ x ∉ interior C := by
  refine ⟨fun ⟨_, hn⟩ ↦ notMem_interior_of_mem_sepHyperplaneSet hn, fun hx_not ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨u, hu⟩ := exists_ne (0 : E); exact ⟨unitVec u, by simp [norm_unitVec hu]⟩
  · have hex_out : ∀ m : ℕ, ∃ ym : E, ‖ym - x‖ < ((m : ℝ) + 1)⁻¹ ∧ ym ∉ C := fun m ↦ by
      by_contra hall; push Not at hall; apply hx_not
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      exact ⟨((m : ℝ) + 1)⁻¹, by positivity, fun y hy ↦ hall y (by simpa [dist_eq_norm] using hy)⟩
    choose ym hym_dist hym_not using hex_out
    choose nm hnm using fun m ↦ sepHyperplaneSet_nonempty_of_notMem hne hcl hcv (hym_not m)
    obtain ⟨n, hn_sph, φ, hφ, hn_lim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq fun m ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using (mem_sepHyperplaneSet_iff.1 (hnm m)).1
    rw [Metric.mem_sphere, dist_zero_right] at hn_sph
    have hy_lim : Tendsto (ym ∘ φ) atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hym_dist (φ m)).le)
        (h1.comp hφ.tendsto_atTop)
    refine ⟨n, mem_sepHyperplaneSet_iff.2 ⟨hn_sph, fun y hy ↦ ?_⟩⟩
    exact le_of_tendsto (hn_lim.inner (tendsto_const_nhds.sub hy_lim))
      (Eventually.of_forall fun m ↦ (mem_sepHyperplaneSet_iff.1 (hnm (φ m))).2 y hy)

/-- A unit normal `n ∈ N_C(z)` satisfying `⟪n, z - x⟫ ≤ 0` belongs to `sepHyperplaneSet C x`. -/
theorem mem_sepHyperplaneSet_of_mem_normalCone {C : Set E} {x z n : E}
    (hn1 : ‖n‖ = 1) (hcone : n ∈ Optimization.normalCone C z) (hzx : ⟪n, z - x⟫_ℝ ≤ 0) :
    n ∈ sepHyperplaneSet C x :=
  mem_sepHyperplaneSet_iff.2 ⟨hn1, fun y hy ↦ by
    rw [show y - x = (y - z) + (z - x) by abel, inner_add_right]; linarith [hcone.2 y hy]⟩

/-- On nonempty compact `C`, every `n ∈ SH_C(x)` lies in `N_C(z)` at some `z ∈ C` with
`⟪n, z - x⟫ ≤ 0`. -/
theorem exists_mem_normalCone_of_mem_sepHyperplaneSet {C : Set E}
    (hcomp : IsCompact C) (hne : C.Nonempty) {x n : E} (hn : n ∈ sepHyperplaneSet C x) :
    ∃ z ∈ C, n ∈ Optimization.normalCone C z ∧ ⟪n, z - x⟫_ℝ ≤ 0 := by
  rw [mem_sepHyperplaneSet_iff] at hn
  obtain ⟨z, hzC, hz_max⟩ :=
    hcomp.exists_isMaxOn hne (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  refine ⟨z, hzC, ⟨hzC, fun y hy ↦ ?_⟩, hn.2 z hzC⟩
  have hle : ⟪n, y⟫_ℝ ≤ ⟪n, z⟫_ℝ := hz_max hy
  rw [inner_sub_right]; linarith

end SeparatingHyperplaneOracle

section IterationDefs

/-- Iterates of `x_{i+1} = x_i - ∑_{j ≤ i} H_{i,j} • n_j` (`Eqn:SH-general-step`). -/
def shIterates {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (x₀ : M) (n : Fin N → M) (k : Fin (N + 1)) : M :=
  Fin.induction x₀ (fun i cur ↦ cur - ∑ j ∈ Finset.Iic i, H i j • n j) k

theorem shIterates_def {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (x₀ : M) (n : Fin N → M) (k : Fin (N + 1)) :
    shIterates H x₀ n k =
      Fin.induction x₀ (fun i cur ↦ cur - ∑ j ∈ Finset.Iic i, H i j • n j) k := by rfl

@[simp] theorem shIterates_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (x₀ : M) (n : Fin N → M) : shIterates H x₀ n 0 = x₀ := by rfl

@[simp] theorem shIterates_succ {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (x₀ : M) (n : Fin N → M) (i : Fin N) :
    shIterates H x₀ n i.succ =
      shIterates H x₀ n i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j := by rfl

/-- Characterization of a trajectory `x : Fin (N + 1) → M` satisfying `Eqn:SH-general-step`. -/
theorem eq_shIterates_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℝ} {x : Fin (N + 1) → M} {n : Fin N → M} :
    x = shIterates H (x 0) n ↔
      ∀ i : Fin N, x i.succ = x i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j := by
  refine ⟨fun hEq i ↦ by conv_lhs => rw [hEq]; rw [shIterates_succ, ← hEq], fun hrec ↦ ?_⟩
  ext k; refine Fin.induction (by rw [shIterates_zero]) (fun i ih ↦ ?_) k
  rw [hrec i, shIterates_succ, ih]

/-- Diagonal step-size matrix `diag(h, ..., h)` for `Eqn:SH-constant-step`. -/
def constStepMatrix (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun _ ↦ h

theorem constStepMatrix_def (N : ℕ) (h : ℝ) :
    constStepMatrix N h = Matrix.diagonal fun _ ↦ h := by rfl

@[simp] theorem constStepMatrix_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    constStepMatrix N h i j = if i = j then h else 0 := by
  rw [constStepMatrix_def, Matrix.diagonal_apply]

/-- Under `constStepMatrix N h`, `shIterates` reduces to `x_{i+1} = x_i - h • n_i`. -/
theorem shIterates_constStepMatrix_succ {M : Type*} [AddCommGroup M] [Module ℝ M]
    {N : ℕ} (h : ℝ) (x₀ : M) (n : Fin N → M) (i : Fin N) :
    shIterates (constStepMatrix N h) x₀ n i.succ =
      shIterates (constStepMatrix N h) x₀ n i.castSucc - h • n i := by simp

/-- Minimax optimal constant stepsize `h = max δ (1 / β)` (`SeparatingHyperplane.tex`, line 51). -/
noncomputable def shOptStepsize (β : ℝ≥0∞) (δ : ℝ) : ℝ := max δ β⁻¹.toReal

theorem shOptStepsize_def (β : ℝ≥0∞) (δ : ℝ) : shOptStepsize β δ = max δ β⁻¹.toReal := by rfl

@[simp] theorem shOptStepsize_top {δ : ℝ} (hδ : 0 ≤ δ) : shOptStepsize ⊤ δ = δ := by
  rw [shOptStepsize_def, ENNReal.inv_top, ENNReal.toReal_zero, max_eq_left hδ]

/-- Minimax optimal worst-case iteration bound `N_max = ⌊(R + h - δ)^2 / h^2⌋`
(`Thm:SH-minimax-optimal`). -/
noncomputable def shMaxIter (β : ℝ≥0∞) (δ R : ℝ) : ℕ :=
  Nat.floor ((R + shOptStepsize β δ - δ) ^ 2 / (shOptStepsize β δ) ^ 2)

theorem shMaxIter_def (β : ℝ≥0∞) (δ R : ℝ) :
    shMaxIter β δ R =
      Nat.floor ((R + shOptStepsize β δ - δ) ^ 2 / (shOptStepsize β δ) ^ 2) := by rfl

@[simp] theorem shMaxIter_top {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ) :
    shMaxIter ⊤ δ R = Nat.floor (R ^ 2 / δ ^ 2) := by
  rw [shMaxIter_def, shOptStepsize_top hδ, add_sub_cancel_right]

end IterationDefs

section BallHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma normalCone_closedBall_eq {c z n : E} {r : ℝ} (hr : 0 ≤ r)
    (hn : n ∈ Optimization.normalCone (Metric.closedBall c r) z) (hn1 : ‖n‖ = 1) :
    z - c = r • n := by
  have hz : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hn.1
  have hy : c + r • n ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hn1, mul_one]
  have hineq := hn.2 _ hy
  rw [show c + r • n - z = r • n - (z - c) by abel, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn1] at hineq
  have hcomm : ⟪z - c, n⟫_ℝ = ⟪n, z - c⟫_ℝ := real_inner_comm _ _
  have hsq : ‖(z - c) - r • n‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hcomm, norm_smul, Real.norm_of_nonneg hr, hn1,
      mul_one]; nlinarith [norm_nonneg (z - c)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg ((z - c) - r • n)]))

private lemma isSmoothSet_closedBall_of_le {β : ℝ≥0∞} (hβ₀ : β ≠ 0) {c : E} {r : ℝ}
    (hr : β⁻¹.toReal ≤ r) : IsSmoothSet β (Metric.closedBall c r) := by
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg.trans hr
  rw [isSmoothSet_iff_of_ne_zero hβ₀, ← ENNReal.toReal_inv]
  refine ⟨⟨c, Metric.mem_closedBall_self hr_nn⟩, isClosed_closedBall, convex_closedBall c r,
    fun z _ n hn hn1 y hy ↦ ?_⟩
  have hzc := normalCone_closedBall_eq hr_nn hn hn1
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  rw [show y - c = (y - (z - β⁻¹.toReal • n)) + (r - β⁻¹.toReal) • n by
    calc y - c = y - z + (z - c) := by abel
      _ = (y - (z - β⁻¹.toReal • n)) + (r - β⁻¹.toReal) • n := by rw [hzc]; module]
  exact (norm_add_le _ _).trans ((add_le_add hy (by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr), hn1, mul_one])).trans_eq
    (add_sub_cancel _ _))

private lemma inSetClass_closedBall_of_bounds {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0)
    {c : E} {r : ℝ} (hr_pos : 0 < r) (hr_sm : β⁻¹.toReal ≤ r) (hr_sc : ENNReal.ofReal r ≤ α⁻¹)
    (hD : D = ⊤ ∨ 2 * r ≤ D.toReal) : InSetClass α β D (Metric.closedBall c r) := by
  have hsm : IsSmoothSet β (Metric.closedBall c r) := isSmoothSet_closedBall_of_le hβ₀ hr_sm
  have hsc : IsStronglyConvexSet α (Metric.closedBall c r) := by
    by_cases hα₀ : α = 0
    · subst hα₀; exact isStronglyConvexSet_zero_iff.2
        ⟨⟨c, Metric.mem_closedBall_self hr_pos.le⟩, isClosed_closedBall, convex_closedBall c r⟩
    · have hαi_t : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hα₀
      have hαt : α ≠ ⊤ := fun ht ↦ by
        subst ht; simp only [ENNReal.inv_top, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hr_sc
        linarith
      have hr_le_rα : r ≤ α.toReal⁻¹ := by
        rw [← ENNReal.toReal_inv]; exact (ENNReal.ofReal_le_iff_le_toReal hαi_t).1 hr_sc
      rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt]
      refine ⟨⟨c, Metric.mem_closedBall_self hr_pos.le⟩, isClosed_closedBall,
        convex_closedBall c r, fun z _ n hn hn1 y hy ↦ ?_⟩
      have hzc := normalCone_closedBall_eq hr_pos.le hn hn1
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      rw [show y - (z - α.toReal⁻¹ • n) = (y - c) + (α.toReal⁻¹ - r) • n by
        calc y - (z - α.toReal⁻¹ • n) = (y - c) - (z - c) + α.toReal⁻¹ • n := by abel
          _ = (y - c) + (α.toReal⁻¹ - r) • n := by rw [hzc]; module]
      exact (norm_add_le _ _).trans ((add_le_add hy (by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr_le_rα), hn1, mul_one])).trans_eq
        (add_sub_cancel _ _))
  exact inSetClass_iff.2 ⟨hsc, hsm, hD.imp id fun hD' ↦ ⟨isBounded_closedBall,
    (Metric.diam_le_of_subset_closedBall hr_pos.le Subset.rfl).trans hD'⟩⟩

/-- **Inscribed `h`-ball lemma (`Appendix.tex`, `App:SH-minimax-optimal-proof`, lines 84–92)**:
for any `β`-smooth set `C` (`β ≠ 0`) and `q ∈ deltaInterior δ C` (`0 ≤ δ`), there exists `qHat`
such that `closedBall qHat h ⊆ C` and `‖qHat - q‖ ≤ h - δ`, where `h = shOptStepsize β δ`. -/
theorem exists_closedBall_shOptStepsize_subset [FiniteDimensional ℝ E]
    {β : ℝ≥0∞} (hβ₀ : β ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) {C : Set E}
    (hSm : IsSmoothSet β C) {q : E} (hq : q ∈ deltaInterior δ C) :
    ∃ qHat : E, Metric.closedBall qHat (shOptStepsize β δ) ⊆ C ∧
      ‖qHat - q‖ ≤ shOptStepsize β δ - δ := by
  let rSm : ℝ := β⁻¹.toReal
  rcases le_or_gt rSm δ with hrδ | hδr
  · have hh : shOptStepsize β δ = δ := by rw [shOptStepsize_def]; exact max_eq_left hrδ
    exact ⟨q, by rw [hh]; exact mem_deltaInterior_iff.1 hq, by simp [hh]⟩
  · have hh : shOptStepsize β δ = rSm := by rw [shOptStepsize_def]; exact max_eq_right hδr.le
    have hSm' := hSm; rw [isSmoothSet_def] at hSm'
    obtain ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hC₀_eq⟩ :=
      ((isSmoothSet_tfae hβ₀ hSm'.1 hSm'.2.1 hSm'.2.2.1).out 1 3).1 hSm
    set qHat : E := Optimization.metricProj C₀ q
    have hqHat : qHat ∈ C₀ := Optimization.metricProj_mem hC₀_ne hC₀_cl hC₀_cv q
    have hball : Metric.closedBall qHat rSm ⊆ C := fun y hy ↦ by
      rw [← hC₀_eq]; rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact ⟨qHat, hqHat, y - qHat, mem_closedBall_zero_iff.2 hy, add_sub_cancel qHat y⟩
    refine ⟨qHat, by rwa [hh], ?_⟩; rw [hh, norm_sub_rev]
    by_cases hqC₀ : q ∈ C₀
    · rw [show qHat = q from Optimization.metricProj_eq_self hqC₀, sub_self, norm_zero]; linarith
    · have hqw_ne : q - qHat ≠ 0 := fun h ↦ hqC₀ (sub_eq_zero.1 h ▸ hqHat)
      have hd_pos : 0 < ‖q - qHat‖ := norm_pos_iff.2 hqw_ne
      set ζ : E := unitVec (q - qHat); have hζ1 : ‖ζ‖ = 1 := norm_unitVec hqw_ne
      have hmem : q + δ • ζ ∈ C := (mem_deltaInterior_iff.1 hq) <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ, hζ1, mul_one]
      rcases Set.mem_add.1 (hC₀_eq.symm ▸ hmem) with ⟨c, hc, u, hu, hcu⟩
      rw [mem_closedBall_zero_iff] at hu
      have hvi : ⟪ζ, c - qHat⟫_ℝ ≤ 0 := by
        rw [show ζ = ‖q - qHat‖⁻¹ • (q - qHat) from unitVec_def _, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
          (Optimization.inner_sub_metricProj_le_zero hC₀_ne hC₀_cl hC₀_cv q hc)
      have hcs : ⟪ζ, u⟫_ℝ ≤ rSm := (real_inner_le_norm ζ u).trans (by rw [hζ1, one_mul]; exact hu)
      have hident : ⟪ζ, c - qHat⟫_ℝ + ⟪ζ, u⟫_ℝ = ‖q - qHat‖ + δ := by
        rw [← inner_add_right, show (c - qHat) + u = (q - qHat) + δ • ζ by
          calc (c - qHat) + u = (c + u) - qHat := by abel
            _ = (q - qHat) + δ • ζ := by rw [hcu]; abel,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hζ1]
        have h2 : ⟪ζ, q - qHat⟫_ℝ = ‖q - qHat‖ := by
          rw [show ζ = ‖q - qHat‖⁻¹ • (q - qHat) from unitVec_def _, real_inner_smul_left,
            real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
        rw [h2]; ring
      linarith

end BallHelpers

section QCQPReformulation

/-- Infinite-dimensional PEP decision problem asking whether method `H` can fail to reach
`interior C` across `x_0, ..., x_N` on `C ∈ C_{α, β, D}` (`SeparatingHyperplane.tex`, §4). -/
@[expose] def SHStoppingPEP (α β D : ℝ≥0∞) (δ R : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ (C : Set E) (q : E) (x n : Fin (N + 1) → E),
    InSetClass α β D C ∧ q ∈ deltaInterior δ C ∧
    (∀ i : Fin (N + 1), n i ∈ sepHyperplaneSet C (x i)) ∧ ‖x 0 - q‖ ≤ R ∧
    (∀ i : Fin N, x i.succ = x i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j.castSucc)

/-- Finite-dimensional set-interpolation QCQP decision problem parameterized by diameter slack `λ`
(`SeparatingHyperplane.tex`, `Eqn:OptSH-QCQP`). -/
@[expose] def SHInterpQCQP (α β D : ℝ≥0∞) (δ R : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ (x z n : Fin (N + 1) → E) (q : E),
    InterpConditions α β D z n (fun _ : Unit ↦ q) (fun _ : Unit ↦ δ) lam ∧
    (∀ i : Fin (N + 1), ⟪n i, z i - x i⟫_ℝ ≤ 0) ∧
    (∀ i : Fin (N + 1), ‖n i‖ = 1) ∧ ‖x 0 - q‖ ≤ R ∧
    (∀ i : Fin N, x i.succ = x i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j.castSucc)

/-- Explicit squared-norm QCQP formulation (`Eqn:OptSH-QCQP`) for `D = ⊤` and `0 < α ≤ β`. -/
@[expose] def SHSquaredQCQP (α β : ℝ≥0∞) (δ R : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  let s := interpSlack β δ; let rγ := (effGamma α β)⁻¹.toReal
  ∃ (x z n : Fin (N + 1) → E) (q w : E),
    (∀ i j : Fin (N + 1),
      ‖z i - α⁻¹.toReal • n i - (z j - β⁻¹.toReal • n j)‖ ^ 2 ≤ rγ ^ 2) ∧
    (∀ i : Fin (N + 1), ‖z i - α⁻¹.toReal • n i - w‖ ^ 2 ≤ (rγ - s) ^ 2) ∧
    ‖q - w‖ ^ 2 ≤ (β⁻¹.toReal - δ + s) ^ 2 ∧
    (∀ i : Fin (N + 1), ⟪n i, z i - x i⟫_ℝ ≤ 0) ∧
    (∀ i : Fin (N + 1), ‖n i‖ ^ 2 = 1) ∧ ‖x 0 - q‖ ^ 2 ≤ R ^ 2 ∧
    (∀ i : Fin N, x i.succ = x i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j.castSucc)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_bounded_subset_of_inSetClass [FiniteDimensional ℝ E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) {C : Set E}
    (hC_cls : InSetClass α β D C) {q x₀ n₀ : E}
    (hq : q ∈ deltaInterior δ C) (hn₀ : n₀ ∈ sepHyperplaneSet C x₀) :
    ∃ K : Set E, K ⊆ C ∧ InSetClass α β D K ∧ q ∈ deltaInterior δ K ∧ Bornology.IsBounded K := by
  rcases (inSetClass_iff.1 hC_cls) with ⟨hC_sc, hC_sm, rfl | ⟨hC_bdd, hC_diam_le⟩⟩
  · by_cases hα₀ : α = 0
    · subst hα₀
      obtain ⟨qHat, hball, hdist⟩ := exists_closedBall_shOptStepsize_subset hβ₀ hδ hC_sm hq
      set h : ℝ := shOptStepsize β δ
      have hrSm_le : β⁻¹.toReal ≤ h := le_max_right δ _
      have hh_nn : 0 ≤ h := ENNReal.toReal_nonneg.trans hrSm_le
      set K : Set E := Metric.closedBall qHat h
      have hK_sm : IsSmoothSet β K := isSmoothSet_closedBall_of_le hβ₀ hrSm_le
      have hK_sc : IsStronglyConvexSet 0 K := isStronglyConvexSet_zero_iff.2
        ⟨⟨qHat, Metric.mem_closedBall_self hh_nn⟩, isClosed_closedBall, convex_closedBall qHat h⟩
      have hq_K : q ∈ deltaInterior δ K := mem_deltaInterior_iff.2 fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
        calc ‖y - qHat‖ = ‖(y - q) + (q - qHat)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖y - q‖ + ‖q - qHat‖ := norm_add_le _ _
          _ ≤ δ + (h - δ) := add_le_add hy (by rwa [norm_sub_rev])
          _ = h := add_sub_cancel _ _
      exact ⟨K, hball, inSetClass_iff.2 ⟨hK_sc, hK_sm, Or.inl rfl⟩, hq_K, isBounded_closedBall⟩
    · have hC_bdd : Bornology.IsBounded C := by
        by_cases hαt : α = ⊤
        · subst hαt
          rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
          · exact Bornology.isBounded_empty
          · have hsub : C ⊆ Metric.closedBall c₀ 0 := fun y hy ↦ by
              rw [(isStronglyConvexSet_top_iff.1 hC_sc).2.2.2 hy hc₀]
              exact Metric.mem_closedBall_self (le_rfl : (0 : ℝ) ≤ 0)
            exact isBounded_closedBall.subset hsub
        · refine isBounded_of_isStronglyConvexSet_ne_univ hα₀ hαt (fun huniv ↦ ?_) hC_sc
          rw [mem_sepHyperplaneSet_iff] at hn₀
          have h1 := hn₀.2 (x₀ + n₀) (huniv ▸ trivial)
          rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, hn₀.1] at h1; linarith
      exact ⟨C, Subset.rfl, inSetClass_iff.2 ⟨hC_sc, hC_sm, Or.inl rfl⟩, hq, hC_bdd⟩
  · exact ⟨C, Subset.rfl, inSetClass_iff.2 ⟨hC_sc, hC_sm, Or.inr ⟨hC_bdd, hC_diam_le⟩⟩, hq, hC_bdd⟩

/-- **Necessity of QCQP conditions (`Thm:Interpolation_Necc` applied to `SHStoppingPEP`)**. -/
theorem shInterpQCQP_of_shStoppingPEP [FiniteDimensional ℝ E] [Nontrivial E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hPEP : SHStoppingPEP α β D δ R N H E) :
    SHInterpQCQP α β D δ R N H 1 E := by
  obtain ⟨C, q, x, n, hC_cls, hq, hn_sh, hx0, hrec⟩ := hPEP
  obtain ⟨K, hK_sub, hK_cls, hq_K, hK_bdd⟩ :=
    exists_bounded_subset_of_inSetClass hβ₀ hδ hC_cls hq (hn_sh 0)
  have hK_sm := (inSetClass_iff.1 hK_cls).2.1; rw [isSmoothSet_def] at hK_sm
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_sm.2.1 hK_bdd
  have hn_K : ∀ i : Fin (N + 1), n i ∈ sepHyperplaneSet K (x i) := fun i ↦
    mem_sepHyperplaneSet_iff.2 ⟨(mem_sepHyperplaneSet_iff.1 (hn_sh i)).1,
      fun y hy ↦ (mem_sepHyperplaneSet_iff.1 (hn_sh i)).2 y (hK_sub hy)⟩
  choose z hzK hn_cone hzx using fun i ↦
    exists_mem_normalCone_of_mem_sepHyperplaneSet hK_comp hK_sm.1 (hn_K i)
  have hn1 : ∀ i : Fin (N + 1), ‖n i‖ = 1 := fun i ↦ (mem_sepHyperplaneSet_iff.1 (hn_sh i)).1
  have hn_ne : ∀ i : Fin (N + 1), n i ≠ 0 := fun i h0 ↦ by have := hn1 i; simp [h0] at this
  have hInt : IsSetInterpolable α β D z n (fun _ : Unit ↦ q) (fun _ : Unit ↦ δ) :=
    isSetInterpolable_iff.2 ⟨K, hK_cls, fun i ↦ ⟨hzK i, hn_cone i⟩, fun _ ↦ hq_K⟩
  exact ⟨x, z, n, q, interpConditions_of_isSetInterpolable hβ₀ hαβ hn_ne (fun _ ↦ hδ) hInt,
    hzx, hn1, hx0, hrec⟩

/-- **Sufficiency of QCQP conditions with Jung slack (`Thm:Interpolation_SuffWithSlack`)**. -/
theorem shStoppingPEP_of_shInterpQCQP_jung [FiniteDimensional ℝ E] [Nontrivial E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hQCQP : SHInterpQCQP α β D δ R N H
      (Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ)))) E) :
    SHStoppingPEP α β D δ R N H E := by
  obtain ⟨x, z, n, q, hInterp, hzx, hn1, hx0, hrec⟩ := hQCQP
  have hn_ne : ∀ i : Fin (N + 1), n i ≠ 0 := fun i h0 ↦ by have := hn1 i; simp [h0] at this
  obtain ⟨C, hC_cls, hzn, hq⟩ := isSetInterpolable_iff.1 <|
    isSetInterpolable_of_interpConditions_jung hβ₀ hαβ hn_ne (fun _ ↦ hδ) hD_ge
      (Or.inr (Or.inl ⟨0⟩)) hInterp
  exact ⟨C, q, x, n, hC_cls, hq (),
    fun i ↦ mem_sepHyperplaneSet_of_mem_normalCone (hn1 i) (hzn i).2 (hzx i), hx0, hrec⟩

/-- **Sufficiency of QCQP conditions with dimension-free `1 / √2` slack
(`Thm:Interpolation_SuffWithSlack`)**. -/
theorem shStoppingPEP_of_shInterpQCQP_inv_sqrt_two [FiniteDimensional ℝ E] [Nontrivial E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hQCQP : SHInterpQCQP α β D δ R N H (1 / Real.sqrt 2) E) :
    SHStoppingPEP α β D δ R N H E := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hle : 1 / Real.sqrt 2 ≤
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ))) := by
    rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith)
  obtain ⟨x, z, n, q, hInterp, hzx, hn1, hx0, hrec⟩ := hQCQP
  exact shStoppingPEP_of_shInterpQCQP_jung hβ₀ hαβ hδ hD_ge
    ⟨x, z, n, q, interpConditions_mono_lam hle hD_ge hInterp, hzx, hn1, hx0, hrec⟩

/-- **Exact PEP–QCQP equivalence in the no-slack regime (`Thm:Interpolation_NoSlack`)**. -/
theorem shStoppingPEP_iff_shInterpQCQP_of_noSlack [FiniteDimensional ℝ E] [Nontrivial E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hNoSlack : α = 0 ∨ 2 * α⁻¹ ≤ D)
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} :
    SHStoppingPEP α β D δ R N H E ↔ SHInterpQCQP α β D δ R N H 1 E := by
  refine ⟨shInterpQCQP_of_shStoppingPEP hβ₀ hαβ hδ, fun ⟨x, z, n, q, hInterp, hzx, hn1, hx0,
    hrec⟩ ↦ ?_⟩
  have hn_ne : ∀ i : Fin (N + 1), n i ≠ 0 := fun i h0 ↦ by have := hn1 i; simp [h0] at this
  obtain ⟨C, hC_cls, hzn, hq⟩ := isSetInterpolable_iff.1 <|
    (isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ hαβ hn_ne (fun _ ↦ hδ)
      hD_ge (Or.inr (Or.inl ⟨0⟩)) hNoSlack).2 hInterp
  exact ⟨C, q, x, n, hC_cls, hq (),
    fun i ↦ mem_sepHyperplaneSet_of_mem_normalCone (hn1 i) (hzn i).2 (hzx i), hx0, hrec⟩

/-- **Exact PEP–QCQP equivalence for `D = ⊤` (`SeparatingHyperplane.tex`, Section 4)**. -/
theorem shStoppingPEP_top_iff_shInterpQCQP [FiniteDimensional ℝ E] [Nontrivial E]
    {α β : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ)
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} :
    SHStoppingPEP α β ⊤ δ R N H E ↔ SHInterpQCQP α β ⊤ δ R N H 1 E :=
  shStoppingPEP_iff_shInterpQCQP_of_noSlack hβ₀ hαβ hδ (Or.inl rfl) (Or.inr le_top)

private lemma interpConditionsWith_top_iff_sq {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β)
    {δ : ℝ} (hδα : ENNReal.ofReal δ ≤ α⁻¹)
    {N : ℕ} {z n : Fin (N + 1) → E} (hn1 : ∀ i, ‖n i‖ = 1) {q w : E} :
    InterpConditionsWith α β ⊤ z n (fun _ : Unit ↦ q) (fun _ : Unit ↦ δ) 1 (fun _ : Unit ↦ w) ↔
      (∀ i j : Fin (N + 1),
        ‖z i - α⁻¹.toReal • n i - (z j - β⁻¹.toReal • n j)‖ ^ 2 ≤ ((effGamma α β)⁻¹.toReal) ^ 2) ∧
      (∀ i : Fin (N + 1),
        ‖z i - α⁻¹.toReal • n i - w‖ ^ 2 ≤ ((effGamma α β)⁻¹.toReal - interpSlack β δ) ^ 2) ∧
      ‖q - w‖ ^ 2 ≤ (β⁻¹.toReal - δ + interpSlack β δ) ^ 2 := by
  have hαi_t : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hα₀
  have hδ_le_rSc : δ ≤ α⁻¹.toReal := (ENNReal.ofReal_le_iff_le_toReal hαi_t).1 hδα
  have hunit : ∀ i, unitVec (n i) = n i := fun i ↦ by rw [unitVec_def, hn1 i, inv_one, one_smul]
  let rSm : ℝ := β⁻¹.toReal; let s : ℝ := interpSlack β δ
  have hrad3_nn : 0 ≤ rSm - δ + s := by
    dsimp only [s]; rw [interpSlack_def]
    rcases le_total 0 (δ - rSm) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith
  have hcond3_iff : ‖q - w‖ ≤ rSm - δ + s ↔ ‖q - w‖ ^ 2 ≤ (rSm - δ + s) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by nlinarith [norm_nonneg (q - w)]⟩
  rw [interpConditionsWith_def]
  simp only [hunit, forall_const, true_or, and_true]
  rcases hαβ.eq_or_lt with rfl | hα_lt_β
  · have hγt : effGamma α α = ⊤ := by rw [effGamma_def, tsub_self, ENNReal.inv_zero]
    have hs0 : interpSlack α δ = 0 := by
      rw [interpSlack_def]; exact max_eq_left (sub_nonpos.2 hδ_le_rSc)
    simp only [hγt, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero]
    refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_) (and_congr ?_ hcond3_iff)
    · exact ⟨fun hEq ↦ by rw [hEq, sub_self, norm_zero],
        fun hle ↦ sub_eq_zero.1 (norm_eq_zero.1
          (by nlinarith [norm_nonneg (z i - rSm • n i - (z j - rSm • n j))]))⟩
    · refine ⟨fun h i ↦ by rw [(h i).2, hs0, sub_self, norm_zero]; norm_num, fun h i ↦ ⟨hs0, ?_⟩⟩
      have hi := h i; rw [hs0, sub_zero] at hi
      exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (z i - rSm • n i - w)]))).symm
  · have hβi_lt : β⁻¹ < α⁻¹ := ENNReal.inv_lt_inv.2 hα_lt_β
    have hγ₀ : effGamma α β ≠ 0 := by
      rw [effGamma_def]; exact ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top hαi_t tsub_le_self)
    have hγt : effGamma α β ≠ ⊤ := by
      rw [effGamma_def]; exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hβi_lt).ne'
    have hγ_pos : 0 < (effGamma α β).toReal := ENNReal.toReal_pos hγ₀ hγt
    let rγ : ℝ := (effGamma α β)⁻¹.toReal
    have hrγ_eq : (effGamma α β).toReal⁻¹ = rγ := (ENNReal.toReal_inv _).symm
    have hrγ_pos : 0 < rγ := hrγ_eq ▸ inv_pos.2 hγ_pos
    have hr_sum : rSm + rγ = α⁻¹.toReal := by
      dsimp only [rSm, rγ]
      rw [effGamma_def, inv_inv, ENNReal.toReal_sub_of_le hβi_lt.le hαi_t]; ring
    have hs_le : s ≤ rγ := by
      dsimp only [s]; rw [interpSlack_def]; exact max_le hrγ_pos.le (by linarith)
    have hcenter : ∀ i, z i - rSm • n i - (effGamma α β).toReal⁻¹ • n i =
        z i - α⁻¹.toReal • n i := fun i ↦ by rw [hrγ_eq, ← hr_sum]; module
    simp only [hγt, hγ₀, false_or, ↓reduceIte]
    refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
      (and_congr (forall_congr' fun i ↦ ?_) hcond3_iff)
    · rw [← norm_sub_smul_le_iff_quad hγ_pos (hn1 i), hcenter i, hrγ_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ by nlinarith [norm_nonneg (z i - α⁻¹.toReal • n i - (z j - rSm • n j))]⟩
    · have hiff_quad := norm_sub_smul_le_sub_iff_quad (a := z i - rSm • n i) (w := w)
        hγ_pos (hrγ_eq.symm ▸ hs_le) (hn1 i)
      rw [hcenter i, hrγ_eq] at hiff_quad
      refine ⟨fun ⟨_, hq_i⟩ ↦ pow_le_pow_left₀ (norm_nonneg _) (hiff_quad.2 hq_i) 2, fun hsq ↦ ?_⟩
      have hrs_nn : 0 ≤ rγ - s := sub_nonneg.2 hs_le
      exact ⟨hs_le, hiff_quad.1 (by nlinarith [norm_nonneg (z i - α⁻¹.toReal • n i - w)])⟩

/-- Equivalence between `SHInterpQCQP` (`D = ⊤`) and `SHSquaredQCQP` (`Eqn:OptSH-QCQP`) when
`0 < α ≤ β`, `0 ≤ R`, and `δ ≤ α⁻¹`. -/
theorem shInterpQCQP_top_iff_shSquaredQCQP {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β)
    {δ R : ℝ} (hR : 0 ≤ R) (hδα : ENNReal.ofReal δ ≤ α⁻¹)
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} :
    SHInterpQCQP α β ⊤ δ R N H 1 E ↔ SHSquaredQCQP α β δ R N H E := by
  dsimp only [SHInterpQCQP, SHSquaredQCQP]; simp_rw [interpConditions_def]
  have hnorm1 : ∀ v : E, ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 := fun v ↦
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg v]⟩
  have hnormR : ∀ v : E, ‖v‖ ≤ R ↔ ‖v‖ ^ 2 ≤ R ^ 2 := fun v ↦
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg v) h 2, fun h ↦ by nlinarith [norm_nonneg v]⟩
  constructor
  · rintro ⟨x, z, n, q, ⟨w_fn, hw⟩, hzx, hn1, hx0, hrec⟩
    rw [show w_fn = fun _ : Unit ↦ w_fn () from funext fun _ ↦ rfl] at hw
    obtain ⟨h1, h2, h3⟩ := (interpConditionsWith_top_iff_sq hα₀ hαβ hδα hn1).1 hw
    exact ⟨x, z, n, q, w_fn (), h1, h2, h3, hzx, fun i ↦ (hnorm1 _).1 (hn1 i),
      (hnormR _).1 hx0, hrec⟩
  · rintro ⟨x, z, n, q, w, h1, h2, h3, hzx, hn1_sq, hx0_sq, hrec⟩
    have hn1 : ∀ i, ‖n i‖ = 1 := fun i ↦ (hnorm1 _).2 (hn1_sq i)
    exact ⟨x, z, n, q, ⟨fun _ : Unit ↦ w,
      (interpConditionsWith_top_iff_sq hα₀ hαβ hδα hn1).2 ⟨h1, h2, h3⟩⟩,
      hzx, hn1, (hnormR _).2 hx0_sq, hrec⟩

/-- **Exact equivalence between `SHStoppingPEP` (`D = ⊤`) and `SHSquaredQCQP` (`Eqn:OptSH-QCQP`)**
for `0 < α ≤ β`, `0 ≤ δ`, `0 ≤ R`, and `δ ≤ α⁻¹`. -/
theorem shStoppingPEP_top_iff_shSquaredQCQP [FiniteDimensional ℝ E] [Nontrivial E]
    {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hδα : ENNReal.ofReal δ ≤ α⁻¹) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} :
    SHStoppingPEP α β ⊤ δ R N H E ↔ SHSquaredQCQP α β δ R N H E :=
  (shStoppingPEP_top_iff_shInterpQCQP ((pos_iff_ne_zero.2 hα₀ |>.trans_le hαβ).ne') hαβ hδ).trans
    (shInterpQCQP_top_iff_shSquaredQCQP hα₀ hαβ hR hδα)

/-- Translation invariance of `SHInterpQCQP`: WLOG `q = 0` (`SeparatingHyperplane.tex`, line 39). -/
theorem shInterpQCQP_iff_zero_origin {α β D : ℝ≥0∞} {δ R : ℝ} {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ} :
    SHInterpQCQP α β D δ R N H lam E ↔
      ∃ (x z n : Fin (N + 1) → E) (w : E),
        InterpConditionsWith α β D z n (fun _ : Unit ↦ (0 : E)) (fun _ : Unit ↦ δ) lam
          (fun _ : Unit ↦ w) ∧
        (∀ i : Fin (N + 1), ⟪n i, z i - x i⟫_ℝ ≤ 0) ∧
        (∀ i : Fin (N + 1), ‖n i‖ = 1) ∧ ‖x 0‖ ≤ R ∧
        (∀ i : Fin N, x i.succ = x i.castSucc - ∑ j ∈ Finset.Iic i, H i j • n j.castSucc) := by
  dsimp only [SHInterpQCQP]; simp_rw [interpConditions_def]
  constructor
  · rintro ⟨x, z, n, q, ⟨w_fn, hw⟩, hzx, hn1, hx0, hrec⟩
    refine ⟨fun i ↦ x i - q, fun i ↦ z i - q, n, w_fn () - q, ?_,
      fun i ↦ by simpa [sub_sub_sub_cancel_right] using hzx i, hn1, hx0,
      fun i ↦ by dsimp only; rw [hrec i]; abel⟩
    rw [interpConditionsWith_def] at hw ⊢
    rcases hw with ⟨h1, h2, h3, h456⟩
    refine ⟨fun i j ↦ ?_, fun i _ ↦ ?_, fun _ ↦ ?_, ?_⟩
    · have hij := h1 i j; split_ifs at hij ⊢
      · calc z i - q - β⁻¹.toReal • unitVec (n i)
            = (z i - β⁻¹.toReal • unitVec (n i)) - q := by abel
          _ = (z j - β⁻¹.toReal • unitVec (n j)) - q := by rw [hij]
          _ = z j - q - β⁻¹.toReal • unitVec (n j) := by abel
      · rw [show z j - q - β⁻¹.toReal • unitVec (n j) - (z i - q - β⁻¹.toReal • unitVec (n i)) =
          z j - β⁻¹.toReal • unitVec (n j) - (z i - β⁻¹.toReal • unitVec (n i)) by abel,
          show z i - q - β⁻¹.toReal • unitVec (n i) - (z j - q - β⁻¹.toReal • unitVec (n j)) =
          z i - β⁻¹.toReal • unitVec (n i) - (z j - β⁻¹.toReal • unitVec (n j)) by abel]
        exact hij
    · have hi := h2 i (); split_ifs at hi ⊢
      · refine ⟨hi.1, ?_⟩
        calc w_fn () - q = (z i - β⁻¹.toReal • unitVec (n i)) - q := by rw [hi.2]
          _ = z i - q - β⁻¹.toReal • unitVec (n i) := by abel
      · refine ⟨hi.1, ?_⟩
        rw [show w_fn () - q + interpSlack β δ • unitVec (n i) -
            (z i - q - β⁻¹.toReal • unitVec (n i)) =
            w_fn () + interpSlack β δ • unitVec (n i) - (z i - β⁻¹.toReal • unitVec (n i)) by abel,
          show w_fn () - q - (z i - q - β⁻¹.toReal • unitVec (n i)) =
            w_fn () - (z i - β⁻¹.toReal • unitVec (n i)) by abel]
        exact hi.2
    · rw [zero_sub, norm_neg, show w_fn () - q = -(q - w_fn ()) by abel, norm_neg]; exact h3 ()
    · rcases h456 with hDt | ⟨h4, h5, h6⟩
      · exact Or.inl hDt
      · refine Or.inr ⟨fun i j ↦ ?_, fun i _ ↦ ?_, fun _ _ ↦ ?_⟩
        · rw [show z i - q - β⁻¹.toReal • unitVec (n i) - (z j - q - β⁻¹.toReal • unitVec (n j)) =
            z i - β⁻¹.toReal • unitVec (n i) - (z j - β⁻¹.toReal • unitVec (n j)) by abel]
          exact h4 i j
        · rw [show z i - q - β⁻¹.toReal • unitVec (n i) - (w_fn () - q) =
            z i - β⁻¹.toReal • unitVec (n i) - w_fn () by abel]
          exact h5 i ()
        · have h60 := h6 () (); rw [sub_self] at h60 ⊢; exact h60
  · rintro ⟨x, z, n, w, hw, hzx, hn1, hx0, hrec⟩
    exact ⟨x, z, n, 0, ⟨fun _ ↦ w, hw⟩, hzx, hn1, by simpa using hx0, hrec⟩

end QCQPReformulation

section SDPReformulation

/-- Selection vector `x_0 = e_0 ∈ ℝ^{2N + 4}` (`Appendix.tex`, `App:SH-SDP-reformulation`). -/
def shSelX0 (N : ℕ) : Fin (2 * N + 4) → ℝ := Pi.single ⟨0, by omega⟩ 1

/-- Selection vector `z_i = e_{i + 1} ∈ ℝ^{2N + 4}` for `i ∈ Fin (N + 1)`. -/
def shSelZ (N : ℕ) (i : Fin (N + 1)) : Fin (2 * N + 4) → ℝ := Pi.single ⟨i.val + 1, by omega⟩ 1

/-- Selection vector `n_i = e_{N + 2 + i} ∈ ℝ^{2N + 4}` for `i ∈ Fin (N + 1)`. -/
def shSelN (N : ℕ) (i : Fin (N + 1)) : Fin (2 * N + 4) → ℝ :=
  Pi.single ⟨N + 2 + i.val, by omega⟩ 1

/-- Selection vector `w = e_{2N + 3} ∈ ℝ^{2N + 4}`. -/
def shSelW (N : ℕ) : Fin (2 * N + 4) → ℝ := Pi.single ⟨2 * N + 3, by omega⟩ 1

/-- Recursive iterate selection vectors `x_i ∈ ℝ^{2N + 4}` (`App:SH-SDP-reformulation`). -/
def shSelX (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) : Fin (N + 1) → (Fin (2 * N + 4) → ℝ) :=
  shIterates H (shSelX0 N) (fun j ↦ shSelN N j.castSucc)

/-- Column tuple `Λ = [x_0 | z_0 | ... | z_N | n_0 | ... | n_N | w]` indexed by `Fin (2N + 4)`. -/
def shBasisVecs {E : Type*} {N : ℕ} (x₀ : E) (z n : Fin (N + 1) → E) (w : E)
    (a : Fin (2 * N + 4)) : E :=
  if h0 : a.val = 0 then x₀
  else if hz : a.val < N + 2 then z ⟨a.val - 1, by omega⟩
  else if hn : a.val < 2 * N + 3 then n ⟨a.val - (N + 2), by omega⟩
  else w

/-- Exact Gram-matrix SDP feasibility problem (`Eqn:SDP_SH`, `Appendix.tex`) for `0 < α ≤ β` and
`D = ⊤`. -/
@[expose] noncomputable def SHSDP (α β : ℝ≥0∞) (δ R : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ)
    (G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ) : Prop :=
  let s := interpSlack β δ; let rγ := (effGamma α β)⁻¹.toReal
  let rα := α⁻¹.toReal; let rβ := β⁻¹.toReal
  G.PosSemidef ∧
  (∀ i j : Fin (N + 1),
    let u := shSelZ N i - rα • shSelN N i - shSelZ N j + rβ • shSelN N j
    (G * symOuterProduct u u).trace ≤ rγ ^ 2) ∧
  (∀ i : Fin (N + 1),
    let u := shSelZ N i - rα • shSelN N i - shSelW N
    (G * symOuterProduct u u).trace ≤ (rγ - s) ^ 2) ∧
  (G * symOuterProduct (shSelW N) (shSelW N)).trace ≤ (rβ - δ + s) ^ 2 ∧
  (∀ i : Fin (N + 1),
    (G * symOuterProduct (shSelN N i) (shSelZ N i - shSelX N H i)).trace ≤ 0) ∧
  (∀ i : Fin (N + 1), (G * symOuterProduct (shSelN N i) (shSelN N i)).trace = 1) ∧
  (G * symOuterProduct (shSelX0 N) (shSelX0 N)).trace ≤ R ^ 2

/-- Unified Gram-matrix SDP feasibility problem covering all `0 ≤ α ≤ β ≤ ⊤` (`β ≠ 0`, `D = ⊤`),
including the smooth convex case `α = 0` (`Fig:SepHMaxNData`). -/
@[expose] noncomputable def SHUnifiedSDP (α β : ℝ≥0∞) (δ R : ℝ) (N : ℕ)
    (H : Matrix (Fin N) (Fin N) ℝ) (G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ) : Prop :=
  let s := interpSlack β δ; let rSm := β⁻¹.toReal; let γ := effGamma α β
  G.PosSemidef ∧
  (∀ i j : Fin (N + 1),
    let ci := shSelZ N i - rSm • shSelN N i; let cj := shSelZ N j - rSm • shSelN N j
    if γ = ⊤ then (G * symOuterProduct (ci - cj) (ci - cj)).trace ≤ 0
    else (G * symOuterProduct (shSelN N i) (cj - ci)).trace +
      (γ.toReal / 2) * (G * symOuterProduct (ci - cj) (ci - cj)).trace ≤ 0) ∧
  (∀ i : Fin (N + 1),
    let ci := shSelZ N i - rSm • shSelN N i
    if γ = ⊤ then s = 0 ∧ (G * symOuterProduct (shSelW N - ci) (shSelW N - ci)).trace ≤ 0
    else (γ = 0 ∨ s ≤ γ⁻¹.toReal) ∧
      (G * symOuterProduct (shSelN N i) (shSelW N + s • shSelN N i - ci)).trace +
        (γ.toReal / 2) * ((G * symOuterProduct (shSelW N - ci) (shSelW N - ci)).trace - s ^ 2) ≤
          0) ∧
  (G * symOuterProduct (shSelW N) (shSelW N)).trace ≤ (rSm - δ + s) ^ 2 ∧
  (∀ i : Fin (N + 1),
    (G * symOuterProduct (shSelN N i) (shSelZ N i - shSelX N H i)).trace ≤ 0) ∧
  (∀ i : Fin (N + 1), (G * symOuterProduct (shSelN N i) (shSelN N i)).trace = 1) ∧
  (G * symOuterProduct (shSelX0 N) (shSelX0 N)).trace ≤ R ^ 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gram-matrix trace identity** (`Appendix.tex`, line 66):
`Tr(gram(P) * (u ⊙ v)) = ⟪∑ a, u_a P_a, ∑ b, v_b P_b⟫_ℝ`. -/
theorem trace_gram_mul_symOuterProduct {ι : Type*} [Fintype ι] (P : ι → E) (u v : ι → ℝ) :
    (Matrix.gram ℝ P * symOuterProduct u v).trace =
      ⟪∑ a : ι, u a • P a, ∑ b : ι, v b • P b⟫_ℝ := by
  rw [Matrix.trace, sum_inner]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.gram_apply, symOuterProduct_apply,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  have h1 : (∑ a : ι, ∑ b : ι, ⟪P a, P b⟫_ℝ * (1 / 2 * (u b * v a + v b * u a))) =
      (1 / 2 : ℝ) * (∑ a : ι, ∑ b : ι, u b * (v a * ⟪P a, P b⟫_ℝ)) +
        (1 / 2 : ℝ) * (∑ a : ι, ∑ b : ι, u a * (v b * ⟪P a, P b⟫_ℝ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hswap : (∑ a : ι, ∑ b : ι, u b * (v a * ⟪P a, P b⟫_ℝ)) =
      ∑ a : ι, ∑ b : ι, u a * (v b * ⟪P a, P b⟫_ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [real_inner_comm (P a) (P b)]
  rw [h1, hswap]; ring

/-- Squared-norm specialization of `trace_gram_mul_symOuterProduct`. -/
theorem trace_gram_mul_symOuterProduct_self {ι : Type*} [Fintype ι] (P : ι → E) (u : ι → ℝ) :
    (Matrix.gram ℝ P * symOuterProduct u u).trace = ‖∑ a : ι, u a • P a‖ ^ 2 := by
  rw [trace_gram_mul_symOuterProduct, real_inner_self_eq_norm_sq]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **PSD Gram-matrix factorization** (`TauCeti.Analysis.Matrix.Sqrt`):
if `m ≤ d`, `G.PosSemidef ↔ ∃ P : Fin m → EuclideanSpace ℝ (Fin d), Matrix.gram ℝ P = G`. -/
theorem posSemidef_iff_exists_gram_eq {m d : ℕ} (hmd : m ≤ d) {G : Matrix (Fin m) (Fin m) ℝ} :
    G.PosSemidef ↔ ∃ P : Fin m → EuclideanSpace ℝ (Fin d), Matrix.gram ℝ P = G := by
  refine ⟨fun hG ↦ ?_, fun ⟨P, hP⟩ ↦ hP ▸ Matrix.posSemidef_gram ℝ P⟩
  set S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt G
  have hSS : S * Sᵀ = G := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hG
  let P : Fin m → EuclideanSpace ℝ (Fin d) := fun a ↦
    WithLp.toLp 2 fun k : Fin d ↦ if hk : k.val < m then S a ⟨k.val, hk⟩ else 0
  refine ⟨P, ?_⟩; ext a b
  rw [Matrix.gram_apply, PiLp.inner_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hmd)))]
  · rw [Finset.sum_map]
    have hsum : (∑ c : Fin m,
        ⟪(P a).ofLp (Fin.castLEEmb hmd c), (P b).ofLp (Fin.castLEEmb hmd c)⟫_ℝ) =
        ∑ c : Fin m, S a c * Sᵀ c b := Finset.sum_congr rfl fun c _ ↦ by
      have hPa : (P a).ofLp (Fin.castLEEmb hmd c) = S a c := by simp [P]
      have hPb : (P b).ofLp (Fin.castLEEmb hmd c) = S b c := by simp [P]
      rw [hPa, hPb, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]; ring
    rw [hsum, ← Matrix.mul_apply, hSS]
  · intro k _ hk_not
    have hge : ¬ (k.val < m) := fun hk_lt ↦ hk_not <|
      Finset.mem_map.2 ⟨⟨k.val, hk_lt⟩, Finset.mem_univ _, by ext; rfl⟩
    have hPa : (P a).ofLp k = 0 := by simp [P, hge]
    have hPb : (P b).ofLp k = 0 := by simp [P, hge]
    rw [hPa, hPb, inner_zero_left]

private def shEval {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (P : Fin (2 * N + 4) → M) : (Fin (2 * N + 4) → ℝ) →ₗ[ℝ] M where
  toFun u := ∑ a : Fin (2 * N + 4), u a • P a
  map_add' u v := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl

private lemma shEval_single {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (P : Fin (2 * N + 4) → M) (idx : Fin (2 * N + 4)) : shEval P (Pi.single idx 1) = P idx := by
  change ∑ a : Fin (2 * N + 4), (Pi.single idx (1 : ℝ) : Fin (2 * N + 4) → ℝ) a • P a = P idx
  rw [Finset.sum_eq_single idx]
  · simp
  · intro a _ ha; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) ha (1 : ℝ), zero_smul]
  · intro h; exact absurd (Finset.mem_univ idx) h

private lemma shBasisVecs_reconstruct {M : Type*} {N : ℕ} (P : Fin (2 * N + 4) → M) :
    shBasisVecs (P ⟨0, by omega⟩) (fun i ↦ P ⟨i.val + 1, by omega⟩)
      (fun i ↦ P ⟨N + 2 + i.val, by omega⟩) (P ⟨2 * N + 3, by omega⟩) = P := by
  ext a; have ha := a.isLt; simp only [shBasisVecs]; split_ifs with h0 h1 h2
  · exact congrArg P (Fin.ext (by change 0 = a.val; omega))
  · exact congrArg P (Fin.ext (by change a.val - 1 + 1 = a.val; omega))
  · exact congrArg P (Fin.ext (by change N + 2 + (a.val - (N + 2)) = a.val; omega))
  · exact congrArg P (Fin.ext (by change 2 * N + 3 = a.val; omega))

private lemma shEval_shSel {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (x₀ : M) (z n : Fin (N + 1) → M) (w : M) (H : Matrix (Fin N) (Fin N) ℝ) :
    let P := shBasisVecs x₀ z n w
    shEval P (shSelX0 N) = x₀ ∧ (∀ i : Fin (N + 1), shEval P (shSelZ N i) = z i) ∧
    (∀ i : Fin (N + 1), shEval P (shSelN N i) = n i) ∧ shEval P (shSelW N) = w ∧
    (∀ i : Fin (N + 1), shEval P (shSelX N H i) = shIterates H x₀ (fun j ↦ n j.castSucc) i) := by
  intro P
  have hx0 : shEval P (shSelX0 N) = x₀ := by rw [shSelX0, shEval_single]; simp [P, shBasisVecs]
  have hz : ∀ i : Fin (N + 1), shEval P (shSelZ N i) = z i := fun i ↦ by
    rw [shSelZ, shEval_single]; have h2 : i.val + 1 < N + 2 := by omega
    simp [P, shBasisVecs, h2]
  have hn : ∀ i : Fin (N + 1), shEval P (shSelN N i) = n i := fun i ↦ by
    rw [shSelN, shEval_single]
    have h2 : ¬ (N + 2 + i.val < N + 2) := by omega
    have h3 : N + 2 + i.val < 2 * N + 3 := by omega
    have hsub : N + 2 + i.val - (N + 2) = i.val := by omega
    simp [P, shBasisVecs, h2, h3, hsub]
  have hw : shEval P (shSelW N) = w := by
    rw [shSelW, shEval_single]; have h2 : ¬ (2 * N + 3 < N + 2) := by omega
    simp [P, shBasisVecs, h2]
  refine ⟨hx0, hz, hn, hw, fun i ↦ Fin.induction (by rw [shSelX, shIterates_zero, shIterates_zero,
    hx0]) (fun k ih ↦ ?_) i⟩
  rw [shSelX, shIterates_succ, map_sub, map_sum, shIterates_succ, ← shSelX, ih]
  exact congrArg (shIterates H x₀ (fun j ↦ n j.castSucc) k.castSucc - ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hn j.castSucc])

private lemma shUnifiedSDP_gram_iff {α β : ℝ≥0∞} {δ R : ℝ} (hR : 0 ≤ R)
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {x₀ : E} {z n : Fin (N + 1) → E} {w : E} :
    SHUnifiedSDP α β δ R N H (Matrix.gram ℝ (shBasisVecs x₀ z n w)) ↔
      InterpConditionsWith α β ⊤ z n (fun _ : Unit ↦ (0 : E)) (fun _ : Unit ↦ δ) 1
        (fun _ : Unit ↦ w) ∧
      (∀ i : Fin (N + 1), ⟪n i, z i - shIterates H x₀ (fun j ↦ n j.castSucc) i⟫_ℝ ≤ 0) ∧
      (∀ i : Fin (N + 1), ‖n i‖ = 1) ∧ ‖x₀‖ ≤ R := by
  set P := shBasisVecs x₀ z n w
  obtain ⟨hEx0, hEz, hEn, hEw, hEx⟩ := shEval_shSel x₀ z n w H
  have htr : ∀ u v, (Matrix.gram ℝ P * symOuterProduct u v).trace = ⟪shEval P u, shEval P v⟫_ℝ :=
    trace_gram_mul_symOuterProduct P
  have htr_sq : ∀ u, (Matrix.gram ℝ P * symOuterProduct u u).trace = ‖shEval P u‖ ^ 2 :=
    trace_gram_mul_symOuterProduct_self P
  have hpsd : (Matrix.gram ℝ P).PosSemidef := Matrix.posSemidef_gram ℝ P
  let rSm : ℝ := β⁻¹.toReal; let s : ℝ := interpSlack β δ
  have hrad3_nn : 0 ≤ rSm - δ + s := by
    dsimp only [s]; rw [interpSlack_def]
    rcases le_total 0 (δ - rSm) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith
  have hci : ∀ i, shEval P (shSelZ N i - β⁻¹.toReal • shSelN N i) = z i - β⁻¹.toReal • n i :=
    fun i ↦ by rw [map_sub, map_smul, hEz i, hEn i]
  dsimp only [SHUnifiedSDP]; rw [interpConditionsWith_def]
  simp only [hpsd, true_and, forall_const, true_or, and_true, zero_sub, norm_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hn1 : ∀ i, ‖n i‖ = 1 := fun i ↦ by
      have hi := h5 i; rw [htr_sq, hEn i] at hi; nlinarith [norm_nonneg (n i)]
    have hunit : ∀ i, unitVec (n i) = n i := fun i ↦ by rw [unitVec_def, hn1 i, inv_one, one_smul]
    simp only [hunit]; refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩, fun i ↦ ?_, hn1, ?_⟩
    · have hij := h1 i j; split_ifs at hij ⊢
      · rw [htr_sq, map_sub (shEval P), hci i, hci j] at hij
        exact sub_eq_zero.1 (norm_eq_zero.1
          (by nlinarith [norm_nonneg (z i - rSm • n i - (z j - rSm • n j))]))
      · rwa [htr, htr_sq, hEn i, map_sub (shEval P), hci j, hci i, map_sub (shEval P), hci i,
          hci j] at hij
    · have hi := h2 i; split_ifs at hi ⊢
      · rcases hi with ⟨hs0, hsq⟩; rw [htr_sq, map_sub (shEval P), hEw, hci i] at hsq
        exact ⟨hs0, sub_eq_zero.1 (norm_eq_zero.1
          (by nlinarith [norm_nonneg (w - (z i - rSm • n i))]))⟩
      · rcases hi with ⟨hs_le, hquad⟩
        rw [htr, htr_sq, hEn i, map_sub (shEval P), hci i, map_add, map_smul, hEw, hEn i,
          map_sub (shEval P), hEw, hci i] at hquad
        exact ⟨hs_le, hquad⟩
    · rw [htr_sq, hEw] at h3; nlinarith [norm_nonneg w]
    · have hi := h4 i; rwa [htr, hEn i, map_sub, hEz i, hEx i] at hi
    · rw [htr_sq, hEx0] at h6; nlinarith [norm_nonneg x₀]
  · rintro ⟨⟨h1, h2, h3⟩, h4, hn1, hx0⟩
    have hunit : ∀ i, unitVec (n i) = n i := fun i ↦ by rw [unitVec_def, hn1 i, inv_one, one_smul]
    simp only [hunit] at h1 h2
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · have hij := h1 i j; split_ifs at hij ⊢
      · rw [htr_sq, map_sub (shEval P), hci i, hci j, hij, sub_self, norm_zero, sq]; norm_num
      · rwa [htr, htr_sq, hEn i, map_sub (shEval P), hci j, hci i, map_sub (shEval P), hci i,
          hci j]
    · have hi := h2 i; split_ifs at hi ⊢
      · rcases hi with ⟨hs0, hEq⟩
        rw [htr_sq, map_sub (shEval P), hEw, hci i, hEq, sub_self, norm_zero, sq]
        exact ⟨hs0, by norm_num⟩
      · rcases hi with ⟨hs_le, hquad⟩
        rw [htr, htr_sq, hEn i, map_sub (shEval P), hci i, map_add, map_smul, hEw, hEn i,
          map_sub (shEval P), hEw, hci i]
        exact ⟨hs_le, hquad⟩
    · rw [htr_sq, hEw]; exact pow_le_pow_left₀ (norm_nonneg w) h3 2
    · rw [htr, hEn i, map_sub, hEz i, hEx i]; exact h4 i
    · rw [htr_sq, hEn i, hn1 i, one_pow]
    · rw [htr_sq, hEx0]; exact pow_le_pow_left₀ (norm_nonneg x₀) hx0 2

private lemma shSDP_gram_iff {α β : ℝ≥0∞} {δ R : ℝ} {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {x₀ : E} {z n : Fin (N + 1) → E} {w : E} :
    SHSDP α β δ R N H (Matrix.gram ℝ (shBasisVecs x₀ z n w)) ↔
      (∀ i j : Fin (N + 1),
        ‖z i - α⁻¹.toReal • n i - (z j - β⁻¹.toReal • n j)‖ ^ 2 ≤ ((effGamma α β)⁻¹.toReal) ^ 2) ∧
      (∀ i : Fin (N + 1),
        ‖z i - α⁻¹.toReal • n i - w‖ ^ 2 ≤ ((effGamma α β)⁻¹.toReal - interpSlack β δ) ^ 2) ∧
      ‖(0 : E) - w‖ ^ 2 ≤ (β⁻¹.toReal - δ + interpSlack β δ) ^ 2 ∧
      (∀ i : Fin (N + 1), ⟪n i, z i - shIterates H x₀ (fun j ↦ n j.castSucc) i⟫_ℝ ≤ 0) ∧
      (∀ i : Fin (N + 1), ‖n i‖ ^ 2 = 1) ∧ ‖x₀‖ ^ 2 ≤ R ^ 2 := by
  set P := shBasisVecs x₀ z n w
  obtain ⟨hEx0, hEz, hEn, hEw, hEx⟩ := shEval_shSel x₀ z n w H
  have htr : ∀ u v, (Matrix.gram ℝ P * symOuterProduct u v).trace = ⟪shEval P u, shEval P v⟫_ℝ :=
    trace_gram_mul_symOuterProduct P
  have htr_sq : ∀ u, (Matrix.gram ℝ P * symOuterProduct u u).trace = ‖shEval P u‖ ^ 2 :=
    trace_gram_mul_symOuterProduct_self P
  have hpsd : (Matrix.gram ℝ P).PosSemidef := Matrix.posSemidef_gram ℝ P
  dsimp only [SHSDP]; simp only [hpsd, true_and, zero_sub, norm_neg]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
    (and_congr (forall_congr' fun i ↦ ?_)
      (and_congr ?_ (and_congr (forall_congr' fun i ↦ ?_)
        (and_congr (forall_congr' fun i ↦ ?_) ?_))))
  · rw [htr_sq, map_add, map_sub, map_sub, map_smul, map_smul, hEz i, hEn i, hEz j, hEn j,
      show z i - α⁻¹.toReal • n i - z j + β⁻¹.toReal • n j =
        z i - α⁻¹.toReal • n i - (z j - β⁻¹.toReal • n j) by abel]
  · rw [htr_sq, map_sub, map_sub, map_smul, hEz i, hEn i, hEw]
  · rw [htr_sq, hEw]
  · rw [htr, hEn i, map_sub, hEz i, hEx i]
  · rw [htr_sq, hEn i]
  · rw [htr_sq, hEx0]

/-- **Equivalence between `SHUnifiedSDP` and `SHSDP` (`Eqn:SDP_SH`)** when `0 < α ≤ β`,
`0 ≤ R`, and `δ ≤ α⁻¹`. -/
theorem shUnifiedSDP_iff_shSDP {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β)
    {δ R : ℝ} (hR : 0 ≤ R) (hδα : ENNReal.ofReal δ ≤ α⁻¹) {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ} :
    SHUnifiedSDP α β δ R N H G ↔ SHSDP α β δ R N H G := by
  by_cases hG : G.PosSemidef
  · obtain ⟨P, hP⟩ := (posSemidef_iff_exists_gram_eq (le_rfl : 2 * N + 4 ≤ 2 * N + 4)).1 hG
    rw [← hP, ← shBasisVecs_reconstruct P, shUnifiedSDP_gram_iff hR, shSDP_gram_iff]
    have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin (2 * N + 4)), ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 := fun v ↦
      ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg v]⟩
    have hnormR : ∀ v : EuclideanSpace ℝ (Fin (2 * N + 4)), ‖v‖ ≤ R ↔ ‖v‖ ^ 2 ≤ R ^ 2 := fun v ↦
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg v) h 2, fun h ↦ by nlinarith [norm_nonneg v]⟩
    constructor
    · rintro ⟨hw, hzx, hn1, hx0⟩
      obtain ⟨h1, h2, h3⟩ := (interpConditionsWith_top_iff_sq hα₀ hαβ hδα hn1).1 hw
      exact ⟨h1, h2, h3, hzx, fun i ↦ (hnorm1 _).1 (hn1 i), (hnormR _).1 hx0⟩
    · rintro ⟨h1, h2, h3, hzx, hn1_sq, hx0_sq⟩
      have hn1 := fun i ↦ (hnorm1 _).2 (hn1_sq i)
      exact ⟨(interpConditionsWith_top_iff_sq hα₀ hαβ hδα hn1).2 ⟨h1, h2, h3⟩,
        hzx, hn1, (hnormR _).2 hx0_sq⟩
  · exact ⟨fun h ↦ absurd h.1 hG, fun h ↦ absurd h.1 hG⟩

/-- **Dimension-independent SDP relaxation (`Rem:DimensionBound`)**: any stopping failure in `E`
yields a feasible PSD Gram matrix `G` for `SHUnifiedSDP`. -/
theorem exists_shUnifiedSDP_of_shStoppingPEP [FiniteDimensional ℝ E] [Nontrivial E]
    {α β : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hPEP : SHStoppingPEP α β ⊤ δ R N H E) :
    ∃ G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ, SHUnifiedSDP α β δ R N H G := by
  obtain ⟨x, z, n, w, hw, hzx, hn1, hx0, hrec⟩ :=
    shInterpQCQP_iff_zero_origin.1 ((shStoppingPEP_top_iff_shInterpQCQP hβ₀ hαβ hδ).1 hPEP)
  have hx_eq : x = shIterates H (x 0) (fun j ↦ n j.castSucc) := eq_shIterates_iff.2 hrec
  exact ⟨Matrix.gram ℝ (shBasisVecs (x 0) z n w),
    (shUnifiedSDP_gram_iff hR).2 ⟨hw, fun i ↦ by rw [← hx_eq]; exact hzx i, hn1, hx0⟩⟩

/-- **High-dimensional exact SDP reformulation (`SeparatingHyperplane.tex`, lines 40–44)**:
for `d ≥ 2N + 4`, `SHStoppingPEP` on `ℝ^d` is equivalent to `∃ G, SHUnifiedSDP α β δ R N H G`. -/
theorem shStoppingPEP_top_iff_exists_shUnifiedSDP {d N : ℕ} (hd : 2 * N + 4 ≤ d)
    {α β : ℝ≥0∞} (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {H : Matrix (Fin N) (Fin N) ℝ} :
    SHStoppingPEP α β ⊤ δ R N H (EuclideanSpace ℝ (Fin d)) ↔
      ∃ G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ, SHUnifiedSDP α β δ R N H G := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
    have := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) h; simp at this
  refine ⟨exists_shUnifiedSDP_of_shStoppingPEP hβ₀ hαβ hδ hR, fun ⟨G, hSDP⟩ ↦ ?_⟩
  obtain ⟨P, hP⟩ := (posSemidef_iff_exists_gram_eq hd).1 hSDP.1
  rw [← hP, ← shBasisVecs_reconstruct P, shUnifiedSDP_gram_iff hR] at hSDP
  rcases hSDP with ⟨hw, hzx, hn1, hx0⟩
  let x₀ := P ⟨0, by omega⟩
  let n := fun i : Fin (N + 1) ↦ P ⟨N + 2 + i.val, by omega⟩
  let x := shIterates H x₀ (fun j ↦ n j.castSucc)
  refine (shStoppingPEP_top_iff_shInterpQCQP hβ₀ hαβ hδ).2 (shInterpQCQP_iff_zero_origin.2 ?_)
  exact ⟨x, fun i ↦ P ⟨i.val + 1, by omega⟩, n, P ⟨2 * N + 3, by omega⟩, hw, hzx, hn1,
    by dsimp only [x]; rw [shIterates_zero]; exact hx0, fun i ↦ shIterates_succ H x₀ _ i⟩

/-- **High-dimensional exact SDP reformulation for `Eqn:SDP_SH` (`Appendix.tex`, lines 70–81)**:
for `d ≥ 2N + 4`, `0 < α ≤ β`, `0 ≤ δ`, `0 ≤ R`, and `δ ≤ α⁻¹`, `SHStoppingPEP` on `ℝ^d` is
equivalent to `∃ G, SHSDP α β δ R N H G`. -/
theorem shStoppingPEP_top_iff_exists_shSDP {d N : ℕ} (hd : 2 * N + 4 ≤ d)
    {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hδα : ENNReal.ofReal δ ≤ α⁻¹) {H : Matrix (Fin N) (Fin N) ℝ} :
    SHStoppingPEP α β ⊤ δ R N H (EuclideanSpace ℝ (Fin d)) ↔
      ∃ G : Matrix (Fin (2 * N + 4)) (Fin (2 * N + 4)) ℝ, SHSDP α β δ R N H G := by
  have hβ₀ : β ≠ 0 := (pos_iff_ne_zero.2 hα₀ |>.trans_le hαβ).ne'
  rw [shStoppingPEP_top_iff_exists_shUnifiedSDP hd hβ₀ hαβ hδ hR]
  exact exists_congr fun _ ↦ shUnifiedSDP_iff_shSDP hα₀ hαβ hR hδα

end SDPReformulation

section MinimaxOptimalMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step Lyapunov decrease (`Appendix.tex`, `App:SH-minimax-optimal-proof`, lines 94–98)**:
if `closedBall qHat h ⊆ C` (`0 ≤ h`) and `n ∈ SH_C(x)`, then `h ≤ ⟪n, x - qHat⟫` and
`‖(x - h • n) - qHat‖^2 ≤ ‖x - qHat‖^2 - h^2`. -/
theorem norm_sub_sq_const_step_le {C : Set E} {qHat x n : E} {h : ℝ} (hh : 0 ≤ h)
    (hball : Metric.closedBall qHat h ⊆ C) (hn : n ∈ sepHyperplaneSet C x) :
    h ≤ ⟪n, x - qHat⟫_ℝ ∧ ‖(x - h • n) - qHat‖ ^ 2 ≤ ‖x - qHat‖ ^ 2 - h ^ 2 := by
  rw [mem_sepHyperplaneSet_iff] at hn
  have hyC : qHat + h • n ∈ C := hball <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hh, hn.1, mul_one]
  have hineq := hn.2 _ hyC
  rw [show (qHat + h • n) - x = -(x - qHat) + h • n by abel, inner_add_right, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1] at hineq
  refine ⟨by linarith, ?_⟩
  have hcomm : ⟪x - qHat, n⟫_ℝ = ⟪n, x - qHat⟫_ℝ := real_inner_comm _ _
  rw [show (x - h • n) - qHat = (x - qHat) - h • n by abel, norm_sub_sq_real,
    real_inner_smul_right, hcomm, norm_smul, Real.norm_of_nonneg hh, hn.1, mul_one]
  nlinarith

/-- **Minimax optimal stopping upper bound (`Thm:SH-minimax-optimal`, `SeparatingHyperplane.tex`,
line 62)**: with constant stepsize `h = shOptStepsize β δ > 0`, the separating hyperplane method
reaches `interior C` at some iteration `i ≤ shMaxIter β δ R`. -/
theorem sh_const_step_halts_le_shMaxIter [FiniteDimensional ℝ E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hh : 0 < shOptStepsize β δ) {C : Set E} (hC : InSetClass α β D C)
    {q : E} (hq : q ∈ deltaInterior δ C) {x n : ℕ → E} (hx0 : ‖x 0 - q‖ ≤ R)
    (hstep : ∀ k < shMaxIter β δ R, (∀ j ≤ k, x j ∉ interior C) →
      n k ∈ sepHyperplaneSet C (x k) ∧ x (k + 1) = x k - shOptStepsize β δ • n k) :
    ∃ i ≤ shMaxIter β δ R, x i ∈ interior C := by
  by_contra hnot; push Not at hnot
  set h : ℝ := shOptStepsize β δ; set N : ℕ := shMaxIter β δ R
  obtain ⟨qHat, hball, hqHat_dist⟩ :=
    exists_closedBall_shOptStepsize_subset hβ₀ hδ (inSetClass_iff.1 hC).2.1 hq
  have hR_dist : ‖x 0 - qHat‖ ≤ R + h - δ := by
    calc ‖x 0 - qHat‖ = ‖(x 0 - q) + (q - qHat)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x 0 - q‖ + ‖q - qHat‖ := norm_add_le _ _
      _ ≤ R + (h - δ) := add_le_add hx0 (by rwa [norm_sub_rev])
      _ = R + h - δ := by ring
  have hR_sq : ‖x 0 - qHat‖ ^ 2 ≤ (R + h - δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR_dist 2
  have hind : ∀ k ≤ N, ‖x k - qHat‖ ^ 2 ≤ ‖x 0 - qHat‖ ^ 2 - (k : ℝ) * h ^ 2 := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hk
        obtain ⟨hn_k, hx_k⟩ := hstep k hk_lt (fun j hj ↦ hnot j (hj.trans hk_lt.le))
        have hdec := (norm_sub_sq_const_step_le hh.le hball hn_k).2
        have hprev := ih hk_lt.le
        rw [hx_k, Nat.cast_add, Nat.cast_one]; linarith
  have hN_le := hind N le_rfl
  have hxN_out : x N ∉ Metric.ball qHat h := fun hm ↦
    hnot N le_rfl (interior_maximal (Metric.ball_subset_closedBall.trans hball)
      Metric.isOpen_ball hm)
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxN_out
  have hxN_sq : h ^ 2 ≤ ‖x N - qHat‖ ^ 2 := pow_le_pow_left₀ hh.le hxN_out 2
  have hdiv : (N : ℝ) + 1 ≤ (R + h - δ) ^ 2 / h ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hh)).2 (by nlinarith)
  have hlt : (R + h - δ) ^ 2 / h ^ 2 < (N : ℝ) + 1 := by
    dsimp only [N, h]; rw [shMaxIter_def]; exact Nat.lt_floor_add_one _
  linarith

/-- Constant-stepsize PEP infeasibility at `N ≥ shMaxIter β δ R`. -/
theorem not_shStoppingPEP_constStepMatrix [FiniteDimensional ℝ E]
    {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hh : 0 < shOptStepsize β δ) {N : ℕ} (hN : shMaxIter β δ R ≤ N) :
    ¬ SHStoppingPEP α β D δ R N (constStepMatrix N (shOptStepsize β δ)) E := by
  rintro ⟨C, q, x, n, hC, hq, hn, hx0, hrec⟩
  have hx_eq : x = shIterates (constStepMatrix N (shOptStepsize β δ)) (x 0)
      (fun j ↦ n j.castSucc) := eq_shIterates_iff.2 hrec
  let xNat : ℕ → E := fun k ↦ if hk : k ≤ N then x ⟨k, Nat.lt_succ_of_le hk⟩ else x 0
  let nNat : ℕ → E := fun k ↦ if hk : k ≤ N then n ⟨k, Nat.lt_succ_of_le hk⟩ else n 0
  have hx_at : ∀ (k : ℕ) (hk : k ≤ N), xNat k = x ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun k hk ↦ by simp [xNat, hk]
  have hn_at : ∀ (k : ℕ) (hk : k ≤ N), nNat k = n ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun k hk ↦ by simp [nNat, hk]
  obtain ⟨i, hi_le, hi_int⟩ := sh_const_step_halts_le_shMaxIter (R := R) hβ₀ hδ hh hC hq
    (x := xNat) (n := nNat) (by rw [hx_at 0 (Nat.zero_le N)]; exact hx0) fun k hk_lt _ ↦ by
      have hkN : k < N := lt_of_lt_of_le hk_lt hN
      refine ⟨by rw [hx_at k hkN.le, hn_at k hkN.le]; exact hn ⟨k, Nat.lt_succ_of_le hkN.le⟩, ?_⟩
      rw [hx_at (k + 1) hkN, hx_at k hkN.le, hn_at k hkN.le]
      let idx : Fin N := ⟨k, hkN⟩
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)) = idx.succ := rfl
      have hcast : (⟨k, Nat.lt_succ_of_le hkN.le⟩ : Fin (N + 1)) = idx.castSucc := rfl
      rw [hsucc, hcast, hx_eq, shIterates_constStepMatrix_succ, ← hx_eq]
  have hiN : i ≤ N := hi_le.trans hN
  rw [hx_at i hiN] at hi_int
  exact notMem_interior_of_mem_sepHyperplaneSet (hn ⟨i, Nat.lt_succ_of_le hiN⟩) hi_int

private lemma neg_single_mem_sepHyperplaneSet_closedBall {d N₀ : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {qHat x : EuclideanSpace ℝ (Fin d)} (hqHat : ∀ j : Fin d, j.val < N₀ → qHat.ofLp j = h)
    {j : Fin d} (hj : j.val < N₀) (hxj : x.ofLp j ≤ 0) :
    -EuclideanSpace.single j (1 : ℝ) ∈ sepHyperplaneSet (Metric.closedBall qHat h) x := by
  rw [mem_sepHyperplaneSet_iff]
  refine ⟨by rw [norm_neg]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j,
    fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hy_sq : ‖(y - qHat).ofLp j‖ ^ 2 ≤ ‖y - qHat‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k : Fin d ↦ ‖(y - qHat).ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h1 : |y.ofLp j - h| ^ 2 ≤ h ^ 2 :=
    calc |y.ofLp j - h| ^ 2 = ‖(y - qHat).ofLp j‖ ^ 2 := by
          change |y.ofLp j - h| ^ 2 = ‖y.ofLp j - qHat.ofLp j‖ ^ 2
          rw [hqHat j hj, Real.norm_eq_abs]
      _ ≤ ‖y - qHat‖ ^ 2 := hy_sq
      _ ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hy_coord : |y.ofLp j - h| ≤ h := by nlinarith [abs_nonneg (y.ofLp j - h)]
  have hy_nn : 0 ≤ y.ofLp j := by linarith [abs_le.1 hy_coord]
  rw [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  change -(y.ofLp j - x.ofLp j) ≤ 0; linarith

private def shOracleHist {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (oracle : M → M) (x₀ : M) : ℕ → ℕ → M
  | 0 => fun _ ↦ x₀
  | k + 1 =>
      let prev := shOracleHist H oracle x₀ k
      if hk : k < N then
        Function.update prev (k + 1) (prev k - ∑ j ∈ Finset.Iic ⟨k, hk⟩, H ⟨k, hk⟩ j •
          oracle (prev j.val))
      else prev

private lemma shOracleHist_eq_of_le {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (oracle : M → M) (x₀ : M)
    {a k m : ℕ} (hak : a ≤ k) (hkm : k ≤ m) :
    shOracleHist H oracle x₀ m a = shOracleHist H oracle x₀ k a := by
  induction m with
  | zero => rw [Nat.eq_zero_of_le_zero hkm]
  | succ m ih =>
      rcases Nat.of_le_succ hkm with hle | rfl
      · have hstep : shOracleHist H oracle x₀ (m + 1) a = shOracleHist H oracle x₀ m a := by
          simp only [shOracleHist]; split_ifs
          · exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [hstep, ih hle]
      · rfl

/-- Closed-loop iterate trajectory `x_0, ..., x_N` generated by running `H` against `oracle`. -/
def shOracleIterates {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (oracle : M → M) (x₀ : M) (k : Fin (N + 1)) : M :=
  shOracleHist H oracle x₀ N k.val

@[simp] theorem shOracleIterates_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (oracle : M → M) (x₀ : M) :
    shOracleIterates H oracle x₀ 0 = x₀ := by
  change shOracleHist H oracle x₀ N 0 = x₀
  rw [shOracleHist_eq_of_le H oracle x₀ le_rfl (Nat.zero_le N)]; rfl

@[simp] theorem shOracleIterates_succ {M : Type*} [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (oracle : M → M) (x₀ : M) (i : Fin N) :
    shOracleIterates H oracle x₀ i.succ =
      shOracleIterates H oracle x₀ i.castSucc -
        ∑ j ∈ Finset.Iic i, H i j • oracle (shOracleIterates H oracle x₀ j.castSucc) := by
  change shOracleHist H oracle x₀ N (i.val + 1) = _
  rw [shOracleHist_eq_of_le H oracle x₀ le_rfl (Nat.succ_le_of_lt i.isLt)]
  simp only [shOracleHist, i.isLt, ↓reduceDIte, Fin.eta, Function.update_self]
  have hprev : ∀ a ≤ i.val, shOracleHist H oracle x₀ i.val a = shOracleHist H oracle x₀ N a :=
    fun a ha ↦ (shOracleHist_eq_of_le H oracle x₀ ha i.isLt.le).symm
  rw [hprev i.val le_rfl]
  exact congrArg (shOracleHist H oracle x₀ N i.val - ·)
    (Finset.sum_congr rfl fun j hj ↦ by
      rw [hprev j.val (Fin.le_iff_val_le_val.1 (Finset.mem_Iic.1 hj))]; rfl)

private lemma shOracleIterates_coord_zero {d N₀ N : ℕ} (hdN : N₀ ≤ d)
    (H : Matrix (Fin N) (Fin N) ℝ)
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hor : ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d), j.val < N₀ → x.ofLp j ≤ 0 →
      ∃ idx : Fin d, idx.val ≤ j.val ∧ oracle x = -EuclideanSpace.single idx (1 : ℝ))
    (a : ℕ) (ha1 : a < N + 1) (haN₀ : a ≤ N₀) (m : Fin d) (ham : a ≤ m.val) :
    (shOracleIterates H oracle 0 ⟨a, ha1⟩).ofLp m = 0 := by
  induction a using Nat.strong_induction_on generalizing m with
  | _ a iha =>
    rcases a with _ | a
    · rw [show (⟨0, ha1⟩ : Fin (N + 1)) = 0 from rfl, shOracleIterates_zero]; rfl
    · let idx : Fin N := ⟨a, by omega⟩
      rw [show (⟨a + 1, ha1⟩ : Fin (N + 1)) = idx.succ from rfl, shOracleIterates_succ]
      have hprev0 : (shOracleIterates H oracle 0 idx.castSucc).ofLp m = 0 :=
        iha a (Nat.lt_succ_self a) (by omega) (by omega) m (by omega)
      have hsum0 : (∑ j ∈ Finset.Iic idx,
          H idx j • oracle (shOracleIterates H oracle 0 j.castSucc)).ofLp m = 0 := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j.val ≤ a := Fin.le_iff_val_le_val.1 (Finset.mem_Iic.1 hj)
        set xj := shOracleIterates H oracle 0 j.castSucc; let mj : Fin d := ⟨j.val, by omega⟩
        have hxj0 : xj.ofLp mj = 0 := iha j.val (by omega) (by omega) (by omega) mj le_rfl
        obtain ⟨sIdx, hs_le, hor_eq⟩ := hor xj mj (by change j.val < N₀; omega) hxj0.le
        have hne_m : m ≠ sIdx := fun hEq ↦ by
          rw [hEq] at ham; change j.val ≥ sIdx.val at hs_le; omega
        have hsingle : (EuclideanSpace.single sIdx (1 : ℝ)).ofLp m = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hne_m (1 : ℝ)
        have hor_m : (oracle xj).ofLp m = 0 := by
          rw [hor_eq]; change -((EuclideanSpace.single sIdx (1 : ℝ)).ofLp m) = 0
          rw [hsingle, neg_zero]
        change H idx j * (oracle xj).ofLp m = 0; rw [hor_m, mul_zero]
      change (shOracleIterates H oracle 0 idx.castSucc).ofLp m -
        (∑ j ∈ Finset.Iic idx, H idx j • oracle (shOracleIterates H oracle 0 j.castSucc)).ofLp m = 0
      rw [hprev0, hsum0, sub_zero]

/-- **Minimax optimal stopping lower bound (`Thm:SH-minimax-optimal`, `SeparatingHyperplane.tex`,
line 63; `Appendix.tex`, lines 109–112)**: whenever the problem class is nonempty and
`d ≥ max (shMaxIter β δ R) 1`, there exist `C ∈ C_{α, β, D}`, `q ∈ deltaInterior δ C`, `x₀` with
`‖x₀ - q‖ ≤ R`, and a valid oracle `oracle` such that every lower-triangular method `H` keeps
`x_0, ..., x_{N_max - 1} ∉ interior C`. -/
theorem sh_minimax_lower_bound {d : ℕ} {α β D : ℝ≥0∞}
    (hβ₀ : β ≠ 0) (hαβ : α ≤ β) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hh : 0 < shOptStepsize β δ) (hδα : ENNReal.ofReal δ ≤ α⁻¹)
    (hD_feas : D = ⊤ ∨ 2 * shOptStepsize β δ ≤ D.toReal)
    (hd1 : 1 ≤ d) (hdN : shMaxIter β δ R ≤ d) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (q x₀ : EuclideanSpace ℝ (Fin d))
      (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      InSetClass α β D C ∧ q ∈ deltaInterior δ C ∧ ‖x₀ - q‖ ≤ R ∧
      (∀ x, x ∉ interior C → oracle x ∈ sepHyperplaneSet C x) ∧
      ∀ (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) (k : Fin (N + 1)),
        k.val < shMaxIter β δ R → shOracleIterates H oracle x₀ k ∉ interior C := by
  classical
  let Ed := EuclideanSpace ℝ (Fin d)
  have hnt : Nontrivial Ed := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h0 ↦ by
    have := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) h0; simp at this⟩
  set h : ℝ := shOptStepsize β δ; set N₀ : ℕ := shMaxIter β δ R
  have hh_ge_δ : δ ≤ h := le_max_left δ _; have hr_sm : β⁻¹.toReal ≤ h := le_max_right δ _
  have hr_sc : ENNReal.ofReal h ≤ α⁻¹ := by
    dsimp only [h]; rw [shOptStepsize_def]; rcases le_total δ β⁻¹.toReal with hle | hle
    · rw [max_eq_right hle, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hβ₀)]
      exact ENNReal.inv_le_inv.2 hαβ
    · rw [max_eq_left hle]; exact hδα
  rcases Nat.eq_zero_or_pos N₀ with hN0 | hN_pos
  · set C : Set Ed := Metric.closedBall (0 : Ed) h
    let oracle : Ed → Ed := fun x ↦ if hx : x ∉ interior C then
      ((sepHyperplaneSet_nonempty_iff_notMem_interior
        isClosed_closedBall (convex_closedBall (0 : Ed) h)).2 hx).choose else 0
    refine ⟨C, 0, 0, oracle, inSetClass_closedBall_of_bounds hβ₀ hh hr_sm hr_sc hD_feas,
      mem_deltaInterior_iff.2 (Metric.closedBall_subset_closedBall hh_ge_δ),
      by simpa using hR, fun x hx ↦ ?_, fun _ _ k hk ↦ by omega⟩
    dsimp only [oracle]; simp only [hx]
    exact ((sepHyperplaneSet_nonempty_iff_notMem_interior
      isClosed_closedBall (convex_closedBall (0 : Ed) h)).2 hx).choose_spec
  · have hN₀_pos_r : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.2 hN_pos
    have hsqrt_pos : 0 < Real.sqrt (N₀ : ℝ) := Real.sqrt_pos.2 hN₀_pos_r
    have hsqrt_ge_one : 1 ≤ Real.sqrt (N₀ : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hN_pos)
    set R' : ℝ := Real.sqrt (N₀ : ℝ) * h - (h - δ)
    have hR'_nn : 0 ≤ R' := by
      rw [show R' = (Real.sqrt (N₀ : ℝ) - 1) * h + δ by dsimp only [R']; ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hsqrt_ge_one) hh.le) hδ
    have hR'_le : R' ≤ R := by
      have hfl : (N₀ : ℝ) ≤ (R + h - δ) ^ 2 / h ^ 2 :=
        Nat.floor_le (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hRhd_nn : 0 ≤ R + h - δ := by linarith
      have hsq_le : (Real.sqrt (N₀ : ℝ) * h) ^ 2 ≤ (R + h - δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hN₀_pos_r.le]; exact (le_div_iff₀ (sq_pos_of_pos hh)).1 hfl
      have hprod_le : Real.sqrt (N₀ : ℝ) * h ≤ R + h - δ := by
        nlinarith [mul_nonneg hsqrt_pos.le hh.le]
      dsimp only [R']; linarith
    let qHat : Ed := WithLp.toLp 2 fun j : Fin d ↦ if j.val < N₀ then h else 0
    let q : Ed := WithLp.toLp 2 fun j : Fin d ↦
      if j.val < N₀ then R' / Real.sqrt (N₀ : ℝ) else 0
    set C : Set Ed := Metric.closedBall qHat h
    have hsum_const : ∀ c : ℝ,
        (∑ j : Fin d, (if j.val < N₀ then c else 0) ^ 2) = (N₀ : ℝ) * c ^ 2 := fun c ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hdN)))]
      · rw [Finset.sum_map]
        have hcongr : (∑ i : Fin N₀, (if (Fin.castLEEmb hdN i).val < N₀ then c else 0) ^ 2) =
            ∑ _i : Fin N₀, c ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          have hi_lt : (Fin.castLEEmb hdN i).val < N₀ := i.isLt; simp only [hi_lt, ↓reduceIte]
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro j _ hj_not
        have hge : ¬ (j.val < N₀) := fun hj_lt ↦ hj_not <|
          Finset.mem_map.2 ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, by ext; rfl⟩
        simp [hge]
    have hq_norm : ‖(0 : Ed) - q‖ ≤ R := by
      rw [zero_sub, norm_neg]
      have hsq : ‖q‖ ^ 2 = R' ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ j : Fin d, ‖q.ofLp j‖ ^ 2) =
            ∑ j : Fin d, (if j.val < N₀ then R' / Real.sqrt (N₀ : ℝ) else 0) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            change ‖(if j.val < N₀ then R' / Real.sqrt (N₀ : ℝ) else 0)‖ ^ 2 = _
            rw [Real.norm_eq_abs, sq_abs]
        rw [h1, hsum_const, div_pow, Real.sq_sqrt hN₀_pos_r.le, mul_div_cancel₀ _ hN₀_pos_r.ne']
      exact (show ‖q‖ = R' by nlinarith [norm_nonneg q]) ▸ hR'_le
    have hqqHat_dist : ‖q - qHat‖ = h - δ := by
      have hsq : ‖q - qHat‖ ^ 2 = (h - δ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hstep : R' / Real.sqrt (N₀ : ℝ) - h = -(h - δ) / Real.sqrt (N₀ : ℝ) := by
          dsimp only [R']; field_simp [hsqrt_pos.ne']; ring
        have h1 : (∑ j : Fin d, ‖(q - qHat).ofLp j‖ ^ 2) =
            ∑ j : Fin d, (if j.val < N₀ then -(h - δ) / Real.sqrt (N₀ : ℝ) else 0) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            change ‖q.ofLp j - qHat.ofLp j‖ ^ 2 = _
            by_cases hj : j.val < N₀
            · simp only [q, qHat, hj, ↓reduceIte, Real.norm_eq_abs, sq_abs, hstep]
            · simp [q, qHat, hj]
        rw [h1, hsum_const, div_pow, neg_sq, Real.sq_sqrt hN₀_pos_r.le,
          mul_div_cancel₀ _ hN₀_pos_r.ne']
      have hhd_nn : 0 ≤ h - δ := sub_nonneg.2 hh_ge_δ
      nlinarith [norm_nonneg (q - qHat)]
    have hq_int : q ∈ deltaInterior δ C := mem_deltaInterior_iff.2 fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      calc ‖y - qHat‖ = ‖(y - q) + (q - qHat)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - q‖ + ‖q - qHat‖ := norm_add_le _ _
        _ ≤ δ + (h - δ) := add_le_add hy (le_of_eq hqqHat_dist)
        _ = h := add_sub_cancel _ _
    have hqHat_coord : ∀ j : Fin d, j.val < N₀ → qHat.ofLp j = h := fun j hj ↦ by simp [qHat, hj]
    let suppSet : Ed → Finset (Fin d) := fun x ↦
      Finset.univ.filter fun j : Fin d ↦ j.val < N₀ ∧ x.ofLp j ≤ 0
    let oracle : Ed → Ed := fun x ↦
      if hS : (suppSet x).Nonempty then -EuclideanSpace.single ((suppSet x).min' hS) (1 : ℝ)
      else if hx : x ∉ interior C then ((sepHyperplaneSet_nonempty_iff_notMem_interior
        isClosed_closedBall (convex_closedBall qHat h)).2 hx).choose else 0
    have horacle_valid : ∀ x : Ed, x ∉ interior C → oracle x ∈ sepHyperplaneSet C x := by
      intro x hx; dsimp only [oracle]; split_ifs with hS
      · have hmem := Finset.mem_filter.1 (Finset.min'_mem (suppSet x) hS)
        exact neg_single_mem_sepHyperplaneSet_closedBall hh.le hqHat_coord hmem.2.1 hmem.2.2
      · exact ((sepHyperplaneSet_nonempty_iff_notMem_interior
          isClosed_closedBall (convex_closedBall qHat h)).2 hx).choose_spec
    have hor_min : ∀ (x : Ed) (j : Fin d), j.val < N₀ → x.ofLp j ≤ 0 →
        ∃ idx : Fin d, idx.val ≤ j.val ∧ oracle x = -EuclideanSpace.single idx (1 : ℝ) := by
      intro x j hj hxj
      have hmj : j ∈ suppSet x := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, hxj⟩
      refine ⟨(suppSet x).min' ⟨j, hmj⟩,
        Fin.le_iff_val_le_val.1 (Finset.min'_le (suppSet x) j hmj), ?_⟩
      dsimp only [oracle]; simp only [show (suppSet x).Nonempty from ⟨j, hmj⟩, ↓reduceDIte]
    refine ⟨C, q, 0, oracle, inSetClass_closedBall_of_bounds hβ₀ hh hr_sm hr_sc hD_feas,
      hq_int, hq_norm, horacle_valid, fun N H k hk_lt ↦ ?_⟩
    let mLast : Fin d := ⟨N₀ - 1, by omega⟩
    have hk_zero := shOracleIterates_coord_zero hdN H hor_min k.val k.isLt hk_lt.le mLast
      (show k.val ≤ mLast.val by change k.val ≤ N₀ - 1; omega)
    exact notMem_interior_of_mem_sepHyperplaneSet <|
      neg_single_mem_sepHyperplaneSet_closedBall hh.le hqHat_coord
        (show mLast.val < N₀ by change N₀ - 1 < N₀; omega) hk_zero.le

/-- **Minimax optimal separating hyperplane stopping theorem (`Thm:SH-minimax-optimal`,
`SeparatingHyperplane.tex`, lines 61–64)**: combines the minimax optimal stopping guarantee for
constant stepsize `shOptStepsize β δ` with the matching lower bound across all lower-triangular
separating hyperplane methods `H`. -/
theorem thm_sh_minimax_optimal {α β D : ℝ≥0∞} (hβ₀ : β ≠ 0) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hR : 0 ≤ R) (hh : 0 < shOptStepsize β δ) :
    (∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      {C : Set F}, InSetClass α β D C → ∀ {q : F}, q ∈ deltaInterior δ C →
      ∀ {x n : ℕ → F}, ‖x 0 - q‖ ≤ R →
      (∀ k < shMaxIter β δ R, (∀ j ≤ k, x j ∉ interior C) →
        n k ∈ sepHyperplaneSet C (x k) ∧ x (k + 1) = x k - shOptStepsize β δ • n k) →
      ∃ i ≤ shMaxIter β δ R, x i ∈ interior C) ∧
    (∀ {d : ℕ}, 1 ≤ d → shMaxIter β δ R ≤ d → α ≤ β → ENNReal.ofReal δ ≤ α⁻¹ →
      (D = ⊤ ∨ 2 * shOptStepsize β δ ≤ D.toReal) →
      ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (q x₀ : EuclideanSpace ℝ (Fin d))
        (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        InSetClass α β D C ∧ q ∈ deltaInterior δ C ∧ ‖x₀ - q‖ ≤ R ∧
        (∀ x, x ∉ interior C → oracle x ∈ sepHyperplaneSet C x) ∧
        ∀ (N : ℕ) (H : Matrix (Fin N) (Fin N) ℝ) (k : Fin (N + 1)),
          k.val < shMaxIter β δ R → shOracleIterates H oracle x₀ k ∉ interior C) :=
  ⟨fun hC _ hq _ _ hx0 hstep ↦ sh_const_step_halts_le_shMaxIter hβ₀ hδ hh hC hq hx0 hstep,
    fun hd1 hdN hαβ hδα hD_feas ↦
      sh_minimax_lower_bound hβ₀ hαβ hδ hR hh hδα hD_feas hd1 hdN⟩

end MinimaxOptimalMethod

end Papers.arxiv_2410_14811
