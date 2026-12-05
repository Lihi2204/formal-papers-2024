module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.Algorithm

/-!
# Piecewise-Multilinear Grid Interpolation and Backward Value-Policy Loop

Formalizes the finite-grid piecewise-multilinear interpolation operator and the backward dynamic
programming value-table and optimal attention allocation policy recursion of Algorithm 3.1
(`algo:1`, Section 3 of Cui, Gao, and Kong, `arXiv:2403.18528`). Establishes continuity, exact node
recovery, interval bound preservation, affine reproduction of the attention capacity coordinate on
the grid range, and feasibility of the multilinearly interpolated attention allocation policy in
the attention budget simplex.

## Main declarations

- `Papers.arxiv_2403_18528.rampWeight`, `Papers.arxiv_2403_18528.gridWeights`,
  `Papers.arxiv_2403_18528.gridInterp`: clamped piecewise-linear barycentric weights and
  tensor-product multilinear interpolation on finite $(\Lambda, \bm{f})$ grids, together with
  continuity (`continuous_gridInterp`), node exactness (`gridInterp_node`), interval bound
  preservation (`gridInterp_mem_Icc`), and capacity identity (`gridInterp_Lambda`).
- `Papers.arxiv_2403_18528.AttentionLQProblem.algoBackwardStep`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.algoValueInterp`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.algoValueInterp_properties`: backward interpolated
  value recursion from $h_T^{\mathrm{alg}} = q_T$ down to $t = 0$, with joint continuity,
  nonnegativity, and explicit upper bounds.
- `Papers.arxiv_2403_18528.AttentionLQProblem.algoNodeOptAttn`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.algoNodeOptAttn_spec`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.algoAttnInterp`: grid-node empirical optimal
  attention vector and its coordinatewise multilinear policy interpolant, with joint continuity
  (`continuous_algoAttnInterp`), node exactness (`algoAttnInterp_node`), simplex feasibility
  (`algoAttnInterp_mem_simplex`), and node Bellman attainment (`algoValueInterp_node_eq`).

## Source correspondence

- Section 3, Algorithm 3.1 (`algo:1`), Steps 1–5: `gridInterp`, `algoBackwardStep`,
  `algoValueInterp`, `algoValueInterp_properties`, `algoNodeOptAttn`, `algoNodeOptAttn_spec`,
  `algoAttnInterp`, `continuous_algoAttnInterp`, `algoAttnInterp_node`,
  `algoAttnInterp_mem_simplex`, `algoValueInterp_node_eq`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section GridInterpolationAndBackwardLoop

/-- Clamped affine ramp weight $w(x_0, x_1, x) = \min(1, \max(0, (x - x_0)/(x_1 - x_0)))$
mapping $x \le x_0$ to $0$ and $x \ge x_1$ to $1$ whenever $x_0 < x_1$. -/
noncomputable def rampWeight (x₀ x₁ x : ℝ) : ℝ :=
  if x₁ ≤ x₀ then 0 else max 0 (min 1 ((x - x₀) / (x₁ - x₀)))

/-- Definitional unfolding of `rampWeight`. -/
lemma rampWeight_def (x₀ x₁ x : ℝ) :
    rampWeight x₀ x₁ x = if x₁ ≤ x₀ then 0 else max 0 (min 1 ((x - x₀) / (x₁ - x₀))) := by rfl

/-- Nonnegativity of `rampWeight`. -/
lemma rampWeight_nonneg (x₀ x₁ x : ℝ) : 0 ≤ rampWeight x₀ x₁ x := by
  unfold rampWeight; split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- Upper bound `rampWeight x₀ x₁ x ≤ 1`. -/
lemma rampWeight_le_one (x₀ x₁ x : ℝ) : rampWeight x₀ x₁ x ≤ 1 := by
  unfold rampWeight; split_ifs
  · exact zero_le_one
  · exact max_le zero_le_one (min_le_left 1 _)

/-- Continuity of `rampWeight x₀ x₁` in `x`. -/
lemma continuous_rampWeight (x₀ x₁ : ℝ) : Continuous (rampWeight x₀ x₁) := by
  unfold rampWeight; split_ifs
  · exact continuous_const
  · exact continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const _))

/-- Left-clamping identity `rampWeight x₀ x₁ x = 0` for `x ≤ x₀`. -/
lemma rampWeight_of_le {x₀ x₁ x : ℝ} (hx : x ≤ x₀) : rampWeight x₀ x₁ x = 0 := by
  unfold rampWeight; split_ifs with h
  · rfl
  · have hsub : (x - x₀) / (x₁ - x₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr (not_le.mp h).le)
    rw [min_eq_right (le_trans hsub zero_le_one), max_eq_left hsub]

/-- Right-clamping identity `rampWeight x₀ x₁ x = 1` for `x₀ < x₁` and `x₁ ≤ x`. -/
lemma rampWeight_of_ge {x₀ x₁ x : ℝ} (hlt : x₀ < x₁) (hx : x₁ ≤ x) :
    rampWeight x₀ x₁ x = 1 := by
  have hnot : ¬ (x₁ ≤ x₀) := not_le.mpr hlt
  simp only [rampWeight, hnot, ↓reduceIte]
  have hdiv : 1 ≤ (x - x₀) / (x₁ - x₀) := by
    rw [one_le_div (sub_pos.mpr hlt)]; linarith
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

/-- Adjacent interval ordering `rampWeight x₁ x₂ x ≤ rampWeight x₀ x₁ x` when `x₀ < x₁`. -/
lemma rampWeight_antitone {x₀ x₁ x₂ x : ℝ} (h01 : x₀ < x₁) :
    rampWeight x₁ x₂ x ≤ rampWeight x₀ x₁ x := by
  by_cases hx : x ≤ x₁
  · rw [rampWeight_of_le hx]; exact rampWeight_nonneg x₀ x₁ x
  · rw [rampWeight_of_ge h01 (not_le.mp hx).le]; exact rampWeight_le_one x₁ x₂ x

private lemma rampWeight_mul_sub {x₀ x₁ : ℝ} (hlt : x₀ < x₁) (x : ℝ) :
    rampWeight x₀ x₁ x * (x₁ - x₀) = min x₁ x - min x₀ x := by
  by_cases hx0 : x ≤ x₀
  · rw [rampWeight_of_le hx0, zero_mul, min_eq_right (hx0.trans hlt.le), min_eq_right hx0,
      sub_self]
  · by_cases hx1 : x₁ ≤ x
    · rw [rampWeight_of_ge hlt hx1, one_mul, min_eq_left hx1, min_eq_left (hlt.le.trans hx1)]
    · have hnot : ¬ (x₁ ≤ x₀) := not_le.mpr hlt
      have hdiv0 : 0 ≤ (x - x₀) / (x₁ - x₀) :=
        div_nonneg (sub_nonneg.mpr (not_le.mp hx0).le) (sub_nonneg.mpr hlt.le)
      have hdiv1 : (x - x₀) / (x₁ - x₀) ≤ 1 :=
        (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [not_le.mp hx1])
      simp only [rampWeight, hnot, ↓reduceIte, min_eq_right hdiv1, max_eq_right hdiv0]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), min_eq_right (not_le.mp hx1).le,
        min_eq_left (not_le.mp hx0).le]

/-- Convex barycentric weight `gridWeights grid x i` for 1D clamped piecewise-linear interpolation
on a strictly increasing grid `grid : Fin N → ℝ` (`0 < N`). -/
noncomputable def gridWeights {N : ℕ} (grid : Fin N → ℝ) (x : ℝ) (i : Fin N) : ℝ :=
  if hN : N ≤ 1 then 1
  else if hi0 : i.1 = 0 then 1 - rampWeight (grid ⟨0, by omega⟩) (grid ⟨1, by omega⟩) x
  else if hiN : i.1 + 1 = N then
    rampWeight (grid ⟨N - 2, by omega⟩) (grid ⟨N - 1, by omega⟩) x
  else
    rampWeight (grid ⟨i.1 - 1, by omega⟩) (grid i) x -
      rampWeight (grid i) (grid ⟨i.1 + 1, by omega⟩) x

/-- Definitional unfolding of `gridWeights`. -/
lemma gridWeights_def {N : ℕ} (grid : Fin N → ℝ) (x : ℝ) (i : Fin N) :
    gridWeights grid x i =
      if hN : N ≤ 1 then 1
      else if _ : i.1 = 0 then 1 - rampWeight (grid ⟨0, by omega⟩) (grid ⟨1, by omega⟩) x
      else if _ : i.1 + 1 = N then
        rampWeight (grid ⟨N - 2, by omega⟩) (grid ⟨N - 1, by omega⟩) x
      else
        rampWeight (grid ⟨i.1 - 1, by omega⟩) (grid i) x -
          rampWeight (grid i) (grid ⟨i.1 + 1, by omega⟩) x := by rfl

/-- Continuity of `x ↦ gridWeights grid x i`. -/
lemma continuous_gridWeights {N : ℕ} (grid : Fin N → ℝ) (i : Fin N) :
    Continuous (fun x ↦ gridWeights grid x i) := by
  unfold gridWeights
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub (continuous_rampWeight _ _)
  · exact continuous_rampWeight _ _
  · exact (continuous_rampWeight _ _).sub (continuous_rampWeight _ _)

/-- Nonnegativity of `gridWeights` on a strictly increasing grid. -/
lemma gridWeights_nonneg {N : ℕ} {grid : Fin N → ℝ} (hmono : StrictMono grid)
    (x : ℝ) (i : Fin N) : 0 ≤ gridWeights grid x i := by
  unfold gridWeights; split_ifs with hN hi0 hiN
  · exact zero_le_one
  · exact sub_nonneg.mpr (rampWeight_le_one _ _ x)
  · exact rampWeight_nonneg _ _ x
  · refine sub_nonneg.mpr (rampWeight_antitone ?_)
    exact hmono (Fin.mk_lt_mk.mpr (by omega))

/-- Partition-of-unity identity `∑ i, gridWeights grid x i = 1` for `0 < N`. -/
lemma sum_gridWeights_eq_one {N : ℕ} (hN : 0 < N) (grid : Fin N → ℝ) (x : ℝ) :
    ∑ i : Fin N, gridWeights grid x i = 1 := by
  by_cases h1 : N ≤ 1
  · have hNeq : N = 1 := by omega
    subst hNeq; simp [gridWeights]
  · let w : ℕ → ℝ := fun j ↦
      if hj : j + 1 < N then rampWeight (grid ⟨j, by omega⟩) (grid ⟨j + 1, hj⟩) x else 0
    have hterm (i : Fin N) : gridWeights grid x i =
        (if i.1 = 0 then 1 else w (i.1 - 1)) - (if i.1 + 1 = N then 0 else w i.1) := by
      have hi := i.isLt
      by_cases hi0 : i.1 = 0
      · have h0N : ¬ (0 + 1 = N) := by omega
        have h0lt : 0 + 1 < N := by omega
        simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte]
        have hw0 : w 0 = rampWeight (grid ⟨0, by omega⟩) (grid ⟨1, by omega⟩) x := by
          simp only [w, h0lt, ↓reduceDIte]
        simp only [h0N, ↓reduceIte, hw0]
      · by_cases hiN : i.1 + 1 = N
        · have hprev : i.1 - 1 + 1 < N := by omega
          have hidx1 : (⟨i.1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨i.1 - 1 + 1, hprev⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte, hiN, sub_zero]
          have hwi : w (i.1 - 1) =
              rampWeight (grid ⟨N - 2, by omega⟩) (grid ⟨N - 1, by omega⟩) x := by
            simp only [w, hprev, ↓reduceDIte, hidx1, hidx2]
          rw [hwi]
        · have hprev : i.1 - 1 + 1 < N := by omega
          have hcur : i.1 + 1 < N := by omega
          have hidx1 : (⟨i.1 - 1 + 1, hprev⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
          simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte, hiN]
          have hwp : w (i.1 - 1) = rampWeight (grid ⟨i.1 - 1, by omega⟩) (grid i) x := by
            simp only [w, hprev, ↓reduceDIte, hidx1]
          have hwc : w i.1 = rampWeight (grid i) (grid ⟨i.1 + 1, by omega⟩) x := by
            simp only [w, hcur, ↓reduceDIte, hidx2]
          rw [hwp, hwc]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hsumL : (∑ i : Fin N, if i.1 = 0 then (1 : ℝ) else w (i.1 - 1)) =
        ∑ j ∈ Finset.range N, if j = 0 then (1 : ℝ) else w (j - 1) :=
      Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then (1 : ℝ) else w (j - 1)) N
    have hsumR : (∑ i : Fin N, if i.1 + 1 = N then (0 : ℝ) else w i.1) =
        ∑ j ∈ Finset.range N, if j + 1 = N then (0 : ℝ) else w j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ if j + 1 = N then (0 : ℝ) else w j) N
    rw [hsumL, hsumR]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    subst hm
    have hL : ∑ j ∈ Finset.range (m + 1), (if j = 0 then (1 : ℝ) else w (j - 1)) =
        1 + ∑ j ∈ Finset.range m, w j := by
      rw [Finset.sum_range_succ']; simp; ring
    have hR : ∑ j ∈ Finset.range (m + 1), (if j + 1 = m + 1 then (0 : ℝ) else w j) =
        ∑ j ∈ Finset.range m, w j := by
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      simp [Nat.ne_of_lt hjlt]
    rw [hL, hR]; ring

/-- Kronecker-delta property `gridWeights grid (grid m) i = if i = m then 1 else 0` on a strictly
increasing grid. -/
lemma gridWeights_self {N : ℕ} {grid : Fin N → ℝ} (hmono : StrictMono grid) (m i : Fin N) :
    gridWeights grid (grid m) i = if i = m then 1 else 0 := by
  have hi := i.isLt
  have hm := m.isLt
  by_cases hN : N ≤ 1
  · have him : i = m := Fin.ext (by omega)
    simp only [gridWeights, hN, ↓reduceDIte, him, ↓reduceIte]
  · by_cases hi0 : i.1 = 0
    · simp only [gridWeights, hN, ↓reduceDIte, hi0]
      by_cases him : i = m
      · subst him
        have h0 : (⟨0, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
        simp only [↓reduceIte, h0, rampWeight_of_le le_rfl, sub_zero]
      · have hne : m.1 ≠ 0 := fun h ↦ him (Fin.ext (hi0.trans h.symm))
        have hm1 : (⟨1, by omega⟩ : Fin N) ≤ m := Fin.mk_le_mk.mpr (by omega)
        have h01 : grid ⟨0, by omega⟩ < grid ⟨1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr one_pos)
        simp only [him, ↓reduceIte, rampWeight_of_ge h01 (hmono.monotone hm1), sub_self]
    · by_cases hiN : i.1 + 1 = N
      · simp only [gridWeights, hN, ↓reduceDIte, hi0, hiN]
        by_cases him : i = m
        · subst him
          have hN1 : (⟨N - 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          have hlt : grid ⟨N - 2, by omega⟩ < grid ⟨N - 1, by omega⟩ :=
            hmono (Fin.mk_lt_mk.mpr (by omega))
          simp only [↓reduceIte, ← hN1, rampWeight_of_ge hlt le_rfl]
        · have hne : m.1 ≠ i.1 := fun h ↦ him (Fin.ext h.symm)
          have hmle : m ≤ ⟨N - 2, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          simp only [him, ↓reduceIte, rampWeight_of_le (hmono.monotone hmle)]
      · simp only [gridWeights, hN, ↓reduceDIte, hi0, hiN]
        by_cases him : i = m
        · subst him
          have hlt1 : grid ⟨i.1 - 1, by omega⟩ < grid i := hmono (Fin.mk_lt_mk.mpr (by omega))
          simp only [↓reduceIte, rampWeight_of_ge hlt1 le_rfl, rampWeight_of_le le_rfl, sub_zero]
        · simp only [him, ↓reduceIte]
          have hne : m.1 ≠ i.1 := fun h ↦ him (Fin.ext h.symm)
          by_cases hmi : m.1 < i.1
          · have hm1 : m ≤ ⟨i.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            have hm2 : m ≤ i := Fin.mk_le_mk.mpr (by omega)
            rw [rampWeight_of_le (hmono.monotone hm1), rampWeight_of_le (hmono.monotone hm2),
              sub_self]
          · have hlt1 : grid ⟨i.1 - 1, by omega⟩ < grid i := hmono (Fin.mk_lt_mk.mpr (by omega))
            have hlt2 : grid i < grid ⟨i.1 + 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
            have him0 : i ≤ m := Fin.mk_le_mk.mpr (by omega)
            have hi1m : (⟨i.1 + 1, by omega⟩ : Fin N) ≤ m := Fin.mk_le_mk.mpr (by omega)
            rw [rampWeight_of_ge hlt1 (hmono.monotone him0),
              rampWeight_of_ge hlt2 (hmono.monotone hi1m), sub_self]

/-- Exact 1D affine reproduction `∑ i, gridWeights grid x i * grid i = x` for every `x` in the
grid interval `[grid 0, grid (N - 1)]`. -/
lemma sum_gridWeights_mul_self {N : ℕ} (hN : 0 < N) {grid : Fin N → ℝ} (hmono : StrictMono grid)
    {x : ℝ} (hx : x ∈ Set.Icc (grid ⟨0, hN⟩) (grid ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) :
    ∑ i : Fin N, gridWeights grid x i * grid i = x := by
  by_cases h1 : N ≤ 1
  · have hNeq : N = 1 := by omega
    subst hNeq
    rw [Fin.sum_univ_one]
    simp only [gridWeights, le_rfl, ↓reduceDIte, one_mul]
    have hx0 : (⟨0, hN⟩ : Fin 1) = 0 := Fin.ext rfl
    have hx1 : (⟨1 - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin 1) = 0 := Fin.ext rfl
    rw [hx0, hx1] at hx
    exact le_antisymm hx.1 hx.2
  · let w : ℕ → ℝ := fun j ↦
      if hj : j + 1 < N then rampWeight (grid ⟨j, by omega⟩) (grid ⟨j + 1, hj⟩) x else 0
    let g : ℕ → ℝ := fun j ↦ if hj : j < N then grid ⟨j, hj⟩ else 0
    have hterm (i : Fin N) : gridWeights grid x i * grid i =
        (if i.1 = 0 then g 0 else w (i.1 - 1) * g i.1) -
          (if i.1 + 1 = N then 0 else w i.1 * g i.1) := by
      have hi := i.isLt
      have hgi : g i.1 = grid i := by simp [g, hi]
      by_cases hi0 : i.1 = 0
      · have h0N : ¬ (0 + 1 = N) := by omega
        have h0lt : 0 + 1 < N := by omega
        have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
        have hg0 : g 0 = grid i := by simp [g, hN, hi_eq]
        have hw0 : w 0 = rampWeight (grid ⟨0, by omega⟩) (grid ⟨1, by omega⟩) x := by
          simp [w, h0lt]
        simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte, h0N, hw0, hg0]
        ring
      · by_cases hiN : i.1 + 1 = N
        · have hprev : i.1 - 1 + 1 < N := by omega
          have hidx1 : (⟨i.1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨i.1 - 1 + 1, hprev⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hwi : w (i.1 - 1) =
              rampWeight (grid ⟨N - 2, by omega⟩) (grid ⟨N - 1, by omega⟩) x := by
            simp only [w, hprev, ↓reduceDIte, hidx1, hidx2]
          simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte, hiN, hwi, hgi, sub_zero]
        · have hprev : i.1 - 1 + 1 < N := by omega
          have hcur : i.1 + 1 < N := by omega
          have hidx1 : (⟨i.1 - 1 + 1, hprev⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
          have hwp : w (i.1 - 1) = rampWeight (grid ⟨i.1 - 1, by omega⟩) (grid i) x := by
            simp only [w, hprev, ↓reduceDIte, hidx1]
          have hwc : w i.1 = rampWeight (grid i) (grid ⟨i.1 + 1, by omega⟩) x := by
            simp only [w, hcur, ↓reduceDIte, hidx2]
          simp only [gridWeights, h1, ↓reduceDIte, hi0, ↓reduceIte, hiN, hwp, hwc, hgi]
          ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hsumL : (∑ i : Fin N, if i.1 = 0 then g 0 else w (i.1 - 1) * g i.1) =
        ∑ j ∈ Finset.range N, if j = 0 then g 0 else w (j - 1) * g j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then g 0 else w (j - 1) * g j) N
    have hsumR : (∑ i : Fin N, if i.1 + 1 = N then (0 : ℝ) else w i.1 * g i.1) =
        ∑ j ∈ Finset.range N, if j + 1 = N then (0 : ℝ) else w j * g j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ if j + 1 = N then (0 : ℝ) else w j * g j) N
    rw [hsumL, hsumR]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    subst hm
    have hL : ∑ j ∈ Finset.range (m + 1), (if j = 0 then g 0 else w (j - 1) * g j) =
        g 0 + ∑ j ∈ Finset.range m, w j * g (j + 1) := by
      rw [Finset.sum_range_succ']; simp; ring
    have hR : ∑ j ∈ Finset.range (m + 1), (if j + 1 = m + 1 then (0 : ℝ) else w j * g j) =
        ∑ j ∈ Finset.range m, w j * g j := by
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    have hdiff : (g 0 + ∑ j ∈ Finset.range m, w j * g (j + 1)) -
          ∑ j ∈ Finset.range m, w j * g j =
        g 0 + ∑ j ∈ Finset.range m, w j * (g (j + 1) - g j) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL, hR, hdiff]
    have hstep : ∑ j ∈ Finset.range m, w j * (g (j + 1) - g j) =
        ∑ j ∈ Finset.range m, (min (g (j + 1)) x - min (g j) x) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have hj1 : j + 1 < m + 1 := by omega
      have hj0 : j < m + 1 := by omega
      have hlt : grid ⟨j, hj0⟩ < grid ⟨j + 1, hj1⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
      simp only [w, hj1, ↓reduceDIte, g, hj0]
      exact rampWeight_mul_sub hlt x
    rw [hstep, Finset.sum_range_sub (fun j ↦ min (g j) x) m]
    have hg0_eq : g 0 = grid ⟨0, hN⟩ := by simp [g]
    have hgm_eq : g m = grid ⟨m + 1 - 1, Nat.sub_lt hN zero_lt_one⟩ := by simp [g]
    rw [hg0_eq, hgm_eq, min_eq_right hx.2, min_eq_left hx.1]
    ring

/-- Tensor-product clamped piecewise-multilinear interpolation on finite grids
`ΛGrid : Fin N → ℝ` and `fGrid : Fin k → Fin M → ℝ`. -/
noncomputable def gridInterp {k N M : ℕ} (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (table : Fin N → (Fin k → Fin M) → ℝ) (Λ : ℝ) (f : Fin k → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ ι : Fin k → Fin M,
    gridWeights ΛGrid Λ i * (∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) * table i ι

/-- Definitional unfolding of `gridInterp`. -/
lemma gridInterp_def {k N M : ℕ} (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (table : Fin N → (Fin k → Fin M) → ℝ) (Λ : ℝ) (f : Fin k → ℝ) :
    gridInterp ΛGrid fGrid table Λ f =
      ∑ i : Fin N, ∑ ι : Fin k → Fin M,
        gridWeights ΛGrid Λ i * (∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) *
          table i ι := by rfl

/-- Continuity of `gridInterp` in $(\Lambda, \bm{f})$. -/
theorem continuous_gridInterp {k N M : ℕ} (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (table : Fin N → (Fin k → Fin M) → ℝ) :
    Continuous (Function.uncurry (gridInterp ΛGrid fGrid table)) := by
  simp only [Function.uncurry_def, gridInterp_def]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun ι _ ↦ ?_
  have hwΛ : Continuous (fun p : ℝ × (Fin k → ℝ) ↦ gridWeights ΛGrid p.1 i) :=
    (continuous_gridWeights ΛGrid i).comp continuous_fst
  have hwf : Continuous (fun p : ℝ × (Fin k → ℝ) ↦
      ∏ j : Fin k, gridWeights (fGrid j) (p.2 j) (ι j)) :=
    continuous_finsetProd _ fun j _ ↦
      (continuous_gridWeights (fGrid j) (ι j)).comp ((continuous_apply j).comp continuous_snd)
  exact (hwΛ.mul hwf).mul continuous_const

/-- Exact recovery at every grid node `(ΛGrid i₀, fun j ↦ fGrid j (ι₀ j))`. -/
theorem gridInterp_node {k N M : ℕ} {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (table : Fin N → (Fin k → Fin M) → ℝ) (i₀ : Fin N) (ι₀ : Fin k → Fin M) :
    gridInterp ΛGrid fGrid table (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)) = table i₀ ι₀ := by
  simp only [gridInterp_def, gridWeights_self hΛ]
  have hf_w (ι : Fin k → Fin M) :
      (∏ j : Fin k, gridWeights (fGrid j) (fGrid j (ι₀ j)) (ι j)) = if ι = ι₀ then 1 else 0 := by
    simp_rw [fun j ↦ gridWeights_self (hf j) (ι₀ j) (ι j)]
    by_cases h : ι = ι₀
    · subst h; simp
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, ι j₀ ≠ ι₀ j₀ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [hf_w]
  simp

/-- Pointwise monotonicity of `gridInterp` in the node table when the grids are strictly
increasing. -/
theorem gridInterp_mono {k N M : ℕ} {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    {table₁ table₂ : Fin N → (Fin k → Fin M) → ℝ}
    (hle : ∀ i ι, table₁ i ι ≤ table₂ i ι) (Λ : ℝ) (f : Fin k → ℝ) :
    gridInterp ΛGrid fGrid table₁ Λ f ≤ gridInterp ΛGrid fGrid table₂ Λ f := by
  simp only [gridInterp_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ι _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (hle i ι) (mul_nonneg (gridWeights_nonneg hΛ Λ i) ?_)
  exact Finset.prod_nonneg fun j _ ↦ gridWeights_nonneg (hf j) (f j) (ι j)

/-- Linearity of `gridInterp` over finite sums of node tables. -/
lemma gridInterp_sum {k N M : ℕ} {α : Type*} (s : Finset α)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (tables : α → Fin N → (Fin k → Fin M) → ℝ) (Λ : ℝ) (f : Fin k → ℝ) :
    (∑ a ∈ s, gridInterp ΛGrid fGrid (tables a) Λ f) =
      gridInterp ΛGrid fGrid (fun i ι ↦ ∑ a ∈ s, tables a i ι) Λ f := by
  simp only [gridInterp_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Convexity and interval bound preservation: if all grid table values lie in `[a, b]`, then
`gridInterp` lies in `[a, b]` everywhere on $\mathbb{R} \times \mathbb{R}^k$. -/
theorem gridInterp_mem_Icc {k N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (table : Fin N → (Fin k → Fin M) → ℝ) {a b : ℝ}
    (hbounds : ∀ i ι, a ≤ table i ι ∧ table i ι ≤ b) (Λ : ℝ) (f : Fin k → ℝ) :
    a ≤ gridInterp ΛGrid fGrid table Λ f ∧ gridInterp ΛGrid fGrid table Λ f ≤ b := by
  have hw_sum : (∑ i : Fin N, ∑ ι : Fin k → Fin M,
      gridWeights ΛGrid Λ i * ∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) = 1 := by
    simp_rw [← Finset.mul_sum]
    have hprod_sum : (∑ ι : Fin k → Fin M, ∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) = 1 := by
      rw [← Fintype.prod_sum fun j m ↦ gridWeights (fGrid j) (f j) m]
      exact Finset.prod_eq_one fun j _ ↦ sum_gridWeights_eq_one hM (fGrid j) (f j)
    simp_rw [hprod_sum, mul_one, sum_gridWeights_eq_one hN ΛGrid Λ]
  have hconst (c : ℝ) : gridInterp ΛGrid fGrid (fun _ _ ↦ c) Λ f = c := by
    simp only [gridInterp_def, ← Finset.sum_mul, hw_sum, one_mul]
  exact ⟨hconst a ▸ gridInterp_mono hΛ hf (fun i ι ↦ (hbounds i ι).1) Λ f,
    hconst b ▸ gridInterp_mono hΛ hf (fun i ι ↦ (hbounds i ι).2) Λ f⟩

/-- Piecewise-linear identity for the attention capacity coordinate: `gridInterp` reproduces `Λ`
identically on the grid interval `[ΛGrid 0, ΛGrid (N - 1)]`. -/
theorem gridInterp_Lambda {k N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {ΛGrid : Fin N → ℝ} (hΛ : StrictMono ΛGrid) (fGrid : Fin k → Fin M → ℝ)
    {Λ : ℝ} (hΛ_mem : Λ ∈ Set.Icc (ΛGrid ⟨0, hN⟩) (ΛGrid ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
    (f : Fin k → ℝ) :
    gridInterp ΛGrid fGrid (fun i _ ↦ ΛGrid i) Λ f = Λ := by
  simp only [gridInterp_def]
  have hprod_sum : (∑ ι : Fin k → Fin M, ∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) = 1 := by
    rw [← Fintype.prod_sum fun j m ↦ gridWeights (fGrid j) (f j) m]
    exact Finset.prod_eq_one fun j _ ↦ sum_gridWeights_eq_one hM (fGrid j) (f j)
  have hfactor (i : Fin N) :
      (∑ ι : Fin k → Fin M,
        gridWeights ΛGrid Λ i * (∏ j : Fin k, gridWeights (fGrid j) (f j) (ι j)) * ΛGrid i) =
      gridWeights ΛGrid Λ i * ΛGrid i := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hprod_sum, one_mul]
  simp_rw [hfactor]
  exact sum_gridWeights_mul_self hN hΛ hΛ_mem

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- One backward step of the Monte Carlo grid value recursion: given next-stage interpolated value
function `hNext`, evaluates the empirical minimum over `attentionSimplex k (max 0 (ΛGrid i))` on
every grid node `(i, ι)` and multilinearly interpolates the resulting table. -/
noncomputable def algoBackwardStep {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hNext : ℝ → (Fin k → ℝ) → ℝ) : ℝ → (Fin k → ℝ) → ℝ :=
  let table : Fin N → (Fin k → Fin M) → ℝ := fun i ι ↦
    sInf ((fun lam ↦ P.mcPreObj t hNext (max 0 (ΛGrid i)) lam
      (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i)))
  gridInterp ΛGrid fGrid table

/-- Definitional unfolding of `algoBackwardStep`. -/
lemma algoBackwardStep_def {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hNext : ℝ → (Fin k → ℝ) → ℝ) :
    P.algoBackwardStep t ΛGrid fGrid eps1 eps2 eps3 hNext =
      gridInterp ΛGrid fGrid (fun i ι ↦
        sInf ((fun lam ↦ P.mcPreObj t hNext (max 0 (ΛGrid i)) lam
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) ''
          attentionSimplex k (max 0 (ΛGrid i)))) := by rfl

/-- Backward interpolated value function sequence $h_t^{\mathrm{alg}}(\Lambda, \bm{f})$ defined
recursively from $t = T$ down to $t = 0$. -/
noncomputable def algoValueInterp {L1 L2 N M : ℕ}
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (t : ℕ) : ℝ → (Fin k → ℝ) → ℝ :=
  if ht : t < T then
    P.algoBackwardStep ⟨t, ht⟩ ΛGrid fGrid eps1 eps2 eps3
      (algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t + 1))
  else fun _ _ ↦ P.qT
termination_by T - t

/-- Backward recursion step for `algoValueInterp` when `t < T`. -/
lemma algoValueInterp_succ {L1 L2 N M : ℕ}
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    {t : ℕ} (ht : t < T) :
    P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t =
      P.algoBackwardStep ⟨t, ht⟩ ΛGrid fGrid eps1 eps2 eps3
        (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t + 1)) := by
  ext Λ f; rw [algoValueInterp]; simp [ht]

/-- Terminal boundary identity `algoValueInterp = fun _ _ ↦ P.qT` for `T ≤ t`. -/
lemma algoValueInterp_of_ge {L1 L2 N M : ℕ}
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    {t : ℕ} (ht : T ≤ t) :
    P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t = fun _ _ ↦ P.qT := by
  ext Λ f; rw [algoValueInterp]; simp [not_lt.mpr ht]

/-- Terminal value identity $h_T^{\mathrm{alg}}(\Lambda, \bm{f}) = q_T$. -/
@[simp]
lemma algoValueInterp_T {L1 L2 N M : ℕ}
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) :
    P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 T Λ f = P.qT := by
  rw [P.algoValueInterp_of_ge ΛGrid fGrid eps1 eps2 eps3 le_rfl]

/-- Joint continuity, nonnegativity, and explicit upper bound preservation along the backward
interpolated value recursion when every stage empirical gain matrix is positive definite on the
attention simplex. -/
theorem algoValueInterp_properties {L1 L2 N M : ℕ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hN : 0 < N) (hM : 0 < M) {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hPD : ∀ (t : Fin T) (i : Fin N) (ι : Fin k → Fin M) (lam : Fin k → ℝ),
      lam ∈ attentionSimplex k (max 0 (ΛGrid i)) → ∀ (l1 : Fin L1),
      (P.A t + P.mcEmpiricalSecondMoment
        (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1))
        (max 0 (max 0 (ΛGrid i) - ∑ j, lam j)) lam (fun j ↦ fGrid j (ι j))
        (P.mcNormSignalSample lam (fun j ↦ fGrid j (ι j)) (eps1 l1)) eps2 eps3).PosDef)
    (t : ℕ) :
    Continuous (Function.uncurry (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t)) ∧
      (∀ Λ f, 0 ≤ P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t Λ f) ∧
      (∀ Λ f, P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t Λ f ≤ P.dpUpperBound t) := by
  by_cases ht : t < T
  · obtain ⟨ih_cont, ih_nn, ih_le⟩ :=
      algoValueInterp_properties hL1 hL2 hN hM hΛ hf eps1 eps2 eps3 hPD (t + 1)
    let tf : Fin T := ⟨t, ht⟩
    let hNext := P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t + 1)
    have htbl (i : Fin N) (ι : Fin k → Fin M) :
        0 ≤ sInf ((fun lam ↦ P.mcPreObj tf hNext (max 0 (ΛGrid i)) lam
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i))) ∧
        sInf ((fun lam ↦ P.mcPreObj tf hNext (max 0 (ΛGrid i)) lam
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i))) ≤
          P.q tf + P.a tf ^ 2 * P.dpUpperBound (t + 1) := by
      let S := (fun lam ↦ P.mcPreObj tf hNext (max 0 (ΛGrid i)) lam
        (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i))
      have hSne : S.Nonempty := ⟨_, ⟨0, zero_mem_attentionSimplex (le_max_left 0 _), rfl⟩⟩
      have hSnn : ∀ y ∈ S, 0 ≤ y := by
        rintro _ ⟨lam, hlam, rfl⟩
        dsimp only
        rw [mcPreObj_def]
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L1)) (Finset.sum_nonneg fun l1 _ ↦ ?_)
        exact (P.mcPostObj_nonneg_and_le hL2 tf (fun f' ↦ ⟨ih_nn _ f', ih_le _ f'⟩)
          lam (fun j ↦ fGrid j (ι j)) _ eps2 eps3 (hPD tf i ι lam hlam l1)).1
      have h0mem : P.mcPreObj tf hNext (max 0 (ΛGrid i)) 0
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ∈ S :=
        ⟨0, zero_mem_attentionSimplex (le_max_left 0 _), rfl⟩
      have h0le : P.mcPreObj tf hNext (max 0 (ΛGrid i)) 0
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤
          P.q tf + P.a tf ^ 2 * P.dpUpperBound (t + 1) := by
        rw [mcPreObj_def]
        calc (L1 : ℝ)⁻¹ * ∑ l1 : Fin L1, P.mcPostObj tf hNext _ 0 (fun j ↦ fGrid j (ι j))
              (P.mcNormSignalSample 0 _ (eps1 l1)) eps2 eps3
            ≤ (L1 : ℝ)⁻¹ * ∑ _l1 : Fin L1, (P.q tf + P.a tf ^ 2 * P.dpUpperBound (t + 1)) := by
              gcongr with l1 _
              exact (P.mcPostObj_nonneg_and_le hL2 tf (fun f' ↦ ⟨ih_nn _ f', ih_le _ f'⟩)
                0 (fun j ↦ fGrid j (ι j)) _ eps2 eps3
                (hPD tf i ι 0 (zero_mem_attentionSimplex (le_max_left 0 _)) l1)).2
          _ = P.q tf + P.a tf ^ 2 * P.dpUpperBound (t + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL1.ne'), one_mul]
      exact ⟨le_csInf hSne hSnn, le_trans (csInf_le ⟨0, hSnn⟩ h0mem) h0le⟩
    rw [P.algoValueInterp_succ ΛGrid fGrid eps1 eps2 eps3 ht, P.dpUpperBound_succ ht]
    refine ⟨continuous_gridInterp ΛGrid fGrid _, fun Λ f ↦ ?_, fun Λ f ↦ ?_⟩
    · exact (gridInterp_mem_Icc hN hM hΛ hf _ htbl Λ f).1
    · exact (gridInterp_mem_Icc hN hM hΛ hf _ htbl Λ f).2
  · rw [P.algoValueInterp_of_ge ΛGrid fGrid eps1 eps2 eps3 (not_lt.mp ht),
      P.dpUpperBound_of_ge (not_lt.mp ht)]
    exact ⟨continuous_const, fun _ _ ↦ P.qT_pos.le, fun _ _ ↦ le_rfl⟩
termination_by T - t

/-- Empirical optimal attention allocation vector at grid node `(ΛGrid i, fun j ↦ fGrid j (ι j))`
for stage `t` and next-stage value function `hNext`, defaulting to `0` if no simplex minimizer
exists. -/
noncomputable def algoNodeOptAttn {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hNext : ℝ → (Fin k → ℝ) → ℝ) (i : Fin N) (ι : Fin k → Fin M) : Fin k → ℝ := by
  classical
  exact if h : ∃ lamOpt ∈ attentionSimplex k (max 0 (ΛGrid i)),
      ∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i)),
        P.mcPreObj t hNext (max 0 (ΛGrid i)) lamOpt (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤
          P.mcPreObj t hNext (max 0 (ΛGrid i)) lam (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3
  then h.choose
  else 0

/-- Definitional unfolding of `algoNodeOptAttn`. -/
lemma algoNodeOptAttn_def {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hNext : ℝ → (Fin k → ℝ) → ℝ) (i : Fin N) (ι : Fin k → Fin M) :
    P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι = by
      classical
      exact if h : ∃ lamOpt ∈ attentionSimplex k (max 0 (ΛGrid i)),
          ∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i)),
            P.mcPreObj t hNext (max 0 (ΛGrid i)) lamOpt
                (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤
              P.mcPreObj t hNext (max 0 (ΛGrid i)) lam
                (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3
      then h.choose
      else 0 := by rfl

/-- Unconditional simplex membership of `algoNodeOptAttn` at every grid node `(i, ι)`. -/
lemma algoNodeOptAttn_mem_simplex {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hNext : ℝ → (Fin k → ℝ) → ℝ) (i : Fin N) (ι : Fin k → Fin M) :
    P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι ∈
      attentionSimplex k (max 0 (ΛGrid i)) := by
  classical
  rw [algoNodeOptAttn_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem_attentionSimplex (le_max_left 0 (ΛGrid i))

/-- Optimality specification of `algoNodeOptAttn`: when `hNext` is continuous and the empirical
gain matrix is positive definite on `attentionSimplex k (max 0 (ΛGrid i))`, `algoNodeOptAttn` lies
in the simplex, minimizes `mcPreObj` over the simplex, and attains its infimum `sInf`. -/
theorem algoNodeOptAttn_spec {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} (hh_cont : Continuous (Function.uncurry hNext))
    (i : Fin N) (ι : Fin k → Fin M)
    (hPD : ∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i)), ∀ l1 : Fin L1,
      (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (max 0 (ΛGrid i) - ∑ j, lam j)) lam
        (fun j ↦ fGrid j (ι j))
        (P.mcNormSignalSample lam (fun j ↦ fGrid j (ι j)) (eps1 l1)) eps2 eps3).PosDef) :
    P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι ∈
        attentionSimplex k (max 0 (ΛGrid i)) ∧
      (∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i)),
        P.mcPreObj t hNext (max 0 (ΛGrid i))
          (P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι)
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤
        P.mcPreObj t hNext (max 0 (ΛGrid i)) lam (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) ∧
      P.mcPreObj t hNext (max 0 (ΛGrid i))
          (P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι)
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 =
        sInf ((fun lam ↦ P.mcPreObj t hNext (max 0 (ΛGrid i)) lam
          (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i))) := by
  have hex : ∃ lamOpt ∈ attentionSimplex k (max 0 (ΛGrid i)),
      ∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i)),
        P.mcPreObj t hNext (max 0 (ΛGrid i)) lamOpt (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤
          P.mcPreObj t hNext (max 0 (ΛGrid i)) lam (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 :=
    P.exists_mcOptAttnAlloc t hh_cont (le_max_left 0 (ΛGrid i)) (fun j ↦ fGrid j (ι j))
      eps1 eps2 eps3 hPD
  have hchoose : P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι = hex.choose := by
    classical
    rw [algoNodeOptAttn]
    split_ifs
    rfl
  obtain ⟨hmem, hmin⟩ := hex.choose_spec
  rw [← hchoose] at hmem hmin
  refine ⟨hmem, hmin, ?_⟩
  let S := (fun lam ↦ P.mcPreObj t hNext (max 0 (ΛGrid i)) lam
    (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3) '' attentionSimplex k (max 0 (ΛGrid i))
  have hmemS : P.mcPreObj t hNext (max 0 (ΛGrid i))
      (P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι)
      (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ∈ S := ⟨_, hmem, rfl⟩
  have hlb : ∀ y ∈ S, P.mcPreObj t hNext (max 0 (ΛGrid i))
      (P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι)
      (fun j ↦ fGrid j (ι j)) eps1 eps2 eps3 ≤ y := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact hmin lam hlam
  exact le_antisymm (le_csInf ⟨_, hmemS⟩ hlb) (csInf_le ⟨_, hlb⟩ hmemS)

/-- Coordinatewise piecewise-multilinearly interpolated optimal attention allocation policy
$\bm{\lambda}_t^{\mathrm{alg}}(\Lambda, \bm{f})$ constructed from `algoNodeOptAttn` using
next-stage interpolated value function `algoValueInterp ... (t.1 + 1)`. -/
noncomputable def algoAttnInterp {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ gridInterp ΛGrid fGrid
    (fun i ι ↦ P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3
      (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1)) i ι j)
    Λ f

/-- Definitional unfolding of `algoAttnInterp`. -/
lemma algoAttnInterp_def {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) :
    P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 Λ f =
      fun j ↦ gridInterp ΛGrid fGrid
        (fun i ι ↦ P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3
          (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1)) i ι j)
        Λ f := by rfl

/-- Coordinate evaluation of `algoAttnInterp`. -/
@[simp]
lemma algoAttnInterp_apply {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) (j : Fin k) :
    P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 Λ f j =
      gridInterp ΛGrid fGrid
        (fun i ι ↦ P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3
          (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1)) i ι j)
        Λ f := by rfl

/-- Joint continuity of the multilinearly interpolated attention allocation policy
`algoAttnInterp` in $(\Lambda, \bm{f})$. -/
theorem continuous_algoAttnInterp {L1 L2 N M : ℕ} (t : Fin T)
    (ΛGrid : Fin N → ℝ) (fGrid : Fin k → Fin M → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ) :
    Continuous (Function.uncurry (P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3)) := by
  refine continuous_pi fun j ↦ ?_
  exact continuous_gridInterp ΛGrid fGrid _

/-- Exact node recovery for `algoAttnInterp` at every grid point
`(ΛGrid i₀, fun j ↦ fGrid j (ι₀ j))`. -/
theorem algoAttnInterp_node {L1 L2 N M : ℕ} (t : Fin T)
    {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (i₀ : Fin N) (ι₀ : Fin k → Fin M) :
    P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)) =
      P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3
        (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1)) i₀ ι₀ := by
  ext j
  exact gridInterp_node hΛ hf _ i₀ ι₀

/-- Feasibility of the multilinearly interpolated attention policy `algoAttnInterp` in
`attentionSimplex k Λ` whenever the capacity grid is nonnegative and `Λ` lies in the grid range
`[ΛGrid 0, ΛGrid (N - 1)]`. -/
theorem algoAttnInterp_mem_simplex {L1 L2 N M : ℕ} (t : Fin T)
    (hN : 0 < N) (hM : 0 < M) {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (hΛ0 : 0 ≤ ΛGrid ⟨0, hN⟩)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    {Λ : ℝ} (hΛ_mem : Λ ∈ Set.Icc (ΛGrid ⟨0, hN⟩) (ΛGrid ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
    (f : Fin k → ℝ) :
    P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 Λ f ∈ attentionSimplex k Λ := by
  let hNext := P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1)
  have hnode (i : Fin N) (ι : Fin k → Fin M) :
      (∀ j, 0 ≤ P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι j) ∧
        (∑ j, P.algoNodeOptAttn t ΛGrid fGrid eps1 eps2 eps3 hNext i ι j) ≤ ΛGrid i := by
    have hi_nn : 0 ≤ ΛGrid i :=
      hΛ0.trans (hΛ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
    have hmem := P.algoNodeOptAttn_mem_simplex t ΛGrid fGrid eps1 eps2 eps3 hNext i ι
    rwa [max_eq_right hi_nn, mem_attentionSimplex_iff] at hmem
  rw [mem_attentionSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h0 : (0 : ℝ) = gridInterp ΛGrid fGrid (fun _ _ ↦ 0) Λ f := by simp [gridInterp_def]
    rw [algoAttnInterp_apply, h0]
    exact gridInterp_mono hΛ hf (fun i ι ↦ (hnode i ι).1 j) Λ f
  · simp_rw [algoAttnInterp_apply]
    rw [gridInterp_sum]
    exact (gridInterp_mono hΛ hf (fun i ι ↦ (hnode i ι).2) Λ f).trans_eq
      (gridInterp_Lambda hN hM hΛ fGrid hΛ_mem f)

/-- Consistency between the interpolated value function `algoValueInterp` and interpolated policy
`algoAttnInterp` at every grid node `(ΛGrid i₀, fun j ↦ fGrid j (ι₀ j))`: `algoValueInterp` equals
`mcPreObj` evaluated at `algoAttnInterp` and minimizes `mcPreObj` over the simplex. -/
theorem algoValueInterp_node_eq {L1 L2 N M : ℕ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hN : 0 < N) (hM : 0 < M) {ΛGrid : Fin N → ℝ} {fGrid : Fin k → Fin M → ℝ}
    (hΛ : StrictMono ΛGrid) (hf : ∀ j, StrictMono (fGrid j))
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hPD : ∀ (t : Fin T) (i : Fin N) (ι : Fin k → Fin M) (lam : Fin k → ℝ),
      lam ∈ attentionSimplex k (max 0 (ΛGrid i)) → ∀ (l1 : Fin L1),
      (P.A t + P.mcEmpiricalSecondMoment
        (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1))
        (max 0 (max 0 (ΛGrid i) - ∑ j, lam j)) lam (fun j ↦ fGrid j (ι j))
        (P.mcNormSignalSample lam (fun j ↦ fGrid j (ι j)) (eps1 l1)) eps2 eps3).PosDef)
    (t : Fin T) (i₀ : Fin N) (ι₀ : Fin k → Fin M) :
    P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t.1 (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)) =
        P.mcPreObj t (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1))
          (max 0 (ΛGrid i₀))
          (P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)))
          (fun j ↦ fGrid j (ι₀ j)) eps1 eps2 eps3 ∧
      ∀ lam ∈ attentionSimplex k (max 0 (ΛGrid i₀)),
        P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t.1 (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)) ≤
          P.mcPreObj t (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1))
            (max 0 (ΛGrid i₀)) lam (fun j ↦ fGrid j (ι₀ j)) eps1 eps2 eps3 := by
  have ih_cont :=
    (P.algoValueInterp_properties hL1 hL2 hN hM hΛ hf eps1 eps2 eps3 hPD (t.1 + 1)).1
  obtain ⟨_, hmin, hsInf⟩ :=
    P.algoNodeOptAttn_spec t ΛGrid fGrid eps1 eps2 eps3 ih_cont i₀ ι₀ (hPD t i₀ ι₀)
  have hval : P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 t.1
      (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)) =
      P.mcPreObj t (P.algoValueInterp ΛGrid fGrid eps1 eps2 eps3 (t.1 + 1))
        (max 0 (ΛGrid i₀))
        (P.algoAttnInterp t ΛGrid fGrid eps1 eps2 eps3 (ΛGrid i₀) (fun j ↦ fGrid j (ι₀ j)))
        (fun j ↦ fGrid j (ι₀ j)) eps1 eps2 eps3 := by
    rw [P.algoValueInterp_succ ΛGrid fGrid eps1 eps2 eps3 t.isLt, algoBackwardStep_def,
      gridInterp_node hΛ hf _ i₀ ι₀, P.algoAttnInterp_node t hΛ hf eps1 eps2 eps3 i₀ ι₀, hsInf]
  exact ⟨hval, fun lam hlam ↦ hval.trans_le
    ((P.algoAttnInterp_node t hΛ hf eps1 eps2 eps3 i₀ ι₀).symm ▸ hmin lam hlam)⟩

end AttentionLQProblem

end GridInterpolationAndBackwardLoop

end Papers.arxiv_2403_18528
