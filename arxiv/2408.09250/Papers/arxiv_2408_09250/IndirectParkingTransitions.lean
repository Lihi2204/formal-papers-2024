module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
public import Papers.arxiv_2408_09250.Preliminaries
public import Papers.arxiv_2408_09250.DirectTransitions

/-!
# Parking Orbit Transition Matrices (`arxiv-2408.09250`, Section 4.2)

This module formalizes the Section 4.2 parking-orbit Markov chain transition matrices,
lead-time segment weights, source discrepancy counterexamples, and unichain stationary distributions
$\pi^{q_p}, \pi^{r_p}$ under standard Lean axioms:

1. **Parking demand failure matrix $P_{f_p}$**: `parkingFailureMatrix`, entrywise nonnegativity,
   column sums, column stochasticity, lower triangularity, diagonal value $\eta_0$, bottom-row
   positivity of $P_{f_p}^k$ for $k \ge \max(\bar{N}_{\mathrm{sat}_p}, 1)$, parameter
   `ContinuousOn`, and Erratum 6 (`printedParkingFailureBottomCol0`,
   `printedParkingFailureCol0_sum_lt_one`).
2. **Non-reordering parking transition $P_{r_p/q_p}$**: weighted $\ell^1$ contraction bounds for
   both $P_{f_p} C_{r_p}^+$ and $C_{r_p}^+ P_{f_p}$, Neumann series invertibility and
   nonnegativity, repaired transition `parkingQToRTransition`
   ($C_{r_p}^- (I - P_{f_p} C_{r_p}^+)^{-1} P_{f_p}$), right-inverse equivalence
   `parkingQToRTransition_eq_right`, column stochasticity,
   infinite series `parkingQToR_hasSum`, parameter `ContinuousOn`, and Erratum 4
   (`printedParkingQToRTransition`, `printedParkingQToR_twoState_sum_eq_two`).
3. **Parking lead-time parameters, $P_{q_p/r_p}$, and stationary distributions $\pi^{q_p},
   \pi^{r_p}$**: `parkingQuot` ($m_p$), `parkingLeftTime` ($T_{lp}$), `parkingRightTime`
   ($T_{rp}$), repaired $\rho_{p_3}, \rho_{p_4}$ (`parkingRho3`, `parkingRho4`) matched to
   `shiftedExpMeasure`, Erratum 5 (`printedParkingRho3`, `printedParkingRho3_neg`),
   `parkingRToQTransition` reusing `replenishMatrix`, row-$q_p$ positivity, self-transition matrices
   `parkingSelfQ` / `parkingSelfR`, transpose unichainness, unique stationary distributions
   `parkingPiQ` / `parkingPiR`, coupling equations, and parameter `ContinuousOn`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 4.2
  (lines 455–510): `\label{eq:fail_matrix_park}` (lines 461–470), `\label{eq:indirect_q2r_park}`
  (lines 482–485), and `\label{eq:indirect_r2q_park}` (lines 494–510).

-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2408_09250

/-! ### 1. Parking demand failure matrix $P_{f_p}$ and Erratum 6 -/

section ParkingFailureMatrix

/-- Repaired parking-orbit demand failure matrix $P_{f_p}$ on `Fin (N_bar_p + 1)` ordered by
descending stock level `x = (Fin.rev i : ℕ)`, `n = (Fin.rev j : ℕ)`. -/
def parkingFailureMatrix (N_bar_p : ℕ) (η : ℕ → ℝ) :
    Matrix (Fin (N_bar_p + 1)) (Fin (N_bar_p + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0 then 1
    else if (Fin.rev i : ℕ) = 0 ∧ 0 < (Fin.rev j : ℕ) then
      1 - ∑ d ∈ Finset.range (Fin.rev j : ℕ), η d
    else if 0 < (Fin.rev i : ℕ) ∧ (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
      η ((Fin.rev j : ℕ) - (Fin.rev i : ℕ))
    else 0

/-- Definitional formula for `parkingFailureMatrix`. -/
theorem parkingFailureMatrix_def (N_bar_p : ℕ) (η : ℕ → ℝ) :
    parkingFailureMatrix N_bar_p η =
      Matrix.of fun i j ↦
        if (Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0 then 1
        else if (Fin.rev i : ℕ) = 0 ∧ 0 < (Fin.rev j : ℕ) then
          1 - ∑ d ∈ Finset.range (Fin.rev j : ℕ), η d
        else if 0 < (Fin.rev i : ℕ) ∧ (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
          η ((Fin.rev j : ℕ) - (Fin.rev i : ℕ))
        else 0 := (rfl)

/-- Entrywise evaluation formula for `parkingFailureMatrix`. -/
@[simp, grind =]
theorem parkingFailureMatrix_apply (N_bar_p : ℕ) (η : ℕ → ℝ) (i j : Fin (N_bar_p + 1)) :
    parkingFailureMatrix N_bar_p η i j =
      if (Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0 then 1
      else if (Fin.rev i : ℕ) = 0 ∧ 0 < (Fin.rev j : ℕ) then
        1 - ∑ d ∈ Finset.range (Fin.rev j : ℕ), η d
      else if 0 < (Fin.rev i : ℕ) ∧ (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
        η ((Fin.rev j : ℕ) - (Fin.rev i : ℕ))
      else 0 := (rfl)

/-- Bottom-right entry of `parkingFailureMatrix` at stock levels `x = 0`, `n = 0` equals `1`. -/
theorem parkingFailureMatrix_apply_zero_zero {N_bar_p : ℕ} (η : ℕ → ℝ)
    {i j : Fin (N_bar_p + 1)} (hi : (Fin.rev i : ℕ) = 0) (hj : (Fin.rev j : ℕ) = 0) :
    parkingFailureMatrix N_bar_p η i j = 1 := by
  rw [parkingFailureMatrix_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hj⟩).elim]

/-- Bottom-row entry of `parkingFailureMatrix` at `x = 0` and `0 < n` equals
`1 - ∑ d ∈ Finset.range n, η d`. -/
theorem parkingFailureMatrix_apply_zero_pos {N_bar_p : ℕ} (η : ℕ → ℝ)
    {i j : Fin (N_bar_p + 1)} (hi : (Fin.rev i : ℕ) = 0) (hj : 0 < (Fin.rev j : ℕ)) :
    parkingFailureMatrix N_bar_p η i j = 1 - ∑ d ∈ Finset.range (Fin.rev j : ℕ), η d := by
  have h1 : ¬ ((Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0) := fun h ↦ hj.ne' h.2
  rw [parkingFailureMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hj⟩).elim]

/-- Entry of `parkingFailureMatrix` when `0 < x ≤ n` equals `η (n - x)`. -/
theorem parkingFailureMatrix_apply_pos_le {N_bar_p : ℕ} (η : ℕ → ℝ)
    {i j : Fin (N_bar_p + 1)} (hi : 0 < (Fin.rev i : ℕ))
    (hij : (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) :
    parkingFailureMatrix N_bar_p η i j = η ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) := by
  have h1 : ¬ ((Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0) := fun h ↦ hi.ne' h.1
  have h2 : ¬ ((Fin.rev i : ℕ) = 0 ∧ 0 < (Fin.rev j : ℕ)) := fun h ↦ hi.ne' h.1
  rw [parkingFailureMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_left_iff.mpr fun h ↦ (h ⟨hi, hij⟩).elim]

/-- Entry of `parkingFailureMatrix` vanishes when `n < x`. -/
theorem parkingFailureMatrix_apply_gt {N_bar_p : ℕ} (η : ℕ → ℝ)
    {i j : Fin (N_bar_p + 1)} (hij : (Fin.rev j : ℕ) < (Fin.rev i : ℕ)) :
    parkingFailureMatrix N_bar_p η i j = 0 := by
  have hi : (Fin.rev i : ℕ) ≠ 0 := by omega
  have h1 : ¬ ((Fin.rev i : ℕ) = 0 ∧ (Fin.rev j : ℕ) = 0) := fun h ↦ hi h.1
  have h2 : ¬ ((Fin.rev i : ℕ) = 0 ∧ 0 < (Fin.rev j : ℕ)) := fun h ↦ hi h.1
  have h3 : ¬ (0 < (Fin.rev i : ℕ) ∧ (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) :=
    fun h ↦ not_le.mpr hij h.2
  rw [parkingFailureMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]

/-- Every entry of `parkingFailureMatrix` is nonnegative when `∀ d, 0 ≤ η d` and all prefix sums
are at most `1`. -/
theorem parkingFailureMatrix_nonneg (N_bar_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (i j : Fin (N_bar_p + 1)) :
    0 ≤ parkingFailureMatrix N_bar_p η i j := by
  rw [parkingFailureMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (hsum _)
  · exact hη _
  · exact le_rfl

/-- Every column of `parkingFailureMatrix N_bar_p η` sums to `1`. -/
theorem parkingFailureMatrix_col_sum (N_bar_p : ℕ) (η : ℕ → ℝ) (j : Fin (N_bar_p + 1)) :
    ∑ i : Fin (N_bar_p + 1), parkingFailureMatrix N_bar_p η i j = 1 := by
  let n : ℕ := (Fin.rev j : ℕ)
  have hn_le : n ≤ N_bar_p := Nat.le_of_lt_succ (Fin.rev j).isLt
  let g : ℕ → ℝ := fun x ↦
    if x = 0 ∧ n = 0 then 1
    else if x = 0 ∧ 0 < n then 1 - ∑ d ∈ Finset.range n, η d
    else if 0 < x ∧ x ≤ n then η (n - x)
    else 0
  have hrev :
      ∑ i : Fin (N_bar_p + 1), parkingFailureMatrix N_bar_p η i j =
        ∑ x : Fin (N_bar_p + 1), g (x : ℕ) :=
    Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun i ↦ by
      simp only [parkingFailureMatrix_apply, g, n]
  rw [hrev, Fin.sum_univ_eq_sum_range g (N_bar_p + 1)]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [Finset.sum_eq_single 0]
    · simp [g, hn0]
    · intro x _ hx0
      have h1 : ¬ (x = 0 ∧ n = 0) := fun h ↦ hx0 h.1
      have h2 : ¬ (x = 0 ∧ 0 < n) := fun h ↦ hx0 h.1
      have h3 : ¬ (0 < x ∧ x ≤ n) := fun h ↦ by omega
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
    · simp
  · rw [Finset.sum_range_succ']
    have hg0 : g 0 = 1 - ∑ d ∈ Finset.range n, η d := by
      have h1 : ¬ ((0 : ℕ) = 0 ∧ n = 0) := fun h ↦ hn_pos.ne' h.2
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hn_pos⟩).elim]
    have hg_succ : ∀ x ∈ Finset.range N_bar_p, g (x + 1) = if x < n then η (n - 1 - x) else 0 := by
      intro x _
      have hne : x + 1 ≠ 0 := Nat.succ_ne_zero x
      have h1 : ¬ (x + 1 = 0 ∧ n = 0) := fun h ↦ hne h.1
      have h2 : ¬ (x + 1 = 0 ∧ 0 < n) := fun h ↦ hne h.1
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      by_cases hlt : x < n
      · have h3 : 0 < x + 1 ∧ x + 1 ≤ n := ⟨Nat.succ_pos x, hlt⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h3).elim, show n - (x + 1) = n - 1 - x by omega]
      · have h3 : ¬ (0 < x + 1 ∧ x + 1 ≤ n) := fun h ↦ hlt h.2
        rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
    rw [hg0, Finset.sum_congr rfl hg_succ, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range N_bar_p).filter (· < n) = Finset.range n := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hn_le, h⟩⟩
    rw [hfilt, Finset.sum_range_reflect η n]
    ring

/-- `parkingFailureMatrix N_bar_p η` is column-stochastic whenever `∀ d, 0 ≤ η d` and
`∀ n, ∑ d ∈ Finset.range n, η d ≤ 1`. -/
theorem parkingFailureMatrix_mem_colStochastic (N_bar_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) :
    parkingFailureMatrix N_bar_p η ∈ Matrix.colStochastic ℝ (Fin (N_bar_p + 1)) :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨parkingFailureMatrix_nonneg N_bar_p hη hsum, parkingFailureMatrix_col_sum N_bar_p η⟩

/-- Prefix-sum bound from `HasSum η 1` and nonnegativity. -/
theorem sum_range_le_one_of_hasSum {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d) (hhas : HasSum η 1) (n : ℕ) :
    ∑ d ∈ Finset.range n, η d ≤ 1 :=
  (hhas.summable.sum_le_tsum (Finset.range n) fun d _ ↦ hη d).trans_eq hhas.tsum_eq

/-- Prefix-sum bound from finite-support total sum `1`. -/
theorem sum_range_le_one_of_finite_sum {d_max : ℕ} {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (htot : ∑ d ∈ Finset.range (d_max + 1), η d = 1) (hgt : ∀ d, d_max < d → η d = 0) (n : ℕ) :
    ∑ d ∈ Finset.range n, η d ≤ 1 := by
  by_cases hn : n ≤ d_max + 1
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun d _ _ ↦ hη d).trans_eq htot
  · rw [not_le] at hn
    have hsub : Finset.range (d_max + 1) ⊆ Finset.range n := Finset.range_mono hn.le
    rw [← Finset.sum_subset hsub fun d _ hd ↦ hgt d (by
      simp only [Finset.mem_range, not_lt] at hd; omega)]
    exact htot.le

/-- `parkingFailureMatrix` is lower triangular (`i < j` entries vanish). -/
theorem parkingFailureMatrix_lower_triangular {N_bar_p : ℕ} {η : ℕ → ℝ}
    {i j : Fin (N_bar_p + 1)} (hij : (i : ℕ) < (j : ℕ)) :
    parkingFailureMatrix N_bar_p η i j = 0 := by
  have hrev : (Fin.rev j : ℕ) < (Fin.rev i : ℕ) := by
    simp only [Fin.val_rev]; have hj : (j : ℕ) ≤ N_bar_p := Nat.le_of_lt_succ j.isLt; omega
  exact parkingFailureMatrix_apply_gt η hrev

/-- Diagonal entry of `parkingFailureMatrix` at any positive stock level `0 < Fin.rev i` equals
`η 0`. -/
theorem parkingFailureMatrix_diag_eq {N_bar_p : ℕ} (η : ℕ → ℝ) {i : Fin (N_bar_p + 1)}
    (hi : 0 < (Fin.rev i : ℕ)) :
    parkingFailureMatrix N_bar_p η i i = η 0 := by
  rw [parkingFailureMatrix_apply_pos_le η hi le_rfl, Nat.sub_self]

private lemma parkingFailureMatrix_pow_bottom_diag (N_bar_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (k : ℕ) :
    1 ≤ (parkingFailureMatrix N_bar_p η ^ k) (Fin.last N_bar_p) (Fin.last N_bar_p) := by
  have hP := parkingFailureMatrix_mem_colStochastic N_bar_p hη hsum
  induction k with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm := Finset.single_le_sum (f := fun l : Fin (N_bar_p + 1) ↦
        (parkingFailureMatrix N_bar_p η ^ m) (Fin.last N_bar_p) l *
          parkingFailureMatrix N_bar_p η l (Fin.last N_bar_p))
      (fun l _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (pow_mem hP m))
        (parkingFailureMatrix_nonneg N_bar_p hη hsum l _))
      (Finset.mem_univ (Fin.last N_bar_p))
    have hbot : parkingFailureMatrix N_bar_p η (Fin.last N_bar_p) (Fin.last N_bar_p) = 1 :=
      parkingFailureMatrix_apply_zero_zero η (by simp) (by simp)
    linarith [show (parkingFailureMatrix N_bar_p η ^ m) (Fin.last N_bar_p) (Fin.last N_bar_p) *
        parkingFailureMatrix N_bar_p η (Fin.last N_bar_p) (Fin.last N_bar_p) =
        (parkingFailureMatrix N_bar_p η ^ m) (Fin.last N_bar_p) (Fin.last N_bar_p) by
      rw [hbot, mul_one]]

private lemma parkingFailureMatrix_pow_bottom_pos_aux (N_bar_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hpos : 0 < η d₀) :
    ∀ n : ℕ, n ≤ N_bar_p → ∀ (k : ℕ) (j : Fin (N_bar_p + 1)),
      (Fin.rev j : ℕ) = n → n ≤ k →
      0 < (parkingFailureMatrix N_bar_p η ^ k) (Fin.last N_bar_p) j := by
  have hP := parkingFailureMatrix_mem_colStochastic N_bar_p hη hsum
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn k j hj hk
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hj_last : j = Fin.last N_bar_p := Fin.rev_injective (by ext; simpa using hj)
      rw [hj_last]
      exact zero_lt_one.trans_le (parkingFailureMatrix_pow_bottom_diag N_bar_p hη hsum k)
    · have hk1 : 1 ≤ k := hn_pos.trans_le hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
      rw [pow_succ, Matrix.mul_apply]
      by_cases hle : n ≤ d₀
      · have hterm := Finset.single_le_sum (f := fun l : Fin (N_bar_p + 1) ↦
            (parkingFailureMatrix N_bar_p η ^ m) (Fin.last N_bar_p) l *
              parkingFailureMatrix N_bar_p η l j)
          (fun l _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (pow_mem hP m))
            (parkingFailureMatrix_nonneg N_bar_p hη hsum l j))
          (Finset.mem_univ (Fin.last N_bar_p))
        have hdiag := parkingFailureMatrix_pow_bottom_diag N_bar_p hη hsum m
        have hbot : 0 < parkingFailureMatrix N_bar_p η (Fin.last N_bar_p) j := by
          rw [parkingFailureMatrix_apply_zero_pos η (by simp) (hj ▸ hn_pos), hj]
          have hsub : Finset.range n ⊆ Finset.range d₀ := Finset.range_mono hle
          have hle1 : (∑ d ∈ Finset.range n, η d) + η d₀ ≤ ∑ d ∈ Finset.range (d₀ + 1), η d := by
            rw [Finset.sum_range_succ]
            exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ hη d) _
          linarith [hsum (d₀ + 1)]
        exact (mul_pos (zero_lt_one.trans_le hdiag) hbot).trans_le hterm
      · rw [not_le] at hle
        let n' : ℕ := n - d₀
        have hn'_lt : n' < n := Nat.sub_lt hn_pos hd₀
        have hn'_le : n' ≤ N_bar_p := hn'_lt.le.trans hn
        have hn'_pos : 0 < n' := Nat.sub_pos_of_lt hle
        have hn'_le_m : n' ≤ m := by omega
        let j' : Fin (N_bar_p + 1) := Fin.rev ⟨n', hn'_le.trans_lt (Nat.lt_succ_self _)⟩
        have hj'_rev : (Fin.rev j' : ℕ) = n' := by simp [j']
        have hrec := ih n' hn'_lt hn'_le m j' hj'_rev hn'_le_m
        have hstep : parkingFailureMatrix N_bar_p η j' j = η d₀ := by
          rw [parkingFailureMatrix_apply_pos_le η (hj'_rev ▸ hn'_pos) (by omega), hj, hj'_rev]
          congr 1; omega
        have hterm := Finset.single_le_sum (f := fun l : Fin (N_bar_p + 1) ↦
            (parkingFailureMatrix N_bar_p η ^ m) (Fin.last N_bar_p) l *
              parkingFailureMatrix N_bar_p η l j)
          (fun l _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (pow_mem hP m))
            (parkingFailureMatrix_nonneg N_bar_p hη hsum l j))
          (Finset.mem_univ j')
        exact (mul_pos hrec (hstep ▸ hpos)).trans_le hterm

/-- Bottom-row (`stockLevel = 0`) positivity of `parkingFailureMatrix N_bar_p η ^ k` whenever
`k ≥ max N_bar_p 1` and there exists `1 ≤ d₀` with `0 < η d₀`. -/
theorem parkingFailureMatrix_pow_bottom_pos_of_exists (N_bar_p : ℕ) {k : ℕ} {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hk : max N_bar_p 1 ≤ k) (j : Fin (N_bar_p + 1)) :
    0 < (parkingFailureMatrix N_bar_p η ^ k) (Fin.last N_bar_p) j := by
  obtain ⟨d₀, hd₀, hd₀_pos⟩ := hpos
  have hj_le : (Fin.rev j : ℕ) ≤ N_bar_p := Nat.le_of_lt_succ (Fin.rev j).isLt
  exact parkingFailureMatrix_pow_bottom_pos_aux N_bar_p hη hsum hd₀ hd₀_pos (Fin.rev j : ℕ)
    hj_le k j rfl (hj_le.trans ((le_max_left _ _).trans hk))

/-- Bottom-row positivity of `parkingFailureMatrix N_bar_p η ^ k` for `k ≥ max N_bar_p 1` when
`1 ≤ d_max`, `∀ d, 0 ≤ η d`, `∑ d ∈ Finset.range (d_max + 1), η d = 1`, `∀ d, d_max < d → η d = 0`,
and `0 < η d_max` (or via `parkingFailureMatrix_pow_bottom_pos_of_exists`). -/
theorem parkingFailureMatrix_pow_bottom_pos (N_bar_p : ℕ) {d_max k : ℕ} {η : ℕ → ℝ}
    (hd : 1 ≤ d_max) (hη : ∀ d, 0 ≤ η d)
    (htot : ∑ d ∈ Finset.range (d_max + 1), η d = 1) (hgt : ∀ d, d_max < d → η d = 0)
    (hpos : 0 < η d_max) (hk : max N_bar_p 1 ≤ k) (j : Fin (N_bar_p + 1)) :
    0 < (parkingFailureMatrix N_bar_p η ^ k) (Fin.last N_bar_p) j :=
  parkingFailureMatrix_pow_bottom_pos_of_exists N_bar_p hη
    (sum_range_le_one_of_finite_sum hη htot hgt) ⟨d_max, hd, hpos⟩ hk j

/-- Continuity of `x ↦ parkingFailureMatrix N_bar_p (η x)` on `s` when each `x ↦ η x d` is
continuous on `s`. -/
theorem continuousOn_parkingFailureMatrix {E : Type*} [TopologicalSpace E] (N_bar_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} (hη : ∀ d, ContinuousOn (fun x ↦ η x d) s) :
    ContinuousOn (fun x ↦ parkingFailureMatrix N_bar_p (η x)) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [parkingFailureMatrix_apply]
  split_ifs
  · exact continuousOn_const
  · exact continuousOn_const.sub (continuousOn_multiset_sum _ fun d _ ↦ hη d)
  · exact hη _
  · exact continuousOn_const

/-- Printed bottom-row entry in column `0` of `\label{eq:fail_matrix_park}` (line 467):
`1 - ∑ d ∈ Finset.range (N_bar_p + 1), η d` instead of `Finset.range N_bar_p`. -/
def printedParkingFailureBottomCol0 (N_bar_p : ℕ) (η : ℕ → ℝ) : ℝ :=
  1 - ∑ d ∈ Finset.range (N_bar_p + 1), η d

/-- Definitional formula for `printedParkingFailureBottomCol0`. -/
theorem printedParkingFailureBottomCol0_def :
    printedParkingFailureBottomCol0 = fun (N_bar_p : ℕ) (η : ℕ → ℝ) ↦
      1 - ∑ d ∈ Finset.range (N_bar_p + 1), η d := (rfl)

/-- Evaluation formula for `printedParkingFailureBottomCol0`. -/
@[simp, grind =]
theorem printedParkingFailureBottomCol0_apply (N_bar_p : ℕ) (η : ℕ → ℝ) :
    printedParkingFailureBottomCol0 N_bar_p η =
      1 - ∑ d ∈ Finset.range (N_bar_p + 1), η d := (rfl)

/-- Erratum 6 counterexample (`\label{eq:fail_matrix_park}`, line 467): for `1 ≤ N_bar_p`,
`0 < η N_bar_p`, and `∑ d ∈ Finset.range (N_bar_p + 1), η d ≤ 1`, replacing the bottom entry of
column `0` with `printedParkingFailureBottomCol0` produces column sum `1 - η N_bar_p < 1`. -/
theorem printedParkingFailureCol0_sum_lt_one {N_bar_p : ℕ} {η : ℕ → ℝ} (hN : 1 ≤ N_bar_p)
    (hpos : 0 < η N_bar_p) (hsum : ∑ d ∈ Finset.range (N_bar_p + 1), η d ≤ 1) :
    0 ≤ printedParkingFailureBottomCol0 N_bar_p η ∧
      (0 : Fin (N_bar_p + 1)) ≠ Fin.last N_bar_p ∧
      (∑ i ∈ Finset.univ.erase (Fin.last N_bar_p),
          parkingFailureMatrix N_bar_p η i 0) +
          printedParkingFailureBottomCol0 N_bar_p η =
        1 - η N_bar_p ∧
      (∑ i ∈ Finset.univ.erase (Fin.last N_bar_p),
          parkingFailureMatrix N_bar_p η i 0) +
          printedParkingFailureBottomCol0 N_bar_p η < 1 := by
  have hrev0 : (Fin.rev (0 : Fin (N_bar_p + 1)) : ℕ) = N_bar_p := by simp
  have hne : (0 : Fin (N_bar_p + 1)) ≠ Fin.last N_bar_p := by
    intro h; have hv := congr_arg Fin.val h; simp at hv; omega
  have hcol := parkingFailureMatrix_col_sum N_bar_p η 0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last N_bar_p))] at hcol
  have hbot : parkingFailureMatrix N_bar_p η (Fin.last N_bar_p) 0 =
      1 - ∑ d ∈ Finset.range N_bar_p, η d := by
    rw [parkingFailureMatrix_apply_zero_pos η (by simp) (by rw [hrev0]; exact hN), hrev0]
  have heq :
      (∑ i ∈ Finset.univ.erase (Fin.last N_bar_p), parkingFailureMatrix N_bar_p η i 0) +
          printedParkingFailureBottomCol0 N_bar_p η =
        1 - η N_bar_p := by
    rw [printedParkingFailureBottomCol0_apply, Finset.sum_range_succ]; linarith
  exact ⟨sub_nonneg.mpr hsum, hne, heq, by linarith⟩

end ParkingFailureMatrix

/-! ### 2. Non-reordering parking transition $P_{r_p/q_p}$ and Erratum 4 -/

section ParkingQToR

private lemma parkingFailureMatrix_weighted_col_bound (N_bar_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    {j : Fin (N_bar_p + 1)} (hj : 0 < (Fin.rev j : ℕ)) :
    ∑ i : Fin (N_bar_p + 1),
        directQToRWeight N_bar_p i * parkingFailureMatrix N_bar_p η i j ≤
      ((1 + η 0) / 2) * directQToRWeight N_bar_p j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hterm_le : ∀ i ∈ Finset.univ.erase j,
      directQToRWeight N_bar_p i * parkingFailureMatrix N_bar_p η i j ≤
        ((1 / 2 : ℝ) * directQToRWeight N_bar_p j) *
          parkingFailureMatrix N_bar_p η i j := by
    intro i hi
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1) with hlt | hgt
    · rw [parkingFailureMatrix_lower_triangular hlt, mul_zero, mul_zero]
    · have hw_le : directQToRWeight N_bar_p i ≤ (1 / 2 : ℝ) * directQToRWeight N_bar_p j := by
        rw [directQToRWeight_apply, directQToRWeight_apply, ← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      exact mul_le_mul_of_nonneg_right hw_le
        (parkingFailureMatrix_nonneg N_bar_p hη hsum i j)
  have hsum_erase_eq :
      ∑ i ∈ Finset.univ.erase j, parkingFailureMatrix N_bar_p η i j =
        1 - parkingFailureMatrix N_bar_p η j j := by
    have htot := parkingFailureMatrix_col_sum N_bar_p η j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at htot
    linarith
  have hsum_erase :
      ∑ i ∈ Finset.univ.erase j,
          directQToRWeight N_bar_p i * parkingFailureMatrix N_bar_p η i j ≤
        ((1 / 2 : ℝ) * directQToRWeight N_bar_p j) *
          (1 - parkingFailureMatrix N_bar_p η j j) :=
    (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.mul_sum, hsum_erase_eq])
  rw [parkingFailureMatrix_diag_eq η hj] at hsum_erase ⊢
  linarith

private lemma parkingFailure_mul_stateDivPos_apply (q_p r_p : ℕ) (η : ℕ → ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    (parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) i j =
      if r_p < stockLevel (q_p + r_p) j then parkingFailureMatrix (q_p + r_p) η i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hj : r_p < stockLevel (q_p + r_p) j <;> simp [hj]
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma stateDivPos_mul_parkingFailure_apply (q_p r_p : ℕ) (η : ℕ → ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) i j =
      if r_p < stockLevel (q_p + r_p) i then parkingFailureMatrix (q_p + r_p) η i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hi : r_p < stockLevel (q_p + r_p) i <;> simp [hi]
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Weighted $\ell^1$ contraction bound for `P_{f_p} * C_{r_p}^+` with weight
`directQToRWeight (q_p + r_p)` and contraction rate `(1 + η 0) / 2` whenever `∀ d, 0 ≤ η d`,
`∀ n, ∑ d ∈ Finset.range n, η d ≤ 1`, and `η 0 < 1`. -/
theorem parkingFailure_mul_stateDivPos_weighted_bound (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    (∀ i j, 0 ≤ (parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) i j) ∧
      (∀ i, 0 < directQToRWeight (q_p + r_p) i) ∧
      0 ≤ (1 + η 0) / 2 ∧ (1 + η 0) / 2 < 1 ∧
      (∀ j,
        ∑ i, directQToRWeight (q_p + r_p) i *
            (parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) i j ≤
          ((1 + η 0) / 2) * directQToRWeight (q_p + r_p) j) := by
  have hθ0 : 0 ≤ (1 + η 0) / 2 := by linarith [hη 0]
  refine ⟨?_, directQToRWeight_pos (q_p + r_p), hθ0, by linarith, ?_⟩
  · intro i j; rw [parkingFailure_mul_stateDivPos_apply]
    split_ifs
    · exact parkingFailureMatrix_nonneg (q_p + r_p) hη hsum i j
    · exact le_rfl
  · intro j
    by_cases hj : r_p < stockLevel (q_p + r_p) j
    · have hcol : ∀ i, (parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) i j =
          parkingFailureMatrix (q_p + r_p) η i j := fun i ↦ by
        rw [parkingFailure_mul_stateDivPos_apply, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
      simp_rw [hcol]
      have hj_pos : 0 < (Fin.rev j : ℕ) := by rw [← stockLevel_def]; omega
      exact parkingFailureMatrix_weighted_col_bound (q_p + r_p) hη hsum hj_pos
    · have hzero : ∑ i : Fin (q_p + r_p + 1), directQToRWeight (q_p + r_p) i *
          (parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [parkingFailure_mul_stateDivPos_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
            mul_zero]
      rw [hzero]; exact mul_nonneg hθ0 (directQToRWeight_pos (q_p + r_p) j).le

/-- Weighted $\ell^1$ contraction bound for `C_{r_p}^+ * P_{f_p}` with weight
`directQToRWeight (q_p + r_p)` and contraction rate `(1 + η 0) / 2`. -/
theorem stateDivPos_mul_parkingFailure_weighted_bound (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    (∀ i j, 0 ≤ (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) i j) ∧
      (∀ i, 0 < directQToRWeight (q_p + r_p) i) ∧
      0 ≤ (1 + η 0) / 2 ∧ (1 + η 0) / 2 < 1 ∧
      (∀ j,
        ∑ i, directQToRWeight (q_p + r_p) i *
            (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) i j ≤
          ((1 + η 0) / 2) * directQToRWeight (q_p + r_p) j) := by
  have hθ0 : 0 ≤ (1 + η 0) / 2 := by linarith [hη 0]
  refine ⟨?_, directQToRWeight_pos (q_p + r_p), hθ0, by linarith, ?_⟩
  · intro i j; rw [stateDivPos_mul_parkingFailure_apply]
    split_ifs
    · exact parkingFailureMatrix_nonneg (q_p + r_p) hη hsum i j
    · exact le_rfl
  · intro j
    rcases Nat.eq_zero_or_pos (Fin.rev j : ℕ) with hj0 | hj_pos
    · have hj_last : j = Fin.last (q_p + r_p) := Fin.rev_injective (by ext; simpa using hj0)
      have hzero : ∑ i : Fin (q_p + r_p + 1), directQToRWeight (q_p + r_p) i *
          (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) i j = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [stateDivPos_mul_parkingFailure_apply]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · rw [parkingFailureMatrix_lower_triangular hij, ite_self, mul_zero]
        · have hi0 : stockLevel (q_p + r_p) i = 0 := by
            have : (j : ℕ) = q_p + r_p := by rw [hj_last, Fin.val_last]
            rw [stockLevel_eq_sub]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
      rw [hzero]; exact mul_nonneg hθ0 (directQToRWeight_pos (q_p + r_p) j).le
    · calc
        ∑ i : Fin (q_p + r_p + 1), directQToRWeight (q_p + r_p) i *
            (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) i j
          ≤ ∑ i : Fin (q_p + r_p + 1),
              directQToRWeight (q_p + r_p) i * parkingFailureMatrix (q_p + r_p) η i j := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
              (directQToRWeight_pos (q_p + r_p) i).le
            rw [stateDivPos_mul_parkingFailure_apply]
            split_ifs
            · exact le_rfl
            · exact parkingFailureMatrix_nonneg (q_p + r_p) hη hsum i j
        _ ≤ ((1 + η 0) / 2) * directQToRWeight (q_p + r_p) j :=
            parkingFailureMatrix_weighted_col_bound (q_p + r_p) hη hsum hj_pos

/-- Invertibility of `1 - P_{f_p} * C_{r_p}^+`. -/
theorem isUnit_one_sub_parkingFailure_mul_stateDivPos (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    IsUnit (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) := by
  obtain ⟨hA, hw, hθ0, hθ1, hb⟩ := parkingFailure_mul_stateDivPos_weighted_bound q_p r_p hη hsum hη0
  exact isUnit_one_sub_of_weighted_lt_one hA hw hθ0 hθ1 hb

/-- Invertibility of `1 - C_{r_p}^+ * P_{f_p}`. -/
theorem isUnit_one_sub_stateDivPos_mul_parkingFailure (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    IsUnit (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η) := by
  obtain ⟨hA, hw, hθ0, hθ1, hb⟩ := stateDivPos_mul_parkingFailure_weighted_bound q_p r_p hη hsum hη0
  exact isUnit_one_sub_of_weighted_lt_one hA hw hθ0 hθ1 hb

/-- Entrywise nonnegativity of `(1 - P_{f_p} * C_{r_p}^+)⁻¹`. -/
theorem inv_one_sub_parkingFailure_mul_stateDivPos_nonneg (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    (i j : Fin (q_p + r_p + 1)) :
    0 ≤ (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ i j := by
  obtain ⟨hA, hw, hθ0, hθ1, hb⟩ := parkingFailure_mul_stateDivPos_weighted_bound q_p r_p hη hsum hη0
  exact inv_one_sub_nonneg_of_weighted_lt_one hA hw hθ0 hθ1 hb i j

/-- Entrywise nonnegativity of `(1 - C_{r_p}^+ * P_{f_p})⁻¹`. -/
theorem inv_one_sub_stateDivPos_mul_parkingFailure_nonneg (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    (i j : Fin (q_p + r_p + 1)) :
    0 ≤ (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹ i j := by
  obtain ⟨hA, hw, hθ0, hθ1, hb⟩ := stateDivPos_mul_parkingFailure_weighted_bound q_p r_p hη hsum hη0
  exact inv_one_sub_nonneg_of_weighted_lt_one hA hw hθ0 hθ1 hb i j

/-- Repaired non-reordering parking transition matrix
$P_{r_p/q_p} = C_{r_p}^- (I - P_{f_p} C_{r_p}^+)^{-1} P_{f_p}$. -/
noncomputable def parkingQToRTransition (q_p r_p : ℕ) (η : ℕ → ℝ) :
    Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
  stateDivNeg (q_p + r_p) r_p *
    (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ *
    parkingFailureMatrix (q_p + r_p) η

/-- Definitional formula for `parkingQToRTransition`. -/
theorem parkingQToRTransition_def (q_p r_p : ℕ) (η : ℕ → ℝ) :
    parkingQToRTransition q_p r_p η =
      stateDivNeg (q_p + r_p) r_p *
        (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ *
        parkingFailureMatrix (q_p + r_p) η := (rfl)

/-- Entrywise evaluation formula for `parkingQToRTransition`. -/
@[simp, grind =]
theorem parkingQToRTransition_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (i j : Fin (q_p + r_p + 1)) :
    parkingQToRTransition q_p r_p η i j =
      (stateDivNeg (q_p + r_p) r_p *
        (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ *
        parkingFailureMatrix (q_p + r_p) η) i j := (rfl)

/-- Equivalent right-inverse form
$P_{r_p/q_p} = C_{r_p}^- P_{f_p} (I - C_{r_p}^+ P_{f_p})^{-1}$. -/
theorem parkingQToRTransition_eq_right (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    parkingQToRTransition q_p r_p η =
      stateDivNeg (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹ := by
  let P := parkingFailureMatrix (q_p + r_p) η
  let C := stateDivPos (q_p + r_p) r_p
  have hdetL : IsUnit (1 - P * C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_parkingFailure_mul_stateDivPos q_p r_p hη hsum hη0)
  have hdetR : IsUnit (1 - C * P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_stateDivPos_mul_parkingFailure q_p r_p hη hsum hη0)
  have hinter : (1 - P * C) * P = P * (1 - C * P) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
  have hcomm : (1 - P * C)⁻¹ * P = P * (1 - C * P)⁻¹ := by
    calc
      (1 - P * C)⁻¹ * P = (1 - P * C)⁻¹ * (P * ((1 - C * P) * (1 - C * P)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ hdetR, mul_one]
      _ = (1 - P * C)⁻¹ * ((1 - P * C) * P) * (1 - C * P)⁻¹ := by
            rw [← Matrix.mul_assoc P (1 - C * P), ← hinter, ← Matrix.mul_assoc]
      _ = ((1 - P * C)⁻¹ * (1 - P * C)) * P * (1 - C * P)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = P * (1 - C * P)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdetL, one_mul]
  rw [parkingQToRTransition_def, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]

/-- `parkingQToRTransition q_p r_p η` is column-stochastic whenever `∀ d, 0 ≤ η d`,
`∀ n, ∑ d ∈ Finset.range n, η d ≤ 1`, and `η 0 < 1`. -/
theorem parkingQToRTransition_mem_colStochastic (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) :
    parkingQToRTransition q_p r_p η ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
  let P := parkingFailureMatrix (q_p + r_p) η
  let C_pos := stateDivPos (q_p + r_p) r_p
  let C_neg := stateDivNeg (q_p + r_p) r_p
  let B := 1 - P * C_pos
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_parkingFailure_mul_stateDivPos q_p r_p hη hsum hη0)
  have hleft : C_neg * B⁻¹ ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
    refine Matrix.mem_colStochastic.mpr ⟨?_, ?_⟩
    · intro i j; rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (stateDivNeg_nonneg (q_p + r_p) r_p i m)
        (inv_one_sub_parkingFailure_mul_stateDivPos_nonneg q_p r_p hη hsum hη0 m j)
    · have hP_vec : (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* P = 1 :=
        Matrix.one_vecMul_of_mem_colStochastic hP
      have hB_vec : (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* B =
          1 - (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* C_pos := by
        dsimp [B]; rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hP_vec]
      have hC_sum :
          (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* C_pos + (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* C_neg = 1 := by
        rw [← Matrix.vecMul_add, stateDivPos_add_stateDivNeg, Matrix.vecMul_one]
      have hC_neg_vec :
          (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* C_neg = (1 : Fin (q_p + r_p + 1) → ℝ) ᵥ* B := by
        rw [hB_vec]; ext j; have h := congr_fun hC_sum j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at h ⊢; linarith
      rw [← Matrix.vecMul_vecMul, hC_neg_vec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet,
        Matrix.vecMul_one]
  rw [parkingQToRTransition_def]
  exact mul_mem hleft hP

/-- Relative reorder distribution at step `k`:
`π^{r_p, k} = C_{r_p}^- (P_{f_p} C_{r_p}^+)^k P_{f_p} π^{q_p}`. -/
def parkingQToRStep (q_p r_p : ℕ) (η : ℕ → ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) (k : ℕ) :
    Fin (q_p + r_p + 1) → ℝ :=
  stateDivNeg (q_p + r_p) r_p *ᵥ
    ((parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) ^ k *ᵥ
      (parkingFailureMatrix (q_p + r_p) η *ᵥ pi_q))

/-- Definitional formula for `parkingQToRStep`. -/
theorem parkingQToRStep_def (q_p r_p : ℕ) (η : ℕ → ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) (k : ℕ) :
    parkingQToRStep q_p r_p η pi_q k =
      stateDivNeg (q_p + r_p) r_p *ᵥ
        ((parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) ^ k *ᵥ
          (parkingFailureMatrix (q_p + r_p) η *ᵥ pi_q)) := (rfl)

/-- Coordinate evaluation formula for `parkingQToRStep`. -/
@[simp, grind =]
theorem parkingQToRStep_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) (k : ℕ)
    (i : Fin (q_p + r_p + 1)) :
    parkingQToRStep q_p r_p η pi_q k i =
      (stateDivNeg (q_p + r_p) r_p *ᵥ
        ((parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) ^ k *ᵥ
          (parkingFailureMatrix (q_p + r_p) η *ᵥ pi_q))) i := (rfl)

/-- Infinite series expansion
`∑ k, parkingQToRStep q_p r_p η pi_q k i = (P_{r_p/q_p} *ᵥ pi_q) i`. -/
theorem parkingQToR_hasSum (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    (pi_q : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    HasSum (fun k : ℕ ↦ parkingQToRStep q_p r_p η pi_q k i)
      ((parkingQToRTransition q_p r_p η *ᵥ pi_q) i) := by
  obtain ⟨hA, hw, hθ0, hθ1, hb⟩ := parkingFailure_mul_stateDivPos_weighted_bound q_p r_p hη hsum hη0
  let v := parkingFailureMatrix (q_p + r_p) η *ᵥ pi_q
  have hs := hasSum_sum fun m (_ : m ∈ Finset.univ) ↦
    (mulVec_inv_one_sub_hasSum_of_weighted_lt_one hA hw hθ0 hθ1 hb v m).mul_left
      (stateDivNeg (q_p + r_p) r_p i m)
  have hterm :
      (fun k : ℕ ↦ ∑ m : Fin (q_p + r_p + 1), stateDivNeg (q_p + r_p) r_p i m *
          ((parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p) ^ k *ᵥ v) m) =
        fun k : ℕ ↦ parkingQToRStep q_p r_p η pi_q k i := by
    funext k; rw [parkingQToRStep_apply, Matrix.mulVec, dotProduct]
  have hlim :
      (∑ m : Fin (q_p + r_p + 1), stateDivNeg (q_p + r_p) r_p i m *
          ((1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ *ᵥ v) m) =
        (parkingQToRTransition q_p r_p η *ᵥ pi_q) i := by
    rw [parkingQToRTransition_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec, dotProduct]
  rwa [hterm, hlim] at hs

/-- Continuity of `x ↦ parkingQToRTransition q_p r_p (η x)` on `s`. -/
theorem continuousOn_parkingQToRTransition {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_zero : ∀ x ∈ s, η x 0 < 1) :
    ContinuousOn (fun x ↦ parkingQToRTransition q_p r_p (η x)) s := by
  have hP : ContinuousOn (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_parkingFailureMatrix (q_p + r_p) hη_cont
  have hB : ContinuousOn
      (fun x ↦ 1 - parkingFailureMatrix (q_p + r_p) (η x) * stateDivPos (q_p + r_p) r_p) s :=
    continuousOn_const.sub (hP.mul continuousOn_const)
  have hinv : ContinuousOn
      (fun x ↦ (1 - parkingFailureMatrix (q_p + r_p) (η x) * stateDivPos (q_p + r_p) r_p)⁻¹) s :=
    continuousOn_matrix_inv hB fun x hx ↦
      isUnit_one_sub_parkingFailure_mul_stateDivPos q_p r_p (hη_nonneg x hx)
        (hη_sum x hx) (hη_zero x hx)
  exact (continuousOn_const.mul hinv).mul hP

/-- Printed Q-to-R transition matrix from `\label{eq:indirect_q2r_park}` (line 484), which
erroneously places `P_{f_p}` on the left of `(I - P_{f_p} C_{r_p}^+)⁻¹`. -/
noncomputable def printedParkingQToRTransition (q_p r_p : ℕ) (η : ℕ → ℝ) :
    Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
  stateDivNeg (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
    (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹

/-- Definitional formula for `printedParkingQToRTransition`. -/
theorem printedParkingQToRTransition_def (q_p r_p : ℕ) (η : ℕ → ℝ) :
    printedParkingQToRTransition q_p r_p η =
      stateDivNeg (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹ := (rfl)

/-- Entrywise evaluation formula for `printedParkingQToRTransition`. -/
@[simp, grind =]
theorem printedParkingQToRTransition_apply (q_p r_p : ℕ) (η : ℕ → ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    printedParkingQToRTransition q_p r_p η i j =
      (stateDivNeg (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - parkingFailureMatrix (q_p + r_p) η * stateDivPos (q_p + r_p) r_p)⁻¹) i j := (rfl)

/-- Erratum 4 counterexample (`\label{eq:indirect_q2r_park}`, line 484): for `q_p = 1, r_p = 0` and
`η 0 ∈ (0, 1)`, applying `printedParkingQToRTransition 1 0 η` to `Pi.single 0 1` yields total
probability `2 ≠ 1`. -/
theorem printedParkingQToR_twoState_sum_eq_two {η : ℕ → ℝ} (hη0 : η 0 ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ i : Fin 2, (printedParkingQToRTransition 1 0 η *ᵥ Pi.single 0 (1 : ℝ)) i = 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    1 - parkingFailureMatrix (1 + 0) η * stateDivPos (1 + 0) 0
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 - η 0)⁻¹ else if i = 1 then 1 else 0
  have h1η : 1 - η 0 ≠ 0 := sub_ne_zero.mpr hη0.2.ne'
  have hP00 : parkingFailureMatrix (1 + 0) η 0 0 = η 0 :=
    parkingFailureMatrix_diag_eq η (by simp)
  have hP10 : parkingFailureMatrix (1 + 0) η 1 0 = 1 - η 0 := by
    rw [parkingFailureMatrix_apply_zero_pos η (by simp) (by simp)]
    simp [Finset.range_one]
  have hP01 : parkingFailureMatrix (1 + 0) η 0 1 = 0 :=
    parkingFailureMatrix_lower_triangular (by norm_num)
  have hP11 : parkingFailureMatrix (1 + 0) η 1 1 = 1 :=
    parkingFailureMatrix_apply_zero_zero η (by simp) (by simp)
  have hCpos0 : stateDivPos (1 + 0) 0 0 0 = 1 := by simp [stockLevel_def]
  have hCpos1 : stateDivPos (1 + 0) 0 1 1 = 0 := by simp [stockLevel_def]
  have hCpos01 : stateDivPos (1 + 0) 0 0 1 = 0 := by simp [stateDivPos_apply]
  have hCpos10 : stateDivPos (1 + 0) 0 1 0 = 0 := by simp [stateDivPos_apply]
  have hCneg0 : stateDivNeg (1 + 0) 0 0 0 = 0 := by simp [stockLevel_def]
  have hCneg1 : stateDivNeg (1 + 0) 0 1 1 = 1 := by simp [stockLevel_def]
  have hCneg01 : stateDivNeg (1 + 0) 0 0 1 = 0 := by simp [stateDivNeg_apply]
  have hCneg10 : stateDivNeg (1 + 0) 0 1 0 = 0 := by simp [stateDivNeg_apply]
  have hB00 : B 0 0 = 1 - η 0 := by
    dsimp only [B]
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two,
      hP00, hCpos0, hP01, hCpos10]; ring
  have hB01 : B 0 1 = 0 := by
    dsimp only [B]
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two,
      hP00, hCpos01, hP01, hCpos1]; ring
  have hB10 : B 1 0 = -(1 - η 0) := by
    dsimp only [B]
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two,
      hP10, hCpos0, hP11, hCpos10]; ring
  have hB11 : B 1 1 = 1 := by
    dsimp only [B]
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two,
      hP10, hCpos01, hP11, hCpos1]; ring
  have hBi00 : Binv 0 0 = (1 - η 0)⁻¹ := by simp [Binv]
  have hBi01 : Binv 0 1 = 0 := by simp [Binv]
  have hBi10 : Binv 1 0 = 1 := by simp [Binv]
  have hBi11 : Binv 1 1 = 1 := by simp [Binv]
  have hmul_id : B * Binv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        hB00, hBi00, hB01, hBi10, mul_inv_cancel₀ h1η, zero_mul, add_zero]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide),
        hB00, hBi01, hB01, hBi11]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide),
        hB10, hBi00, hB11, hBi10, neg_mul, mul_inv_cancel₀ h1η]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        hB10, hBi01, hB11, hBi11]; ring
  have hinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hmul_id
  have hcol0 : ∀ i : Fin 2,
      (printedParkingQToRTransition 1 0 η *ᵥ Pi.single 0 (1 : ℝ)) i =
        (stateDivNeg (1 + 0) 0 * parkingFailureMatrix (1 + 0) η * Binv) i 0 := by
    intro i
    simp only [printedParkingQToRTransition_def, Matrix.mulVec_single, Pi.smul_apply,
      op_smul_eq_smul, smul_eq_mul, one_mul, Matrix.col_apply]
    change (stateDivNeg (1 + 0) 0 * parkingFailureMatrix (1 + 0) η * B⁻¹) i 0 =
      (stateDivNeg (1 + 0) 0 * parkingFailureMatrix (1 + 0) η * Binv) i 0
    rw [hinv_eq]
  rw [Fin.sum_univ_two, hcol0 0, hcol0 1,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    hCneg0, hCneg01, hCneg10, hCneg1, hP00, hP10, hP01, hP11, hBi00, hBi10]
  field_simp [h1η]
  ring

end ParkingQToR

/-! ### 3. Lead-time parameters, $P_{q_p/r_p}$, Erratum 5, and $\pi^{q_p}, \pi^{r_p}$ -/

section ParkingRToQAndStationary

/-- Integer quotient $m_p = \lfloor T_{\mathrm{LV}} / T_{\mathrm{park}} \rfloor$. -/
noncomputable def parkingQuot (T_LV T_park : ℝ) : ℕ :=
  Nat.floor (T_LV / T_park)

/-- Definitional formula for `parkingQuot`. -/
theorem parkingQuot_def :
    parkingQuot = fun T_LV T_park : ℝ ↦ Nat.floor (T_LV / T_park) := (rfl)

/-- Evaluation formula for `parkingQuot`. -/
@[simp, grind =]
theorem parkingQuot_apply (T_LV T_park : ℝ) :
    parkingQuot T_LV T_park = Nat.floor (T_LV / T_park) := (rfl)

/-- Remainder $T_{lp} = T_{\mathrm{LV}} - m_p T_{\mathrm{park}}$. -/
noncomputable def parkingLeftTime (T_LV T_park : ℝ) : ℝ :=
  T_LV - (parkingQuot T_LV T_park : ℝ) * T_park

/-- Definitional formula for `parkingLeftTime`. -/
theorem parkingLeftTime_def :
    parkingLeftTime = fun T_LV T_park : ℝ ↦ T_LV - (parkingQuot T_LV T_park : ℝ) * T_park := (rfl)

/-- Evaluation formula for `parkingLeftTime`. -/
@[simp, grind =]
theorem parkingLeftTime_apply (T_LV T_park : ℝ) :
    parkingLeftTime T_LV T_park = T_LV - (parkingQuot T_LV T_park : ℝ) * T_park := (rfl)

/-- Complement remainder $T_{rp} = (m_p + 1) T_{\mathrm{park}} - T_{\mathrm{LV}}$. -/
noncomputable def parkingRightTime (T_LV T_park : ℝ) : ℝ :=
  ((parkingQuot T_LV T_park : ℝ) + 1) * T_park - T_LV

/-- Definitional formula for `parkingRightTime`. -/
theorem parkingRightTime_def :
    parkingRightTime =
      fun T_LV T_park : ℝ ↦ ((parkingQuot T_LV T_park : ℝ) + 1) * T_park - T_LV := (rfl)

/-- Evaluation formula for `parkingRightTime`. -/
@[simp, grind =]
theorem parkingRightTime_apply (T_LV T_park : ℝ) :
    parkingRightTime T_LV T_park = ((parkingQuot T_LV T_park : ℝ) + 1) * T_park - T_LV := (rfl)

/-- Nonnegativity of `parkingLeftTime` for `0 ≤ T_LV` and `0 < T_park`. -/
theorem parkingLeftTime_nonneg {T_LV T_park : ℝ} (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) :
    0 ≤ parkingLeftTime T_LV T_park := by
  have hle : (parkingQuot T_LV T_park : ℝ) * T_park ≤ T_LV :=
    (le_div_iff₀ hT_park).mp (Nat.floor_le (div_nonneg hT_LV hT_park.le))
  rw [parkingLeftTime_apply]; linarith

/-- Strict upper bound `parkingLeftTime T_LV T_park < T_park` for `0 < T_park`. -/
theorem parkingLeftTime_lt {T_LV T_park : ℝ} (hT_park : 0 < T_park) :
    parkingLeftTime T_LV T_park < T_park := by
  have hlt : T_LV < ((parkingQuot T_LV T_park : ℝ) + 1) * T_park :=
    (div_lt_iff₀ hT_park).mp (Nat.lt_floor_add_one (T_LV / T_park))
  rw [parkingLeftTime_apply]; linarith

/-- Strict positivity `0 < parkingRightTime T_LV T_park` for `0 < T_park`. -/
theorem parkingRightTime_pos {T_LV T_park : ℝ} (hT_park : 0 < T_park) :
    0 < parkingRightTime T_LV T_park := by
  have hlt : T_LV < ((parkingQuot T_LV T_park : ℝ) + 1) * T_park :=
    (div_lt_iff₀ hT_park).mp (Nat.lt_floor_add_one (T_LV / T_park))
  rw [parkingRightTime_apply]; linarith

/-- Upper bound `parkingRightTime T_LV T_park ≤ T_park` for `0 ≤ T_LV` and `0 < T_park`. -/
theorem parkingRightTime_le {T_LV T_park : ℝ} (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) :
    parkingRightTime T_LV T_park ≤ T_park := by
  linarith [parkingLeftTime_nonneg hT_LV hT_park, show parkingLeftTime T_LV T_park +
    parkingRightTime T_LV T_park = T_park by
      simp [parkingLeftTime_apply, parkingRightTime_apply]; ring]

/-- Partition identity `T_{lp} + T_{rp} = T_{\mathrm{park}}`. -/
theorem parkingLeftTime_add_parkingRightTime (T_LV T_park : ℝ) :
    parkingLeftTime T_LV T_park + parkingRightTime T_LV T_park = T_park := by
  simp only [parkingLeftTime_apply, parkingRightTime_apply]; ring

/-- Repaired third-segment probability $\rho_{p_3} = 1 - e^{-\mu_{\mathrm{LV}} T_{rp}}$. -/
noncomputable def parkingRho3 (mu_LV T_LV T_park : ℝ) : ℝ :=
  1 - Real.exp (-(mu_LV * parkingRightTime T_LV T_park))

/-- Definitional formula for `parkingRho3`. -/
theorem parkingRho3_def :
    parkingRho3 = fun mu_LV T_LV T_park : ℝ ↦
      1 - Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) := (rfl)

/-- Evaluation formula for `parkingRho3`. -/
@[simp, grind =]
theorem parkingRho3_apply (mu_LV T_LV T_park : ℝ) :
    parkingRho3 mu_LV T_LV T_park =
      1 - Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) := (rfl)

/-- Repaired fourth-segment initial probability
$\rho_{p_4} = e^{-\mu_{\mathrm{LV}} T_{rp}} (1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{park}}})$. -/
noncomputable def parkingRho4 (mu_LV T_LV T_park : ℝ) : ℝ :=
  Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) * (1 - Real.exp (-(mu_LV * T_park)))

/-- Definitional formula for `parkingRho4`. -/
theorem parkingRho4_def :
    parkingRho4 = fun mu_LV T_LV T_park : ℝ ↦
      Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) *
        (1 - Real.exp (-(mu_LV * T_park))) := (rfl)

/-- Evaluation formula for `parkingRho4`. -/
@[simp, grind =]
theorem parkingRho4_apply (mu_LV T_LV T_park : ℝ) :
    parkingRho4 mu_LV T_LV T_park =
      Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) *
        (1 - Real.exp (-(mu_LV * T_park))) := (rfl)

/-- Strict positivity `0 < parkingRho3 mu_LV T_LV T_park` for `0 < mu_LV` and `0 < T_park`. -/
theorem parkingRho3_pos {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ}
    (hT_park : 0 < T_park) : 0 < parkingRho3 mu_LV T_LV T_park := by
  rw [parkingRho3_apply, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos hmu (parkingRightTime_pos hT_park)

/-- Strict positivity `0 < parkingRho4 mu_LV T_LV T_park` for `0 < mu_LV` and `0 < T_park`. -/
theorem parkingRho4_pos {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ}
    (hT_park : 0 < T_park) : 0 < parkingRho4 mu_LV T_LV T_park := by
  rw [parkingRho4_apply]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos hmu hT_park))))

/-- Normalization $\rho_{p_3} + \rho_{p_4} / (1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{park}}}) = 1$. -/
theorem parkingRho3_add_div_eq_one {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ}
    (hT_park : 0 < T_park) :
    parkingRho3 mu_LV T_LV T_park +
      parkingRho4 mu_LV T_LV T_park / (1 - Real.exp (-(mu_LV * T_park))) = 1 := by
  have hne : 1 - Real.exp (-(mu_LV * T_park)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park)))).ne'
  rw [parkingRho3_apply, parkingRho4_apply, mul_div_cancel_right₀ _ hne]
  ring

/-- `parkingRho3` matches the `shiftedExpMeasure` mass of `[m_p T_park, (m_p + 1) T_park)`. -/
theorem parkingRho3_eq_shiftedExpMeasure {mu_LV T_LV T_park : ℝ} (hmu : 0 < mu_LV)
    (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) :
    parkingRho3 mu_LV T_LV T_park =
      (shiftedExpMeasure mu_LV T_LV).real
        (Set.Ico ((parkingQuot T_LV T_park : ℝ) * T_park)
          (((parkingQuot T_LV T_park : ℝ) + 1) * T_park)) := by
  have hle : (parkingQuot T_LV T_park : ℝ) * T_park ≤ T_LV :=
    (le_div_iff₀ hT_park).mp (Nat.floor_le (div_nonneg hT_LV hT_park.le))
  have hlt : T_LV < ((parkingQuot T_LV T_park : ℝ) + 1) * T_park :=
    (div_lt_iff₀ hT_park).mp (Nat.lt_floor_add_one (T_LV / T_park))
  have hmeas := leadTimeProb_eq_measureReal hmu T_LV hT_park (parkingQuot T_LV T_park)
  rw [leadTimeProb_apply, ite_eq_right_iff.mpr (not_le.mpr hlt).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hle).elim] at hmeas
  rw [parkingRho3_apply, parkingRightTime_apply, hmeas]

/-- `parkingRho4` matches the `shiftedExpMeasure` mass of `[(m_p + 1) T_park, (m_p + 2) T_park)`. -/
theorem parkingRho4_eq_shiftedExpMeasure {mu_LV T_LV T_park : ℝ} (hmu : 0 < mu_LV)
    (hT_park : 0 < T_park) :
    parkingRho4 mu_LV T_LV T_park =
      (shiftedExpMeasure mu_LV T_LV).real
        (Set.Ico (((parkingQuot T_LV T_park : ℝ) + 1) * T_park)
          (((parkingQuot T_LV T_park : ℝ) + 2) * T_park)) := by
  have hlt1 : T_LV < (((parkingQuot T_LV T_park + 1 : ℕ) : ℝ)) * T_park := by
    push_cast; exact (div_lt_iff₀ hT_park).mp (Nat.lt_floor_add_one (T_LV / T_park))
  have hlt2 : T_LV < (((parkingQuot T_LV T_park + 1 : ℕ) : ℝ) + 1) * T_park :=
    hlt1.trans (mul_lt_mul_of_pos_right (by linarith) hT_park)
  have hmeas := leadTimeProb_eq_measureReal hmu T_LV hT_park (parkingQuot T_LV T_park + 1)
  rw [leadTimeProb_apply, ite_eq_right_iff.mpr (not_le.mpr hlt2).elim,
    ite_eq_right_iff.mpr (not_le.mpr hlt1).elim] at hmeas
  have hcast1 : (((parkingQuot T_LV T_park + 1 : ℕ) : ℝ)) * T_park =
      ((parkingQuot T_LV T_park : ℝ) + 1) * T_park := by push_cast; ring
  have hcast2 : (((parkingQuot T_LV T_park + 1 : ℕ) : ℝ) + 1) * T_park =
      ((parkingQuot T_LV T_park : ℝ) + 2) * T_park := by push_cast; ring
  rw [hcast1, hcast2] at hmeas
  rw [parkingRho4_apply, parkingRightTime_apply, hmeas]

/-- Printed $\rho_{p_3}$ from line 503 omitting the minus sign inside the exponent. -/
noncomputable def printedParkingRho3 (mu_LV T_rp : ℝ) : ℝ :=
  1 - Real.exp (mu_LV * T_rp)

/-- Definitional formula for `printedParkingRho3`. -/
theorem printedParkingRho3_def :
    printedParkingRho3 = fun mu_LV T_rp : ℝ ↦ 1 - Real.exp (mu_LV * T_rp) := (rfl)

/-- Evaluation formula for `printedParkingRho3`. -/
@[simp, grind =]
theorem printedParkingRho3_apply (mu_LV T_rp : ℝ) :
    printedParkingRho3 mu_LV T_rp = 1 - Real.exp (mu_LV * T_rp) := (rfl)

/-- Erratum 5 counterexample (line 503): `printedParkingRho3 mu_LV T_rp < 0` whenever
`0 < mu_LV` and `0 < T_rp`. -/
theorem printedParkingRho3_neg {mu_LV T_rp : ℝ} (hmu : 0 < mu_LV) (hT : 0 < T_rp) :
    printedParkingRho3 mu_LV T_rp < 0 := by
  rw [printedParkingRho3_apply, sub_neg, Real.one_lt_exp_iff]
  exact mul_pos hmu hT

/-- Waiting-period replenishment transition matrix $P_{q_p/r_p}$
(`\label{eq:indirect_r2q_park}`). -/
noncomputable def parkingRToQTransition (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
  replenishMatrix q_p r_p *
    parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park) *
    (parkingRho3 mu_LV T_LV T_park • 1 +
      parkingRho4 mu_LV T_LV T_park •
        (parkingFailureMatrix (q_p + r_p) η *
          (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹))

/-- Definitional formula for `parkingRToQTransition`. -/
theorem parkingRToQTransition_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    parkingRToQTransition q_p r_p η mu_LV T_LV T_park =
      replenishMatrix q_p r_p *
        parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park) *
        (parkingRho3 mu_LV T_LV T_park • 1 +
          parkingRho4 mu_LV T_LV T_park •
            (parkingFailureMatrix (q_p + r_p) η *
              (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹)) := (rfl)

/-- Entrywise evaluation formula for `parkingRToQTransition`. -/
@[simp, grind =]
theorem parkingRToQTransition_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    parkingRToQTransition q_p r_p η mu_LV T_LV T_park i j =
      (replenishMatrix q_p r_p *
        parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park) *
        (parkingRho3 mu_LV T_LV T_park • 1 +
          parkingRho4 mu_LV T_LV T_park •
            (parkingFailureMatrix (q_p + r_p) η *
              (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹)))
        i j := (rfl)

/-- `parkingRToQTransition` is column-stochastic for valid demand distributions `η` and
`0 < mu_LV`, `0 < T_park`. -/
theorem parkingRToQTransition_mem_colStochastic (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV : ℝ} (hmu : 0 < mu_LV)
    (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) :
    parkingRToQTransition q_p r_p η mu_LV T_LV T_park ∈
      Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  let P := parkingFailureMatrix (q_p + r_p) η
  let M := parkingRho3 mu_LV T_LV T_park • (1 : Matrix (Fin (q_p + r_p + 1)) _ ℝ) +
    parkingRho4 mu_LV T_LV T_park • (P * (1 - c • P)⁻¹)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hρ3 := parkingRho3_pos hmu T_LV hT
  have hρ4 := parkingRho4_pos hmu T_LV hT
  have hM : M ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
    refine Matrix.mem_colStochastic_iff_sum.mpr ⟨?_, ?_⟩
    · intro i j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      refine add_nonneg (mul_nonneg hρ3.le (by split_ifs <;> norm_num)) (mul_nonneg hρ4.le ?_)
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hP)
        (inv_one_sub_smul_nonneg_of_colStochastic hP hc0 hc1 m j)
    · intro j
      have hcol : ∑ i : Fin (q_p + r_p + 1), M i j =
          ∑ i : Fin (q_p + r_p + 1), (M *ᵥ Pi.single j (1 : ℝ)) i := by
        simp [Matrix.mulVec_single]
      rw [hcol]
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec_of_mem_colStochastic hP,
        sum_inv_one_sub_smul_mulVec hP hc0 hc1, Finset.sum_pi_single',
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim, mul_one, mul_one,
        ← div_eq_mul_inv]
      exact parkingRho3_add_div_eq_one hmu T_LV hT
  rw [parkingRToQTransition_def]
  exact mul_mem (mul_mem (replenishMatrix_mem_colStochastic q_p r_p)
    (pow_mem hP (parkingQuot T_LV T_park))) hM

private lemma parkingRToQTransition_row_q_pos_of_exists (q_p r_p : ℕ) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ}
    (hT : 0 < T_park) (j : Fin (q_p + r_p + 1)) :
    0 < parkingRToQTransition q_p r_p η mu_LV T_LV T_park ⟨r_p, by omega⟩ j := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  let P := parkingFailureMatrix (q_p + r_p) η
  let bot : Fin (q_p + r_p + 1) := Fin.last (q_p + r_p)
  let i₀ : Fin (q_p + r_p + 1) := ⟨r_p, by omega⟩
  have hc_pos : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hρ3 := parkingRho3_pos hmu T_LV hT
  have hρ4 := parkingRho4_pos hmu T_LV hT
  let K : ℕ := max (q_p + r_p) 1
  have hinv_pos : 0 < (1 - c • P)⁻¹ bot j := by
    have hs := hasSum_smul_pow_inv_one_sub_of_colStochastic hP hc_pos.le hc1 bot j
    have hnn : ∀ k : ℕ, 0 ≤ ((c • P) ^ k) bot j := fun k ↦ by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (pow_nonneg hc_pos.le k) (Matrix.nonneg_of_mem_colStochastic (pow_mem hP k))
    have hK_pos : 0 < ((c • P) ^ K) bot j := by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos hc_pos K)
        (parkingFailureMatrix_pow_bottom_pos_of_exists (q_p + r_p) hη hsum hpos le_rfl j)
    exact hK_pos.trans_le ((hs.summable.le_tsum K fun k _ ↦ hnn k).trans_eq hs.tsum_eq)
  have hPbot : P bot bot = 1 :=
    parkingFailureMatrix_apply_zero_zero η (by simp [bot]) (by simp [bot])
  have hPinv_pos : 0 < (P * (1 - c • P)⁻¹) bot j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hP)
      (inv_one_sub_smul_nonneg_of_colStochastic hP hc_pos.le hc1 m j)) ⟨bot, Finset.mem_univ _, ?_⟩
    rw [hPbot, one_mul]; exact hinv_pos
  let M := parkingRho3 mu_LV T_LV T_park • (1 : Matrix (Fin (q_p + r_p + 1)) _ ℝ) +
    parkingRho4 mu_LV T_LV T_park • (P * (1 - c • P)⁻¹)
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    refine add_nonneg (mul_nonneg hρ3.le (by split_ifs <;> norm_num)) (mul_nonneg hρ4.le ?_)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hP)
      (inv_one_sub_smul_nonneg_of_colStochastic hP hc_pos.le hc1 m b)
  have hM_pos : 0 < M bot j := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h1 : 0 ≤ parkingRho3 mu_LV T_LV T_park * (if bot = j then (1 : ℝ) else 0) :=
      mul_nonneg hρ3.le (by split_ifs <;> norm_num)
    linarith [mul_pos hρ4 hPinv_pos]
  have hPM_pos : 0 < (P ^ (parkingQuot T_LV T_park) * M) bot j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg
      (Matrix.nonneg_of_mem_colStochastic (pow_mem hP (parkingQuot T_LV T_park))) (hM_nn m j))
      ⟨bot, Finset.mem_univ _, ?_⟩
    exact mul_pos (zero_lt_one.trans_le
      (parkingFailureMatrix_pow_bottom_diag (q_p + r_p) hη hsum (parkingQuot T_LV T_park))) hM_pos
  rw [parkingRToQTransition_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (replenishMatrix_nonneg q_p r_p i₀ m)
    (by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun b _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_colStochastic (pow_mem hP _)) (hM_nn b j)))
    ⟨bot, Finset.mem_univ _, ?_⟩
  rw [show replenishMatrix q_p r_p i₀ bot = 1 from replenishMatrix_row_q_last q_p r_p, one_mul]
  exact hPM_pos

/-- Every column of `parkingRToQTransition` has strictly positive entry in row `⟨r_p, by omega⟩`
(stock level `q_p`). -/
theorem parkingRToQTransition_row_q_pos (q_p r_p : ℕ) {d_max : ℕ} {η : ℕ → ℝ} (hd : 1 ≤ d_max)
    (hη : ∀ d, 0 ≤ η d) (htot : ∑ d ∈ Finset.range (d_max + 1), η d = 1)
    (hgt : ∀ d, d_max < d → η d = 0) (hpos : 0 < η d_max) {mu_LV : ℝ} (hmu : 0 < mu_LV)
    (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) (j : Fin (q_p + r_p + 1)) :
    0 < parkingRToQTransition q_p r_p η mu_LV T_LV T_park ⟨r_p, by omega⟩ j :=
  parkingRToQTransition_row_q_pos_of_exists q_p r_p hη
    (sum_range_le_one_of_finite_sum hη htot hgt) ⟨d_max, hd, hpos⟩ hmu T_LV hT j

/-- Continuity of `x ↦ parkingRToQTransition q_p r_p (η x) mu_LV T_LV T_park` on `s`. -/
theorem continuousOn_parkingRToQTransition {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park : ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    ContinuousOn (fun x ↦ parkingRToQTransition q_p r_p (η x) mu_LV T_LV T_park) s := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hP : ContinuousOn (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_parkingFailureMatrix (q_p + r_p) hη_cont
  have hB : ContinuousOn (fun x ↦ 1 - c • parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_const.sub (ContinuousOn.const_smul hP c)
  have hinv : ContinuousOn (fun x ↦ (1 - c • parkingFailureMatrix (q_p + r_p) (η x))⁻¹) s :=
    continuousOn_matrix_inv hB fun x hx ↦ isUnit_one_sub_smul_of_colStochastic
      (parkingFailureMatrix_mem_colStochastic (q_p + r_p) (hη_nonneg x hx) (hη_sum x hx)) hc0 hc1
  exact (continuousOn_const.mul (hP.pow (parkingQuot T_LV T_park))).mul
    (continuousOn_const.add
      (ContinuousOn.const_smul (hP.mul hinv) (parkingRho4 mu_LV T_LV T_park)))

/-- Parking self-transition matrix $P_{q_p/r_p} P_{r_p/q_p}$ for $\pi^{q_p}$. -/
noncomputable def parkingSelfQ (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
  parkingRToQTransition q_p r_p η mu_LV T_LV T_park * parkingQToRTransition q_p r_p η

/-- Definitional formula for `parkingSelfQ`. -/
theorem parkingSelfQ_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    parkingSelfQ q_p r_p η mu_LV T_LV T_park =
      parkingRToQTransition q_p r_p η mu_LV T_LV T_park * parkingQToRTransition q_p r_p η := (rfl)

/-- Entrywise evaluation formula for `parkingSelfQ`. -/
@[simp, grind =]
theorem parkingSelfQ_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    parkingSelfQ q_p r_p η mu_LV T_LV T_park i j =
      (parkingRToQTransition q_p r_p η mu_LV T_LV T_park *
        parkingQToRTransition q_p r_p η) i j := (rfl)

/-- Parking self-transition matrix $P_{r_p/q_p} P_{q_p/r_p}$ for $\pi^{r_p}$. -/
noncomputable def parkingSelfR (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
  parkingQToRTransition q_p r_p η * parkingRToQTransition q_p r_p η mu_LV T_LV T_park

/-- Definitional formula for `parkingSelfR`. -/
theorem parkingSelfR_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) :
    parkingSelfR q_p r_p η mu_LV T_LV T_park =
      parkingQToRTransition q_p r_p η * parkingRToQTransition q_p r_p η mu_LV T_LV T_park := (rfl)

/-- Entrywise evaluation formula for `parkingSelfR`. -/
@[simp, grind =]
theorem parkingSelfR_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ)
    (i j : Fin (q_p + r_p + 1)) :
    parkingSelfR q_p r_p η mu_LV T_LV T_park i j =
      (parkingQToRTransition q_p r_p η *
        parkingRToQTransition q_p r_p η mu_LV T_LV T_park) i j := (rfl)

/-- If `η` is nonnegative with prefix sums at most `1` and `0 < η d` for some `1 ≤ d`, then
`η 0 < 1`. -/
theorem zero_lt_one_of_exists_pos {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) : η 0 < 1 := by
  obtain ⟨d, hd, hd_pos⟩ := hpos
  have hpair := Finset.add_le_sum (fun k _ ↦ hη k) (Finset.mem_range.mpr (Nat.succ_pos d))
    (Finset.mem_range.mpr (Nat.lt_succ_self d)) (Nat.ne_of_lt hd)
  linarith [hsum (d + 1)]

/-- `parkingSelfQ` is column-stochastic. -/
theorem parkingSelfQ_mem_colStochastic (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) {mu_LV : ℝ} (hmu : 0 < mu_LV)
    (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) :
    parkingSelfQ q_p r_p η mu_LV T_LV T_park ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
  rw [parkingSelfQ_def]
  exact mul_mem (parkingRToQTransition_mem_colStochastic q_p r_p hη hsum hmu T_LV hT)
    (parkingQToRTransition_mem_colStochastic q_p r_p hη hsum hη0)

/-- `parkingSelfR` is column-stochastic. -/
theorem parkingSelfR_mem_colStochastic (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1) {mu_LV : ℝ} (hmu : 0 < mu_LV)
    (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) :
    parkingSelfR q_p r_p η mu_LV T_LV T_park ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := by
  rw [parkingSelfR_def]
  exact mul_mem (parkingQToRTransition_mem_colStochastic q_p r_p hη hsum hη0)
    (parkingRToQTransition_mem_colStochastic q_p r_p hη hsum hmu T_LV hT)

/-- Transpose of `parkingSelfQ` is unichain. -/
theorem isUnichain_transpose_parkingSelfQ (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) :
    (parkingSelfQ q_p r_p η mu_LV T_LV T_park)ᵀ.IsUnichain := by
  have hη0 := zero_lt_one_of_exists_pos hη hsum hpos
  have hQ2R := parkingQToRTransition_mem_colStochastic q_p r_p hη hsum hη0
  have hR2Q := parkingRToQTransition_mem_colStochastic q_p r_p hη hsum hmu T_LV hT
  have hSQ := parkingSelfQ_mem_colStochastic q_p r_p hη hsum hη0 hmu T_LV hT
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos hSQ ⟨r_p, by omega⟩ 1 fun j ↦ ?_
  have hex : ∃ b : Fin (q_p + r_p + 1), 0 < parkingQToRTransition q_p r_p η b j := by
    by_contra hnot; push Not at hnot
    linarith [Matrix.sum_col_of_mem_colStochastic hQ2R j,
      Finset.sum_nonpos (fun b (_ : b ∈ Finset.univ) ↦ hnot b)]
  obtain ⟨b, hb⟩ := hex
  rw [pow_one, parkingSelfQ_apply, Matrix.mul_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hR2Q)
    (Matrix.nonneg_of_mem_colStochastic hQ2R)) ⟨b, Finset.mem_univ _, ?_⟩
  exact mul_pos (parkingRToQTransition_row_q_pos_of_exists q_p r_p hη hsum hpos hmu T_LV hT b) hb

/-- Transpose of `parkingSelfR` is unichain. -/
theorem isUnichain_transpose_parkingSelfR (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    {mu_LV : ℝ} (hmu : 0 < mu_LV) (T_LV : ℝ) {T_park : ℝ} (hT : 0 < T_park) :
    (parkingSelfR q_p r_p η mu_LV T_LV T_park)ᵀ.IsUnichain := by
  have hη0 := zero_lt_one_of_exists_pos hη hsum hpos
  have hQ2R := parkingQToRTransition_mem_colStochastic q_p r_p hη hsum hη0
  have hR2Q := parkingRToQTransition_mem_colStochastic q_p r_p hη hsum hmu T_LV hT
  have hSR := parkingSelfR_mem_colStochastic q_p r_p hη hsum hη0 hmu T_LV hT
  let i₀ : Fin (q_p + r_p + 1) := ⟨r_p, by omega⟩
  have hex : ∃ x₀ : Fin (q_p + r_p + 1), 0 < parkingQToRTransition q_p r_p η x₀ i₀ := by
    by_contra hnot; push Not at hnot
    linarith [Matrix.sum_col_of_mem_colStochastic hQ2R i₀,
      Finset.sum_nonpos (fun x (_ : x ∈ Finset.univ) ↦ hnot x)]
  obtain ⟨x₀, hx₀⟩ := hex
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos hSR x₀ 1 fun j ↦ ?_
  rw [pow_one, parkingSelfR_apply, Matrix.mul_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hQ2R)
    (Matrix.nonneg_of_mem_colStochastic hR2Q)) ⟨i₀, Finset.mem_univ _, ?_⟩
  exact mul_pos hx₀ (parkingRToQTransition_row_q_pos_of_exists q_p r_p hη hsum hpos hmu T_LV hT j)

/-- Unique stationary post-replenishment distribution $\pi^{q_p}$ of the parking orbit. -/
noncomputable def parkingPiQ (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    Fin (q_p + r_p + 1) → ℝ :=
  colStochasticStationary
    (parkingSelfQ_mem_colStochastic q_p r_p hη hsum (zero_lt_one_of_exists_pos hη hsum hpos) hmu
      T_LV hT)
    (isUnichain_transpose_parkingSelfQ q_p r_p hη hsum hpos hmu T_LV hT)

/-- Definitional formula for `parkingPiQ`. -/
theorem parkingPiQ_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      colStochasticStationary
        (parkingSelfQ_mem_colStochastic q_p r_p hη hsum (zero_lt_one_of_exists_pos hη hsum hpos)
          hmu T_LV hT)
        (isUnichain_transpose_parkingSelfQ q_p r_p hη hsum hpos hmu T_LV hT) := (rfl)

/-- Unique stationary reorder-moment distribution $\pi^{r_p}$ of the parking orbit. -/
noncomputable def parkingPiR (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    Fin (q_p + r_p + 1) → ℝ :=
  colStochasticStationary
    (parkingSelfR_mem_colStochastic q_p r_p hη hsum (zero_lt_one_of_exists_pos hη hsum hpos) hmu
      T_LV hT)
    (isUnichain_transpose_parkingSelfR q_p r_p hη hsum hpos hmu T_LV hT)

/-- Definitional formula for `parkingPiR`. -/
theorem parkingPiR_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      colStochasticStationary
        (parkingSelfR_mem_colStochastic q_p r_p hη hsum (zero_lt_one_of_exists_pos hη hsum hpos)
          hmu T_LV hT)
        (isUnichain_transpose_parkingSelfR q_p r_p hη hsum hpos hmu T_LV hT) := (rfl)

section ParkingDistLemmas
variable {q_p r_p : ℕ} {η : ℕ → ℝ} {mu_LV T_LV T_park : ℝ} {hη : ∀ d, 0 ≤ η d}
  {hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1} {hpos : ∃ d, 1 ≤ d ∧ 0 < η d}
  {hmu : 0 < mu_LV} {hT : 0 < T_park}

/-- `parkingPiQ` is a probability distribution on `Fin (q_p + r_p + 1)`. -/
theorem isProbDist_parkingPiQ :
    ProbabilityTheory.IsProbDist (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT) := by
  rw [parkingPiQ_def]; exact isProbDist_colStochasticStationary _ _

/-- `parkingPiQ` belongs to `standardSimplex (q_p + r_p)`. -/
theorem mem_standardSimplex_parkingPiQ :
    parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT ∈ standardSimplex (q_p + r_p) :=
  (mem_standardSimplex_iff (q_p + r_p)).mpr isProbDist_parkingPiQ

/-- `parkingPiR` is a probability distribution on `Fin (q_p + r_p + 1)`. -/
theorem isProbDist_parkingPiR :
    ProbabilityTheory.IsProbDist (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT) := by
  rw [parkingPiR_def]; exact isProbDist_colStochasticStationary _ _

/-- `parkingPiR` belongs to `standardSimplex (q_p + r_p)`. -/
theorem mem_standardSimplex_parkingPiR :
    parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT ∈ standardSimplex (q_p + r_p) :=
  (mem_standardSimplex_iff (q_p + r_p)).mpr isProbDist_parkingPiR

/-- Self-transition stationarity `parkingSelfQ *ᵥ parkingPiQ = parkingPiQ`. -/
theorem parkingPiQ_self_mulVec :
    parkingSelfQ q_p r_p η mu_LV T_LV T_park *ᵥ
        parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT := by
  rw [parkingPiQ_def]; exact mulVec_colStochasticStationary _ _

/-- Self-transition stationarity `parkingSelfR *ᵥ parkingPiR = parkingPiR`. -/
theorem parkingPiR_self_mulVec :
    parkingSelfR q_p r_p η mu_LV T_LV T_park *ᵥ
        parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT := by
  rw [parkingPiR_def]; exact mulVec_colStochasticStationary _ _

/-- Coupling identity $\pi^{r_p} = P_{r_p/q_p} \pi^{q_p}$ (`\label{eq:indirect_q2r_park}`). -/
theorem parkingPiR_eq_mulVec :
    parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      parkingQToRTransition q_p r_p η *ᵥ
        parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT := by
  let pi_q := parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT
  let Q2R := parkingQToRTransition q_p r_p η
  have hQ2R := parkingQToRTransition_mem_colStochastic q_p r_p hη hsum
    (zero_lt_one_of_exists_pos hη hsum hpos)
  have hpiq := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_parkingPiQ (q_p := q_p) (r_p := r_p) (η := η) (mu_LV := mu_LV) (T_LV := T_LV)
      (T_park := T_park) (hη := hη) (hsum := hsum) (hpos := hpos) (hmu := hmu) (hT := hT))
  have hv_prob : ProbabilityTheory.IsProbDist (Q2R *ᵥ pi_q) :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hQ2R hpiq.1,
        (Matrix.sum_mulVec_of_mem_colStochastic hQ2R).trans hpiq.2⟩
  have hv_mul : parkingSelfR q_p r_p η mu_LV T_LV T_park *ᵥ (Q2R *ᵥ pi_q) = Q2R *ᵥ pi_q := by
    calc
      parkingSelfR q_p r_p η mu_LV T_LV T_park *ᵥ (Q2R *ᵥ pi_q)
          = Q2R *ᵥ (parkingSelfQ q_p r_p η mu_LV T_LV T_park *ᵥ pi_q) := by
            simp only [parkingSelfR_def, parkingSelfQ_def, Q2R, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
      _ = Q2R *ᵥ pi_q := by rw [parkingPiQ_self_mulVec]
  rw [parkingPiR_def]
  exact (eq_colStochasticStationary_of_mulVec _ _ hv_prob hv_mul).symm

/-- Coupling identity $\pi^{q_p} = P_{q_p/r_p} \pi^{r_p}$ (`\label{eq:indirect_r2q_park}`). -/
theorem parkingPiQ_eq_mulVec :
    parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT =
      parkingRToQTransition q_p r_p η mu_LV T_LV T_park *ᵥ
        parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT := by
  rw [parkingPiR_eq_mulVec, Matrix.mulVec_mulVec, ← parkingSelfQ_def, parkingPiQ_self_mulVec]

end ParkingDistLemmas

/-- Continuity of `x ↦ parkingPiQ` on a valid demand-distribution parameter set `s`. -/
theorem continuousOn_parkingPiQ {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park : ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_pos : ∀ x ∈ s, ∃ d, 1 ≤ d ∧ 0 < η x d)
    (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    ContinuousOn
      (fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
        (fun hx ↦ parkingPiQ q_p r_p (η x) mu_LV T_LV T_park
          (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT)
        (fun _ ↦ 0))
      s := by
  let F : E → Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
    fun x ↦ parkingSelfQ q_p r_p (η x) mu_LV T_LV T_park
  have hF_cont : ContinuousOn F s := by
    simp only [F, parkingSelfQ_def]
    exact (continuousOn_parkingRToQTransition q_p r_p hη_cont hη_nonneg hη_sum hmu hT).mul
      (continuousOn_parkingQToRTransition q_p r_p hη_cont hη_nonneg hη_sum fun x hx ↦
        zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx))
  have hF_col : ∀ x ∈ s, F x ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := fun x hx ↦
    parkingSelfQ_mem_colStochastic q_p r_p (hη_nonneg x hx) (hη_sum x hx)
      (zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)) hmu T_LV hT
  have hF_uni : ∀ x ∈ s, (F x)ᵀ.IsUnichain := fun x hx ↦
    isUnichain_transpose_parkingSelfQ q_p r_p (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)
      hmu T_LV hT
  refine (continuousOn_colStochasticStationary hF_cont hF_col hF_uni).congr fun x hx ↦ ?_
  simp only [dite_eq_left hx, parkingPiQ_def]

/-- Continuity of `x ↦ parkingPiR` on a valid demand-distribution parameter set `s`. -/
theorem continuousOn_parkingPiR {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park : ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_pos : ∀ x ∈ s, ∃ d, 1 ≤ d ∧ 0 < η x d)
    (hmu : 0 < mu_LV) (hT : 0 < T_park) :
    ContinuousOn
      (fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
        (fun hx ↦ parkingPiR q_p r_p (η x) mu_LV T_LV T_park
          (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT)
        (fun _ ↦ 0))
      s := by
  let F : E → Matrix (Fin (q_p + r_p + 1)) (Fin (q_p + r_p + 1)) ℝ :=
    fun x ↦ parkingSelfR q_p r_p (η x) mu_LV T_LV T_park
  have hF_cont : ContinuousOn F s := by
    simp only [F, parkingSelfR_def]
    exact (continuousOn_parkingQToRTransition q_p r_p hη_cont hη_nonneg hη_sum fun x hx ↦
        zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)).mul
      (continuousOn_parkingRToQTransition q_p r_p hη_cont hη_nonneg hη_sum hmu hT)
  have hF_col : ∀ x ∈ s, F x ∈ Matrix.colStochastic ℝ (Fin (q_p + r_p + 1)) := fun x hx ↦
    parkingSelfR_mem_colStochastic q_p r_p (hη_nonneg x hx) (hη_sum x hx)
      (zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)) hmu T_LV hT
  have hF_uni : ∀ x ∈ s, (F x)ᵀ.IsUnichain := fun x hx ↦
    isUnichain_transpose_parkingSelfR q_p r_p (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)
      hmu T_LV hT
  refine (continuousOn_colStochasticStationary hF_cont hF_col hF_uni).congr fun x hx ↦ ?_
  simp only [dite_eq_left hx, parkingPiR_def]

end ParkingRToQAndStationary

end Papers.arxiv_2408_09250
