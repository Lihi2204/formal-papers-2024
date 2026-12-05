module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08856.Defs
public import Papers.arxiv_2408_08856.Knacci
public import Papers.arxiv_2408_08856.OneDim
public import Papers.arxiv_2408_08856.Pagoda

/-!
# Dimensional Projection, Error Bounds, and Single-Square Checker Bounds

This module formalizes the combined one-dimensional exact formulas, coordinate-axis lifting,
finite-box dimensional projection, projection error analysis, and single-square checker bounds
from Section 4 of Bruda, Cooper, Jaber, Marquez, and Miller, *Variants of Conway Checkers and
$k$-nacci Jumping* (`arXiv:2408.08856`), working under standard Lean axioms:

* `maxRowAttainable_one_dim`, `maxRowAttainable_one_dim_two`, `maxRowAttainable_one_one_dim`,
  and `row_one_max_checkers`: exact one-dimensional formulas of Theorem 4.3 and Lemma 4.4.
* `axialPoint`, `lift_moveOnSegment`, `lift_reachableOnSegment`, and `exists_twoSided_axial_add`:
  lifting finite-segment one-dimensional move sequences along any coordinate axis of
  $\mathbb{Z}^d$ and adding $2 \lfloor m / (\phi_k - 1) \rfloor$ checkers from both sides.
* `projectedCheckers`, `projStepEps`, `projErrorSum`, `projErrorConst`, and `projLogError`:
  iterated projection checker counts, Definition 4.7, Definition 4.8, and Lemma 4.9
  (`\mathcal{E}(m) < 1`).
* `exists_reachable_subspace_projected_from`, `exists_reachable_axis_projected`,
  `rowAttainable_of_projectedCheckers`, `maxRowAttainable_ge_sub_projLogError`, and
  `maxRowAttainable_ge_lowerBound`: finite-box dimensional projection and the lower bound
  within $1$ of the upper bound in $d$ dimensions.
* `exists_reachable_single_square_lower` and `single_square_checker_bounds`: Theorem 4.11,
  asymptotically matching lower and upper bounds for the maximum number of checkers on one square.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset

/-! ### 1. Combined One-Dimensional Results (Theorem 4.3 & Lemma 4.4) -/

/-- **Theorem 4.3 (`\label{secondfundamentaltheorem}`, $m > 1$)**: In the Conway $(m, k, 1)$-game
with $m > 1$ and $k \ge 2$, the maximum attainable row equals
$\lfloor \log_{\phi_k} m - \log_{\phi_k}(\phi_k - 1) \rfloor + 1$. -/
theorem maxRowAttainable_one_dim {m k : ℕ} (hm : 1 < m) (hk : 2 ≤ k) :
    maxRowAttainable m k 1 =
      ⌊Real.logb (knacciConstant k) (m : ℝ) -
        Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1 := by
  refine le_antisymm (maxRowAttainable_one_dim_le (by omega) hk) ?_
  exact le_maxRowAttainable (rowAttainable_one_dim_lower hm hk)
    fun _ hn => rowAttainable_le_upperBound (by omega) hk (by decide : 0 < 1) hn

/-- **Section 4.2 (`k = 2` exact formula)**: In the Conway $(m, 2, 1)$-game with $m > 1$, the
maximum attainable row equals $\lfloor \log_{\varphi} m \rfloor + 2$. -/
theorem maxRowAttainable_one_dim_two {m : ℕ} (hm : 1 < m) :
    maxRowAttainable m 2 1 = ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 2 := by
  have h := maxRowAttainable_one_dim hm (by decide : 2 ≤ 2)
  rw [knacciConstant_two] at h
  have hsub : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)
  have hlog : Real.logb Real.goldenRatio (Real.goldenRatio - 1) = -1 := by
    rw [hsub, Real.logb_inv, Real.logb_self_eq_one Real.one_lt_goldenRatio]
  rw [hlog, sub_neg_eq_add, Int.floor_add_one] at h
  omega

/-- **Theorem 4.3 (`\label{secondfundamentaltheorem}`, $m = 1$)**: In the Conway $(1, k, 1)$-game
with $k \ge 2$, the maximum attainable row equals $1$. -/
theorem maxRowAttainable_one_one_dim {k : ℕ} (hk : 2 ≤ k) :
    maxRowAttainable 1 k 1 = 1 :=
  le_antisymm (maxRowAttainable_one_le_one hk)
    (le_maxRowAttainable (rowAttainable_one_one_dim hk)
      fun _ hn => rowAttainable_le_upperBound (by decide) hk (by decide : 0 < 1) hn)

/-- **Lemma 4.4 (`\label{amountaddedfirstcol}`, combined)**: In the Conway $(m, k, 1)$-game
($m \ge 1, k \ge 2$), the maximum number of checkers that can be placed on row $1$ is exactly
$\lfloor m / (\phi_k - 1) \rfloor$: it is achievable in finitely many moves, every reachable
boardstate has at most this many checkers on row $1$, and one more checker is unattainable. -/
theorem row_one_max_checkers {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (∃ B : Board 1, Reachable k (initialBoard m 1) B ∧
      B (fun _ => 1) = ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊) ∧
    (∀ B : Board 1, Reachable k (initialBoard m 1) B →
      B (fun _ => 1) ≤ ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊) ∧
    (¬ ∃ B : Board 1, Reachable k (initialBoard m 1) B ∧
      B (fun _ => 1) = ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ + 1) :=
  ⟨exists_reachable_row_one_floor hm hk,
    fun _ hreach => row_one_checkers_le_floor hm hk hreach,
    not_reachable_row_one_floor_add_one hm hk⟩

/-! ### 2. Lifting One-Dimensional Segment Moves Along Any Coordinate Axis -/

/-- The point $p + (s \cdot t) e_c \in \mathbb{Z}^d$ obtained by moving $s \cdot t$ steps from
$p$ along coordinate axis $c$. -/
def axialPoint {d : ℕ} (p : Fin d → ℤ) (c : Fin d) (s t : ℤ) : Fin d → ℤ :=
  p + (s * t) • Pi.single c 1

theorem axialPoint_def {d : ℕ} (p : Fin d → ℤ) (c : Fin d) (s t : ℤ) :
    axialPoint p c s t = p + (s * t) • Pi.single c 1 := by
  rfl

@[simp]
theorem axialPoint_apply_same {d : ℕ} (p : Fin d → ℤ) (c : Fin d) (s t : ℤ) :
    axialPoint p c s t c = p c + s * t := by
  simp [axialPoint_def]

@[simp]
theorem axialPoint_apply_of_ne {d : ℕ} (p : Fin d → ℤ) {c i : Fin d} (hi : i ≠ c) (s t : ℤ) :
    axialPoint p c s t i = p i := by
  simp [axialPoint_def, Pi.single_eq_of_ne hi]

theorem axialPoint_injective {d : ℕ} (p : Fin d → ℤ) (c : Fin d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    Function.Injective (axialPoint p c s) := by
  intro t₁ t₂ hEq
  have hc := congr_fun hEq c
  simp only [axialPoint_apply_same, add_right_inj] at hc
  rcases hs with rfl | rfl <;> omega

private lemma axialPoint_add_mul {d : ℕ} (p : Fin d → ℤ) (c : Fin d) (s a r : ℤ) (j : ℕ) :
    axialPoint p c s (a + (j : ℤ) * r) =
      axialPoint p c s a + (j : ℤ) • Pi.single c (s * r) := by
  ext i
  by_cases hi : i = c
  · subst hi
    simp only [axialPoint_apply_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  · simp [axialPoint_apply_of_ne p hi, Pi.single_eq_of_ne hi]

/-- Lifting a single one-dimensional segment move along the signed coordinate line
$t \mapsto \mathrm{axialPoint}\, p\, c\, s\, t$ in $\mathbb{Z}^d$ yields a legal move in
$\mathbb{Z}^d$ matching the 1D result on the line and leaving all squares outside the lifted
segment unchanged. -/
theorem lift_moveOnSegment {d k : ℕ} {lo hi : ℤ} (p : Fin d → ℤ) (c : Fin d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {B₀ : Board d} {B1 : Board 1}
    (h : MoveOnSegment k lo hi (fun u => B₀ (axialPoint p c s (u 0))) B1) :
    ∃ B : Board d, Move k B₀ B ∧
      (∀ t : ℤ, B (axialPoint p c s t) = B1 (fun _ => t)) ∧
      (∀ y : Fin d → ℤ, (∀ t : ℤ, lo ≤ t → t ≤ hi → y ≠ axialPoint p c s t) → B y = B₀ y) := by
  rw [moveOnSegment_def] at h
  rcases h with ⟨hk, x, v, hv, hseg, hB, rfl⟩
  rw [isAxialUnitVec_iff] at hv
  rcases hv with ⟨i₀, r, hr, rfl⟩
  have hi₀ : i₀ = 0 := Subsingleton.elim i₀ 0
  subst hi₀
  let v₀ : Fin 1 → ℤ := Pi.single (0 : Fin 1) r
  have hstep_coord : ∀ j : ℕ, (x + (j : ℤ) • v₀) 0 = x 0 + (j : ℤ) * r := by
    intro j
    simp [v₀]
  let X : Fin d → ℤ := axialPoint p c s (x 0)
  let V : Fin d → ℤ := Pi.single c (s * r)
  have hV : IsAxialUnitVec V := by
    rw [isAxialUnitVec_iff]
    refine ⟨c, s * r, ?_, rfl⟩
    rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> decide
  have hXV : ∀ j : ℕ, X + (j : ℤ) • V = axialPoint p c s ((x + (j : ℤ) • v₀) 0) := by
    intro j
    rw [hstep_coord, axialPoint_add_mul]
  refine ⟨moveBoard k B₀ X V, ?_, ?_, ?_⟩
  · rw [move_iff]
    refine ⟨hk, X, V, hV, fun j hj => ?_, rfl⟩
    rw [hXV j]
    exact hB j hj
  · intro t
    rw [moveBoard_def, moveBoard_def]
    have heq_iff : ∀ j : ℕ,
        axialPoint p c s t = X + (j : ℤ) • V ↔
          (fun _ : Fin 1 => t) = x + (j : ℤ) • v₀ := by
      intro j
      rw [hXV j, (axialPoint_injective p c hs).eq_iff]
      constructor
      · intro ht
        ext i
        rw [Subsingleton.elim i 0, ht]
      · intro ht
        exact congr_fun ht 0
    have hex_iff :
        (∃ j < k, axialPoint p c s t = X + (j : ℤ) • V) ↔
          (∃ j < k, (fun _ : Fin 1 => t) = x + (j : ℤ) • v₀) :=
      exists_congr fun j => and_congr_right fun _ => heq_iff j
    simp only [heq_iff k, hex_iff, v₀]
  · intro y hy
    refine moveBoard_other k B₀ X V y fun j hj => ?_
    rw [hXV j]
    obtain ⟨hlo, hhi⟩ := hseg j hj
    exact hy _ hlo hhi

/-- Lifting a finite sequence of one-dimensional segment moves along any signed coordinate line
in $\mathbb{Z}^d$ yields a reachable boardstate matching the 1D boardstate on the line and
unchanged outside the lifted segment. -/
theorem lift_reachableOnSegment {d k : ℕ} {lo hi : ℤ} (p : Fin d → ℤ) (c : Fin d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {B₀ : Board d} {B1 : Board 1}
    (h : ReachableOnSegment k lo hi (fun u => B₀ (axialPoint p c s (u 0))) B1) :
    ∃ B : Board d, Reachable k B₀ B ∧
      (∀ t : ℤ, B (axialPoint p c s t) = B1 (fun _ => t)) ∧
      (∀ y : Fin d → ℤ, (∀ t : ℤ, lo ≤ t → t ≤ hi → y ≠ axialPoint p c s t) → B y = B₀ y) := by
  rw [reachableOnSegment_def] at h
  generalize hA : (fun u : Fin 1 → ℤ => B₀ (axialPoint p c s (u 0))) = A at h
  induction h with
  | refl =>
    refine ⟨B₀, reachable_refl k B₀, fun t => ?_, fun _ _ => rfl⟩
    rw [← hA]
  | @tail B_a _ _ hstep ih =>
    obtain ⟨B_mid, hreach_mid, hline_mid, hout_mid⟩ := ih
    have hA_mid : (fun u : Fin 1 → ℤ => B_mid (axialPoint p c s (u 0))) = B_a := by
      ext u
      rw [hline_mid (u 0)]
      congr 1
      ext i
      rw [Subsingleton.elim i 0]
    rw [← hA_mid] at hstep
    obtain ⟨B, hmove, hline, hout⟩ := lift_moveOnSegment p c hs hstep
    refine ⟨B, hreach_mid.trans hmove.reachable, hline, fun y hy => ?_⟩
    rw [hout y hy, hout_mid y hy]

/-- Two-sided axial addition: for $m \ge 1$ and $k \ge 2$, there is a finite radius
$L \in \mathbb{N}$ such that along any coordinate axis $c$ through any point $p \in \mathbb{Z}^d$,
if every square $p + t e_c$ with $1 \le |t| \le L$ has at least $m$ checkers, then one can add
$2 \lfloor m / (\phi_k - 1) \rfloor$ checkers to $p$ using only squares $p + t e_c$ with
$|t| \le L$. -/
theorem exists_twoSided_axial_add {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ L : ℕ, ∀ {d : ℕ} (c : Fin d) (p : Fin d → ℤ) (B₀ : Board d),
      (∀ t : ℤ, 1 ≤ |t| → |t| ≤ (L : ℤ) → m ≤ B₀ (p + t • Pi.single c 1)) →
      ∃ B : Board d, Reachable k B₀ B ∧
        B p = B₀ p + 2 * ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ ∧
        (∀ y : Fin d → ℤ, (∀ t : ℤ, |t| ≤ (L : ℤ) → y ≠ p + t • Pi.single c 1) →
          B y = B₀ y) := by
  obtain ⟨L₁, hL₁⟩ := exists_segment_add_row_one hm hk
  refine ⟨L₁ + 1, fun {d} c p B₀ hB₀ => ?_⟩
  let p₁ : Fin d → ℤ := p - Pi.single c 1
  have hp₁ : ∀ z : ℤ, axialPoint p₁ c 1 z = p + (z - 1) • Pi.single c 1 := by
    intro z
    ext i
    by_cases hi : i = c
    · subst hi
      simp only [p₁, axialPoint_apply_same, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul]
      ring
    · simp [p₁, axialPoint_apply_of_ne p₁ hi, Pi.single_eq_of_ne hi]
  have h1_init : ∀ z : ℤ, -(L₁ : ℤ) ≤ z → z ≤ 0 → m ≤ B₀ (axialPoint p₁ c 1 z) := by
    intro z hlo hhi
    rw [hp₁ z]
    refine hB₀ (z - 1) ?_ ?_
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      push_cast
      omega
  obtain ⟨B1_seg, hreach1_seg, hrow1_seg⟩ := hL₁ (fun u => B₀ (axialPoint p₁ c 1 (u 0))) h1_init
  obtain ⟨B₁, hreach1, hline1, hout1⟩ :=
    lift_reachableOnSegment p₁ c (Or.inl rfl) hreach1_seg
  have hp₁_one : axialPoint p₁ c 1 1 = p := by
    rw [hp₁ 1]
    simp
  have hB₁_p : B₁ p = B₀ p + ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ := by
    rw [← hp₁_one, hline1 1, hrow1_seg]
  let p₂ : Fin d → ℤ := p + Pi.single c 1
  have hp₂ : ∀ z : ℤ, axialPoint p₂ c (-1) z = p + (1 - z) • Pi.single c 1 := by
    intro z
    ext i
    by_cases hi : i = c
    · subst hi
      simp only [p₂, axialPoint_apply_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul]
      ring
    · simp [p₂, axialPoint_apply_of_ne p₂ hi, Pi.single_eq_of_ne hi]
  have hB₁_pos : ∀ t : ℤ, 1 ≤ t → t ≤ ((L₁ + 1 : ℕ) : ℤ) →
      B₁ (p + t • Pi.single c 1) = B₀ (p + t • Pi.single c 1) := by
    intro t ht1 _
    refine hout1 (p + t • Pi.single c 1) fun z _ hz1 hEq => ?_
    rw [hp₁ z] at hEq
    have hc := congr_fun hEq c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_right_inj] at hc
    omega
  have h2_init : ∀ z : ℤ, -(L₁ : ℤ) ≤ z → z ≤ 0 → m ≤ B₁ (axialPoint p₂ c (-1) z) := by
    intro z hlo hhi
    rw [hp₂ z, hB₁_pos (1 - z) (by omega) (by push_cast; omega)]
    refine hB₀ (1 - z) ?_ ?_
    · rw [abs_of_pos (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      push_cast
      omega
  obtain ⟨B2_seg, hreach2_seg, hrow2_seg⟩ := hL₁ (fun u => B₁ (axialPoint p₂ c (-1) (u 0))) h2_init
  obtain ⟨B₂, hreach2, hline2, hout2⟩ :=
    lift_reachableOnSegment p₂ c (Or.inr rfl) hreach2_seg
  have hp₂_one : axialPoint p₂ c (-1) 1 = p := by
    rw [hp₂ 1]
    simp
  have hB₂_p : B₂ p = B₀ p + 2 * ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ := by
    rw [← hp₂_one, hline2 1, hrow2_seg, hp₂_one, hB₁_p]
    omega
  refine ⟨B₂, hreach1.trans hreach2, hB₂_p, fun y hy => ?_⟩
  have hout2_y : B₂ y = B₁ y := by
    refine hout2 y fun z hlo hhi => ?_
    rw [hp₂ z]
    exact hy (1 - z) (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
  have hout1_y : B₁ y = B₀ y := by
    refine hout1 y fun z hlo hhi => ?_
    rw [hp₁ z]
    refine hy (z - 1) ?_
    rw [abs_le]
    push_cast
    omega
  rw [hout2_y, hout1_y]

/-! ### 3. Projected Checkers, Definition 4.7, Definition 4.8, and Lemma 4.9 -/

/-- The number of checkers per square after $r$ iterated dimensional projections starting from $m$
checkers per square in the $k$-jumping game:
$m_0 = m$ and $m_{r+1} = m_r + 2 \lfloor m_r / (\phi_k - 1) \rfloor$. -/
noncomputable def projectedCheckers (m k : ℕ) : ℕ → ℕ
  | 0 => m
  | r + 1 =>
      projectedCheckers m k r +
        2 * ⌊(projectedCheckers m k r : ℝ) / (knacciConstant k - 1)⌋₊

@[simp]
theorem projectedCheckers_zero (m k : ℕ) : projectedCheckers m k 0 = m := by
  rfl

@[simp]
theorem projectedCheckers_succ (m k r : ℕ) :
    projectedCheckers m k (r + 1) =
      projectedCheckers m k r +
        2 * ⌊(projectedCheckers m k r : ℝ) / (knacciConstant k - 1)⌋₊ := by
  rfl

theorem projectedCheckers_add (m k r s : ℕ) :
    projectedCheckers (projectedCheckers m k r) k s = projectedCheckers m k (r + s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [projectedCheckers_succ, ih, ← Nat.add_assoc, projectedCheckers_succ]

theorem projectedCheckers_ge_self {m k r : ℕ} : m ≤ projectedCheckers m k r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [projectedCheckers_succ]
    exact le_trans ih (Nat.le_add_right _ _)

theorem projectedCheckers_pos {m k r : ℕ} (hm : 1 ≤ m) : 1 ≤ projectedCheckers m k r :=
  le_trans hm projectedCheckers_ge_self

theorem one_lt_projectedCheckers {m k r : ℕ} (hm : 1 < m) : 1 < projectedCheckers m k r :=
  lt_of_lt_of_le hm projectedCheckers_ge_self

/-- Twice the fractional rounding error incurred at step $r$ of iterated projection:
$\varepsilon_r = 2 \left(\frac{m_r}{\phi_k - 1} - \lfloor m_r / (\phi_k - 1) \rfloor\right)$. -/
noncomputable def projStepEps (m k r : ℕ) : ℝ :=
  2 * ((projectedCheckers m k r : ℝ) / (knacciConstant k - 1) -
    (⌊(projectedCheckers m k r : ℝ) / (knacciConstant k - 1)⌋₊ : ℝ))

theorem projStepEps_def (m k r : ℕ) :
    projStepEps m k r =
      2 * ((projectedCheckers m k r : ℝ) / (knacciConstant k - 1) -
        (⌊(projectedCheckers m k r : ℝ) / (knacciConstant k - 1)⌋₊ : ℝ)) := by
  rfl

/-- At each projection step, the rounding error $\varepsilon_r$ lies strictly in $(0, 2)$. -/
theorem projStepEps_mem_Ioo {m k r : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    0 < projStepEps m k r ∧ projStepEps m k r < 2 := by
  rw [projStepEps_def]
  set x : ℝ := (projectedCheckers m k r : ℝ) / (knacciConstant k - 1)
  have hsub_pos : 0 < knacciConstant k - 1 := sub_pos.mpr (one_lt_knacciConstant hk)
  have hx_nonneg : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (le_of_lt hsub_pos)
  have hfl_lt : (⌊x⌋₊ : ℝ) < x := by
    have hcast : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hx_nonneg, Int.cast_natCast]
    rw [hcast]
    exact floor_div_knacciConstant_sub_one_lt hk (projectedCheckers_pos hm)
  have hlt_add : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  constructor <;> linarith

private lemma projectedCheckers_succ_cast {m k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    (projectedCheckers m k (r + 1) : ℝ) =
      ((knacciConstant k + 1) / (knacciConstant k - 1)) * (projectedCheckers m k r : ℝ) -
        projStepEps m k r := by
  rw [projectedCheckers_succ, projStepEps_def]
  have hsub_ne : knacciConstant k - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_knacciConstant hk))
  push_cast
  field_simp [hsub_ne]
  ring

/-- **Definition 4.7 (`\label{Cddefgeneral}`, indexed by number of terms)**: The geometric
projection error sum
$\sum_{i=0}^{n-1} \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^i \varepsilon_i$. -/
noncomputable def projErrorSum (k n : ℕ) (ε : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ i * ε i

theorem projErrorSum_def (k n : ℕ) (ε : ℕ → ℝ) :
    projErrorSum k n ε =
      ∑ i ∈ Finset.range n, ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ i * ε i := by
  rfl

@[simp]
theorem projErrorSum_zero (k : ℕ) (ε : ℕ → ℝ) : projErrorSum k 0 ε = 0 := by
  simp [projErrorSum_def]

/-- **Definition 4.7**: The projection error constant
$C(d) = \sum_{i=0}^{d} \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^i \varepsilon_i$. -/
noncomputable abbrev projErrorConst (k d : ℕ) (ε : ℕ → ℝ) : ℝ :=
  projErrorSum k (d + 1) ε

/-- Exact expansion of the iterated projection checker count:
$m_r = \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^r m -
\sum_{i=0}^{r-1} \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^i \varepsilon_{r-1-i}$. -/
theorem projectedCheckers_eq_sub_projErrorSum {m k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    (projectedCheckers m k r : ℝ) =
      ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ r * (m : ℝ) -
        projErrorSum k r (fun i => projStepEps m k (r - 1 - i)) := by
  induction r with
  | zero =>
    simp [projectedCheckers_zero, projErrorSum_zero]
  | succ r ih =>
    rw [projectedCheckers_succ_cast hk r, ih]
    rw [projErrorSum_def, projErrorSum_def, Finset.sum_range_succ']
    set q : ℝ := (knacciConstant k + 1) / (knacciConstant k - 1)
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    have hmul : q * ∑ i ∈ Finset.range r, q ^ i * projStepEps m k (r - 1 - i) =
        ∑ i ∈ Finset.range r, q ^ (i + 1) * projStepEps m k (r - (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show r - (i + 1) = r - 1 - i by omega, pow_succ']
      ring
    rw [mul_sub, hmul, ← mul_assoc, ← pow_succ']
    ring

theorem projErrorSum_nonneg {k n : ℕ} (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ i < n, 0 ≤ ε i) :
    0 ≤ projErrorSum k n ε := by
  rw [projErrorSum_def]
  have hq_pos : 0 < (knacciConstant k + 1) / (knacciConstant k - 1) := by
    have h1 := one_lt_knacciConstant hk
    exact div_pos (by linarith) (sub_pos.mpr h1)
  refine Finset.sum_nonneg fun i hi => ?_
  exact mul_nonneg (pow_nonneg (le_of_lt hq_pos) i) (hε i (Finset.mem_range.mp hi))

private lemma two_mul_geom_sum_ratio {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ i * (2 : ℝ) =
      (knacciConstant k - 1) *
        (((knacciConstant k + 1) / (knacciConstant k - 1)) ^ n - 1) := by
  set φ := knacciConstant k
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  set q : ℝ := (φ + 1) / (φ - 1)
  have hq_sub : q - 1 = 2 / (φ - 1) := by
    dsimp only [q]
    field_simp [ne_of_gt hsub_pos]
    ring
  have hq_ne : q ≠ 1 := by
    intro hEq
    have : (2 : ℝ) / (φ - 1) = 0 := by linarith
    have : 0 < (2 : ℝ) / (φ - 1) := div_pos (by norm_num) hsub_pos
    linarith
  rw [← Finset.sum_mul, geom_sum_eq hq_ne n, hq_sub]
  field_simp [ne_of_gt hsub_pos]

/-- Sharp upper bound on the projection error sum when $\varepsilon_i \le 2$ for all $i < n$. -/
theorem projErrorSum_le {k n : ℕ} (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ i < n, ε i ≤ 2) :
    projErrorSum k n ε ≤
      (knacciConstant k - 1) *
        (((knacciConstant k + 1) / (knacciConstant k - 1)) ^ n - 1) := by
  rw [projErrorSum_def, ← two_mul_geom_sum_ratio hk n]
  have hq_pos : 0 < (knacciConstant k + 1) / (knacciConstant k - 1) := by
    have h1 := one_lt_knacciConstant hk
    exact div_pos (by linarith) (sub_pos.mpr h1)
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (hε i (Finset.mem_range.mp hi))
    (pow_nonneg (le_of_lt hq_pos) i)

/-- Strict upper bound on the projection error sum when $n \ge 1$ and $\varepsilon_i < 2$ for all
$i < n$. -/
theorem projErrorSum_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {ε : ℕ → ℝ}
    (hε : ∀ i < n, ε i < 2) :
    projErrorSum k n ε <
      (knacciConstant k - 1) *
        (((knacciConstant k + 1) / (knacciConstant k - 1)) ^ n - 1) := by
  rw [projErrorSum_def, ← two_mul_geom_sum_ratio hk n]
  have hq_pos : 0 < (knacciConstant k + 1) / (knacciConstant k - 1) := by
    have h1 := one_lt_knacciConstant hk
    exact div_pos (by linarith) (sub_pos.mpr h1)
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i hi => ?_
  exact mul_lt_mul_of_pos_left (hε i (Finset.mem_range.mp hi)) (pow_pos hq_pos i)

/-- **Definition 4.8**: The logarithmic projection error
$\mathcal{E}(m) = -\log_{\phi_k}\!\left(1 - \frac{C(d - 2)}{m}
\left(\frac{\phi_k - 1}{\phi_k + 1}\right)^{d - 1}\right)$. -/
noncomputable def projLogError (k d m : ℕ) (ε : ℕ → ℝ) : ℝ :=
  -Real.logb (knacciConstant k)
    (1 - projErrorSum k (d - 1) ε / (m : ℝ) *
      ((knacciConstant k - 1) / (knacciConstant k + 1)) ^ (d - 1))

theorem projLogError_def (k d m : ℕ) (ε : ℕ → ℝ) :
    projLogError k d m ε =
      -Real.logb (knacciConstant k)
        (1 - projErrorSum k (d - 1) ε / (m : ℝ) *
          ((knacciConstant k - 1) / (knacciConstant k + 1)) ^ (d - 1)) := by
  rfl

private lemma projLogError_arg_bounds {k n m : ℕ} (hm : 1 < m) (hk : 2 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ i < n, 0 < ε i ∧ ε i < 2) :
    (knacciConstant k)⁻¹ < 1 - (knacciConstant k - 1) / (m : ℝ) ∧
    1 - (knacciConstant k - 1) / (m : ℝ) ≤
      1 - projErrorSum k n ε / (m : ℝ) *
        ((knacciConstant k - 1) / (knacciConstant k + 1)) ^ n ∧
    1 - projErrorSum k n ε / (m : ℝ) *
      ((knacciConstant k - 1) / (knacciConstant k + 1)) ^ n ≤ 1 := by
  set φ := knacciConstant k
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφ_lt2 : φ < 2 := knacciConstant_lt_two hk
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  have hadd_pos : 0 < φ + 1 := by linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hinv_pos : 0 < ((φ - 1) / (φ + 1)) ^ n := pow_pos (div_pos hsub_pos hadd_pos) n
  have hsum_nonneg : 0 ≤ projErrorSum k n ε :=
    projErrorSum_nonneg hk fun i hi => le_of_lt (hε i hi).1
  have hsum_le : projErrorSum k n ε ≤ (φ - 1) * (((φ + 1) / (φ - 1)) ^ n - 1) :=
    projErrorSum_le hk fun i hi => le_of_lt (hε i hi).2
  have hprod_one : ((φ + 1) / (φ - 1)) ^ n * ((φ - 1) / (φ + 1)) ^ n = 1 := by
    rw [← mul_pow]
    have : (φ + 1) / (φ - 1) * ((φ - 1) / (φ + 1)) = 1 := by
      field_simp [ne_of_gt hsub_pos, ne_of_gt hadd_pos]
    rw [this, one_pow]
  have hδ_le : projErrorSum k n ε / (m : ℝ) * ((φ - 1) / (φ + 1)) ^ n ≤ (φ - 1) / (m : ℝ) := by
    calc
      projErrorSum k n ε / (m : ℝ) * ((φ - 1) / (φ + 1)) ^ n
          ≤ ((φ - 1) * (((φ + 1) / (φ - 1)) ^ n - 1)) / (m : ℝ) *
              ((φ - 1) / (φ + 1)) ^ n := by gcongr
      _ = (φ - 1) / (m : ℝ) *
            (((φ + 1) / (φ - 1)) ^ n * ((φ - 1) / (φ + 1)) ^ n -
              ((φ - 1) / (φ + 1)) ^ n) := by ring
      _ = (φ - 1) / (m : ℝ) * (1 - ((φ - 1) / (φ + 1)) ^ n) := by rw [hprod_one]
      _ ≤ (φ - 1) / (m : ℝ) * 1 := by gcongr; linarith
      _ = (φ - 1) / (m : ℝ) := mul_one _
  have hδ_nonneg : 0 ≤ projErrorSum k n ε / (m : ℝ) * ((φ - 1) / (φ + 1)) ^ n :=
    mul_nonneg (div_nonneg hsum_nonneg (le_of_lt hm_pos)) (le_of_lt hinv_pos)
  have hlt_inv : (φ - 1) / (m : ℝ) < 1 - φ⁻¹ := by
    have h1 : (φ - 1) / (m : ℝ) ≤ (φ - 1) / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hsub_pos) (by norm_num) hm_ge2
    have h2 : (φ - 1) / 2 < (φ - 1) / φ := div_lt_div_of_pos_left hsub_pos hφ_pos hφ_lt2
    have h3 : (φ - 1) / φ = 1 - φ⁻¹ := by field_simp [ne_of_gt hφ_pos]
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Lemma 4.9 (nonnegativity)**: For $d \ge 1$, $m > 1$, $k \ge 2$, and
$\varepsilon_i \in (0, 2)$, the projection error satisfies $0 \le \mathcal{E}(m)$. -/
theorem projLogError_nonneg {k d m : ℕ} (hd : 1 ≤ d) (hm : 1 < m) (hk : 2 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ i < d - 1, 0 < ε i ∧ ε i < 2) :
    0 ≤ projLogError k d m ε := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [projLogError_def, Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at hε
  obtain ⟨h1, h2, h3⟩ := projLogError_arg_bounds hm hk hε
  have harg_pos : 0 < 1 - projErrorSum k n ε / (m : ℝ) *
      ((knacciConstant k - 1) / (knacciConstant k + 1)) ^ n :=
    lt_of_lt_of_le (lt_trans (inv_pos.mpr (knacciConstant_pos hk)) h1) h2
  have hlog := Real.logb_le_logb_of_le (one_lt_knacciConstant hk) harg_pos h3
  rw [Real.logb_one] at hlog
  linarith

/-- **Lemma 4.9 (uniform upper bound in $m$)**: For $d \ge 1$, $m > 1$, $k \ge 2$, and
$\varepsilon_i \in (0, 2)$,
$\mathcal{E}(m) \le -\log_{\phi_k}\!\left(1 - \frac{\phi_k - 1}{m}\right)$. -/
theorem projLogError_le_bound {k d m : ℕ} (hd : 1 ≤ d) (hm : 1 < m) (hk : 2 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ i < d - 1, 0 < ε i ∧ ε i < 2) :
    projLogError k d m ε ≤
      -Real.logb (knacciConstant k) (1 - (knacciConstant k - 1) / (m : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [projLogError_def, Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at hε
  obtain ⟨h1, h2, _⟩ := projLogError_arg_bounds hm hk hε
  have hlo_pos : 0 < 1 - (knacciConstant k - 1) / (m : ℝ) :=
    lt_trans (inv_pos.mpr (knacciConstant_pos hk)) h1
  have hlog := Real.logb_le_logb_of_le (one_lt_knacciConstant hk) hlo_pos h2
  linarith

/-- **Lemma 4.9**: For any choice of $d \ge 1$ and $m, k > 1$, we have $\mathcal{E}(m) < 1$. -/
theorem projLogError_lt_one {k d m : ℕ} (hd : 1 ≤ d) (hm : 1 < m) (hk : 2 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ i < d - 1, 0 < ε i ∧ ε i < 2) :
    projLogError k d m ε < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [projLogError_def, Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at hε
  obtain ⟨h1, h2, _⟩ := projLogError_arg_bounds hm hk hε
  have hφ_gt1 : 1 < knacciConstant k := one_lt_knacciConstant hk
  have hlog := Real.logb_lt_logb hφ_gt1 (inv_pos.mpr (knacciConstant_pos hk)) (lt_of_lt_of_le h1 h2)
  rw [Real.logb_inv, Real.logb_self_eq_one hφ_gt1] at hlog
  linarith

/-- Logarithmic decomposition linking the projected checker count `projectedCheckers m k (d - 1)`
to the $d$-dimensional upper-bound logarithm and the error term $\mathcal{E}(m)$. -/
theorem logb_projectedCheckers_sub_eq {d m k : ℕ} (hd : 0 < d) (hm : 1 < m) (hk : 2 ≤ k) :
    Real.logb (knacciConstant k) (projectedCheckers m k (d - 1) : ℝ) -
      Real.logb (knacciConstant k) (knacciConstant k - 1) =
    Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d) -
      projLogError k d m (fun i => projStepEps m k (d - 2 - i)) := by
  set φ := knacciConstant k
  set ε : ℕ → ℝ := fun i => projStepEps m k (d - 2 - i)
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  have hadd_pos : 0 < φ + 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < ((φ + 1) / (φ - 1)) ^ (d - 1) :=
    pow_pos (div_pos hadd_pos hsub_pos) (d - 1)
  have hε_mem : ∀ i < d - 1, 0 < ε i ∧ ε i < 2 :=
    fun i _ => projStepEps_mem_Ioo (by omega) hk
  obtain ⟨h1, h2, _⟩ := projLogError_arg_bounds hm hk hε_mem
  have harg_pos : 0 < 1 - projErrorSum k (d - 1) ε / (m : ℝ) *
      ((φ - 1) / (φ + 1)) ^ (d - 1) :=
    lt_of_lt_of_le (lt_trans (inv_pos.mpr (knacciConstant_pos hk)) h1) h2
  have hexp : (projectedCheckers m k (d - 1) : ℝ) =
      (m : ℝ) * (((φ + 1) / (φ - 1)) ^ (d - 1) *
        (1 - projErrorSum k (d - 1) ε / (m : ℝ) * ((φ - 1) / (φ + 1)) ^ (d - 1))) := by
    have h0 := projectedCheckers_eq_sub_projErrorSum (m := m) hk (d - 1)
    have heps_eq : (fun i => projStepEps m k (d - 1 - 1 - i)) = ε := by
      ext i
      dsimp only [ε]
      congr 1
    rw [heps_eq] at h0
    rw [h0]
    have hprod_one : ((φ + 1) / (φ - 1)) ^ (d - 1) * ((φ - 1) / (φ + 1)) ^ (d - 1) = 1 := by
      rw [← mul_pow]
      have : (φ + 1) / (φ - 1) * ((φ - 1) / (φ + 1)) = 1 := by
        field_simp [ne_of_gt hsub_pos, ne_of_gt hadd_pos]
      rw [this, one_pow]
    have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    calc
      ((φ + 1) / (φ - 1)) ^ (d - 1) * (m : ℝ) - projErrorSum k (d - 1) ε
          = (m : ℝ) * ((φ + 1) / (φ - 1)) ^ (d - 1) -
              (m : ℝ) * (projErrorSum k (d - 1) ε / (m : ℝ)) *
                (((φ + 1) / (φ - 1)) ^ (d - 1) * ((φ - 1) / (φ + 1)) ^ (d - 1)) := by
            rw [hprod_one, mul_one, mul_div_cancel₀ _ hne_m]
            ring
      _ = (m : ℝ) * (((φ + 1) / (φ - 1)) ^ (d - 1) *
            (1 - projErrorSum k (d - 1) ε / (m : ℝ) * ((φ - 1) / (φ + 1)) ^ (d - 1))) := by ring
  rw [hexp, Real.logb_mul (ne_of_gt hm_pos) (ne_of_gt (mul_pos hq_pos harg_pos)),
    Real.logb_mul (ne_of_gt hq_pos) (ne_of_gt harg_pos), projLogError_def]
  have hdiv_log :
      Real.logb φ (((φ + 1) / (φ - 1)) ^ (d - 1)) - Real.logb φ (φ - 1) =
        Real.logb φ ((φ + 1) ^ (d - 1) / (φ - 1) ^ d) := by
    rw [← Real.logb_div (ne_of_gt hq_pos) (ne_of_gt hsub_pos), div_pow, div_div, ← pow_succ,
      Nat.sub_add_cancel hd]
  linarith

/-! ### 4. Generalized Finite-Box Projection and Applications -/

/-- Applying two-sided axial addition simultaneously to a finite set of points lying on pairwise
disjoint axial lines parallel to axis $c$. -/
theorem exists_twoSided_axial_add_finset {d m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (c : Fin d) :
    ∃ L : ℕ, ∀ (T : Finset (Fin d → ℤ)) (B₀ : Board d),
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ j : Fin d, j ≠ c ∧ p j ≠ q j) →
      (∀ p ∈ T, ∀ t : ℤ, |t| ≤ (L : ℤ) → m ≤ B₀ (p + t • Pi.single c 1)) →
      ∃ B : Board d, Reachable k B₀ B ∧
        (∀ p ∈ T, m + 2 * ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ ≤ B p) ∧
        (∀ y : Fin d → ℤ,
          (∀ p ∈ T, ∀ t : ℤ, |t| ≤ (L : ℤ) → y ≠ p + t • Pi.single c 1) → B y = B₀ y) := by
  classical
  obtain ⟨L, hL⟩ := exists_twoSided_axial_add hm hk
  refine ⟨L, fun T => ?_⟩
  induction T using Finset.induction_on with
  | empty =>
    intro B₀ _ _
    exact ⟨B₀, reachable_refl k B₀, fun _ hp => False.elim (Finset.notMem_empty _ hp),
      fun _ _ => rfl⟩
  | insert p T hp ih =>
    intro B₀ hdisj hB₀
    have hdisj_T : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ j : Fin d, j ≠ c ∧ a j ≠ b j :=
      fun a ha b hb => hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hB₀_T : ∀ q ∈ T, ∀ t : ℤ, |t| ≤ (L : ℤ) → m ≤ B₀ (q + t • Pi.single c 1) :=
      fun q hq => hB₀ q (Finset.mem_insert_of_mem hq)
    obtain ⟨B₁, hreach1, hT1, hout1⟩ := ih B₀ hdisj_T hB₀_T
    have hline_disj : ∀ q ∈ T, ∀ t₁ t₂ : ℤ,
        p + t₁ • Pi.single c 1 ≠ q + t₂ • Pi.single c 1 := by
      intro q hq t₁ t₂ hEq
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      obtain ⟨j, hjc, hjpq⟩ :=
        hdisj p (Finset.mem_insert_self p T) q (Finset.mem_insert_of_mem hq) hpq
      have hj := congr_fun hEq j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hjc, smul_zero, add_zero] at hj
      exact hjpq hj
    have hB₁_p_line : ∀ t : ℤ, |t| ≤ (L : ℤ) →
        B₁ (p + t • Pi.single c 1) = B₀ (p + t • Pi.single c 1) := by
      intro t _
      exact hout1 (p + t • Pi.single c 1) fun q hq t' _ => hline_disj q hq t t'
    have hB₁_avail : ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (L : ℤ) → m ≤ B₁ (p + t • Pi.single c 1) := by
      intro t _ hle
      rw [hB₁_p_line t hle]
      exact hB₀ p (Finset.mem_insert_self p T) t hle
    obtain ⟨B₂, hreach2, hB₂_p, hout2⟩ := hL c p B₁ hB₁_avail
    refine ⟨B₂, hreach1.trans hreach2, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with hqp | hqT
      · subst hqp
        have hB₁_p0 : m ≤ B₁ q := by
          have h0 := hB₁_p_line 0 (by simp)
          simp only [zero_smul, add_zero] at h0
          rw [h0]
          have hm0 := hB₀ q (Finset.mem_insert_self q T) 0 (by simp)
          simp only [zero_smul, add_zero] at hm0
          exact hm0
        omega
      · have hq_eq : B₂ q = B₁ q := by
          refine hout2 q fun t _ hEq => ?_
          have hne := hline_disj q hqT t 0
          simp only [zero_smul, add_zero] at hne
          exact hne hEq.symm
        rw [hq_eq]
        exact hT1 q hqT
    · intro y hy
      rw [hout2 y fun t ht => hy p (Finset.mem_insert_self p T) t ht]
      exact hout1 y fun q hq t ht => hy q (Finset.mem_insert_of_mem hq) t ht

/-- Finite-box subspace projection: for any $1 \le s \le d$, $m_0 \ge 1$, $k \ge 2$, and target
depth $R$, there is a finite radius $R_0 \ge R$ such that from any boardstate with at least
$m_0$ checkers on the $s$-dimensional lower box
$\{x \in \mathbb{Z}^d : -R_0 \le x_0 \le 0,\; |x_i| \le R_0\;(0 < i < s),\; x_i = 0\;(i \ge s)\}$,
one can reach a boardstate with at least `projectedCheckers m₀ k (s - 1)` checkers on every
square $z e_0$ with $-R \le z \le 0$. -/
theorem exists_reachable_subspace_projected_from {d : ℕ} (hd : 0 < d) {m₀ k : ℕ}
    (hm₀ : 1 ≤ m₀) (hk : 2 ≤ k) (s : ℕ) (hs1 : 1 ≤ s) (hsd : s ≤ d) (R : ℕ) :
    ∃ R₀ : ℕ, R ≤ R₀ ∧ ∀ B₀ : Board d,
      (∀ x : Fin d → ℤ,
        -(R₀ : ℤ) ≤ x ⟨0, hd⟩ → x ⟨0, hd⟩ ≤ 0 →
        (∀ i : Fin d, 0 < i.1 → i.1 < s → |x i| ≤ (R₀ : ℤ)) →
        (∀ i : Fin d, s ≤ i.1 → x i = 0) →
        m₀ ≤ B₀ x) →
      ∃ B : Board d, Reachable k B₀ B ∧
        ∀ z : ℤ, -(R : ℤ) ≤ z → z ≤ 0 →
          projectedCheckers m₀ k (s - 1) ≤ B (Pi.single ⟨0, hd⟩ z) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  induction n generalizing m₀ R with
  | zero =>
    refine ⟨R, le_rfl, fun B₀ hB₀ => ⟨B₀, reachable_refl k B₀, fun z hlo hhi => ?_⟩⟩
    rw [Nat.add_sub_cancel, projectedCheckers_zero]
    refine hB₀ (Pi.single ⟨0, hd⟩ z) (by simp [hlo]) (by simp [hhi])
      (fun i hi1 hi2 => by omega) (fun i hi => ?_)
    have hne : i ≠ ⟨0, hd⟩ := fun h => by have : i.1 = 0 := congr_arg Fin.val h; omega
    simp [Pi.single_eq_of_ne hne]
  | succ n ih =>
    let m₁ : ℕ := projectedCheckers m₀ k 1
    have hm₁ : 1 ≤ m₁ := projectedCheckers_pos hm₀
    obtain ⟨R₁, hRR₁, hIH⟩ := ih (m₀ := m₁) (R := R) hm₁ (by omega) (by omega)
    let c : Fin d := ⟨n + 1, by omega⟩
    obtain ⟨L, hL⟩ := exists_twoSided_axial_add_finset (d := d) hm₀ hk c
    refine ⟨max R₁ L, le_trans hRR₁ (le_max_left R₁ L), fun B₀ hB₀ => ?_⟩
    let boxCoord : Fin d → Finset ℤ := fun i =>
      if i.1 = 0 then Finset.Icc (-(R₁ : ℤ)) 0
      else if i.1 < n + 1 then Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ)
      else {0}
    let S : Finset (Fin d → ℤ) := Fintype.piFinset boxCoord
    have hmemS : ∀ p : Fin d → ℤ, p ∈ S ↔
        (-(R₁ : ℤ) ≤ p ⟨0, hd⟩ ∧ p ⟨0, hd⟩ ≤ 0 ∧
          (∀ i : Fin d, 0 < i.1 → i.1 < n + 1 → |p i| ≤ (R₁ : ℤ)) ∧
          (∀ i : Fin d, n + 1 ≤ i.1 → p i = 0)) := by
      intro p
      simp only [S, Fintype.mem_piFinset, boxCoord]
      constructor
      · intro hp
        have h0 := hp ⟨0, hd⟩
        simp only [↓reduceIte, Finset.mem_Icc] at h0
        refine ⟨h0.1, h0.2, fun i hi1 hi2 => ?_, fun i hi => ?_⟩
        · have hi := hp i
          split_ifs at hi
          · omega
          · exact abs_le.mpr (Finset.mem_Icc.mp hi)
        · have hi' := hp i
          split_ifs at hi'
          · omega
          · omega
          · exact Finset.mem_singleton.mp hi'
      · rintro ⟨h0lo, h0hi, hmid, hhi⟩ i
        split_ifs with h0 hlt
        · rw [show i = ⟨0, hd⟩ from Fin.ext h0, Finset.mem_Icc]
          exact ⟨h0lo, h0hi⟩
        · exact Finset.mem_Icc.mpr (abs_le.mp (hmid i (by omega) hlt))
        · exact Finset.mem_singleton.mpr (hhi i (by omega))
    have hdisjS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ j : Fin d, j ≠ c ∧ p j ≠ q j := by
      intro p hp q hq hpq
      by_contra hall
      push Not at hall
      apply hpq
      ext i
      by_cases hic : i = c
      · subst hic
        have hp0 := ((hmemS p).mp hp).2.2.2 c (le_rfl)
        have hq0 := ((hmemS q).mp hq).2.2.2 c (le_rfl)
        rw [hp0, hq0]
      · exact hall i hic
    have hB₀_S : ∀ p ∈ S, ∀ t : ℤ, |t| ≤ (L : ℤ) → m₀ ≤ B₀ (p + t • Pi.single c 1) := by
      intro p hp t ht
      obtain ⟨h0lo, h0hi, hmid, hhi⟩ := (hmemS p).mp hp
      have h0ne : (⟨0, hd⟩ : Fin d) ≠ c := by
        intro h
        have := congr_arg Fin.val h
        dsimp only [c] at this
        omega
      refine hB₀ (p + t • Pi.single c 1) ?_ ?_ ?_ ?_
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h0ne, smul_zero, add_zero]
        have : (R₁ : ℤ) ≤ ((max R₁ L : ℕ) : ℤ) := by exact_mod_cast le_max_left R₁ L
        omega
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h0ne, smul_zero, add_zero]
        exact h0hi
      · intro i hi1 hi2
        by_cases hic : i = c
        · subst hic
          have hpc : p c = 0 := hhi c le_rfl
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            hpc, zero_add]
          have : (L : ℤ) ≤ ((max R₁ L : ℕ) : ℤ) := by exact_mod_cast le_max_right R₁ L
          omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hic, smul_zero, add_zero]
          have hilt : i.1 < n + 1 := by
            have : i.1 ≠ n + 1 := fun h => hic (Fin.ext h)
            omega
          have hpi := hmid i hi1 hilt
          have : (R₁ : ℤ) ≤ ((max R₁ L : ℕ) : ℤ) := by exact_mod_cast le_max_left R₁ L
          omega
      · intro i hi
        have hic : i ≠ c := fun h => by subst h; dsimp only [c] at hi; omega
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hic, smul_zero, add_zero]
        exact hhi i (by omega)
    obtain ⟨B₁, hreach1, hB₁_S, _⟩ := hL S B₀ hdisjS hB₀_S
    have hB₁_box : ∀ x : Fin d → ℤ,
        -(R₁ : ℤ) ≤ x ⟨0, hd⟩ → x ⟨0, hd⟩ ≤ 0 →
        (∀ i : Fin d, 0 < i.1 → i.1 < n + 1 → |x i| ≤ (R₁ : ℤ)) →
        (∀ i : Fin d, n + 1 ≤ i.1 → x i = 0) →
        m₁ ≤ B₁ x := by
      intro x h0lo h0hi hmid hhi
      exact hB₁_S x ((hmemS x).mpr ⟨h0lo, h0hi, hmid, hhi⟩)
    obtain ⟨B₂, hreach2, hB₂_axis⟩ := hIH B₁ hB₁_box
    refine ⟨B₂, hreach1.trans hreach2, fun z hlo hhi => ?_⟩
    have hcount := hB₂_axis z hlo hhi
    have hproj : projectedCheckers m₁ k (n + 1 - 1) = projectedCheckers m₀ k (n + 1 + 1 - 1) := by
      dsimp only [m₁]
      rw [projectedCheckers_add]
      congr 1
      omega
    rwa [hproj] at hcount

/-- Projecting the full $d$-dimensional initial boardstate onto the vertical axis: for any
$d \ge 1$, $m \ge 1$, $k \ge 2$, and finite depth $R$, one can reach a boardstate with at least
`projectedCheckers m k (d - 1)` checkers on every square $z e_0$ with $-R \le z \le 0$. -/
theorem exists_reachable_axis_projected {d m k : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (R : ℕ) :
    ∃ B : Board d, Reachable k (initialBoard m d) B ∧
      ∀ z : ℤ, -(R : ℤ) ≤ z → z ≤ 0 →
        projectedCheckers m k (d - 1) ≤ B (Pi.single ⟨0, hd⟩ z) := by
  obtain ⟨R₀, _, hR₀⟩ := exists_reachable_subspace_projected_from hd hm hk d hd le_rfl R
  exact hR₀ (initialBoard m d) fun x _ hx0 _ _ => by rw [initialBoard_of_le_zero hd hx0]

/-- In the Conway $(m, k, d)$-game ($d \ge 1, m > 1, k \ge 2$), projecting onto the vertical axis
and applying the 1D construction reaches row
$\lfloor \log_{\phi_k}(\mathrm{projectedCheckers}(m, k, d - 1)) -
\log_{\phi_k}(\phi_k - 1) \rfloor + 1$. -/
theorem rowAttainable_of_projectedCheckers {d m k : ℕ} (hd : 0 < d) (hm : 1 < m) (hk : 2 ≤ k) :
    RowAttainable m k d
      (⌊Real.logb (knacciConstant k) (projectedCheckers m k (d - 1) : ℝ) -
        Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1) := by
  set m' := projectedCheckers m k (d - 1)
  have hm' : 1 < m' := one_lt_projectedCheckers hm
  obtain ⟨L, hL⟩ := exists_segment_reach_one_dim hm' hk
  obtain ⟨B₁, hreach1, haxis1⟩ := exists_reachable_axis_projected (m := m) hd (by omega) hk L
  have hax : ∀ z : ℤ, axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 z = Pi.single ⟨0, hd⟩ z := by
    intro z
    ext i
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simp
    · simp [axialPoint_apply_of_ne _ hi, Pi.single_eq_of_ne hi]
  obtain ⟨B1_seg, hreach_seg, hgoal_seg⟩ :=
    hL (fun u => B₁ (axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 (u 0))) fun z hlo hhi => by
      rw [hax z]
      exact haxis1 z hlo hhi
  obtain ⟨B₂, hreach2, hline2, _⟩ :=
    lift_reachableOnSegment (0 : Fin d → ℤ) ⟨0, hd⟩ (Or.inl rfl) hreach_seg
  set target : ℤ :=
    ⌊Real.logb (knacciConstant k) (m' : ℝ) -
      Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1
  rw [rowAttainable_iff]
  refine ⟨B₂, hreach1.trans hreach2, axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 target, ?_, ?_⟩
  · intro h
    have hEq : (⟨0, h⟩ : Fin d) = ⟨0, hd⟩ := rfl
    rw [hEq, axialPoint_apply_same]
    simp
  · rw [hline2 target]
    exact hgoal_seg

/-- Exact lower bound on $n_M$ in terms of the projection error $\mathcal{E}(m)$:
$\left\lfloor \log_{\phi_k} m + \log_{\phi_k}\frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d} -
\mathcal{E}(m) \right\rfloor + 1 \le n_M$. -/
theorem maxRowAttainable_ge_sub_projLogError {d m k : ℕ} (hd : 0 < d) (hm : 1 < m) (hk : 2 ≤ k) :
    ⌊Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d) -
      projLogError k d m (fun i => projStepEps m k (d - 2 - i))⌋ + 1 ≤
    maxRowAttainable m k d := by
  have hrow := rowAttainable_of_projectedCheckers hd hm hk
  rw [logb_projectedCheckers_sub_eq hd hm hk] at hrow
  exact le_maxRowAttainable hrow fun _ hn => rowAttainable_le_upperBound (by omega) hk hd hn

/-- **Lemma 4.9 / Theorem 1.1 (lower bound)**: In the Conway $(m, k, d)$-game with $d \ge 1$,
$m > 1$, and $k \ge 2$, it is always possible to attain within one of the upper bound:
$\left\lfloor \log_{\phi_k} m + \log_{\phi_k}\frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d}
\right\rfloor \le n_M$. -/
theorem maxRowAttainable_ge_lowerBound {d m k : ℕ} (hd : 0 < d) (hm : 1 < m) (hk : 2 ≤ k) :
    ⌊Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ ≤
    maxRowAttainable m k d := by
  set X : ℝ := Real.logb (knacciConstant k) (m : ℝ) +
    Real.logb (knacciConstant k)
      ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)
  set E : ℝ := projLogError k d m (fun i => projStepEps m k (d - 2 - i))
  have hE_lt : E < 1 := projLogError_lt_one hd hm hk fun i _ => projStepEps_mem_Ioo (by omega) hk
  have hfl_le : ⌊X - 1⌋ ≤ ⌊X - E⌋ := Int.floor_le_floor (by linarith)
  rw [Int.floor_sub_one] at hfl_le
  have hge : ⌊X - E⌋ + 1 ≤ maxRowAttainable m k d := maxRowAttainable_ge_sub_projLogError hd hm hk
  omega

/-- **Theorem 4.11 (lower bound)**: In the Conway $(m, k, d)$-game ($d \ge 1, m \ge 1, k \ge 2$),
it is possible to reach a boardstate with at least
$\left(\frac{\phi_k + 1}{\phi_k - 1}\right)^d m - C(d - 1)$ checkers on a single square, for
some collection $\varepsilon_i \in (0, 2)$. -/
theorem exists_reachable_single_square_lower {d m k : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (B : Board d) (T : Fin d → ℤ) (ε : ℕ → ℝ),
      (∀ i < d, 0 < ε i ∧ ε i < 2) ∧
      Reachable k (initialBoard m d) B ∧
      ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ d * (m : ℝ) -
        projErrorConst k (d - 1) ε ≤ (B T : ℝ) := by
  set m' := projectedCheckers m k (d - 1)
  have hm' : 1 ≤ m' := projectedCheckers_pos hm
  obtain ⟨L, hL⟩ := exists_twoSided_axial_add hm' hk
  obtain ⟨B₁, hreach1, haxis1⟩ := exists_reachable_axis_projected hd hm hk (2 * L + 1)
  let T : Fin d → ℤ := Pi.single ⟨0, hd⟩ (-((L + 1 : ℕ) : ℤ))
  have hT_add : ∀ t : ℤ, T + t • Pi.single ⟨0, hd⟩ 1 =
      Pi.single ⟨0, hd⟩ (t - ((L + 1 : ℕ) : ℤ)) := by
    intro t
    ext i
    by_cases hi : i = ⟨0, hd⟩
    · subst hi
      simp only [T, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    · simp [T, Pi.single_eq_of_ne hi]
  have hB₁_avail : ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (L : ℤ) → m' ≤ B₁ (T + t • Pi.single ⟨0, hd⟩ 1) := by
    intro t _ hle
    rw [hT_add t]
    have habs := abs_le.mp hle
    refine haxis1 (t - ((L + 1 : ℕ) : ℤ)) ?_ ?_
    · push_cast; omega
    · push_cast; omega
  obtain ⟨B₂, hreach2, hB₂_T, _⟩ := hL ⟨0, hd⟩ T B₁ hB₁_avail
  have hB₁_T : m' ≤ B₁ T := by
    refine haxis1 (-((L + 1 : ℕ) : ℤ)) ?_ ?_
    · push_cast; omega
    · push_cast; omega
  have hB₂_ge : projectedCheckers m k d ≤ B₂ T := by
    have hsucc : projectedCheckers m k d =
        m' + 2 * ⌊(m' : ℝ) / (knacciConstant k - 1)⌋₊ := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [hd_eq, projectedCheckers_succ]
    omega
  let ε : ℕ → ℝ := fun i => projStepEps m k (d - 1 - i)
  refine ⟨B₂, T, ε, fun i _ => projStepEps_mem_Ioo hm hk, hreach1.trans hreach2, ?_⟩
  have hconst_eq : projErrorConst k (d - 1) ε = projErrorSum k d ε := by
    dsimp only [projErrorConst]
    rw [Nat.sub_add_cancel hd]
  rw [hconst_eq, ← projectedCheckers_eq_sub_projErrorSum hk d]
  exact_mod_cast hB₂_ge

/-- **Theorem 4.11 (combined)**: In the Conway $(m, k, d)$-game ($d \ge 1, m \ge 1, k \ge 2$),
it is possible to reach a boardstate with at least
$\left(\frac{\phi_k + 1}{\phi_k - 1}\right)^d m - C(d - 1)$ checkers on one square, and no
reachable boardstate can have more than
$\left\lfloor \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^d m \right\rfloor$ checkers on any
single square. -/
theorem single_square_checker_bounds {d m k : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (∃ (B : Board d) (T : Fin d → ℤ) (ε : ℕ → ℝ),
      (∀ i < d, 0 < ε i ∧ ε i < 2) ∧
      Reachable k (initialBoard m d) B ∧
      ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ d * (m : ℝ) -
        projErrorConst k (d - 1) ε ≤ (B T : ℝ)) ∧
    (∀ (B : Board d), Reachable k (initialBoard m d) B → ∀ T : Fin d → ℤ,
      B T ≤ ⌊((knacciConstant k + 1) / (knacciConstant k - 1)) ^ d * (m : ℝ)⌋₊) :=
  ⟨exists_reachable_single_square_lower hd hm hk,
    fun _ hreach T => checker_count_le_floor_pow hm hk hd hreach T⟩

end Papers.arxiv_2408_08856
