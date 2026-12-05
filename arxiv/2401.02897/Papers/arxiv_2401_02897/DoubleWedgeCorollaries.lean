module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRotation
public import Papers.arxiv_2401_02897.DoubleWedgeRed
public import Papers.arxiv_2401_02897.DoubleWedgeBlue
public import Papers.arxiv_2401_02897.SingleLine
public import Papers.arxiv_2401_02897.WedgeRedSideways
public import Papers.arxiv_2401_02897.WedgeRed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Double Wedges, α-Double Wedges, Table 1 Corollaries, and Non-Vacuity Witnesses

Formalizes the remaining corollaries summarized in Table 1 (`main.tex:215-253`), Section 1
(`main.tex:297-303`), Section 4 (`main.tex:502-505`), Section 6 (`main.tex:759-800`), and Section 7
(`main.tex:870-872`) of Glazenburg–van der Horst–Peters–Speckmann–Staals (*"Robust Bichromatic
Classification using Two Lines"*, `arXiv:2401.02897`):

- `thm_single_outliers_line_blue`: `O(n log n)` halfplane minimizing blue outliers `k_B`
  (`k_R = 0`).
- `thm_single_wedge_red_outliers`: combined `O(n log n)` single wedge (all four directions)
  minimizing red outliers `k_R` (`k_B = 0`).
- `thm_double_wedge_red_outliers`, `thm_double_wedge_blue_outliers`: `O(n² log n)` general double
  wedges (bowtie or hourglass) minimizing `k_R` (`k_B = 0`) or `k_B` (`k_R = 0`).
- `thm_alpha_double_wedge_red_outliers`, `thm_alpha_double_wedge_blue_outliers`: `O(n² / α)`
  α-double wedges via general-position-safe planar rotations.
- `generalPosition_witness`, `classifiers_nonvacuity_witness`: concrete 5-point general-position
  witnesses inhabiting all classifier families.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Linear-Time Outlier Counters -/

/-- Counts points of `P` strictly in `interior W` in `|P|` ticks. -/
noncomputable def countRedOutliersM (P : List (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : TimeM ℕ ℕ :=
  match P with
  | [] => pure 0
  | p :: rest => do
    tick1
    let c ← countRedOutliersM rest W
    pure (if decProp (p ∈ interior W) then c + 1 else c)

/-- Counts points of `P` outside a closed region `W` (`blueOutliers`) in `|P|` ticks. -/
noncomputable def countBlueOutliersClosedM (P : List (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : TimeM ℕ ℕ :=
  match P with
  | [] => pure 0
  | p :: rest => do
    tick1
    let c ← countBlueOutliersClosedM rest W
    pure (if decProp (p ∉ W) then c + 1 else c)

private lemma countRedOutliersM_spec (P : List (ℝ × ℝ)) (hPnd : P.Nodup) (W : Set (ℝ × ℝ)) :
    (countRedOutliersM P W).ret = kR P.toFinset W ∧ (countRedOutliersM P W).time = P.length := by
  induction P with
  | nil => simp [countRedOutliersM, kR_empty]
  | cons p rest ih =>
    rw [List.nodup_cons] at hPnd
    obtain ⟨hret, ht⟩ := ih hPnd.2
    unfold countRedOutliersM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, TimeM.ret_pure,
      TimeM.time_pure, add_zero, hret, ht, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [kR_eq_card, kR_eq_card, List.toFinset_cons]
    have hnotin : p ∉ redOutliers rest.toFinset W := by
      intro hm; exact hPnd.1 (List.mem_toFinset.mp (mem_redOutliers.mp hm).1)
    by_cases hp : p ∈ interior W
    · simp only [(decProp_eq_true _).mpr hp, ↓reduceIte]
      have hins : redOutliers (insert p rest.toFinset) W =
          insert p (redOutliers rest.toFinset W) := by
        ext x; simp only [mem_redOutliers, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hx⟩
        · rintro (rfl | ⟨hr, hx⟩)
          · exact ⟨Or.inl rfl, hp⟩
          · exact ⟨Or.inr hr, hx⟩
      rw [hins, Finset.card_insert_of_notMem hnotin]
    · simp only [(decProp_eq_false _).mpr hp, Bool.false_eq_true, ↓reduceIte]
      have heq : redOutliers (insert p rest.toFinset) W = redOutliers rest.toFinset W := by
        ext x; simp only [mem_redOutliers, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hx⟩
          · exact absurd hx hp
          · exact ⟨hr, hx⟩
        · rintro ⟨hr, hx⟩; exact ⟨Or.inr hr, hx⟩
      rw [heq]

private lemma countBlueOutliersClosedM_spec (P : List (ℝ × ℝ)) (hPnd : P.Nodup)
    {W : Set (ℝ × ℝ)} (hW : IsClosed W) :
    (countBlueOutliersClosedM P W).ret = kB P.toFinset W ∧
    (countBlueOutliersClosedM P W).time = P.length := by
  induction P with
  | nil => simp [countBlueOutliersClosedM, kB_empty]
  | cons p rest ih =>
    rw [List.nodup_cons] at hPnd
    obtain ⟨hret, ht⟩ := ih hPnd.2
    unfold countBlueOutliersClosedM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, TimeM.ret_pure,
      TimeM.time_pure, add_zero, hret, ht, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [kB_eq_card, kB_eq_card, List.toFinset_cons]
    have hnotin : p ∉ blueOutliers rest.toFinset W := by
      intro hm; exact hPnd.1 (List.mem_toFinset.mp (mem_blueOutliers.mp hm).1)
    by_cases hp : p ∉ W
    · simp only [(decProp_eq_true _).mpr hp, ↓reduceIte]
      have hins : blueOutliers (insert p rest.toFinset) W =
          insert p (blueOutliers rest.toFinset W) := by
        ext x; simp only [mem_blueOutliers_of_isClosed hW, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hx⟩
        · rintro (rfl | ⟨hr, hx⟩)
          · exact ⟨Or.inl rfl, hp⟩
          · exact ⟨Or.inr hr, hx⟩
      rw [hins, Finset.card_insert_of_notMem hnotin]
    · simp only [(decProp_eq_false _).mpr hp, Bool.false_eq_true, ↓reduceIte]
      have heq : blueOutliers (insert p rest.toFinset) W = blueOutliers rest.toFinset W := by
        ext x; simp only [mem_blueOutliers_of_isClosed hW, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hx⟩
          · exact absurd hx hp
          · exact ⟨hr, hx⟩
        · rintro ⟨hr, hx⟩; exact ⟨Or.inr hr, hx⟩
      rw [heq]

/-! ### Section 2: Halfplane Blue Outliers & Combined Single Wedge Red Outliers -/

/-- **Table 1 / Section 4 Halfplane Blue-Outliers Algorithm (`main.tex:223, 502-505`)**: runs
`singleLineRedOutliersM R B` on swapped colors and flips the resulting halfplane. -/
noncomputable def singleLineBlueOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ HalfPlane := do
  let H ← singleLineRedOutliersM R B
  pure H.flip

/-- **Table 1 / Section 4 Halfplane Blue-Outliers Theorem (`main.tex:223, 502-505`)**: constructs
a halfplane containing no red points (`k_R = 0`) and minimizing blue outliers `k_B` in
`O(n log n)` time. -/
theorem thm_single_outliers_line_blue :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → GeneralPosition B.toFinset R.toFinset →
      B.length ≤ n → R.length ≤ n →
      let res := singleLineBlueOutliersM B R
      kR R.toFinset res.ret.region = 0 ∧
      (∀ H' : HalfPlane, kR R.toFinset H'.region = 0 →
        kB B.toFinset res.ret.region ≤ kB B.toFinset H'.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨C, hC⟩ := thm_single_outliers_line
  refine ⟨C, fun n B R hBnd hRnd hgp hBn hRn ↦ ?_⟩
  dsimp only; unfold singleLineBlueOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  have h := hC n R B hRnd hBnd hgp.symm hRn hBn
  dsimp only at h
  refine ⟨?_, ?_, h.2.2⟩
  · rw [kR_halfPlane_eq_kB_flip, HalfPlane.flip_flip]; exact h.1
  · intro H' hH'
    rw [kB_halfPlane_eq_kR_flip, HalfPlane.flip_flip, kB_halfPlane_eq_kR_flip]
    exact h.2.1 H'.flip (by rw [← kR_halfPlane_eq_kB_flip]; exact hH')

/-- **Table 1 / Section 6.1 Combined Single-Wedge Red-Outliers Algorithm** (`main.tex:236,
759-800`): runs `singleSidewaysWedgeRedM` (`East`/`West`) and `singleVerticalWedgeRedM`
(`North`/`South`) and picks the wedge with fewer red outliers. -/
noncomputable def singleWedgeRedOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ SingleWedge := do
  let W₁ ← singleSidewaysWedgeRedM B R
  let W₂ ← singleVerticalWedgeRedM B R
  let c₁ ← countRedOutliersM R W₁.region
  let c₂ ← countRedOutliersM R W₂.region
  pure (if c₁ ≤ c₂ then W₁ else W₂)

/-- **Table 1 / Section 6.1 Combined Single-Wedge Red-Outliers Theorem (`main.tex:236, 759-800`)**:
constructs an optimal single wedge `W_B` (across all four directions `North`, `East`, `South`,
`West`) containing all blue points (`k_B = 0`) and minimizing red outliers `k_R` in `O(n log n)`
time. -/
theorem thm_single_wedge_red_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleWedgeRedOutliersM B R
      kB B.toFinset res.ret.region = 0 ∧
      (∀ W : SingleWedge, kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cs, hCs⟩ := thm_single_sideways_wedge
  obtain ⟨Cv, hCv⟩ := thm_single_vertical_wedge
  refine ⟨Cs + Cv + 2, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  dsimp only; unfold singleWedgeRedOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  have h1 := hCs n B R hBnd hRnd hBn hRn hgp
  have h2 := hCv n B R hBnd hRnd hBn hRn hgp
  dsimp only at h1 h2
  set W₁ := (singleSidewaysWedgeRedM B R).ret
  set W₂ := (singleVerticalWedgeRedM B R).ret
  obtain ⟨hc1_r, hc1_t⟩ := countRedOutliersM_spec R hRnd W₁.region
  obtain ⟨hc2_r, hc2_t⟩ := countRedOutliersM_spec R hRnd W₂.region
  rw [hc1_r, hc2_r, hc1_t, hc2_t]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact h1.2.1
    · exact h2.2.1
  · intro W hWkB
    cases hdir : W.dir
    · have hle := h2.2.2.1 W (Or.inl hdir) hWkB
      split_ifs <;> omega
    · have hle := h1.2.2.1 W (Or.inl hdir) hWkB
      split_ifs <;> omega
    · have hle := h2.2.2.1 W (Or.inr hdir) hWkB
      split_ifs <;> omega
    · have hle := h1.2.2.1 W (Or.inr hdir) hWkB
      split_ifs <;> omega
  · have hlog : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    have hR : R.length + R.length ≤ 2 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) :=
      le_trans (by omega : R.length + R.length ≤ 2 * (n + 1)) (Nat.le_mul_of_pos_right _ hlog)
    have hexp : (Cs + Cv + 2) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) =
        Cs * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
        Cv * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
        2 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by ring
    omega

/-! ### Section 3: General Double Wedges (`O(n² log n)`) -/

/-- **General Double Wedge Red-Outliers Algorithm (`main.tex:241-243, 870-872`)**: computes an
optimal double wedge (bowtie or hourglass) containing all blue points (`k_B = 0`) and minimizing
red outliers `k_R` in `O(n² log n)` time by combining `bowtieRedOutliersM B R` with color-swapped
`bowtieBlueOutliersM R B`. -/
noncomputable def doubleWedgeRedOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ DoubleWedge := do
  let W₁ ← bowtieRedOutliersM B R
  let W₂b ← bowtieBlueOutliersM R B
  let W₂ := W₂b.flip
  let c₁ ← countRedOutliersM R W₁.region
  let c₂ ← countRedOutliersM R W₂.region
  pure (if c₁ ≤ c₂ then W₁ else W₂)

/-- **General Double Wedge Red-Outliers Theorem (`main.tex:241-243, 870-872`)**: constructs a
double wedge `W_B` containing all points of `B` (`k_B = 0`) and minimizing red outliers `k_R`
over all double wedges (both bowtie and hourglass) in `O(n² log n)` time. -/
theorem thm_double_wedge_red_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := doubleWedgeRedOutliersM B R
      kB B.toFinset res.ret.region = 0 ∧
      (∀ W : DoubleWedge, kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cr, hCr⟩ := thm_bowtie_red_outliers
  obtain ⟨Cb, hCb⟩ := thm_bowtie_blue_outliers
  refine ⟨Cr + Cb + 2, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  dsimp only; unfold doubleWedgeRedOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  have h1 := hCr n B R hBnd hRnd hBn hRn hgp
  have h2 := hCb n R B hRnd hBnd hRn hBn hgp.symm
  dsimp only at h1 h2
  set W₁ := (bowtieRedOutliersM B R).ret
  set W₂ := (bowtieBlueOutliersM R B).ret.flip
  obtain ⟨hc1_r, hc1_t⟩ := countRedOutliersM_spec R hRnd W₁.region
  obtain ⟨hc2_r, hc2_t⟩ := countRedOutliersM_spec R hRnd W₂.region
  rw [hc1_r, hc2_r, hc1_t, hc2_t]
  have hW₂_kB : kB B.toFinset W₂.region = 0 := by
    rw [kB_doubleWedge_eq_kR_flip, DoubleWedge.flip_flip]; exact h2.2.1
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact h1.2.1
    · exact hW₂_kB
  · intro W hWkB
    cases hWk : W.kind with
    | bowtie =>
      have hle := h1.2.2.1 W hWk hWkB
      split_ifs <;> omega
    | hourglass =>
      have hWf_k : W.flip.kind = .bowtie := DoubleWedge.flip_kind_of_hourglass hWk
      have hWf_kR : kR B.toFinset W.flip.region = 0 := by
        rw [← kB_doubleWedge_eq_kR_flip]; exact hWkB
      have hle := h2.2.2.1 W.flip hWf_k hWf_kR
      rw [kB_doubleWedge_eq_kR_flip, ← kR_doubleWedge_eq_kB_flip] at hle
      change kR R.toFinset W₂.region ≤ kR R.toFinset W.region at hle
      split_ifs <;> omega
  · have hlog : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    have h1' : (bowtieRedOutliersM B R).time ≤
        Cr * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) :=
      le_trans h1.2.2.2 (Nat.le_mul_of_pos_right _ hlog)
    have hR' : R.length + R.length ≤ 2 * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
      have hn2 : R.length + R.length ≤ 2 * (n + 1) ^ 2 := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      exact le_trans hn2 (Nat.le_mul_of_pos_right _ hlog)
    have hexp : (Cr + Cb + 2) * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) =
        Cr * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) +
        Cb * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) +
        2 * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by ring
    omega

/-- **General Double Wedge Blue-Outliers Algorithm (`main.tex:241-243, 870-872`)**: computes an
optimal double wedge (bowtie or hourglass) containing no red points (`k_R = 0`) and minimizing
blue outliers `k_B` in `O(n² log n)` time by combining `bowtieBlueOutliersM B R` with color-swapped
`bowtieRedOutliersM R B`. -/
noncomputable def doubleWedgeBlueOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ DoubleWedge := do
  let W₁ ← bowtieBlueOutliersM B R
  let W₂b ← bowtieRedOutliersM R B
  let W₂ := W₂b.flip
  let c₁ ← countBlueOutliersClosedM B W₁.region
  let c₂ ← countBlueOutliersClosedM B W₂.region
  pure (if c₁ ≤ c₂ then W₁ else W₂)

/-- **General Double Wedge Blue-Outliers Theorem (`main.tex:241-243, 870-872`)**: constructs a
double wedge `W_B` containing no red points (`k_R = 0`) and minimizing blue outliers `k_B` over
all double wedges (both bowtie and hourglass) in `O(n² log n)` time. -/
theorem thm_double_wedge_blue_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := doubleWedgeBlueOutliersM B R
      kR R.toFinset res.ret.region = 0 ∧
      (∀ W : DoubleWedge, kR R.toFinset W.region = 0 →
        kB B.toFinset res.ret.region ≤ kB B.toFinset W.region) ∧
      res.time ≤ C * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cr, hCr⟩ := thm_bowtie_red_outliers
  obtain ⟨Cb, hCb⟩ := thm_bowtie_blue_outliers
  refine ⟨Cr + Cb + 2, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  dsimp only; unfold doubleWedgeBlueOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  have h1 := hCb n B R hBnd hRnd hBn hRn hgp
  have h2 := hCr n R B hRnd hBnd hRn hBn hgp.symm
  dsimp only at h1 h2
  set W₁ := (bowtieBlueOutliersM B R).ret
  set W₂ := (bowtieRedOutliersM R B).ret.flip
  obtain ⟨hc1_r, hc1_t⟩ := countBlueOutliersClosedM_spec B hBnd W₁.isClosed_region
  obtain ⟨hc2_r, hc2_t⟩ := countBlueOutliersClosedM_spec B hBnd W₂.isClosed_region
  rw [hc1_r, hc2_r, hc1_t, hc2_t]
  have hW₂_kR : kR R.toFinset W₂.region = 0 := by
    rw [kR_doubleWedge_eq_kB_flip, DoubleWedge.flip_flip]; exact h2.2.1
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact h1.2.1
    · exact hW₂_kR
  · intro W hWkR
    cases hWk : W.kind with
    | bowtie =>
      have hle := h1.2.2.1 W hWk hWkR
      split_ifs <;> omega
    | hourglass =>
      have hWf_k : W.flip.kind = .bowtie := DoubleWedge.flip_kind_of_hourglass hWk
      have hWf_kB : kB R.toFinset W.flip.region = 0 := by
        rw [← kR_doubleWedge_eq_kB_flip]; exact hWkR
      have hle := h2.2.2.1 W.flip hWf_k hWf_kB
      rw [kR_doubleWedge_eq_kB_flip, ← kB_doubleWedge_eq_kR_flip] at hle
      change kB B.toFinset W₂.region ≤ kB B.toFinset W.region at hle
      split_ifs <;> omega
  · have hlog : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    have h2' : (bowtieRedOutliersM R B).time ≤
        Cr * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) :=
      le_trans h2.2.2.2 (Nat.le_mul_of_pos_right _ hlog)
    have hB' : B.length + B.length ≤ 2 * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
      have hn2 : B.length + B.length ≤ 2 * (n + 1) ^ 2 := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      exact le_trans hn2 (Nat.le_mul_of_pos_right _ hlog)
    have hexp : (Cr + Cb + 2) * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) =
        Cb * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) +
        Cr * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) +
        2 * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by ring
    omega

/-! ### Section 4: α-Double Wedges (`O(n² / α)`) -/

/-- Rotates a list of points by `θ` in `|P|` ticks. -/
noncomputable def rotatePointsM (θ : ℝ) (P : List (ℝ × ℝ)) : TimeM ℕ (List (ℝ × ℝ)) :=
  match P with
  | [] => pure []
  | p :: rest => do
    tick1
    let rs ← rotatePointsM θ rest
    pure (rotPt θ p :: rs)

private lemma rotatePointsM_spec (θ : ℝ) (P : List (ℝ × ℝ)) :
    (rotatePointsM θ P).ret = P.map (rotPt θ) ∧ (rotatePointsM θ P).time = P.length := by
  induction P with
  | nil => simp [rotatePointsM]
  | cons p rest ih =>
    unfold rotatePointsM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, TimeM.ret_pure,
      TimeM.time_pure, add_zero, ih.1, ih.2, List.length_cons]
    exact ⟨rfl, by omega⟩

/-- Loops over `rem` rotation indices `j, j + 1, ..., j + rem - 1`, calling `bowtieRedOutliersM`
on each rotated copy and unrotating the resulting bowtie back to the original frame. -/
noncomputable def loopRotBowtieRedM (B R : List (ℝ × ℝ)) (φ δ : ℝ) :
    ℕ → ℕ → (DoubleWedge × ℕ) → TimeM ℕ (DoubleWedge × ℕ)
  | 0, _, best => pure best
  | rem + 1, j, best => do
    let θ := φ + (j : ℝ) * δ
    let Brot ← rotatePointsM θ B
    let Rrot ← rotatePointsM θ R
    let Wrot ← bowtieRedOutliersM Brot Rrot
    let W := Wrot.rotate (-θ)
    let c ← countRedOutliersM R W.region
    let best' := if c < best.2 then (W, c) else best
    loopRotBowtieRedM B R φ δ rem (j + 1) best'

private lemma loopRotBowtieRedM_spec (B R : List (ℝ × ℝ)) (hRnd : R.Nodup) (φ δ : ℝ)
    (rem j0 : ℕ) (best0 : DoubleWedge × ℕ)
    (hbest0 : best0.2 = kR R.toFinset best0.1.region) :
    let res := loopRotBowtieRedM B R φ δ rem j0 best0
    res.ret.2 = kR R.toFinset res.ret.1.region ∧
    (res.ret.1 = best0.1 ∨
      ∃ k < rem,
        let θ := φ + ((j0 + k : ℕ) : ℝ) * δ
        res.ret.1 = (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).ret.rotate (-θ)) ∧
    res.ret.2 ≤ best0.2 ∧
    (∀ k < rem,
      let θ := φ + ((j0 + k : ℕ) : ℝ) * δ
      res.ret.2 ≤ kR R.toFinset
        ((bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).ret.rotate (-θ)).region) ∧
    res.time = ((List.range rem).map (fun k ↦
      let θ := φ + ((j0 + k : ℕ) : ℝ) * δ
      B.length + R.length +
        (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time + R.length)).sum := by
  induction rem generalizing j0 best0 with
  | zero => simp [loopRotBowtieRedM, hbest0]
  | succ rem ih =>
    dsimp only; unfold loopRotBowtieRedM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have hrotB := rotatePointsM_spec (φ + (j0 : ℝ) * δ) B
    have hrotR := rotatePointsM_spec (φ + (j0 : ℝ) * δ) R
    rw [hrotB.1, hrotR.1, hrotB.2, hrotR.2]
    set θ₀ := φ + (j0 : ℝ) * δ
    set W₀ := (bowtieRedOutliersM (B.map (rotPt θ₀)) (R.map (rotPt θ₀))).ret.rotate (-θ₀)
    obtain ⟨hc_r, hc_t⟩ := countRedOutliersM_spec R hRnd W₀.region
    rw [hc_r, hc_t]
    set best' := if kR R.toFinset W₀.region < best0.2 then (W₀, kR R.toFinset W₀.region) else best0
    have hbest'_eq : best'.2 = kR R.toFinset best'.1.region := by
      dsimp only [best']; split_ifs <;> [rfl; exact hbest0]
    have hbest'_le : best'.2 ≤ best0.2 ∧ best'.2 ≤ kR R.toFinset W₀.region := by
      dsimp only [best']; split_ifs <;> omega
    obtain ⟨hr_eq, hr_src, hr_le, hr_all, hr_t⟩ := ih (j0 + 1) best' hbest'_eq
    refine ⟨hr_eq, ?_, le_trans hr_le hbest'_le.1, fun k hk ↦ ?_, ?_⟩
    · rcases hr_src with hEq | ⟨k, hk, hEq⟩
      · rw [hEq]; dsimp only [best']; split_ifs
        · exact Or.inr ⟨0, by omega, by simp [W₀, θ₀]⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨k + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hEq⟩
    · cases k with
      | zero => simpa [W₀, θ₀] using le_trans hr_le hbest'_le.2
      | succ k' =>
        have hk' := hr_all k' (by omega)
        have hidx : j0 + (k' + 1) = j0 + 1 + k' := by omega
        rwa [hidx]
    · have hrange : List.range (rem + 1) = 0 :: (List.range rem).map (· + 1) :=
        List.range_succ_eq_map
      rw [hrange, List.map_cons, List.sum_cons, List.map_map, hr_t]
      simp only [Nat.add_zero, Function.comp_def]
      have hcongr : ((List.range rem).map (fun x ↦
          let θ := φ + ((j0 + (x + 1) : ℕ) : ℝ) * δ
          B.length + R.length +
            (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time + R.length)).sum =
          ((List.range rem).map (fun x ↦
          let θ := φ + ((j0 + 1 + x : ℕ) : ℝ) * δ
          B.length + R.length +
            (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time + R.length)).sum := by
        congr 1; apply List.map_congr_left; intro x _
        have : j0 + (x + 1) = j0 + 1 + x := by omega
        rw [this]
      rw [hcongr]; dsimp only [θ₀]; omega

/-- **α-Double Wedge Red-Outliers Algorithm (`main.tex:245-246, 297-303`)**: runs `M = ⌊1 / α⌋ + 1`
rotations with general-position-safe offset `φ`, calling `bowtieRedOutliersM` on each rotated
copy and returning the unrotated double wedge with minimum `k_R` (`k_B = 0`), in `O(n² / α)` time.
-/
noncomputable def alphaDoubleWedgeRedOutliersM (α : ℝ) (B R : List (ℝ × ℝ)) :
    TimeM ℕ DoubleWedge := do
  let M := Nat.floor (1 / α) + 1
  let δ := Real.pi / (M : ℝ)
  let φ ← safeRotationOffsetM δ (B ++ R)
  let B0 ← rotatePointsM φ B
  let R0 ← rotatePointsM φ R
  let W0rot ← bowtieRedOutliersM B0 R0
  let W0 := W0rot.rotate (-φ)
  let c0 ← countRedOutliersM R W0.region
  let best ← loopRotBowtieRedM B R φ δ (M - 1) 1 (W0, c0)
  pure best.1

/-- **α-Double Wedge Red-Outliers Theorem (`main.tex:245-246, 297-303`)**: for any `0 < α ≤ 1`,
`alphaDoubleWedgeRedOutliersM α B R` constructs in `O(n² / α)` time a double wedge containing all
blue points (`k_B = 0`) whose red outlier count `k_R` is at most that of every double wedge `W`
with `k_B = 0` and exterior/complement opening angle `α * π ≤ W.flip.interiorAngle` (in particular,
every `W` whose acute angle `min W.interiorAngle W.flip.interiorAngle ≥ α * π`). -/
theorem thm_alpha_double_wedge_red_outliers :
    ∃ C : ℕ, ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
        B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
        GeneralPosition B.toFinset R.toFinset →
        let res := alphaDoubleWedgeRedOutliersM α B R
        kB B.toFinset res.ret.region = 0 ∧
        (∀ W : DoubleWedge, kB B.toFinset W.region = 0 →
          α * Real.pi ≤ W.flip.interiorAngle →
          kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
        (res.time : ℝ) ≤ (C : ℝ) * ((n + 1 : ℝ) ^ 2 / α) := by
  obtain ⟨Cr, hCr⟩ := thm_bowtie_red_outliers
  refine ⟨2 * Cr + 30, fun α hα0 hα1 n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  dsimp only; unfold alphaDoubleWedgeRedOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  set M := Nat.floor (1 / α) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_gt : 1 / α < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (1 / α)
  set δ := Real.pi / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hM_real
  have hδ_lt : δ < α * Real.pi := by
    dsimp only [δ]
    rw [div_lt_iff₀ hM_real]
    have h1 : 1 < α * (M : ℝ) := by
      have := (div_lt_iff₀ hα0).mp hM_gt; linarith
    nlinarith [Real.pi_pos]
  obtain ⟨hφ0, hφ_lt, hφ_av, hφ_t⟩ := safeRotationOffsetM_spec hδ_pos (B ++ R)
  set φ := (safeRotationOffsetM δ (B ++ R)).ret
  have hrot_gp : ∀ j : ℕ,
      GeneralPosition (B.map (rotPt (φ + (j : ℝ) * δ))).toFinset
        (R.map (rotPt (φ + (j : ℝ) * δ))).toFinset :=
    fun j ↦ generalPosition_rotPt_of_safe hgp hM_pos hφ0 hφ_lt hφ_av j
  have hrotB0 := rotatePointsM_spec φ B
  have hrotR0 := rotatePointsM_spec φ R
  rw [hrotB0.1, hrotR0.1, hrotB0.2, hrotR0.2]
  set W0 := (bowtieRedOutliersM (B.map (rotPt φ)) (R.map (rotPt φ))).ret.rotate (-φ)
  obtain ⟨hc0_r, hc0_t⟩ := countRedOutliersM_spec R hRnd W0.region
  rw [hc0_r, hc0_t]
  obtain ⟨hl_eq, hl_src, hl_le0, hl_all, hl_t⟩ :=
    loopRotBowtieRedM_spec B R hRnd φ δ (M - 1) 1 (W0, kR R.toFinset W0.region) rfl
  have hstep_ok : ∀ j : ℕ,
      let θ := φ + (j : ℝ) * δ
      let Wrot := (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).ret
      kB B.toFinset (Wrot.rotate (-θ)).region = 0 ∧
      (∀ W : DoubleWedge, (W.rotate θ).kind = .bowtie → kB B.toFinset W.region = 0 →
        kR R.toFinset (Wrot.rotate (-θ)).region ≤ kR R.toFinset W.region) ∧
      (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time ≤ Cr * (n + 1) ^ 2 := by
    intro j
    set θ := φ + (j : ℝ) * δ
    have hndB : (B.map (rotPt θ)).Nodup := hBnd.map (rotPt_injective θ)
    have hndR : (R.map (rotPt θ)).Nodup := hRnd.map (rotPt_injective θ)
    have hj := hCr n (B.map (rotPt θ)) (R.map (rotPt θ)) hndB hndR
      (by simp [hBn]) (by simp [hRn]) (hrot_gp j)
    dsimp only at hj
    set Wrot := (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).ret
    have himB : (B.map (rotPt θ)).toFinset = B.toFinset.image (rotPt θ) := by ext x; simp
    have himR : (R.map (rotPt θ)).toFinset = R.toFinset.image (rotPt θ) := by ext x; simp
    have hkB_eq : kB B.toFinset (Wrot.rotate (-θ)).region =
        kB (B.map (rotPt θ)).toFinset Wrot.region := by
      rw [himB]
      have h1 := kB_rotate (-θ) (B.toFinset.image (rotPt θ)) Wrot
      have him : (B.toFinset.image (rotPt θ)).image (rotPt (-θ)) = B.toFinset := by
        ext p; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa using hq,
          fun hp ↦ ⟨rotPt θ p, ⟨p, hp, rfl⟩, by simp⟩⟩
      rw [him] at h1; exact h1
    have hkR_eq : kR R.toFinset (Wrot.rotate (-θ)).region =
        kR (R.map (rotPt θ)).toFinset Wrot.region := by
      rw [himR]
      have h1 := kR_rotate (-θ) (R.toFinset.image (rotPt θ)) Wrot
      have him : (R.toFinset.image (rotPt θ)).image (rotPt (-θ)) = R.toFinset := by
        ext p; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa using hq,
          fun hp ↦ ⟨rotPt θ p, ⟨p, hp, rfl⟩, by simp⟩⟩
      rw [him] at h1; exact h1
    refine ⟨by rw [hkB_eq]; exact hj.2.1, fun W hWk hWkB ↦ ?_, hj.2.2.2⟩
    rw [hkR_eq, himR]
    have hWkB' : kB (B.map (rotPt θ)).toFinset (W.rotate θ).region = 0 := by
      rw [himB, kB_rotate]; exact hWkB
    have hle := hj.2.2.1 (W.rotate θ) hWk hWkB'
    rwa [himR, kR_rotate] at hle
  refine ⟨?_, ?_, ?_⟩
  · rcases hl_src with hEq | ⟨k, _, hEq⟩
    · rw [hEq]
      simpa [W0] using (hstep_ok 0).1
    · rw [hEq]; exact (hstep_ok (1 + k)).1
  · intro W hWkB hαW
    obtain ⟨a, b, hba, hint⟩ := exists_bowtie_angle_interval W
    set z : ℤ := ⌊(a - φ) / δ⌋ + 1
    have hza : a < φ + (z : ℝ) * δ := by
      have h1 : (a - φ) / δ < (z : ℝ) := by
        dsimp only [z]; push_cast; exact Int.lt_floor_add_one ((a - φ) / δ)
      have h2 : a - φ < (z : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have hzb : φ + (z : ℝ) * δ < b := by
      have h1 : (⌊(a - φ) / δ⌋ : ℝ) ≤ (a - φ) / δ := Int.floor_le _
      have h2 : (⌊(a - φ) / δ⌋ : ℝ) * δ ≤ a - φ := (le_div_iff₀ hδ_pos).mp h1
      have h3 : (z : ℝ) * δ = (⌊(a - φ) / δ⌋ : ℝ) * δ + δ := by dsimp only [z]; push_cast; ring
      linarith
    set j : ℕ := (z % (M : ℤ)).toNat
    set q : ℤ := z / (M : ℤ)
    have hM_ne0 : (M : ℤ) ≠ 0 := by omega
    have hmod_nn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z hM_ne0
    have hmod_lt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hj_lt : j < M := by omega
    have hz_eq : (z : ℝ) = (j : ℝ) + (q : ℝ) * (M : ℝ) := by
      have hdiv : (M : ℤ) * q + z % (M : ℤ) = z := Int.mul_ediv_add_emod z (M : ℤ)
      have hj_cast : (j : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hcast : ((j : ℤ) + q * (M : ℤ) : ℤ) = z := by linarith
      exact_mod_cast hcast.symm
    have hθ_eq : φ + (j : ℝ) * δ + (q : ℝ) * Real.pi = φ + (z : ℝ) * δ := by
      have hpi : (M : ℝ) * δ = Real.pi := by dsimp only [δ]; field_simp [ne_of_gt hM_real]
      calc φ + (j : ℝ) * δ + (q : ℝ) * Real.pi
          = φ + (j : ℝ) * δ + (q : ℝ) * ((M : ℝ) * δ) := by rw [hpi]
        _ = φ + ((j : ℝ) + (q : ℝ) * (M : ℝ)) * δ := by ring
        _ = φ + (z : ℝ) * δ := by rw [← hz_eq]
    have hbow : (W.rotate (φ + (j : ℝ) * δ)).kind = .bowtie :=
      hint (φ + (j : ℝ) * δ) q (by linarith) (by linarith)
    have hle_j := (hstep_ok j).2.1 W hbow hWkB
    rw [← hl_eq]
    by_cases hj0 : j = 0
    · have hle_j0 : kR R.toFinset W0.region ≤ kR R.toFinset W.region := by
        simpa [W0, hj0] using hle_j
      exact le_trans hl_le0 hle_j0
    · have hle_l := hl_all (j - 1) (by omega)
      have hidx : 1 + (j - 1) = j := by omega
      rw [hidx] at hle_l
      exact le_trans hle_l hle_j
  · -- Time bound: `O(n²) + M * O(n²) ≤ (2 * Cr + 30) * (n + 1)² / α`.
    have hsum_le : ((List.range (M - 1)).map (fun k ↦
        let θ := φ + ((1 + k : ℕ) : ℝ) * δ
        B.length + R.length +
          (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time + R.length)).sum ≤
        (M - 1) * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) := by
      have hle_m : ∀ (l : List ℕ) (f : ℕ → ℕ) (c : ℕ), (∀ x ∈ l, f x ≤ c) →
          (l.map f).sum ≤ l.length * c := by
        intro l f c hf; induction l with
        | nil => simp
        | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hf a (by simp)
          have h2 := iht (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
          rw [Nat.succ_mul]; omega
      have h1 := hle_m (List.range (M - 1))
        (fun k ↦
          let θ := φ + ((1 + k : ℕ) : ℝ) * δ
          B.length + R.length +
            (bowtieRedOutliersM (B.map (rotPt θ)) (R.map (rotPt θ))).time + R.length)
        (Cr * (n + 1) ^ 2 + 3 * (n + 1))
        (fun k _ ↦ by
          dsimp only
          have ht := (hstep_ok (1 + k)).2.2; omega)
      rwa [List.length_range] at h1
    have h0_t : (bowtieRedOutliersM (B.map (rotPt φ)) (R.map (rotPt φ))).time ≤ Cr * (n + 1) ^ 2 :=
      by simpa using (hstep_ok 0).2.2
    have hBR_len : (B ++ R).length * ((B ++ R).length + 1) ≤ 6 * (n + 1) ^ 2 := by
      have h1 : (B ++ R).length ≤ 2 * n := by simp; omega
      have h2 : (B ++ R).length * ((B ++ R).length + 1) ≤ (2 * n) * (2 * n + 1) :=
        Nat.mul_le_mul h1 (by omega)
      have h3 : (2 * n) * (2 * n + 1) = 4 * n ^ 2 + 2 * n := by ring
      have h4 : 6 * (n + 1) ^ 2 = 6 * n ^ 2 + 12 * n + 6 := by ring
      omega
    have hnat_bound : (safeRotationOffsetM δ (B ++ R)).time +
        (B.length + (R.length + ((bowtieRedOutliersM (B.map (rotPt φ)) (R.map (rotPt φ))).time +
          (R.length + (loopRotBowtieRedM B R φ δ (M - 1) 1 (W0, kR R.toFinset W0.region)).time)))) ≤
        M * ((Cr + 15) * (n + 1) ^ 2) := by
      rw [hφ_t, hl_t]
      have hlin : 3 * (n + 1) ≤ 3 * (n + 1) ^ 2 := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have hM_mul : (M - 1) * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) +
          (Cr * (n + 1) ^ 2 + 3 * (n + 1)) = M * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) := by
        have hM1 : M - 1 + 1 = M := by omega
        calc _ = (M - 1 + 1) * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) := by ring
          _ = M * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) := by rw [hM1]
      have h6_le : 6 * (n + 1) ^ 2 ≤ M * (6 * (n + 1) ^ 2) :=
        Nat.le_mul_of_pos_left _ hM_pos
      have h15 : Cr * (n + 1) ^ 2 + 3 * (n + 1) + 6 * (n + 1) ^ 2 ≤ (Cr + 15) * (n + 1) ^ 2 := by
        have : (Cr + 15) * (n + 1) ^ 2 = Cr * (n + 1) ^ 2 + 15 * (n + 1) ^ 2 := by ring
        omega
      have hstep : M * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) + M * (6 * (n + 1) ^ 2) ≤
          M * ((Cr + 15) * (n + 1) ^ 2) := by
        have : M * (Cr * (n + 1) ^ 2 + 3 * (n + 1)) + M * (6 * (n + 1) ^ 2) =
            M * (Cr * (n + 1) ^ 2 + 3 * (n + 1) + 6 * (n + 1) ^ 2) := by ring
        rw [this]
        exact Nat.mul_le_mul_left M h15
      omega
    have hM_le : (M : ℝ) ≤ 2 / α := by
      have hfl : (Nat.floor (1 / α) : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have h2 : (1 / α : ℝ) + 1 / α = 2 / α := by ring
      dsimp only [M]; push_cast; linarith
    have hcast : (((safeRotationOffsetM δ (B ++ R)).time +
        (B.length + (R.length + ((bowtieRedOutliersM (B.map (rotPt φ)) (R.map (rotPt φ))).time +
          (R.length +
            (loopRotBowtieRedM B R φ δ (M - 1) 1 (W0, kR R.toFinset W0.region)).time)))) : ℕ) :
        ℝ) ≤ (M : ℝ) * (((Cr + 15 : ℕ) : ℝ) * (n + 1 : ℝ) ^ 2) := by
      exact_mod_cast hnat_bound
    have hstep2 : (M : ℝ) * (((Cr + 15 : ℕ) : ℝ) * (n + 1 : ℝ) ^ 2) ≤
        (2 / α) * (((Cr + 15 : ℕ) : ℝ) * (n + 1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    have hstep3 : (2 / α) * (((Cr + 15 : ℕ) : ℝ) * (n + 1 : ℝ) ^ 2) =
        ((2 * Cr + 30 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ 2 / α) := by push_cast; ring
    exact le_trans hcast (le_trans hstep2 hstep3.le)

/-- **α-Double Wedge Blue-Outliers Algorithm**: swaps colors and calls
`alphaDoubleWedgeRedOutliersM α R B`, then flips the returned double wedge. Minimizes `k_B`
(with `k_R = 0`) over all double wedges with `α * π ≤ W.interiorAngle` in `O(n² / α)` time. -/
noncomputable def alphaDoubleWedgeBlueOutliersM (α : ℝ) (B R : List (ℝ × ℝ)) :
    TimeM ℕ DoubleWedge := do
  let Wf ← alphaDoubleWedgeRedOutliersM α R B
  pure Wf.flip

/-- **α-Double Wedge Blue-Outliers Theorem**: for any `0 < α ≤ 1`,
`alphaDoubleWedgeBlueOutliersM α B R` constructs in `O(n² / α)` time a double wedge containing no
red points (`k_R = 0`) whose blue outlier count `k_B` is at most that of every double wedge `W`
with `k_R = 0` and interior angle `α * π ≤ W.interiorAngle`. -/
theorem thm_alpha_double_wedge_blue_outliers :
    ∃ C : ℕ, ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
        B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
        GeneralPosition B.toFinset R.toFinset →
        let res := alphaDoubleWedgeBlueOutliersM α B R
        kR R.toFinset res.ret.region = 0 ∧
        (∀ W : DoubleWedge, kR R.toFinset W.region = 0 →
          α * Real.pi ≤ W.interiorAngle →
          kB B.toFinset res.ret.region ≤ kB B.toFinset W.region) ∧
        (res.time : ℝ) ≤ (C : ℝ) * ((n + 1 : ℝ) ^ 2 / α) := by
  obtain ⟨C, hC⟩ := thm_alpha_double_wedge_red_outliers
  refine ⟨C, fun α hα0 hα1 n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  dsimp only; unfold alphaDoubleWedgeBlueOutliersM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  have h := hC α hα0 hα1 n R B hRnd hBnd hRn hBn hgp.symm
  dsimp only at h
  refine ⟨?_, ?_, h.2.2⟩
  · rw [kR_doubleWedge_eq_kB_flip, DoubleWedge.flip_flip]; exact h.1
  · intro W hWkR hαW
    rw [kB_doubleWedge_eq_kR_flip, DoubleWedge.flip_flip, kB_doubleWedge_eq_kR_flip]
    exact h.2.1 W.flip (by rw [← kR_doubleWedge_eq_kB_flip]; exact hWkR)
      (by simpa [DoubleWedge.flip_flip] using hαW)

/-! ### Section 5: Unconditional Non-Vacuity Witnesses -/

/-- Concrete 5-point configuration (`|B| = 3`, `|R| = 2`) satisfying `GeneralPosition`, verifying
non-vacuity of the standing hypotheses across all headline theorems. -/
theorem generalPosition_witness :
    let B : List (ℝ × ℝ) := [(0, 0), (1, 1), (2, 4)]
    let R : List (ℝ × ℝ) := [(3, 2), (4, 5)]
    B.Nodup ∧ R.Nodup ∧ B.length = 3 ∧ R.length = 2 ∧
    GeneralPosition B.toFinset R.toFinset := by
  let B : List (ℝ × ℝ) := [(0, 0), (1, 1), (2, 4)]
  let R : List (ℝ × ℝ) := [(3, 2), (4, 5)]
  have hBnd : B.Nodup := by simp [B]
  have hRnd : R.Nodup := by simp [R]
  refine ⟨hBnd, hRnd, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hpB hpR
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hpB hpR
    rcases hpB with rfl | rfl | rfl <;>
      rcases hpR with h | h <;> (have := congrArg Prod.fst h; norm_num at this)
  · have hsub : ({(0, 0), (1, 1), (2, 4)} : Finset (ℝ × ℝ)) ⊆ B.toFinset ∪ R.toFinset := by
      intro p hp; simp only [B, R, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hp ⊢; tauto
    have hcard : ({(0, 0), (1, 1), (2, 4)} : Finset (ℝ × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  · intro p hp q hq hpq
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hp hq
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl) <;>
      rcases hq with (rfl | rfl | rfl) | (rfl | rfl) <;>
      first | exact absurd rfl hpq | norm_num
  · intro p hp q hq hpq
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hp hq
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl) <;>
      rcases hq with (rfl | rfl | rfl) | (rfl | rfl) <;>
      first | exact absurd rfl hpq | norm_num
  · intro p hp q hq r hr hpq hpr hqr hcol
    rw [collinear_iff_orient2D_eq_zero] at hcol
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hp hq hr
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl) <;>
      rcases hq with (rfl | rfl | rfl) | (rfl | rfl) <;>
      rcases hr with (rfl | rfl | rfl) | (rfl | rfl) <;>
      first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr |
        (simp only [orient2D_eq_det] at hcol; norm_num at hcol)

/-- Concrete non-vacuity witness showing that all classifier families (`HalfPlane`, `Strip`,
`SingleWedge`, bowtie `DoubleWedge`, and `α`-double wedge for `α = 1 / 4`) simultaneously contain
non-degenerate separating regions on `B = {(0,0), (1,1), (2,4)}`, `R = {(3,2), (4,5)}`. -/
theorem classifiers_nonvacuity_witness :
    let B : Finset (ℝ × ℝ) := ({(0, 0), (1, 1), (2, 4)} : Finset (ℝ × ℝ))
    let R : Finset (ℝ × ℝ) := ({(3, 2), (4, 5)} : Finset (ℝ × ℝ))
    (∃ H : HalfPlane, kB B H.region = 0 ∧ kR R H.region = 0) ∧
    (∃ S : Strip, kB B S.region = 0 ∧ kR R S.region = 0) ∧
    (∃ W : SingleWedge, kB B W.region = 0 ∧ kR R W.region = 0) ∧
    (∃ W : DoubleWedge, W.kind = .bowtie ∧ kB B W.region = 0 ∧ kR R W.region = 0 ∧
      (1 / 4 : ℝ) * Real.pi ≤ W.flip.interiorAngle) := by
  let B : Finset (ℝ × ℝ) := ({(0, 0), (1, 1), (2, 4)} : Finset (ℝ × ℝ))
  let R : Finset (ℝ × ℝ) := ({(3, 2), (4, 5)} : Finset (ℝ × ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨.vert (5 / 2), .lower⟩, ?_, ?_⟩
    · rw [kB_eq_zero_iff_of_isClosed (HalfPlane.isClosed_region _)]
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [HalfPlane.region_lower,
        Line.lowerHalf_vert] <;> norm_num
    · rw [kR_eq_zero_iff]
      intro r hr; rw [HalfPlane.interior_region]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [Line.openLowerHalf_vert] <;> norm_num
  · let S : Strip := ⟨.vert (-1), .vert (5 / 2), by simp [Line.belowParallel_vert_vert]; norm_num⟩
    refine ⟨S, ?_, ?_⟩
    · rw [kB_eq_zero_iff_of_isClosed S.isClosed_region]
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;>
        simp [S, Strip.region_eq_inter, Line.upperHalf_vert, Line.lowerHalf_vert] <;> norm_num
    · rw [kR_eq_zero_iff]
      intro r hr; rw [S.interior_region]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [S, Line.openUpperHalf_vert,
        Line.openLowerHalf_vert] <;> norm_num
  · let W : SingleWedge := ⟨.vert (5 / 2), .nonVert 0 (-1), WithBot.bot_lt_coe 0, .west⟩
    refine ⟨W, ?_, ?_⟩
    · rw [kB_eq_zero_iff_of_isClosed W.isClosed_region]
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [SingleWedge.region_of_west rfl]
      rcases hb with rfl | rfl | rfl <;>
        simp [W, westRegion_eq_inter, Line.upperHalf_nonVert,
          Line.lowerHalf_vert] <;> norm_num
    · rw [kR_eq_zero_iff]
      intro r hr; rw [W.interior_region]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [W, Line.openUpperHalf_nonVert,
        Line.openLowerHalf_vert] <;> norm_num
  · let W : DoubleWedge := ⟨.nonVert 0 5, .nonVert 2 (-3),
      WithBot.coe_lt_coe.mpr (by norm_num), .bowtie⟩
    refine ⟨W, rfl, ?_, ?_, ?_⟩
    · rw [kB_eq_zero_iff_of_isClosed W.isClosed_region]
      intro b hb; rw [W.mem_region_iff_signedVal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [W] <;> norm_num
    · rw [kR_eq_zero_iff]
      intro r hr; rw [W.mem_interior_region_iff_signedVal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [W] ; norm_num
    · have hlt : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
      have hfk : W.flip.kind = .hourglass := DoubleWedge.flip_kind_of_bowtie rfl
      rw [DoubleWedge.interiorAngle_of_hourglass hfk]
      simp only [W, DoubleWedge.flip_line1, DoubleWedge.flip_line2, Line.angle_nonVert,
        Real.arctan_zero, sub_zero]
      linarith [Real.pi_pos]

end Papers.arxiv_2401_02897
