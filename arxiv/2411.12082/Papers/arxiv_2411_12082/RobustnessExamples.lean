module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bryan E. Cain,
"Characteristics of Distance Matrices, A Second Look",
arXiv:2411.12082 (v1, 2024-11-18), https://arxiv.org/abs/2411.12082.
Original paper copyright (c) 2024 Bryan E. Cain, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2411_12082.Defs
public import Papers.arxiv_2411_12082.DistanceMatrixLimits
public import Papers.arxiv_2411_12082.NearestNeighborsAndRobustness
public import Papers.arxiv_2411_12082.ConcordanceAndCorrelation
public import Papers.arxiv_2411_12082.WorkedExamples

/-!
# Robustness Examples (`Ex7`), Exercise Example, and Dyadic Collision (`arXiv:2411.12082v1`)

This module formalizes `Ex7` (showing $\mathrm{ROB}^-(N_p, Z) = 1/3$ for all $p \in [1, \infty]$,
and giving a $4 \times 2$ witness with $\mathrm{ROB}^-(N_p, W) = 0$ for all $p \in [1, \infty]$),
the Exercise example on `ex4SubMatrix`, and the collision counterexample for the linear expression
$2j - 2i$ (`main.tex`, lines 259–305).

## Main declarations

* `Papers.«arxiv-2411.12082».ex7Z`, `Papers.«arxiv-2411.12082».ex7_distanceMatrix_finite`,
  `Papers.«arxiv-2411.12082».ex7_robMinus_counterexample`,
  `Papers.«arxiv-2411.12082».ex7_robMinus_top`.
* `Papers.«arxiv-2411.12082».ex7ZeroRobMinusMatrix`,
  `Papers.«arxiv-2411.12082».ex7ZeroRobMinusMatrix_robMinus_eq_zero`.
* `Papers.«arxiv-2411.12082».exercise_robMinus_one`,
  `Papers.«arxiv-2411.12082».exercise_robMinus_top`,
  `Papers.«arxiv-2411.12082».exercise_robMinus_two_counterexample`.
* `Papers.«arxiv-2411.12082».dyadic_linear_collision`.

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`, lines 259–305).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2411_12082

/-! ### Private norm and nearest-neighbor helpers -/

private lemma lpRowNorm_top_vec2' (a b : ℝ) :
    lpRowNorm ⊤ ![a, b] = max |a| |b| := by
  rw [lpRowNorm_top_eq_max' (by decide : 0 < 2)]
  have himg : (Finset.univ.image (fun i : Fin 2 ↦ |(![a, b] : Fin 2 → ℝ) i|)) = {|a|, |b|} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  simp_rw [himg]
  exact Finset.max'_pair |a| |b|

private lemma nearSet_eq_singleton3 {F : RowFunctional} {k : ℕ}
    {X : Matrix (Fin 3) (Fin k) ℝ} {i j₀ : Fin 3} (hij₀ : j₀ ≠ i)
    (huniq : ∀ j : Fin 3, j ≠ i → j ≠ j₀ → distanceMatrix F X i j₀ < distanceMatrix F X i j) :
    nearSet F X i = {j₀} := by
  ext j
  rw [Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, hj⟩ ↦ by_contra fun hne ↦ (huniq j hji hne).not_ge (hj j₀ hij₀), ?_⟩
  rintro rfl
  refine ⟨hij₀, fun m hm ↦ ?_⟩
  by_cases hm0 : m = j
  · rw [hm0]
  · exact (huniq m hm hm0).le

private lemma nearSet_eq_singleton4 {F : RowFunctional} {k : ℕ}
    {X : Matrix (Fin 4) (Fin k) ℝ} {i j₀ : Fin 4} (hij₀ : j₀ ≠ i)
    (huniq : ∀ j : Fin 4, j ≠ i → j ≠ j₀ → distanceMatrix F X i j₀ < distanceMatrix F X i j) :
    nearSet F X i = {j₀} := by
  ext j
  rw [Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, hj⟩ ↦ by_contra fun hne ↦ (huniq j hji hne).not_ge (hj j₀ hij₀), ?_⟩
  rintro rfl
  refine ⟨hij₀, fun m hm ↦ ?_⟩
  by_cases hm0 : m = j
  · rw [hm0]
  · exact (huniq m hm hm0).le

private lemma nearSet_fin3_eq_pair' {F : RowFunctional} {k : ℕ}
    {X : Matrix (Fin 3) (Fin k) ℝ} {i j₁ j₂ : Fin 3}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (h12 : j₁ ≠ j₂)
    (heq : distanceMatrix F X i j₁ = distanceMatrix F X i j₂) :
    nearSet F X i = {j₁, j₂} := by
  have hall : ∀ m : Fin 3, m ≠ i → m = j₁ ∨ m = j₂ := by
    intro m hm
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases m <;> simp_all
  ext j
  rw [Finset.mem_insert, Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, _⟩ ↦ hall j hji, ?_⟩
  rintro (rfl | rfl)
  · refine ⟨hj₁, fun m hm ↦ ?_⟩
    rcases hall m hm with rfl | rfl
    · exact le_rfl
    · exact heq.le
  · refine ⟨hj₂, fun m hm ↦ ?_⟩
    rcases hall m hm with rfl | rfl
    · exact heq.ge
    · exact le_rfl

private lemma nearSet_eq_pair4 {F : RowFunctional} {k : ℕ}
    {X : Matrix (Fin 4) (Fin k) ℝ} {i j₁ j₂ : Fin 4} (j₃ : Fin 4)
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i)
    (hall : ∀ m : Fin 4, m ≠ i → m = j₁ ∨ m = j₂ ∨ m = j₃)
    (heq : distanceMatrix F X i j₁ = distanceMatrix F X i j₂)
    (hlt : distanceMatrix F X i j₁ < distanceMatrix F X i j₃) :
    nearSet F X i = {j₁, j₂} := by
  ext j
  rw [Finset.mem_insert, Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, hj⟩ ↦ ?_, ?_⟩
  · rcases hall j hji with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hj j₁ hj₁) hlt.not_ge
  · rintro (rfl | rfl)
    · refine ⟨hj₁, fun m hm ↦ ?_⟩
      rcases hall m hm with rfl | rfl | rfl
      · exact le_rfl
      · exact heq.le
      · exact hlt.le
    · refine ⟨hj₂, fun m hm ↦ ?_⟩
      rcases hall m hm with rfl | rfl | rfl
      · exact heq.ge
      · exact le_rfl
      · exact heq.symm ▸ hlt.le

private lemma fin3_pair_ne_singleton (a b c : Fin 3) (hne : a ≠ c ∨ b ≠ c) :
    ({a, b} : Finset (Fin 3)) ≠ {c} := fun h ↦ by
  rcases hne with ha | hb
  · have hm : a ∈ ({a, b} : Finset (Fin 3)) := by simp
    rw [h, Finset.mem_singleton] at hm
    exact ha hm
  · have hm : b ∈ ({a, b} : Finset (Fin 3)) := by simp
    rw [h, Finset.mem_singleton] at hm
    exact hb hm

private lemma fin3_singleton_ne_pair (c a b : Fin 3) (hne : a ≠ c ∨ b ≠ c) :
    ({c} : Finset (Fin 3)) ≠ {a, b} :=
  (fin3_pair_ne_singleton a b c hne).symm

/-! ### `Ex7` ($3 \times 2$ analysis + $4 \times 2$ $\mathrm{ROB}^- = 0$ witness) -/

/-- The $3 \times 2$ matrix $Z = \begin{bmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{bmatrix}$ in
`Ex7` (`main.tex`, line 261). -/
def ex7Z : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0], ![0, 1]]

private lemma ex7Z_row (i : Fin 3) :
    ex7Z i = (![![1, 0], ![0, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) i :=
  rfl

/-- Distance matrix $D(N_p, Z)$ for `ex7Z` when $1 \le p < \infty$: off-diagonal entries are `1`
for pairs `(0, 1)` and `(1, 2)`, and `2 ^ (1 / p.toReal)` for `(0, 2)`. -/
theorem ex7_distanceMatrix_finite {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (i j : Fin 3) :
    distanceMatrix (lpRowNorm p) ex7Z i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (2 : ℝ) ^ (1 / p.toReal)
      else 1 := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  have hd01 : distanceMatrix (lpRowNorm p) ex7Z 0 1 = 1 := by
    rw [distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0, Fin.sum_univ_two, ex7Z_row, ex7Z_row]
    dsimp
    norm_num [Real.zero_rpow hp0.ne', Real.one_rpow]
  have hd12 : distanceMatrix (lpRowNorm p) ex7Z 1 2 = 1 := by
    rw [distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0, Fin.sum_univ_two, ex7Z_row, ex7Z_row]
    dsimp
    norm_num [Real.zero_rpow hp0.ne', Real.one_rpow]
  have hd02 : distanceMatrix (lpRowNorm p) ex7Z 0 2 = (2 : ℝ) ^ (1 / p.toReal) := by
    rw [distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0, Fin.sum_univ_two, ex7Z_row, ex7Z_row]
    dsimp
    norm_num [Real.one_rpow]
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have hc := distanceMatrix_comm (lpRowNorm p) ex7Z
  fin_cases i <;> fin_cases j
  · exact distanceMatrix_diag (lpRowNorm p) ex7Z 0
  · exact hd01
  · exact hd02
  · exact (hc 1 0).trans hd01
  · exact distanceMatrix_diag (lpRowNorm p) ex7Z 1
  · exact hd12
  · exact (hc 2 0).trans hd02
  · exact (hc 2 1).trans hd12
  · exact distanceMatrix_diag (lpRowNorm p) ex7Z 2

private lemma ex7_col1_nearSet (F : RowFunctional) [IsRowNorm F] [IsUnitNormalized F] :
    nearSet F (removeCol ex7Z 0) 0 = {1} ∧
      nearSet F (removeCol ex7Z 0) 1 = {0} ∧
      nearSet F (removeCol ex7Z 0) 2 = {0, 1} := by
  have hcol : ∀ a b : Fin 3,
      distanceMatrix F (removeCol ex7Z 0) a b =
        if a = b then 0
        else if a = 2 ∨ b = 2 then 1
        else 0 := by
    intro a b
    rw [ex2_distanceMatrix_apply F (removeCol ex7Z 0)]
    fin_cases a <;> fin_cases b <;> simp [removeCol_apply, ex7Z]
  refine ⟨?_, ?_, ?_⟩
  · refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · exact absurd rfl h1
    · change distanceMatrix F (removeCol ex7Z 0) 0 1 <
          distanceMatrix F (removeCol ex7Z 0) 0 2
      rw [hcol 0 1, hcol 0 2]; norm_num
  · refine nearSet_eq_singleton3 (by decide) fun j hj h0 ↦ ?_
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl hj
    · change distanceMatrix F (removeCol ex7Z 0) 1 0 <
          distanceMatrix F (removeCol ex7Z 0) 1 2
      rw [hcol 1 0, hcol 1 2]; norm_num
  · exact nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [hcol 2 0, hcol 2 1]; simp)

private lemma ex7_col2_nearSet (F : RowFunctional) [IsRowNorm F] [IsUnitNormalized F] :
    nearSet F (removeCol ex7Z 1) 0 = {1, 2} ∧
      nearSet F (removeCol ex7Z 1) 1 = {2} ∧
      nearSet F (removeCol ex7Z 1) 2 = {1} := by
  have hcol : ∀ a b : Fin 3,
      distanceMatrix F (removeCol ex7Z 1) a b =
        if a = b then 0
        else if a = 0 ∨ b = 0 then 1
        else 0 := by
    intro a b
    rw [ex2_distanceMatrix_apply F (removeCol ex7Z 1)]
    fin_cases a <;> fin_cases b <;> simp [removeCol_apply, ex7Z]
  refine ⟨?_, ?_, ?_⟩
  · exact nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [hcol 0 1, hcol 0 2]; simp)
  · refine nearSet_eq_singleton3 (by decide) fun j hj h2 ↦ ?_
    fin_cases j
    · change distanceMatrix F (removeCol ex7Z 1) 1 2 <
          distanceMatrix F (removeCol ex7Z 1) 1 0
      rw [hcol 1 2, hcol 1 0]; norm_num
    · exact absurd rfl hj
    · exact absurd rfl h2
  · refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · change distanceMatrix F (removeCol ex7Z 1) 2 1 <
          distanceMatrix F (removeCol ex7Z 1) 2 0
      rw [hcol 2 1, hcol 2 0]; norm_num
    · exact absurd rfl h1
    · exact absurd rfl hj

/-- **Erratum 2 counterexample**: for `ex7Z` and every finite $1 \le p < \infty$, row 0 preserves
`{1}` upon removing column 0 and row 2 preserves `{1}` upon removing column 1, so $n_1 = n_2 = 2$
and $\mathrm{ROB}^-(N_p, Z) = 1/3$ (correcting `0` on line 271 of `main.tex`). -/
theorem ex7_robMinus_counterexample {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    robMinusRowChanges (lpRowNorm p) ex7Z 0 = 2 ∧
      robMinusRowChanges (lpRowNorm p) ex7Z 1 = 2 ∧
      robMinus (lpRowNorm p) ex7Z = 1 / 3 := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have : IsUnitNormalized (lpRowNorm p) := isUnitNormalized_lpRowNorm hp
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (1 / p.toReal) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp0)
  have hZ0 : nearSet (lpRowNorm p) ex7Z 0 = {1} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · exact absurd rfl h1
    · change distanceMatrix (lpRowNorm p) ex7Z 0 1 < distanceMatrix (lpRowNorm p) ex7Z 0 2
      rw [ex7_distanceMatrix_finite hp hpt 0 1, ex7_distanceMatrix_finite hp hpt 0 2]
      simpa using h2gt
  have hZ1 : nearSet (lpRowNorm p) ex7Z 1 = {0, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex7_distanceMatrix_finite hp hpt 1 0, ex7_distanceMatrix_finite hp hpt 1 2]; simp)
  have hZ2 : nearSet (lpRowNorm p) ex7Z 2 = {1} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · change distanceMatrix (lpRowNorm p) ex7Z 2 1 < distanceMatrix (lpRowNorm p) ex7Z 2 0
      rw [ex7_distanceMatrix_finite hp hpt 2 1, ex7_distanceMatrix_finite hp hpt 2 0]
      simpa using h2gt
    · exact absurd rfl h1
    · exact absurd rfl hj
  obtain ⟨hc1_0, hc1_1, hc1_2⟩ := ex7_col1_nearSet (lpRowNorm p)
  obtain ⟨hc2_0, hc2_1, hc2_2⟩ := ex7_col2_nearSet (lpRowNorm p)
  have hn0 : robMinusRowChanges (lpRowNorm p) ex7Z 0 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm p) ex7Z i ≠ nearSet (lpRowNorm p) (removeCol ex7Z 0) i) = {1, 2} := by
      ext i
      fin_cases i
      · simp [hZ0, hc1_0]
      · simp [hZ1, hc1_1, fin3_pair_ne_singleton 0 2 0 (Or.inr (by decide))]
      · simp [hZ2, hc1_2, fin3_singleton_ne_pair 1 0 1 (Or.inl (by decide))]
    rw [hfilt]
    decide
  have hn1 : robMinusRowChanges (lpRowNorm p) ex7Z 1 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm p) ex7Z i ≠ nearSet (lpRowNorm p) (removeCol ex7Z 1) i) = {0, 1} := by
      ext i
      fin_cases i
      · simp [hZ0, hc2_0, fin3_singleton_ne_pair 1 1 2 (Or.inr (by decide))]
      · simp [hZ1, hc2_1, fin3_pair_ne_singleton 0 2 2 (Or.inl (by decide))]
      · simp [hZ2, hc2_2]
    rw [hfilt]
    decide
  refine ⟨hn0, hn1, ?_⟩
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-- For $p = \infty$ in `Ex7`, $\mathrm{ROB}^-(N_\infty, Z) = 1/3$ (agreeing with `main.tex`). -/
theorem ex7_robMinus_top : robMinus (lpRowNorm ⊤) ex7Z = 1 / 3 := by
  have : IsRowNorm (lpRowNorm ⊤) := isRowNorm_lpRowNorm le_top
  have : IsUnitNormalized (lpRowNorm ⊤) := isUnitNormalized_lpRowNorm le_top
  have hd01 : distanceMatrix (lpRowNorm ⊤) ex7Z 0 1 = 1 := by
    rw [distanceMatrix_apply]
    have hs : ex7Z 1 - ex7Z 0 = ![-1, 0] := by ext k; fin_cases k <;> simp [ex7Z]
    rw [hs, lpRowNorm_top_vec2']; norm_num
  have hd02 : distanceMatrix (lpRowNorm ⊤) ex7Z 0 2 = 1 := by
    rw [distanceMatrix_apply]
    have hs : ex7Z 2 - ex7Z 0 = ![-1, 1] := by ext k; fin_cases k <;> simp [ex7Z]
    rw [hs, lpRowNorm_top_vec2']; norm_num
  have hd12 : distanceMatrix (lpRowNorm ⊤) ex7Z 1 2 = 1 := by
    rw [distanceMatrix_apply]
    have hs : ex7Z 2 - ex7Z 1 = ![0, 1] := by ext k; fin_cases k <;> simp [ex7Z]
    rw [hs, lpRowNorm_top_vec2']; norm_num
  have hc := distanceMatrix_comm (lpRowNorm ⊤) ex7Z
  have hd : ∀ a b : Fin 3, distanceMatrix (lpRowNorm ⊤) ex7Z a b = if a = b then 0 else 1 := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact distanceMatrix_diag (lpRowNorm ⊤) ex7Z 0
    · exact hd01
    · exact hd02
    · exact (hc 1 0).trans hd01
    · exact distanceMatrix_diag (lpRowNorm ⊤) ex7Z 1
    · exact hd12
    · exact (hc 2 0).trans hd02
    · exact (hc 2 1).trans hd12
    · exact distanceMatrix_diag (lpRowNorm ⊤) ex7Z 2
  have hZ0 : nearSet (lpRowNorm ⊤) ex7Z 0 = {1, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide) (by rw [hd 0 1, hd 0 2]; simp)
  have hZ1 : nearSet (lpRowNorm ⊤) ex7Z 1 = {0, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide) (by rw [hd 1 0, hd 1 2]; simp)
  have hZ2 : nearSet (lpRowNorm ⊤) ex7Z 2 = {0, 1} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide) (by rw [hd 2 0, hd 2 1]; simp)
  obtain ⟨hc1_0, hc1_1, hc1_2⟩ := ex7_col1_nearSet (lpRowNorm ⊤)
  obtain ⟨hc2_0, hc2_1, hc2_2⟩ := ex7_col2_nearSet (lpRowNorm ⊤)
  have hn0 : robMinusRowChanges (lpRowNorm ⊤) ex7Z 0 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm ⊤) ex7Z i ≠ nearSet (lpRowNorm ⊤) (removeCol ex7Z 0) i) = {0, 1} := by
      ext i
      fin_cases i
      · simp [hZ0, hc1_0, fin3_pair_ne_singleton 1 2 1 (Or.inr (by decide))]
      · simp [hZ1, hc1_1, fin3_pair_ne_singleton 0 2 0 (Or.inr (by decide))]
      · simp [hZ2, hc1_2]
    rw [hfilt]; decide
  have hn1 : robMinusRowChanges (lpRowNorm ⊤) ex7Z 1 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm ⊤) ex7Z i ≠ nearSet (lpRowNorm ⊤) (removeCol ex7Z 1) i) = {1, 2} := by
      ext i
      fin_cases i
      · simp [hZ0, hc2_0]
      · simp [hZ1, hc2_1, fin3_pair_ne_singleton 0 2 2 (Or.inl (by decide))]
      · simp [hZ2, hc2_2, fin3_pair_ne_singleton 0 1 1 (Or.inl (by decide))]
    rw [hfilt]; decide
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-- A $4 \times 2$ integer matrix whose column-removal robustness vanishes identically:
$\mathrm{ROB}^-(N_p, W) = 0$ for every $p \in [1, \infty]$. -/
def ex7ZeroRobMinusMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 4], ![3, 0], ![4, 3]]

private lemma lpRowNorm_vec2_perm_abs {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ) :
    lpRowNorm p ![a, b] = lpRowNorm p ![|b|, |a|] := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [lpRowNorm_top_vec2', lpRowNorm_top_vec2', abs_abs, abs_abs, max_comm]
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    rw [lpRowNorm_of_ne_top_apply hp0, lpRowNorm_of_ne_top_apply hp0, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [abs_abs, add_comm]

private lemma lpRowNorm_vec2_one_three_lt_two_four {p : ℝ≥0∞} (hp : 1 ≤ p) :
    lpRowNorm p ![1, 3] < lpRowNorm p ![2, 4] := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [lpRowNorm_top_vec2', lpRowNorm_top_vec2']; norm_num
  · refine lpRowNorm_lt_lpRowNorm_of_nonneg hp hpt (fun l ↦ ?_) (fun l ↦ ?_) ⟨0, by norm_num⟩
    · fin_cases l <;> norm_num
    · fin_cases l <;> norm_num

private lemma ex7Zero_nearSet_Z {p : ℝ≥0∞} (hp : 1 ≤ p) :
    nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 0 = {1, 2} ∧
      nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 1 = {0, 3} ∧
      nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 2 = {0, 3} ∧
      nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 3 = {1, 2} := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have hd01 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 0 1 = lpRowNorm p ![1, 3] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 1 - ex7ZeroRobMinusMatrix 0 = ![1, 3] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix]; norm_num
    rw [hsub]
  have hd02 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 0 2 = lpRowNorm p ![1, 3] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 2 - ex7ZeroRobMinusMatrix 0 = ![3, -1] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix]
    rw [hsub, lpRowNorm_vec2_perm_abs hp 3 (-1), abs_neg, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by norm_num)]
  have hd03 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 0 3 = lpRowNorm p ![2, 4] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 3 - ex7ZeroRobMinusMatrix 0 = ![4, 2] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix]; norm_num
    rw [hsub, lpRowNorm_vec2_perm_abs hp 4 2, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by norm_num)]
  have hd12 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 1 2 = lpRowNorm p ![2, 4] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 2 - ex7ZeroRobMinusMatrix 1 = ![2, -4] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix]; norm_num
    rw [hsub]
    calc
      lpRowNorm p ![2, -4] = lpRowNorm p ![|(-4 : ℝ)|, |(2 : ℝ)|] :=
        lpRowNorm_vec2_perm_abs hp 2 (-4)
      _ = lpRowNorm p ![4, 2] := by
        congr 1; ext k; fin_cases k <;> norm_num
      _ = lpRowNorm p ![|(2 : ℝ)|, |(4 : ℝ)|] := lpRowNorm_vec2_perm_abs hp 4 2
      _ = lpRowNorm p ![2, 4] := by
        congr 1; ext k; fin_cases k <;> norm_num
  have hd13 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 1 3 = lpRowNorm p ![1, 3] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 3 - ex7ZeroRobMinusMatrix 1 = ![3, -1] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix] <;> norm_num
    rw [hsub, lpRowNorm_vec2_perm_abs hp 3 (-1), abs_neg, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by norm_num)]
  have hd23 : distanceMatrix (lpRowNorm p) ex7ZeroRobMinusMatrix 2 3 = lpRowNorm p ![1, 3] := by
    rw [distanceMatrix_apply]
    have hsub : ex7ZeroRobMinusMatrix 3 - ex7ZeroRobMinusMatrix 2 = ![1, 3] := by
      ext k; fin_cases k <;> simp [ex7ZeroRobMinusMatrix]; norm_num
    rw [hsub]
  have hlt := lpRowNorm_vec2_one_three_lt_two_four hp
  have hc := distanceMatrix_comm (lpRowNorm p) ex7ZeroRobMinusMatrix
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nearSet_eq_pair4 3 (by decide) (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all)
      (by rw [hd01, hd02]) (by rw [hd01, hd03]; exact hlt)
  · refine nearSet_eq_pair4 2 (by decide) (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all)
      (by rw [hc 1 0, hd01, hd13]) (by rw [hc 1 0, hd01, hd12]; exact hlt)
  · refine nearSet_eq_pair4 1 (by decide) (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all)
      (by rw [hc 2 0, hd02, hd23]) (by rw [hc 2 0, hc 2 1, hd02, hd12]; exact hlt)
  · refine nearSet_eq_pair4 0 (by decide) (by decide)
      (fun m hm ↦ by fin_cases m <;> simp_all)
      (by rw [hc 3 1, hc 3 2, hd13, hd23]) (by rw [hc 3 1, hc 3 0, hd13, hd03]; exact hlt)

/-- Sharp existence witness for $\mathrm{ROB}^- = 0$: for the $4 \times 2$ matrix
`ex7ZeroRobMinusMatrix`, $\mathrm{ROB}^-(N_p, W) = 0$ for every $p \in [1, \infty]$. -/
theorem ex7ZeroRobMinusMatrix_robMinus_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    robMinus (lpRowNorm p) ex7ZeroRobMinusMatrix = 0 := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have : IsUnitNormalized (lpRowNorm p) := isUnitNormalized_lpRowNorm hp
  obtain ⟨hZ0, hZ1, hZ2, hZ3⟩ := ex7Zero_nearSet_Z hp
  have hcard_Z : ∀ i : Fin 4, (nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix i).card = 2 := by
    intro i; fin_cases i
    · change (nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 0).card = 2; rw [hZ0]; decide
    · change (nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 1).card = 2; rw [hZ1]; decide
    · change (nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 2).card = 2; rw [hZ2]; decide
    · change (nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix 3).card = 2; rw [hZ3]; decide
  have hcol0 : ∀ i : Fin 4,
      (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) i).card = 1 := by
    have hd : ∀ a b : Fin 4,
        distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) a b =
          |((![1, 4, 0, 3] : Fin 4 → ℝ) b - (![1, 4, 0, 3] : Fin 4 → ℝ) a)| := by
      intro a b
      rw [ex2_distanceMatrix_apply (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0)]
      fin_cases a <;> fin_cases b <;> simp [removeCol_apply, ex7ZeroRobMinusMatrix]
    intro i; fin_cases i
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0 = {2} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h2 ↦ ?_
        fin_cases j
        · exact absurd rfl hj
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0 2 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0 1
          rw [hd 0 2, hd 0 1]; norm_num
        · exact absurd rfl h2
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0 2 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0 3
          rw [hd 0 2, hd 0 3]; norm_num
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 0).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1 = {3} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h3 ↦ ?_
        fin_cases j
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1 3 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1 0
          rw [hd 1 3, hd 1 0]; norm_num
        · exact absurd rfl hj
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1 3 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1 2
          rw [hd 1 3, hd 1 2]; norm_num
        · exact absurd rfl h3
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 1).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2 = {0} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h0 ↦ ?_
        fin_cases j
        · exact absurd rfl h0
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2 0 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2 1
          rw [hd 2 0, hd 2 1]; norm_num
        · exact absurd rfl hj
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2 0 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2 3
          rw [hd 2 0, hd 2 3]; norm_num
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 2).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3 = {1} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h1 ↦ ?_
        fin_cases j
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3 1 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3 0
          rw [hd 3 1, hd 3 0]; norm_num
        · exact absurd rfl h1
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3 1 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3 2
          rw [hd 3 1, hd 3 2]; norm_num
        · exact absurd rfl hj
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) 3).card = 1
      rw [hs]; decide
  have hcol1 : ∀ i : Fin 4,
      (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) i).card = 1 := by
    have hd : ∀ a b : Fin 4,
        distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) a b =
          |((![0, 1, 3, 4] : Fin 4 → ℝ) b - (![0, 1, 3, 4] : Fin 4 → ℝ) a)| := by
      intro a b
      rw [ex2_distanceMatrix_apply (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1)]
      fin_cases a <;> fin_cases b <;> simp [removeCol_apply, ex7ZeroRobMinusMatrix]
    intro i; fin_cases i
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0 = {1} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h1 ↦ ?_
        fin_cases j
        · exact absurd rfl hj
        · exact absurd rfl h1
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0 1 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0 2
          rw [hd 0 1, hd 0 2]; norm_num
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0 1 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0 3
          rw [hd 0 1, hd 0 3]; norm_num
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 0).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1 = {0} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h0 ↦ ?_
        fin_cases j
        · exact absurd rfl h0
        · exact absurd rfl hj
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1 0 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1 2
          rw [hd 1 0, hd 1 2]; norm_num
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1 0 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1 3
          rw [hd 1 0, hd 1 3]; norm_num
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 1).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2 = {3} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h3 ↦ ?_
        fin_cases j
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2 3 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2 0
          rw [hd 2 3, hd 2 0]; norm_num
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2 3 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2 1
          rw [hd 2 3, hd 2 1]; norm_num
        · exact absurd rfl hj
        · exact absurd rfl h3
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 2).card = 1
      rw [hs]; decide
    · have hs : nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3 = {2} := by
        refine nearSet_eq_singleton4 (by decide) fun j hj h2 ↦ ?_
        fin_cases j
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3 2 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3 0
          rw [hd 3 2, hd 3 0]; norm_num
        · change distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3 2 <
              distanceMatrix (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3 1
          rw [hd 3 2, hd 3 1]; norm_num
        · exact absurd rfl h2
        · exact absurd rfl hj
      change (nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) 3).card = 1
      rw [hs]; decide
  have hn0 : robMinusRowChanges (lpRowNorm p) ex7ZeroRobMinusMatrix 0 = 4 := by
    rw [robMinusRowChanges_def]
    have hall :
        (Finset.univ.filter fun i : Fin 4 ↦
          nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix i ≠
            nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 0) i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro heq
      have hcard := congrArg Finset.card heq
      rw [hcard_Z i, hcol0 i] at hcard
      omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hn1 : robMinusRowChanges (lpRowNorm p) ex7ZeroRobMinusMatrix 1 = 4 := by
    rw [robMinusRowChanges_def]
    have hall :
        (Finset.univ.filter fun i : Fin 4 ↦
          nearSet (lpRowNorm p) ex7ZeroRobMinusMatrix i ≠
            nearSet (lpRowNorm p) (removeCol ex7ZeroRobMinusMatrix 1) i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro heq
      have hcard := congrArg Finset.card heq
      rw [hcard_Z i, hcol1 i] at hcard
      omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-! ### Exercise Example (`ex4SubMatrix`) & Dyadic Linear Collision -/

private lemma ex4Sub_col0_nearSet (F : RowFunctional) [IsRowNorm F] [IsUnitNormalized F] :
    nearSet F (removeCol ex4SubMatrix 0) 0 = {1, 2} ∧
      nearSet F (removeCol ex4SubMatrix 0) 1 = {0} ∧
      nearSet F (removeCol ex4SubMatrix 0) 2 = {0} := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd01 : distanceMatrix F (removeCol ex4SubMatrix 0) 0 1 = Real.sqrt 3 := by
    rw [ex2_distanceMatrix_apply F (removeCol ex4SubMatrix 0)]
    simp [removeCol_apply, ex4SubMatrix_apply, abs_of_nonneg hs3.le]
  have hd02 : distanceMatrix F (removeCol ex4SubMatrix 0) 0 2 = Real.sqrt 3 := by
    rw [ex2_distanceMatrix_apply F (removeCol ex4SubMatrix 0)]
    simp [removeCol_apply, ex4SubMatrix_apply, abs_of_nonneg hs3.le]
  have hd12 : distanceMatrix F (removeCol ex4SubMatrix 0) 1 2 = 2 * Real.sqrt 3 := by
    rw [ex2_distanceMatrix_apply F (removeCol ex4SubMatrix 0)]
    simp only [Fin.isValue, removeCol_apply, Nat.add_one_sub_one, Fin.val_eq_zero,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false, ↓reduceIte, zero_add, Fin.mk_one,
      ex4SubMatrix_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Matrix.cons_val_zero]
    rw [show (-Real.sqrt 3 - Real.sqrt 3 : ℝ) = -(2 * Real.sqrt 3) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) hs3.le)]
  have hc := distanceMatrix_comm F (removeCol ex4SubMatrix 0)
  refine ⟨?_, ?_, ?_⟩
  · exact nearSet_fin3_eq_pair' (by decide) (by decide) (by decide) (hd01.trans hd02.symm)
  · refine nearSet_eq_singleton3 (by decide) fun j hj h0 ↦ ?_
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl hj
    · change distanceMatrix F (removeCol ex4SubMatrix 0) 1 0 <
          distanceMatrix F (removeCol ex4SubMatrix 0) 1 2
      rw [hc 1 0, hd01, hd12]; linarith
  · refine nearSet_eq_singleton3 (by decide) fun j hj h0 ↦ ?_
    fin_cases j
    · exact absurd rfl h0
    · change distanceMatrix F (removeCol ex4SubMatrix 0) 2 0 <
          distanceMatrix F (removeCol ex4SubMatrix 0) 2 1
      rw [hc 2 0, hc 2 1, hd02, hd12]; linarith
    · exact absurd rfl hj

private lemma ex4Sub_col1_nearSet (F : RowFunctional) [IsRowNorm F] [IsUnitNormalized F] :
    nearSet F (removeCol ex4SubMatrix 1) 0 = {1, 2} ∧
      nearSet F (removeCol ex4SubMatrix 1) 1 = {2} ∧
      nearSet F (removeCol ex4SubMatrix 1) 2 = {1} := by
  have hd : ∀ a b : Fin 3,
      distanceMatrix F (removeCol ex4SubMatrix 1) a b =
        if a = b then 0 else if a = 0 ∨ b = 0 then 3 else 0 := by
    intro a b
    rw [ex2_distanceMatrix_apply F (removeCol ex4SubMatrix 1)]
    fin_cases a <;> fin_cases b <;> simp [removeCol_apply, ex4SubMatrix_apply] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact nearSet_fin3_eq_pair' (by decide) (by decide) (by decide) (by rw [hd 0 1, hd 0 2]; simp)
  · refine nearSet_eq_singleton3 (by decide) fun j hj h2 ↦ ?_
    fin_cases j
    · change distanceMatrix F (removeCol ex4SubMatrix 1) 1 2 <
          distanceMatrix F (removeCol ex4SubMatrix 1) 1 0
      rw [hd 1 2, hd 1 0]; norm_num
    · exact absurd rfl hj
    · exact absurd rfl h2
  · refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · change distanceMatrix F (removeCol ex4SubMatrix 1) 2 1 <
          distanceMatrix F (removeCol ex4SubMatrix 1) 2 0
      rw [hd 2 1, hd 2 0]; norm_num
    · exact absurd rfl h1
    · exact absurd rfl hj

/-- Entrywise evaluation of `distanceMatrix (lpRowNorm ⊤) ex4SubMatrix`. -/
theorem ex4SubMatrix_distanceMatrix_top (i j : Fin 3) :
    distanceMatrix (lpRowNorm ⊤) ex4SubMatrix i j =
      if i = j then 0 else if i = 0 ∨ j = 0 then 3 else 2 * Real.sqrt 3 := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : Real.sqrt 3 < 3 := by
    have h1 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hd01 : distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 0 1 = 3 := by
    rw [distanceMatrix_apply]
    have hsub : ex4SubMatrix 1 - ex4SubMatrix 0 = ![-3, Real.sqrt 3] := by
      ext k; fin_cases k <;> simp [ex4SubMatrix_apply]; ring
    rw [hsub, lpRowNorm_top_vec2', show |(-3 : ℝ)| = 3 by norm_num, abs_of_nonneg hs3]
    exact max_eq_left hsq.le
  have hd02 : distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 0 2 = 3 := by
    rw [distanceMatrix_apply]
    have hsub : ex4SubMatrix 2 - ex4SubMatrix 0 = ![-3, -Real.sqrt 3] := by
      ext k; fin_cases k <;> simp [ex4SubMatrix_apply]; ring
    rw [hsub, lpRowNorm_top_vec2', show |(-3 : ℝ)| = 3 by norm_num, abs_neg, abs_of_nonneg hs3]
    exact max_eq_left hsq.le
  have hd12 : distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 1 2 = 2 * Real.sqrt 3 := by
    rw [distanceMatrix_apply]
    have hsub : ex4SubMatrix 2 - ex4SubMatrix 1 = ![0, -(2 * Real.sqrt 3)] := by
      ext k; fin_cases k <;> simp [ex4SubMatrix_apply]; ring
    rw [hsub, lpRowNorm_top_vec2', abs_zero, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) hs3),
      max_eq_right (mul_nonneg (by norm_num) hs3)]
  have hc := distanceMatrix_comm (lpRowNorm ⊤) ex4SubMatrix
  fin_cases i <;> fin_cases j
  · exact distanceMatrix_diag (lpRowNorm ⊤) ex4SubMatrix 0
  · exact hd01
  · exact hd02
  · exact (hc 1 0).trans hd01
  · exact distanceMatrix_diag (lpRowNorm ⊤) ex4SubMatrix 1
  · exact hd12
  · exact (hc 2 0).trans hd02
  · exact (hc 2 1).trans hd12
  · exact distanceMatrix_diag (lpRowNorm ⊤) ex4SubMatrix 2

/-- Exercise example ($p = 1$): $\mathrm{ROB}^-(N_1, Y) = 2/3$ for `Y = ex4SubMatrix`. -/
theorem exercise_robMinus_one : robMinus (lpRowNorm 1) ex4SubMatrix = 2 / 3 := by
  have hs3 : (1.7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.8 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have h0 : nearSet (lpRowNorm 1) ex4SubMatrix 0 = {1, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex4SubMatrix_distanceMatrix_one 0 1, ex4SubMatrix_distanceMatrix_one 0 2]; simp)
  have h1 : nearSet (lpRowNorm 1) ex4SubMatrix 1 = {2} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h2 ↦ ?_
    fin_cases j
    · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 2 <
          distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 0
      rw [ex4SubMatrix_distanceMatrix_one 1 2, ex4SubMatrix_distanceMatrix_one 1 0]
      simp; linarith
    · exact absurd rfl hj
    · exact absurd rfl h2
  have h2 : nearSet (lpRowNorm 1) ex4SubMatrix 2 = {1} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h1 ↦ ?_
    fin_cases j
    · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 1 <
          distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 0
      rw [ex4SubMatrix_distanceMatrix_one 2 1, ex4SubMatrix_distanceMatrix_one 2 0]
      simp; linarith
    · exact absurd rfl h1
    · exact absurd rfl hj
  obtain ⟨c0_0, c0_1, c0_2⟩ := ex4Sub_col0_nearSet (lpRowNorm 1)
  obtain ⟨c1_0, c1_1, c1_2⟩ := ex4Sub_col1_nearSet (lpRowNorm 1)
  have hn0 : robMinusRowChanges (lpRowNorm 1) ex4SubMatrix 0 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm 1) ex4SubMatrix i ≠
            nearSet (lpRowNorm 1) (removeCol ex4SubMatrix 0) i) = {1, 2} := by
      ext i; fin_cases i
      · simp [h0, c0_0]
      · simp [h1, c0_1]
      · simp [h2, c0_2]
    rw [hfilt]; decide
  have hn1 : robMinusRowChanges (lpRowNorm 1) ex4SubMatrix 1 = 0 := by
    rw [robMinusRowChanges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i <;> simp [h0, h1, h2, c1_0, c1_1, c1_2]
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-- Exercise example ($p = \infty$): $\mathrm{ROB}^-(N_\infty, Y) = 2/3$ for `Y = ex4SubMatrix`. -/
theorem exercise_robMinus_top : robMinus (lpRowNorm ⊤) ex4SubMatrix = 2 / 3 := by
  have hs3 : (1.7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.8 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have h0 : nearSet (lpRowNorm ⊤) ex4SubMatrix 0 = {1, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex4SubMatrix_distanceMatrix_top 0 1, ex4SubMatrix_distanceMatrix_top 0 2]; simp)
  have h1 : nearSet (lpRowNorm ⊤) ex4SubMatrix 1 = {0} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h0' ↦ ?_
    fin_cases j
    · exact absurd rfl h0'
    · exact absurd rfl hj
    · change distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 1 0 <
          distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 1 2
      rw [ex4SubMatrix_distanceMatrix_top 1 0, ex4SubMatrix_distanceMatrix_top 1 2]; norm_num
      linarith
  have h2 : nearSet (lpRowNorm ⊤) ex4SubMatrix 2 = {0} := by
    refine nearSet_eq_singleton3 (by decide) fun j hj h0' ↦ ?_
    fin_cases j
    · exact absurd rfl h0'
    · change distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 2 0 <
          distanceMatrix (lpRowNorm ⊤) ex4SubMatrix 2 1
      rw [ex4SubMatrix_distanceMatrix_top 2 0, ex4SubMatrix_distanceMatrix_top 2 1]; norm_num
      linarith
    · exact absurd rfl hj
  obtain ⟨c0_0, c0_1, c0_2⟩ := ex4Sub_col0_nearSet (lpRowNorm ⊤)
  obtain ⟨c1_0, c1_1, c1_2⟩ := ex4Sub_col1_nearSet (lpRowNorm ⊤)
  have hn0 : robMinusRowChanges (lpRowNorm ⊤) ex4SubMatrix 0 = 0 := by
    rw [robMinusRowChanges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i <;> simp [h0, h1, h2, c0_0, c0_1, c0_2]
  have hn1 : robMinusRowChanges (lpRowNorm ⊤) ex4SubMatrix 1 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm ⊤) ex4SubMatrix i ≠
            nearSet (lpRowNorm ⊤) (removeCol ex4SubMatrix 1) i) = {1, 2} := by
      ext i; fin_cases i
      · simp [h0, c1_0]
      · simp [h1, c1_1]
      · simp [h2, c1_2]
    rw [hfilt]; decide
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-- **Erratum 3 counterexample**: for `Y = ex4SubMatrix`, all off-diagonal entries of
$D(N_2, Y)$ equal $2\sqrt{3}$, so rows 1 and 2 have tied nearest neighbors and
$\mathrm{ROB}^-(N_2, Y) = 1/3 \ne 2/3$. -/
theorem exercise_robMinus_two_counterexample :
    robMinus (lpRowNorm 2) ex4SubMatrix = 1 / 3 := by
  have h0 : nearSet (lpRowNorm 2) ex4SubMatrix 0 = {1, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex4SubMatrix_distanceMatrix_two 0 1, ex4SubMatrix_distanceMatrix_two 0 2]; simp)
  have h1 : nearSet (lpRowNorm 2) ex4SubMatrix 1 = {0, 2} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex4SubMatrix_distanceMatrix_two 1 0, ex4SubMatrix_distanceMatrix_two 1 2]; simp)
  have h2 : nearSet (lpRowNorm 2) ex4SubMatrix 2 = {0, 1} :=
    nearSet_fin3_eq_pair' (by decide) (by decide) (by decide)
      (by rw [ex4SubMatrix_distanceMatrix_two 2 0, ex4SubMatrix_distanceMatrix_two 2 1]; simp)
  obtain ⟨c0_0, c0_1, c0_2⟩ := ex4Sub_col0_nearSet (lpRowNorm 2)
  obtain ⟨c1_0, c1_1, c1_2⟩ := ex4Sub_col1_nearSet (lpRowNorm 2)
  have hn0 : robMinusRowChanges (lpRowNorm 2) ex4SubMatrix 0 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm 2) ex4SubMatrix i ≠
            nearSet (lpRowNorm 2) (removeCol ex4SubMatrix 0) i) = {1, 2} := by
      ext i; fin_cases i
      · simp [h0, c0_0]
      · simp [h1, c0_1, fin3_pair_ne_singleton 0 2 0 (Or.inr (by decide))]
      · simp [h2, c0_2, fin3_pair_ne_singleton 0 1 0 (Or.inr (by decide))]
    rw [hfilt]; decide
  have hn1 : robMinusRowChanges (lpRowNorm 2) ex4SubMatrix 1 = 2 := by
    rw [robMinusRowChanges_def]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦
          nearSet (lpRowNorm 2) ex4SubMatrix i ≠
            nearSet (lpRowNorm 2) (removeCol ex4SubMatrix 1) i) = {1, 2} := by
      ext i; fin_cases i
      · simp [h0, c1_0]
      · simp [h1, c1_1, fin3_pair_ne_singleton 0 2 2 (Or.inl (by decide))]
      · simp [h2, c1_2, fin3_pair_ne_singleton 0 1 1 (Or.inl (by decide))]
    rw [hfilt]; decide
  rw [robMinus_def, Fin.sum_univ_two, hn0, hn1]
  norm_num

/-- **Erratum 4 counterexample** for the printed linear expression $u(i, j) = 2j - 2i$ on
$T = \{(i, j) : 1 \le i < j \le n\}$: injectivity fails for $n \ge 4$ since `(1, 3) ≠ (2, 4)`
both yield `4`. -/
theorem dyadic_linear_collision :
    let u : ℕ × ℕ → ℤ := fun p ↦ 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)
    ((1 : ℕ), 3) ≠ (2, 4) ∧ 1 < 3 ∧ 2 < 4 ∧ u (1, 3) = u (2, 4) := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

end Papers.arxiv_2411_12082
