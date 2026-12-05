module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.StackedBijectionMain
public import Papers.arxiv_2406_16417.AnimalGeneratingFunctions

/-!
# Asymptotic Width Bounds for Stacked Pyramids

Formalization of Section 4, Theorem 15 (`\label{thm:width}`) of Florian Schager and Michael
Wallner, *A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`), establishing the asymptotic normalized width bounds
`[9 / 28, 6 / 7]` for uniformly random stacked pyramids (`StackedPyramid n`) and stacked directed
animals (`StackedDirectedAnimal n`), together with verified counterexamples for the literal formula
at line 352, proved under standard Lean axioms.

## Source correspondence

- `arXiv_v2.tex` lines 350–353 and 626–636 (`\label{thm:width}`):
  combining the pointwise bijection bounds `cumCatSize + (minimalDimers H).card ≤ heapWidth H`
  and `heapWidth H + seStepCount ≤ n + 1` with `E[S_n] / n → 3 / 14`, `E[K_n] / n → 3 / 28`, and
  `E[X_n] / n → 1 / 7` yields `[9 / 28, 6 / 7]` bounds on the normalized expected width
  `expectedStackedWidth n / n`.

## Formalization notes

- Line 352 (`thm_width_literal_limit_false`, `thm_width_finite_one_false`): states
  `\lim_{n \to \infty} \mathbb{E}[W_n] \in [9 / (28 n), 6 n / 7]`. In fact `E[W_n] → +∞` so
  `expectedStackedWidth` has no finite real limit as `n → ∞`, the lower bound `9 / (28 n)`
  converges to `0` rather than `(9 / 28) n`, and at `n = 1` we have `E[W_1] = 1 > 6 / 7`.
-/

public section

namespace Papers.arxiv_2406_16417

open Filter
open scoped Topology

/-! ### 1. Expected Width of a Uniformly Random Stacked Pyramid -/

/-- Expected width `E[W_n]` of a uniformly random stacked pyramid of size `n`. -/
noncomputable def expectedStackedWidth (n : ℕ) : ℝ :=
  (∑ H : StackedPyramid n, (heapWidth H.1.1 : ℝ)) /
    (Fintype.card (StackedPyramid n) : ℝ)

/-- Unfolding formula for `expectedStackedWidth`. -/
theorem expectedStackedWidth_def (n : ℕ) :
    expectedStackedWidth n =
      (∑ H : StackedPyramid n, (heapWidth H.1.1 : ℝ)) /
        (Fintype.card (StackedPyramid n) : ℝ) := by rfl

private theorem heapWidth_le_card (H : Finset (ℤ × ℕ)) : heapWidth H ≤ H.card := by
  rw [heapWidth_def, heapCols_def]
  exact Finset.card_image_le

private theorem one_le_heapWidth_stackedPyramid {n : ℕ} (H : StackedPyramid n) :
    1 ≤ heapWidth H.1.1 := by
  have h0 : (0 : ℤ) ∈ heapCols H.1.1 :=
    mem_heapCols.mpr ⟨0, (mem_minimalDimers.mp H.1.2.2.2.1).1⟩
  rw [heapWidth_def]
  exact Finset.card_pos.mpr ⟨0, h0⟩

private theorem card_stackedPyramid_succ_pos (n : ℕ) :
    0 < Fintype.card (StackedPyramid (n + 1)) := by
  rw [card_stackedPyramid_eq_card_motzkinCatExcursion]
  exact card_motzkinCatExcursion_pos n

/-- For `n = 0`, `StackedPyramid 0` is empty, so `expectedStackedWidth 0 = 0`. -/
theorem expectedStackedWidth_zero : expectedStackedWidth 0 = 0 := by
  simp [expectedStackedWidth_def]

/-- For `n = 1`, the unique stacked pyramid `{(0, 0)}` has width `1`, so
`expectedStackedWidth 1 = 1`. -/
theorem expectedStackedWidth_one : expectedStackedWidth 1 = 1 := by
  have hwidth : ∀ H : StackedPyramid 1, heapWidth H.1.1 = 1 := fun H ↦
    le_antisymm ((heapWidth_le_card H.1.1).trans_eq H.1.2.2.2.2.2)
      (one_le_heapWidth_stackedPyramid H)
  simp [expectedStackedWidth_def, hwidth, card_stackedPyramid_initial.2.1]

/-- For every `n`, the expected width satisfies `0 ≤ E[W_n] ≤ n`. -/
theorem expectedStackedWidth_nonneg_le_self (n : ℕ) :
    0 ≤ expectedStackedWidth n ∧ expectedStackedWidth n ≤ (n : ℝ) := by
  rw [expectedStackedWidth_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
  calc ∑ H : StackedPyramid n, (heapWidth H.1.1 : ℝ)
      ≤ ∑ _H : StackedPyramid n, (n : ℝ) :=
        Finset.sum_le_sum fun H _ ↦ by
          exact_mod_cast (heapWidth_le_card H.1.1).trans_eq H.1.2.2.2.2.2
    _ = (n : ℝ) * (Fintype.card (StackedPyramid n) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Transfer of `expectedStackedWidth n` to uniformly random `StackedDirectedAnimal n` via
Viennot's bijection `stackedDirectedAnimalEquivStackedPyramid`. -/
theorem expectedStackedWidth_eq_animal (n : ℕ) :
    expectedStackedWidth n =
      (∑ A : StackedDirectedAnimal n,
        (heapWidth ((stackedDirectedAnimalEquivStackedPyramid n A).1.1) : ℝ)) /
        (Fintype.card (StackedDirectedAnimal n) : ℝ) := by
  rw [expectedStackedWidth_def, Fintype.card_congr (stackedDirectedAnimalEquivStackedPyramid n),
    Fintype.sum_equiv (stackedDirectedAnimalEquivStackedPyramid n)
      (fun A ↦ (heapWidth ((stackedDirectedAnimalEquivStackedPyramid n A).1.1) : ℝ))
      (fun H ↦ (heapWidth H.1.1 : ℝ)) fun _ ↦ rfl]

/-! ### 2. Expectation Inequalities from the Main Bijection -/

/-- Expectation lower bound for `n + 1`: `E[S_n] + E[K_{n+1}] ≤ E[W_{n+1}]`. -/
theorem expectedCumCatSize_add_expectedMinimalDimers_le_expectedStackedWidth (n : ℕ) :
    expectedCumCatSize n + expectedMinimalDimers (n + 1) ≤ expectedStackedWidth (n + 1) := by
  have hsum :
      (∑ w : MotzkinCatExcursion n, (w.cumCatSize : ℝ)) +
          ∑ H : StackedPyramid (n + 1), ((minimalDimers H.1.1).card : ℝ) ≤
        ∑ H : StackedPyramid (n + 1), (heapWidth H.1.1 : ℝ) := by
    rw [← Fintype.sum_equiv (stackedPyramidEquivMotzkinCatExcursion n)
        (fun H ↦ ((stackedPyramidEquivMotzkinCatExcursion n H).cumCatSize : ℝ))
        (fun w ↦ (w.cumCatSize : ℝ)) (fun _ ↦ rfl),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H _ ↦ ?_
    exact_mod_cast cumCatSize_add_card_minimalDimers_le_heapWidth n H
  have hcard : (Fintype.card (MotzkinCatExcursion n) : ℝ) =
      (Fintype.card (StackedPyramid (n + 1)) : ℝ) := by
    exact_mod_cast (card_stackedPyramid_eq_card_motzkinCatExcursion n).symm
  have hpos : (0 : ℝ) < (Fintype.card (StackedPyramid (n + 1)) : ℝ) := by
    exact_mod_cast card_stackedPyramid_succ_pos n
  rw [expectedCumCatSize_def, expectedMinimalDimers_def, expectedStackedWidth_def, hcard,
    ← add_div]
  exact div_le_div_of_nonneg_right hsum hpos.le

/-- Expectation upper bound for `n + 1`: `E[W_{n+1}] + E[X_n] ≤ n + 1`. -/
theorem expectedStackedWidth_add_expectedCatSeSteps_le (n : ℕ) :
    expectedStackedWidth (n + 1) + expectedCatSeSteps n ≤ (n + 1 : ℝ) := by
  have hsum :
      (∑ H : StackedPyramid (n + 1), (heapWidth H.1.1 : ℝ)) +
          ∑ w : MotzkinCatExcursion n, (w.seStepCount : ℝ) ≤
        (Fintype.card (StackedPyramid (n + 1)) : ℝ) * (n + 1 : ℝ) := by
    rw [← Fintype.sum_equiv (stackedPyramidEquivMotzkinCatExcursion n)
        (fun H ↦ ((stackedPyramidEquivMotzkinCatExcursion n H).seStepCount : ℝ))
        (fun w ↦ (w.seStepCount : ℝ)) (fun _ ↦ rfl),
      ← Finset.sum_add_distrib]
    calc ∑ H : StackedPyramid (n + 1),
          ((heapWidth H.1.1 : ℝ) +
            ((stackedPyramidEquivMotzkinCatExcursion n H).seStepCount : ℝ))
        ≤ ∑ _H : StackedPyramid (n + 1), (n + 1 : ℝ) :=
          Finset.sum_le_sum fun H _ ↦ by
            exact_mod_cast heapWidth_add_seStepCount_le n H
      _ = (Fintype.card (StackedPyramid (n + 1)) : ℝ) * (n + 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (MotzkinCatExcursion n) : ℝ) =
      (Fintype.card (StackedPyramid (n + 1)) : ℝ) := by
    exact_mod_cast (card_stackedPyramid_eq_card_motzkinCatExcursion n).symm
  have hpos : (0 : ℝ) < (Fintype.card (StackedPyramid (n + 1)) : ℝ) := by
    exact_mod_cast card_stackedPyramid_succ_pos n
  rw [expectedStackedWidth_def, expectedCatSeSteps_def, hcard, ← add_div]
  rw [mul_comm] at hsum
  exact div_le_of_le_mul₀ hpos.le (by positivity) hsum

/-! ### 3. Asymptotic Limits of the Lower and Upper Width Bounds -/

private theorem tendsto_natCast_div_succ_nat :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem tendsto_div_succ_of_tendsto_div_nat {f : ℕ → ℝ} {c : ℝ}
    (hf : Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ ↦ f n / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds c) := by
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (f n / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (c * 1)) := hf.mul tendsto_natCast_div_succ_nat
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- Normalized limit of the lower width bound: `(E[S_n] + E[K_{n+1}]) / (n + 1) → 9 / 28`. -/
theorem tendsto_lowerWidthBound_div_nat :
    Filter.Tendsto
      (fun n : ℕ ↦ (expectedCumCatSize n + expectedMinimalDimers (n + 1)) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (9 / 28 : ℝ)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ expectedCumCatSize n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (3 / 14 : ℝ)) :=
    tendsto_div_succ_of_tendsto_div_nat tendsto_expectedCumCatSize_div_nat
  have h2 : Filter.Tendsto (fun n : ℕ ↦ expectedMinimalDimers (n + 1) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (3 / 28 : ℝ)) :=
    tendsto_expectedMinimalDimers_div_nat.comp (tendsto_add_atTop_nat 1)
  have hadd := h1.add h2
  norm_num at hadd
  refine hadd.congr fun n ↦ ?_
  rw [add_div, Nat.cast_add, Nat.cast_one]

/-- Normalized limit of the upper width bound: `((n + 1) - E[X_n]) / (n + 1) → 6 / 7`. -/
theorem tendsto_upperWidthBound_div_nat :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℝ) - expectedCatSeSteps n) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (6 / 7 : ℝ)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ expectedCatSeSteps n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 / 7 : ℝ)) :=
    tendsto_div_succ_of_tendsto_div_nat tendsto_expectedCatSeSteps_div_nat
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - expectedCatSeSteps n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 - 1 / 7 : ℝ)) := tendsto_const_nhds.sub h1
  norm_num at hsub
  refine hsub.congr fun n ↦ ?_
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sub_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) from by push_cast; rfl, div_self hne]

/-! ### 4. Main Theorem 15 (`thm:width`): Asymptotic Width Bounds `[9 / 28, 6 / 7]` -/

/-- **Theorem 15 (`thm:width`, ε-neighborhood form):** for every `ε > 0`, eventually
`9 / 28 - ε ≤ E[W_n] / n ≤ 6 / 7 + ε`. -/
theorem thm_width_eventually_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (9 / 28 : ℝ) - ε ≤ expectedStackedWidth n / (n : ℝ) ∧
        expectedStackedWidth n / (n : ℝ) ≤ (6 / 7 : ℝ) + ε := by
  have hlo : ∀ᶠ m : ℕ in Filter.atTop,
      (9 / 28 : ℝ) - ε ≤
        (expectedCumCatSize m + expectedMinimalDimers (m + 1)) / ((m + 1 : ℕ) : ℝ) :=
    tendsto_lowerWidthBound_div_nat.eventually (Ici_mem_nhds (sub_lt_self _ hε))
  have hhi : ∀ᶠ m : ℕ in Filter.atTop,
      ((m + 1 : ℝ) - expectedCatSeSteps m) / ((m + 1 : ℕ) : ℝ) ≤ (6 / 7 : ℝ) + ε :=
    tendsto_upperWidthBound_div_nat.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlo.and hhi)
  refine eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : M ≤ m := by omega
  obtain ⟨hmlo, hmhi⟩ := hM m hm
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlow := div_le_div_of_nonneg_right
    (expectedCumCatSize_add_expectedMinimalDimers_le_expectedStackedWidth m) hpos.le
  have hupp := div_le_div_of_nonneg_right
    (le_sub_iff_add_le.mpr (expectedStackedWidth_add_expectedCatSeSteps_le m)) hpos.le
  exact ⟨hmlo.trans hlow, hupp.trans hmhi⟩

/-- **Theorem 15 (`thm:width`, subsequential limit form):** every limit `L` of a convergent
subsequence `E[W_{φ(k)}] / φ(k)` with `φ(k) → ∞` satisfies `9 / 28 ≤ L ≤ 6 / 7`. -/
theorem thm_width_subseq_limit_mem {L : ℝ} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun k ↦ expectedStackedWidth (φ k) / (φ k : ℝ))
      Filter.atTop (nhds L)) :
    (9 / 28 : ℝ) ≤ L ∧ L ≤ (6 / 7 : ℝ) := by
  have hbounds : ∀ ε : ℝ, 0 < ε → (9 / 28 : ℝ) - ε ≤ L ∧ L ≤ (6 / 7 : ℝ) + ε := fun ε hε ↦ by
    have hev := hφ.eventually (thm_width_eventually_between hε)
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hev.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto hlim tendsto_const_nhds (hev.mono fun _ h ↦ h.2)⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hlt' : L < 9 / 28 := not_le.mp hlt
    have hε : 0 < ((9 / 28 : ℝ) - L) / 2 := by linarith
    have := (hbounds _ hε).1
    linarith
  · by_contra hlt
    have hlt' : 6 / 7 < L := not_le.mp hlt
    have hε : 0 < (L - (6 / 7 : ℝ)) / 2 := by linarith
    have := (hbounds _ hε).2
    linarith

/-- Normalized expected width satisfies `0 ≤ E[W_n] / n ≤ 1` for every `n`. -/
theorem expectedStackedWidth_div_nat_nonneg_le_one (n : ℕ) :
    0 ≤ expectedStackedWidth n / (n : ℝ) ∧ expectedStackedWidth n / (n : ℝ) ≤ 1 := by
  obtain ⟨h0, hn⟩ := expectedStackedWidth_nonneg_le_self n
  exact ⟨div_nonneg h0 (Nat.cast_nonneg n), div_le_one_of_le₀ hn (Nat.cast_nonneg n)⟩

/-- Upper boundedness of `E[W_n] / n` by `1` along `Filter.atTop`. -/
theorem isBoundedUnder_le_expectedStackedWidth_div_nat :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ (expectedStackedWidth_div_nat_nonneg_le_one n).2⟩

/-- Lower boundedness of `E[W_n] / n` by `0` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_expectedStackedWidth_div_nat :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, fun n ↦ (expectedStackedWidth_div_nat_nonneg_le_one n).1⟩

/-- **Theorem 15 (`thm:width`, `liminf` form):** `9 / 28 ≤ liminf_{n → ∞} (E[W_n] / n)`. -/
theorem le_liminf_expectedStackedWidth_div_nat :
    (9 / 28 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) :=
    isBoundedUnder_le_expectedStackedWidth_div_nat.isCoboundedUnder_ge
  by_contra hlt
  have hlt' :
      Filter.liminf (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop < 9 / 28 :=
    not_le.mp hlt
  set ε : ℝ := ((9 / 28 : ℝ) -
    Filter.liminf (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle : (9 / 28 : ℝ) - ε ≤
      Filter.liminf (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop :=
    Filter.le_liminf_of_le hcob ((thm_width_eventually_between hε).mono fun _ h ↦ h.1)
  dsimp [ε] at hle
  linarith

/-- **Theorem 15 (`thm:width`, `limsup` form):** `limsup_{n → ∞} (E[W_n] / n) ≤ 6 / 7`. -/
theorem limsup_expectedStackedWidth_div_nat_le :
    Filter.limsup (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop ≤ (6 / 7 : ℝ) := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) :=
    isBoundedUnder_ge_expectedStackedWidth_div_nat.isCoboundedUnder_le
  by_contra hlt
  have hlt' :
      (6 / 7 : ℝ) < Filter.limsup (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop :=
    not_le.mp hlt
  set ε : ℝ := (Filter.limsup (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop -
    (6 / 7 : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle : Filter.limsup (fun n : ℕ ↦ expectedStackedWidth n / (n : ℝ)) Filter.atTop ≤
      (6 / 7 : ℝ) + ε :=
    Filter.limsup_le_of_le hcob ((thm_width_eventually_between hε).mono fun _ h ↦ h.2)
  dsimp [ε] at hle
  linarith

/-- `E[W_n] → +∞` as `n → ∞`. -/
theorem tendsto_expectedStackedWidth_atTop :
    Filter.Tendsto expectedStackedWidth Filter.atTop Filter.atTop := by
  have hε : (0 : ℝ) < 9 / 28 - 1 / 4 := by norm_num
  have h14 : ∀ᶠ n : ℕ in Filter.atTop, (1 / 4 : ℝ) * (n : ℝ) ≤ expectedStackedWidth n := by
    filter_upwards [thm_width_eventually_between hε, eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hdiv : (1 / 4 : ℝ) ≤ expectedStackedWidth n / (n : ℝ) := by linarith [hn.1]
    exact (le_div_iff₀ hn_pos).mp hdiv
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact tendsto_atTop_mono' Filter.atTop h14 hmul

/-! ### 5. Source Discrepancy Counterexamples (`arXiv_v2.tex` line 352) -/

/-- **Counterexample for Theorem 15 (`thm:width`, `arXiv_v2.tex` line 352):**
the unnormalized expected width `E[W_n]` diverges to `+∞` and therefore admits no finite real
limit `L` as `n → ∞`, refuting `\lim_{n \to \infty} \mathbb{E}[W_n] \in ...`. -/
theorem thm_width_literal_limit_false :
    ¬ ∃ L : ℝ, Filter.Tendsto expectedStackedWidth Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  obtain ⟨n, hn1, hn2⟩ := ((hL.eventually (Iio_mem_nhds (lt_add_one L))).and
    (tendsto_expectedStackedWidth_atTop.eventually (eventually_ge_atTop (L + 1)))).exists
  linarith

/-- **Counterexample for Theorem 15 (`thm:width`, `arXiv_v2.tex` line 352):**
even at finite `n = 1`, `E[W_1] = 1 > 6 / 7` (and `6 * 1 / 7 < E[W_1]`), refuting the literal
upper bound `6 n / 7` for `E[W_n]` as well as `6 / 7` for `E[W_n] / n` at `n = 1`. -/
theorem thm_width_finite_one_false : (6 / 7 : ℝ) < expectedStackedWidth 1 := by
  rw [expectedStackedWidth_one]
  norm_num

/-- Scaled and normalized finite `n = 1` forms of `thm_width_finite_one_false`. -/
theorem thm_width_finite_one_scaled_false :
    (6 * (1 : ℝ) / 7) < expectedStackedWidth 1 ∧
      (6 / 7 : ℝ) < expectedStackedWidth 1 / (1 : ℝ) := by
  rw [expectedStackedWidth_one]
  norm_num

end Papers.arxiv_2406_16417
