module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11594.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Strict Boundary Condition and Instability of Non-Periodic Ground States

This module formalizes Section 2 (`main.tex:116–171`) of Głodkowski and Miękisz
(`arXiv:2401.11594v1`):

* equivalence of symmetric word frequency with denominator $2N$ and denominator $2N + 1$
  (`hasWordFrequency_iff_two_mul_add_one`), and exact identification of symmetric window word
  counts with segment word counts (`symmWordCount_eq_segmentWordCount`,
  `symmWordCount_singleton_true`),
* proof that any configuration with word frequency $\xi_w$ violating the strict boundary condition
  for $w$ exhibits arbitrarily large equal-length segment fluctuations
  $n_w(X(S_2)) - n_w(X(S_1)) > C$
  (`exists_unbounded_fluctuations_of_not_hasWordStrictBoundaryCondition`,
  `exists_unbounded_fluctuations_of_not_hasParticleStrictBoundaryCondition`),
* the short-range and long-range power-law interaction energy bounds (equations (2.1) and (2.2),
  `shortRangeBoundaryEnergy_le`, `shortRangeBoundaryEnergy_lt`, `longRangeBoundaryEnergy_lt`,
  `shortRangeBoundaryEnergy_add_longRangeBoundaryEnergy_lt`,
  `tendsto_longRangeBoundaryEnergy_atTop`),
* the explicit two-body patch interaction energy difference `twoBodyPatchEnergyDiff` across a
  finite segment $S_1 = [a_1, a_1 + L)$ and its upper bound by
  `shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L` (`twoBodyPatchEnergyDiff_le`),
* Theorem 2.2 (`instability_of_not_hasParticleStrictBoundaryCondition` and
  `instability_of_not_hasStrictBoundaryCondition`), establishing instability under an arbitrarily
  small chemical potential $\mu > 0$ when $\alpha > 2$.

## Main declarations

* `Papers.arxiv_2401_11594.hasWordFrequency_iff_two_mul_add_one`
* `Papers.arxiv_2401_11594.symmWordCount_singleton_true`
* `Papers.arxiv_2401_11594.exists_unbounded_fluctuations_of_not_hasWordStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.shortRangeBoundaryEnergy_le`
* `Papers.arxiv_2401_11594.shortRangeBoundaryEnergy_lt`
* `Papers.arxiv_2401_11594.summable_longRangeBoundaryTerm`
* `Papers.arxiv_2401_11594.longRangeBoundaryEnergy_lt`
* `Papers.arxiv_2401_11594.shortRangeBoundaryEnergy_add_longRangeBoundaryEnergy_lt`
* `Papers.arxiv_2401_11594.tendsto_longRangeBoundaryEnergy_atTop`
* `Papers.arxiv_2401_11594.twoBodyDistanceEnergyDiff`
* `Papers.arxiv_2401_11594.twoBodyPatchEnergyDiff`
* `Papers.arxiv_2401_11594.twoBodyPatchEnergyDiff_le`
* `Papers.arxiv_2401_11594.patchWordCountDiff_eq_of_subset`
* `Papers.arxiv_2401_11594.patchWordCountDiff_singleton_true`
* `Papers.arxiv_2401_11594.sub_two_mul_le_patchWordCountDiff`
* `Papers.arxiv_2401_11594.instability_of_not_hasWordStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.instability_of_not_hasParticleStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.instability_of_not_hasStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.twoBody_instability_of_not_hasParticleStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.twoBody_instability_of_not_hasStrictBoundaryCondition`

## Source correspondence

* `main.tex`, lines 116–171 (Section 2, Definition 2.1,
  Theorem 2.2, and equations (2.1)–(2.2)).
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology InfiniteWord SymbolicDynamics.FullShift

/-! ### Section 2.1: Word Frequencies, Symmetric Windows, and Unbounded Segment Fluctuations -/

private theorem tendsto_symmWordCount_div_sub (X : ℤ → Bool) (w : List Bool) :
    Tendsto (fun N : ℕ ↦
      (symmWordCount X w N : ℝ) / (2 * (N : ℝ)) -
        (symmWordCount X w N : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [mul_inv, mul_comm] using h1.const_mul (2 : ℝ)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hN1_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    rw [div_sub_div _ _ hN_pos.ne' hN1_pos.ne',
      show (symmWordCount X w N : ℝ) * (2 * (N : ℝ) + 1) -
        2 * (N : ℝ) * (symmWordCount X w N : ℝ) = (symmWordCount X w N : ℝ) by ring]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hN1_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    rw [div_sub_div _ _ hN_pos.ne' hN1_pos.ne',
      show (symmWordCount X w N : ℝ) * (2 * (N : ℝ) + 1) -
        2 * (N : ℝ) * (symmWordCount X w N : ℝ) = (symmWordCount X w N : ℝ) by ring, ← one_div]
    have hle : (symmWordCount X w N : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      exact_mod_cast symmWordCount_le X w N
    calc (symmWordCount X w N : ℝ) / (2 * (N : ℝ) * (2 * (N : ℝ) + 1))
        ≤ (2 * (N : ℝ) + 1) / (2 * (N : ℝ) * (2 * (N : ℝ) + 1)) := by gcongr
      _ = 1 / (2 * (N : ℝ)) := by
        rw [mul_comm (2 * (N : ℝ)), div_mul_eq_div_div, div_self hN1_pos.ne']

/-- Asymptotic word frequency with denominator $2N$ (`HasWordFrequency`, `main.tex:127`) is
equivalent to convergence of the symmetric window ratio with denominator $2N + 1$ (the cardinality
of $[-N, N] \cap \mathbb{Z}$). -/
theorem hasWordFrequency_iff_two_mul_add_one (X : ℤ → Bool) (w : List Bool) (ξ : ℝ) :
    HasWordFrequency X w ξ ↔
      Tendsto (fun N : ℕ ↦ (symmWordCount X w N : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 ξ) := by
  rw [hasWordFrequency_iff]
  have hdiff := tendsto_symmWordCount_div_sub X w
  exact ⟨fun h ↦ by simpa using h.sub hdiff, fun h ↦ by simpa using h.add hdiff⟩

/-- Explicit filter-cardinality formula for `segmentWordCount X w a L` when `w ≠ []`. -/
theorem segmentWordCount_eq_card_filter (X : ℤ → Bool) {w : List Bool} (hw : w ≠ [])
    (a : ℤ) (L : ℕ) :
    segmentWordCount X w a L =
      ((Finset.range (L + 1 - w.length)).filter
        (fun j : ℕ ↦ biSlice X (a + (j : ℤ)) w.length = w)).card := by
  rw [segmentWordCount_def, wordOccCountList_eq_of_ne_nil hw, length_biSlice]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hj
  have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hw
  rw [biSlice_drop, biSlice_take, Nat.min_eq_left (by omega)]

/-- For any nonempty word `w`, the symmetric window count `symmWordCount X w N` on `[-N, N]` equals
the segment word count `segmentWordCount X w (-N) (2 * N + w.length)`. -/
theorem symmWordCount_eq_segmentWordCount (X : ℤ → Bool) {w : List Bool} (hw : w ≠ []) (N : ℕ) :
    symmWordCount X w N = segmentWordCount X w (-(N : ℤ)) (2 * N + w.length) := by
  rw [symmWordCount_def, segmentWordCount_eq_card_filter X hw,
    show 2 * N + w.length + 1 - w.length = 2 * N + 1 by omega]
  symm
  refine Finset.card_bij (fun (j : ℕ) _ ↦ -(N : ℤ) + (j : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    refine ⟨(n + (N : ℤ)).toNat, ⟨by omega, ?_⟩, by omega⟩
    have heq : -(N : ℤ) + (((n + (N : ℤ)).toNat : ℕ) : ℤ) = n := by omega
    rw [heq]; exact hn.2

/-- For the single-site particle word `w = [true]`, `symmWordCount X [true] N` equals
`segmentParticleCount X (-N) (2 * N + 1)`. -/
@[simp]
theorem symmWordCount_singleton_true (X : ℤ → Bool) (N : ℕ) :
    symmWordCount X [true] N = segmentParticleCount X (-(N : ℤ)) (2 * N + 1) := by
  rw [symmWordCount_eq_segmentWordCount X (by simp), List.length_singleton,
    segmentWordCount_singleton_true]

/-- Splitting a segment $[a, a + M + K)$ into $[a, a + M)$ and $[a + M, a + M + K)$ changes the
occurrence count of `w` by at most `w.length`. -/
theorem abs_segmentWordCount_add_sub_le (X : ℤ → Bool) (w : List Bool) (a : ℤ) (M K : ℕ) :
    |(segmentWordCount X w a (M + K) : ℝ) - (segmentWordCount X w a M : ℝ) -
        (segmentWordCount X w (a + (M : ℤ)) K : ℝ)| ≤ (w.length : ℝ) := by
  rw [segmentWordCount_def, segmentWordCount_def, segmentWordCount_def, biSlice_add]
  exact abs_wordOccCountList_append_sub_le w (biSlice X a M) (biSlice X (a + (M : ℤ)) K)

private theorem abs_segmentWordCount_mul_sub_sum_le (X : ℤ → Bool) (w : List Bool)
    (a : ℤ) (m L : ℕ) :
    |(segmentWordCount X w a (m * L) : ℝ) -
        ∑ j ∈ Finset.range m, (segmentWordCount X w (a + ((j * L : ℕ) : ℤ)) L : ℝ)| ≤
      (m : ℝ) * (w.length : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := abs_le.mp (abs_segmentWordCount_add_sub_le X w a (m * L) L)
    have h1 := abs_le.mp ih
    rw [Nat.succ_mul, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_symmWordCount_sub_segmentWordCount_two_mul_le (X : ℤ → Bool)
    {w : List Bool} (hw : w ≠ []) (N : ℕ) :
    |(symmWordCount X w N : ℝ) - (segmentWordCount X w (-(N : ℤ)) (2 * N) : ℝ)| ≤
      2 * (w.length : ℝ) := by
  rw [symmWordCount_eq_segmentWordCount X hw N]
  have h1 := abs_le.mp (abs_segmentWordCount_add_sub_le X w (-(N : ℤ)) (2 * N) w.length)
  have h2 : (0 : ℝ) ≤ (segmentWordCount X w (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) w.length : ℝ) :=
    Nat.cast_nonneg _
  have h3 : (segmentWordCount X w (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) w.length : ℝ) ≤
      (w.length : ℝ) := by
    exact_mod_cast segmentWordCount_le X w (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) w.length
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_segmentWordCount_sub_freq_mul_le_of_diff_le {X : ℤ → Bool} {w : List Bool}
    {ξ C : ℝ} (hw : w ≠ []) (hfreq : HasWordFrequency X w ξ) (hC : 0 ≤ C)
    (hdiff : ∀ (a₁ a₂ : ℤ) (L : ℕ), 1 ≤ L →
      (segmentWordCount X w a₂ L : ℝ) - (segmentWordCount X w a₁ L : ℝ) ≤ C)
    (a : ℤ) (L : ℕ) :
    |(segmentWordCount X w a L : ℝ) - ξ * (L : ℝ)| ≤ C + (w.length : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [segmentWordCount_zero, Nat.cast_zero, mul_zero, sub_self, abs_zero]; positivity
  · have habs_diff : ∀ a' : ℤ,
        |(segmentWordCount X w a' L : ℝ) - (segmentWordCount X w a L : ℝ)| ≤ C := fun a' ↦
      abs_le.mpr ⟨by linarith [hdiff a' a L hL], hdiff a a' L hL⟩
    have hbound_k : ∀ k : ℕ, 1 ≤ k →
        |(L : ℝ) * ((symmWordCount X w (k * L) : ℝ) / (2 * ((k * L : ℕ) : ℝ))) -
            (segmentWordCount X w a L : ℝ)| ≤
          C + (w.length : ℝ) + (w.length : ℝ) / (k : ℝ) := by
      intro k hk
      set a₀ : ℤ := -((k * L : ℕ) : ℤ)
      have hsum_diff :
          |(∑ j ∈ Finset.range (2 * k),
              (segmentWordCount X w (a₀ + ((j * L : ℕ) : ℤ)) L : ℝ)) -
            (2 * (k : ℝ)) * (segmentWordCount X w a L : ℝ)| ≤ (2 * (k : ℝ)) * C := by
        have hrew : (∑ j ∈ Finset.range (2 * k),
              (segmentWordCount X w (a₀ + ((j * L : ℕ) : ℤ)) L : ℝ)) -
            (2 * (k : ℝ)) * (segmentWordCount X w a L : ℝ) =
            ∑ j ∈ Finset.range (2 * k),
              ((segmentWordCount X w (a₀ + ((j * L : ℕ) : ℤ)) L : ℝ) -
                (segmentWordCount X w a L : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
        rw [hrew]
        calc |∑ j ∈ Finset.range (2 * k),
              ((segmentWordCount X w (a₀ + ((j * L : ℕ) : ℤ)) L : ℝ) -
                (segmentWordCount X w a L : ℝ))|
            ≤ ∑ j ∈ Finset.range (2 * k),
                |(segmentWordCount X w (a₀ + ((j * L : ℕ) : ℤ)) L : ℝ) -
                  (segmentWordCount X w a L : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (2 * k), C :=
              Finset.sum_le_sum fun j _ ↦ habs_diff (a₀ + ((j * L : ℕ) : ℤ))
          _ = (2 * (k : ℝ)) * C := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hmul := abs_segmentWordCount_mul_sub_sum_le X w a₀ (2 * k) L
      rw [Nat.mul_assoc] at hmul
      have hcomb :
          |(symmWordCount X w (k * L) : ℝ) -
              (2 * (k : ℝ)) * (segmentWordCount X w a L : ℝ)| ≤
            (2 * (k : ℝ)) * (C + (w.length : ℝ)) + 2 * (w.length : ℝ) := by
        have h1 := abs_le.mp hsum_diff
        have h2 := abs_le.mp hmul
        have h3 := abs_le.mp (abs_symmWordCount_sub_segmentWordCount_two_mul_le X hw (k * L))
        rw [Nat.cast_mul, Nat.cast_ofNat] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hquot :
          (L : ℝ) * ((symmWordCount X w (k * L) : ℝ) / (2 * ((k * L : ℕ) : ℝ))) -
            (segmentWordCount X w a L : ℝ) =
          ((symmWordCount X w (k * L) : ℝ) -
            (2 * (k : ℝ)) * (segmentWordCount X w a L : ℝ)) / (2 * (k : ℝ)) := by
        rw [Nat.cast_mul]; field_simp [hk_pos.ne', hL_pos.ne']
      rw [hquot, abs_div, abs_of_pos h2k_pos]
      calc |(symmWordCount X w (k * L) : ℝ) -
              (2 * (k : ℝ)) * (segmentWordCount X w a L : ℝ)| / (2 * (k : ℝ))
          ≤ ((2 * (k : ℝ)) * (C + (w.length : ℝ)) + 2 * (w.length : ℝ)) / (2 * (k : ℝ)) := by
            gcongr
        _ = C + (w.length : ℝ) + (w.length : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne']
    have hmul_atTop : Tendsto (fun k : ℕ ↦ k * L) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hL) tendsto_id
    have hfreq_tendsto := hasWordFrequency_iff.mp hfreq
    have h_lhs : Tendsto (fun k : ℕ ↦
        |(L : ℝ) * ((symmWordCount X w (k * L) : ℝ) / (2 * ((k * L : ℕ) : ℝ))) -
          (segmentWordCount X w a L : ℝ)|) atTop
        (𝓝 (|(L : ℝ) * ξ - (segmentWordCount X w a L : ℝ)|)) :=
      (((hfreq_tendsto.comp hmul_atTop).const_mul (L : ℝ)).sub_const _).abs
    have h_rhs : Tendsto (fun k : ℕ ↦ C + (w.length : ℝ) + (w.length : ℝ) / (k : ℝ))
        atTop (𝓝 (C + (w.length : ℝ))) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (w.length : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (w.length : ℝ)
      simpa using tendsto_const_nhds.add hdiv
    have hle := le_of_tendsto_of_tendsto h_lhs h_rhs (eventually_ge_atTop 1 |>.mono hbound_k)
    rwa [abs_sub_comm, mul_comm (L : ℝ) ξ] at hle

/-- If `X` has asymptotic frequency for a nonempty word `w` and does not satisfy
`HasWordStrictBoundaryCondition X w`, then for every $C > 0$ there exist two segments
$S_1 = [a_1, a_1 + L)$ and $S_2 = [a_2, a_2 + L)$ of positive length $L \ge 1$ such that
$n_w(X(S_2)) - n_w(X(S_1)) > C$ (`main.tex:148–150`). -/
theorem exists_unbounded_fluctuations_of_not_hasWordStrictBoundaryCondition
    {X : ℤ → Bool} {w : List Bool} (hw : w ≠ [])
    (hfreq : ∃ ξ : ℝ, HasWordFrequency X w ξ)
    (hnot : ¬ HasWordStrictBoundaryCondition X w) :
    ∀ C > (0 : ℝ), ∃ (a₁ a₂ : ℤ) (L : ℕ),
      1 ≤ L ∧ C < (segmentWordCount X w a₂ L : ℝ) - (segmentWordCount X w a₁ L : ℝ) := by
  rcases hfreq with ⟨ξ, hξ⟩
  intro C hC
  by_contra! hle
  apply hnot
  rw [hasWordStrictBoundaryCondition_iff]
  refine ⟨ξ, hξ, C + (w.length : ℝ) + 1, by positivity, fun a L ↦ ?_⟩
  linarith [abs_segmentWordCount_sub_freq_mul_le_of_diff_le hw hξ hC.le hle a L]

/-- One-body particle specialization (`main.tex:148–150`): if `X` has particle frequency and does
not satisfy `HasParticleStrictBoundaryCondition X`, then for every $C > 0$ there exist two
equal-length segments $S_1 = [a_1, a_1 + L)$ and $S_2 = [a_2, a_2 + L)$ with $L \ge 1$ such that
$n(X(S_2)) - n(X(S_1)) > C$. -/
theorem exists_unbounded_fluctuations_of_not_hasParticleStrictBoundaryCondition
    {X : ℤ → Bool} (hfreq : ∃ ξ : ℝ, HasWordFrequency X [true] ξ)
    (hnot : ¬ HasParticleStrictBoundaryCondition X) :
    ∀ C > (0 : ℝ), ∃ (a₁ a₂ : ℤ) (L : ℕ),
      1 ≤ L ∧ C < (segmentParticleCount X a₂ L : ℝ) - (segmentParticleCount X a₁ L : ℝ) := by
  rw [hasParticleStrictBoundaryCondition_def] at hnot
  intro C hC
  rcases exists_unbounded_fluctuations_of_not_hasWordStrictBoundaryCondition
      (by simp) hfreq hnot C hC with ⟨a₁, a₂, L, hL, hlt⟩
  simp only [segmentWordCount_singleton_true] at hlt
  exact ⟨a₁, a₂, L, hL, hlt⟩

/-! ### Section 2.2: Short-Range and Long-Range Power-Law Energy Bounds (Equations (2.1)–(2.2)) -/

private theorem rpow_step_shortRange {α r : ℝ} (hα : 2 < α) (hr : 1 ≤ r) :
    (r + 1) / (r + 1) ^ α <
      (r + 1) ^ (2 - α) / (2 - α) - r ^ (2 - α) / (2 - α) := by
  have h2α : 2 - α ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Icc r (r + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (2 - α) / (2 - α)) (x ^ (1 - α)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd := (Real.hasDerivAt_rpow_const (p := 2 - α) (Or.inl hx_pos.ne')).div_const (2 - α)
    rwa [show 2 - α - 1 = 1 - α by ring, mul_div_cancel_left₀ _ h2α] at hd
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 - α) / (2 - α)) (fun x ↦ x ^ (1 - α))
      (by linarith : r < r + 1) (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc, hslope⟩
  rw [add_sub_cancel_left, div_one] at hslope
  have hc_pos : 0 < c := by linarith [hc.1]
  have hr1_pos : 0 < r + 1 := by linarith
  rw [← hslope, show (r + 1) / (r + 1) ^ α = ((r + 1) ^ (α - 1))⁻¹ by
      rw [← Real.rpow_neg hr1_pos.le, show -(α - 1) = 1 - α by ring,
        Real.rpow_sub hr1_pos, Real.rpow_one],
    show c ^ (1 - α) = (c ^ (α - 1))⁻¹ by
      rw [← Real.rpow_neg hc_pos.le, show -(α - 1) = 1 - α by ring]]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hc_pos (α - 1))
    (Real.rpow_lt_rpow hc_pos.le hc.2 (by linarith))

/-- Equation (2.1) (`main.tex:163`): for $\alpha > 2$ and $L \ge 1$,
$$E_1(L, \alpha) = 2 \sum_{r=1}^L \frac{r}{r^\alpha} \le \frac{2}{2 - \alpha} L^{2 - \alpha} + 2 -
\frac{2}{2 - \alpha} \le \frac{2(\alpha - 1)}{\alpha - 2}.$$ -/
theorem shortRangeBoundaryEnergy_le {α : ℝ} (hα : 2 < α) {L : ℕ} (hL : 1 ≤ L) :
    shortRangeBoundaryEnergy α L ≤
      2 / (2 - α) * (L : ℝ) ^ (2 - α) + 2 - 2 / (2 - α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero => simp [shortRangeBoundaryEnergy_def]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [shortRangeBoundaryEnergy_def] at ih' ⊢
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add]
    have hstep := rpow_step_shortRange hα (r := ((1 + k : ℕ) : ℝ)) (by exact_mod_cast (by omega))
    have hcast : ((1 + k + 1 : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((1 + (k + 1) : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    have hrew1 : 2 / (2 - α) * (((1 + k : ℕ) : ℝ) + 1) ^ (2 - α) =
        2 * ((((1 + k : ℕ) : ℝ) + 1) ^ (2 - α) / (2 - α)) := by ring
    have hrew2 : 2 / (2 - α) * ((1 + k : ℕ) : ℝ) ^ (2 - α) =
        2 * (((1 + k : ℕ) : ℝ) ^ (2 - α) / (2 - α)) := by ring
    linarith

/-- Strict form of equation (2.1) (`main.tex:163`) for $L \ge 2$:
$$E_1(L, \alpha) < \frac{2}{2 - \alpha} L^{2 - \alpha} + 2 - \frac{2}{2 - \alpha}.$$ -/
theorem shortRangeBoundaryEnergy_lt_of_two_le {α : ℝ} (hα : 2 < α) {L : ℕ} (hL : 2 ≤ L) :
    shortRangeBoundaryEnergy α L <
      2 / (2 - α) * (L : ℝ) ^ (2 - α) + 2 - 2 / (2 - α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  have h1 : 1 ≤ 1 + k := by omega
  have ih := shortRangeBoundaryEnergy_le hα h1
  rw [shortRangeBoundaryEnergy_def] at ih ⊢
  rw [show 2 + k = 1 + k + 1 by omega,
    show Finset.Icc 1 (1 + k + 1) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), mul_add]
  have hstep := rpow_step_shortRange hα (r := ((1 + k : ℕ) : ℝ)) (by exact_mod_cast h1)
  rw [show ((1 + k + 1 : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) + 1 by push_cast; ring]
  have hrew1 : 2 / (2 - α) * (((1 + k : ℕ) : ℝ) + 1) ^ (2 - α) =
      2 * ((((1 + k : ℕ) : ℝ) + 1) ^ (2 - α) / (2 - α)) := by ring
  have hrew2 : 2 / (2 - α) * ((1 + k : ℕ) : ℝ) ^ (2 - α) =
      2 * (((1 + k : ℕ) : ℝ) ^ (2 - α) / (2 - α)) := by ring
  linarith

/-- Uniform strict upper bound on `shortRangeBoundaryEnergy α L` (`main.tex:163`) for $\alpha > 2$
and all $L \ge 1$:
$$E_1(L, \alpha) \le \frac{2}{2 - \alpha} L^{2 - \alpha} + 2 - \frac{2}{2 - \alpha} <
\frac{2(\alpha - 1)}{\alpha - 2}.$$ -/
theorem shortRangeBoundaryEnergy_lt {α : ℝ} (hα : 2 < α) {L : ℕ} (hL : 1 ≤ L) :
    shortRangeBoundaryEnergy α L < 2 * (α - 1) / (α - 2) := by
  have hle := shortRangeBoundaryEnergy_le hα hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hneg : 2 / (2 - α) * (L : ℝ) ^ (2 - α) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg two_pos (by linarith))
      (Real.rpow_pos_of_pos hL_pos (2 - α))
  have heq : 2 - 2 / (2 - α) = 2 * (α - 1) / (α - 2) := by
    have : 2 - α ≠ 0 := by linarith
    have : α - 2 ≠ 0 := by linarith
    field_simp; ring
  linarith

private theorem rpow_step_longRange {α r : ℝ} (hα : 1 < α) (hr : 1 ≤ r) :
    1 / (r + 1) ^ α < (r ^ (1 - α) - (r + 1) ^ (1 - α)) / (α - 1) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Icc r (r + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx_pos.ne')).div_const (1 - α)
    rwa [show 1 - α - 1 = -α by ring, mul_div_cancel_left₀ _ h1α] at hd
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α) / (1 - α)) (fun x ↦ x ^ (-α))
      (by linarith : r < r + 1) (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc, hslope⟩
  rw [add_sub_cancel_left, div_one] at hslope
  have hrew : (r + 1) ^ (1 - α) / (1 - α) - r ^ (1 - α) / (1 - α) =
      (r ^ (1 - α) - (r + 1) ^ (1 - α)) / (α - 1) := by
    have : α - 1 ≠ 0 := by linarith
    field_simp; ring
  have hc_pos : 0 < c := by linarith [hc.1]
  rw [← hrew, ← hslope, one_div, Real.rpow_neg hc_pos.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hc_pos α)
    (Real.rpow_lt_rpow hc_pos.le hc.2 (by linarith))

private theorem sum_range_longRange_tail_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / ((M + 1 + j : ℕ) : ℝ) ^ α ≤
      ((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := rpow_step_longRange hα (r := ((M + N : ℕ) : ℝ)) (by exact_mod_cast (by omega))
    rw [show ((M + 1 + N : ℕ) : ℝ) = ((M + N : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((M + (N + 1) : ℕ) : ℝ) = ((M + N : ℕ) : ℝ) + 1 by push_cast; ring]
    have hdiv : ((M : ℝ) ^ (1 - α) - (((M + N : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) =
        ((M : ℝ) ^ (1 - α) - ((M + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) +
          (((M + N : ℕ) : ℝ) ^ (1 - α) - (((M + N : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) := by ring
    linarith

private theorem summable_longRange_tail {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun j : ℕ ↦ 1 / ((M + 1 + j : ℕ) : ℝ) ^ α) := by
  refine summable_of_sum_range_le (c := (M : ℝ) ^ (1 - α) / (α - 1))
    (fun _ ↦ by positivity) (fun N ↦ ?_)
  have h1 := sum_range_longRange_tail_le hα hM N
  have hpos : 0 ≤ ((M + N : ℕ) : ℝ) ^ (1 - α) / (α - 1) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
  rw [sub_div] at h1; linarith

private theorem tsum_longRange_tail_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    (∑' j : ℕ, 1 / ((M + 1 + j : ℕ) : ℝ) ^ α) ≤ (M : ℝ) ^ (1 - α) / (α - 1) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (fun N ↦ ?_)
  have h1 := sum_range_longRange_tail_le hα hM N
  have hpos : 0 ≤ ((M + N : ℕ) : ℝ) ^ (1 - α) / (α - 1) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
  rw [sub_div] at h1; linarith

/-- For $\alpha > 1$ and $L \ge 1$, the long-range tail series $\sum_{k=0}^\infty (L + k)^{-\alpha}$
is summable (`main.tex:167`). -/
theorem summable_longRangeBoundaryTerm {α : ℝ} (hα : 1 < α) {L : ℕ} (hL : 1 ≤ L) :
    Summable (fun k : ℕ ↦ 1 / ((L + k : ℕ) : ℝ) ^ α) := by
  rw [← summable_nat_add_iff 1, show (fun k : ℕ ↦ 1 / ((L + (k + 1) : ℕ) : ℝ) ^ α) =
      (fun k : ℕ ↦ 1 / ((L + 1 + k : ℕ) : ℝ) ^ α) by
    ext k; rw [show L + (k + 1) = L + 1 + k by omega]]
  exact summable_longRange_tail hα hL

/-- Strict tail series comparison (`main.tex:167`): for $\alpha > 1$ and $L \ge 1$,
$$\sum_{k=0}^\infty \frac{1}{(L + k)^\alpha} < \frac{L^{1 - \alpha}}{\alpha - 1} +
\frac{1}{L^\alpha}.$$ -/
theorem tsum_longRangeBoundaryTerm_lt {α : ℝ} (hα : 1 < α) {L : ℕ} (hL : 1 ≤ L) :
    (∑' k : ℕ, 1 / ((L + k : ℕ) : ℝ) ^ α) <
      (L : ℝ) ^ (1 - α) / (α - 1) + 1 / (L : ℝ) ^ α := by
  rw [(summable_longRangeBoundaryTerm hα hL).tsum_eq_zero_add,
    show (fun k : ℕ ↦ 1 / ((L + (k + 1) : ℕ) : ℝ) ^ α) =
      (fun k : ℕ ↦ 1 / ((L + 1 + k : ℕ) : ℝ) ^ α) by
        ext k; rw [show L + (k + 1) = L + 1 + k by omega],
    (summable_longRange_tail hα hL).tsum_eq_zero_add]
  have htail : (∑' k : ℕ, 1 / ((L + 1 + (k + 1) : ℕ) : ℝ) ^ α) ≤
      ((L + 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1) := by
    have h2 := tsum_longRange_tail_le hα (M := L + 1) (by omega)
    rwa [show (fun k : ℕ ↦ 1 / ((L + 1 + (k + 1) : ℕ) : ℝ) ^ α) =
        (fun k : ℕ ↦ 1 / ((L + 1 + 1 + k : ℕ) : ℝ) ^ α) by
      ext k; rw [show L + 1 + (k + 1) = L + 1 + 1 + k by omega]]
  have hstep := rpow_step_longRange hα (r := (L : ℝ)) (by exact_mod_cast hL)
  rw [show ((L + 1 + 0 : ℕ) : ℝ) = (L : ℝ) + 1 by push_cast; ring,
    show ((L + 0 : ℕ) : ℝ) = (L : ℝ) by push_cast; ring]
  rw [show ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 by push_cast; ring] at htail
  rw [sub_div] at hstep; linarith

/-- Equation (2.2) (`main.tex:167`): for $\alpha > 2$ and $L \ge 1$,
$$E_2(L, \alpha) = 2 L \sum_{k=0}^\infty \frac{1}{(L + k)^\alpha} <
\frac{2}{\alpha - 1} L^{2 - \alpha} + 2 L^{1 - \alpha}.$$ -/
theorem longRangeBoundaryEnergy_lt_rpow {α : ℝ} (hα : 2 < α) {L : ℕ} (hL : 1 ≤ L) :
    longRangeBoundaryEnergy α L <
      2 / (α - 1) * (L : ℝ) ^ (2 - α) + 2 * (L : ℝ) ^ (1 - α) := by
  rw [longRangeBoundaryEnergy_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmul : 2 * (L : ℝ) * (∑' k : ℕ, 1 / ((L + k : ℕ) : ℝ) ^ α) <
      2 * (L : ℝ) * ((L : ℝ) ^ (1 - α) / (α - 1) + 1 / (L : ℝ) ^ α) :=
    mul_lt_mul_of_pos_left (tsum_longRangeBoundaryTerm_lt (by linarith) hL) (by positivity)
  refine hmul.trans_eq ?_
  have hr1 : (L : ℝ) * (L : ℝ) ^ (1 - α) = (L : ℝ) ^ (2 - α) := by
    rw [← Real.rpow_one_add' hL_pos.le (by linarith)]; congr 1; ring
  have hr2 : (L : ℝ) * (1 / (L : ℝ) ^ α) = (L : ℝ) ^ (1 - α) := by
    calc (L : ℝ) * (1 / (L : ℝ) ^ α)
        = (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ α := by rw [Real.rpow_one, mul_one_div]
      _ = (L : ℝ) ^ (1 - α) := (Real.rpow_sub hL_pos 1 α).symm
  calc 2 * (L : ℝ) * ((L : ℝ) ^ (1 - α) / (α - 1) + 1 / (L : ℝ) ^ α)
      = 2 / (α - 1) * ((L : ℝ) * (L : ℝ) ^ (1 - α)) +
          2 * ((L : ℝ) * (1 / (L : ℝ) ^ α)) := by ring
    _ = 2 / (α - 1) * (L : ℝ) ^ (2 - α) + 2 * (L : ℝ) ^ (1 - α) := by rw [hr1, hr2]

/-- Equation (2.2) uniform upper bound (`main.tex:167`): for $\alpha > 2$ and $L \ge 1$,
$$E_2(L, \alpha) < \frac{2}{\alpha - 1} L^{2 - \alpha} + 2 L^{1 - \alpha} \le
\frac{2\alpha}{\alpha - 1}.$$ -/
theorem longRangeBoundaryEnergy_lt {α : ℝ} (hα : 2 < α) {L : ℕ} (hL : 1 ≤ L) :
    longRangeBoundaryEnergy α L < 2 * α / (α - 1) := by
  refine (longRangeBoundaryEnergy_lt_rpow hα hL).trans_le ?_
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hr1 : (L : ℝ) ^ (2 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL_ge (by linarith)
  have hr2 : (L : ℝ) ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL_ge (by linarith)
  have hpos : 0 < 2 / (α - 1) := div_pos two_pos (by linarith)
  calc 2 / (α - 1) * (L : ℝ) ^ (2 - α) + 2 * (L : ℝ) ^ (1 - α)
      ≤ 2 / (α - 1) * 1 + 2 * 1 := by gcongr
    _ = 2 * α / (α - 1) := by
        have : α - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- Combined uniform boundary energy bound (`main.tex:163–170`): for $\alpha > 2$ and all $L \ge 1$,
$$E_1(L, \alpha) + E_2(L, \alpha) < \frac{2(\alpha - 1)}{\alpha - 2} +
\frac{2\alpha}{\alpha - 1}.$$ -/
theorem shortRangeBoundaryEnergy_add_longRangeBoundaryEnergy_lt {α : ℝ} (hα : 2 < α)
    {L : ℕ} (hL : 1 ≤ L) :
    shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L <
      2 * (α - 1) / (α - 2) + 2 * α / (α - 1) :=
  add_lt_add (shortRangeBoundaryEnergy_lt hα hL) (longRangeBoundaryEnergy_lt hα hL)

theorem longRangeBoundaryEnergy_nonneg (α : ℝ) (L : ℕ) :
    0 ≤ longRangeBoundaryEnergy α L := by
  rw [longRangeBoundaryEnergy_def]
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- As the segment length $L \to \infty$, the long-range boundary interaction energy
$E_2(L, \alpha)$ tends to $0$ for $\alpha > 2$ (`main.tex:167`). -/
theorem tendsto_longRangeBoundaryEnergy_atTop {α : ℝ} (hα : 2 < α) :
    Tendsto (longRangeBoundaryEnergy α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (2 - α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < α - 2)).comp tendsto_natCast_atTop_atTop
      |>.congr fun L ↦ by simp [show -(α - 2) = 2 - α by ring]
  have h2 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp tendsto_natCast_atTop_atTop
      |>.congr fun L ↦ by simp [show -(α - 1) = 1 - α by ring]
  have hupper : Tendsto
      (fun L : ℕ ↦ 2 / (α - 1) * (L : ℝ) ^ (2 - α) + 2 * (L : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2 / (α - 1))).add (h2.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (longRangeBoundaryEnergy_nonneg α)) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact (longRangeBoundaryEnergy_lt_rpow hα hL).le

/-! ### Section 2.3: Explicit Two-Body Patch Interaction Energy Bound -/

/-- The net two-body interaction energy difference at distance $r \ge 1$ when replacing $X$ by the
patch excitation $Y = \mathrm{patchExcitation}\ X\ a_1\ a_2\ L$ on $S_1 = [a_1, a_1 + L)$
(`main.tex:157–168`). Only pairs $(i, i + r)$ with $i \in [a_1 - r, a_1 + L)$ can intersect
$S_1$. -/
noncomputable def twoBodyDistanceEnergyDiff (V : ℕ → Bool → Bool → ℝ) (X : ℤ → Bool)
    (a₁ a₂ : ℤ) (L r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ)),
    (V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
      V r (X i) (X (i + (r : ℤ))))

theorem twoBodyDistanceEnergyDiff_def (V : ℕ → Bool → Bool → ℝ) (X : ℤ → Bool)
    (a₁ a₂ : ℤ) (L r : ℕ) :
    twoBodyDistanceEnergyDiff V X a₁ a₂ L r =
      ∑ i ∈ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ)),
        (V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
          V r (X i) (X (i + (r : ℤ)))) := by
  rfl

/-- Outside the finite interval $[a_1 - r, a_1 + L)$, every distance-$r$ pair $(i, i + r)$ lies
entirely outside $S_1 = [a_1, a_1 + L)$ and therefore contributes zero interaction energy
difference. -/
theorem twoBodyPairEnergyDiff_eq_zero_of_not_mem (V : ℕ → Bool → Bool → ℝ) (X : ℤ → Bool)
    (a₁ a₂ : ℤ) (L r : ℕ) {i : ℤ} (hi : i ∉ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ))) :
    V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
      V r (X i) (X (i + (r : ℤ))) = 0 := by
  simp only [Finset.mem_Ico] at hi
  rw [patchExcitation_of_not_mem X a₁ a₂ L (by omega),
    patchExcitation_of_not_mem X a₁ a₂ L (by omega), sub_self]

private theorem twoBodyDistanceEnergyDiff_le_card_mul {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool}
    {α : ℝ} (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (a₁ a₂ : ℤ) (L : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (B : Finset ℤ)
    (hzero : ∀ i ∈ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ)), i ∉ B →
      V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
        V r (X i) (X (i + (r : ℤ))) = 0) :
    twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤ (B.card : ℝ) * (1 / (r : ℝ) ^ α) := by
  rw [twoBodyDistanceEnergyDiff_def]
  calc ∑ i ∈ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ)),
          (V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
            V r (X i) (X (i + (r : ℤ))))
      = ∑ i ∈ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ)) ∩ B,
          (V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
            V r (X i) (X (i + (r : ℤ)))) := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        exact fun i hi hnot ↦ hzero i hi fun hB ↦ hnot (Finset.mem_inter.mpr ⟨hi, hB⟩)
    _ ≤ ∑ i ∈ B,
          (V r (patchExcitation X a₁ a₂ L i) (patchExcitation X a₁ a₂ L (i + (r : ℤ))) -
            V r (X i) (X (i + (r : ℤ)))) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦ ?_
        rw [hX_gs r hr1 i, sub_zero]; exact hV_nonneg r hr1 _ _
    _ ≤ ∑ _i ∈ B, (1 / (r : ℝ) ^ α) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hX_gs r hr1 i, sub_zero]; exact hV_le r hr1 _ _
    _ = (B.card : ℝ) * (1 / (r : ℝ) ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Short-range distance-$r$ energy bound ($1 \le r \le L$, `main.tex:158–163`): pairs $(i, i + r)$
strictly inside $S_1$ are copied from $X(S_2)$ and therefore have zero interaction energy, leaving
at most $2r$ boundary-crossing pairs. -/
theorem twoBodyDistanceEnergyDiff_le_shortRange {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool}
    {α : ℝ} (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (a₁ a₂ : ℤ) {L r : ℕ} (hr1 : 1 ≤ r) :
    twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤ 2 * ((r : ℝ) / (r : ℝ) ^ α) := by
  set B := Finset.Ico (a₁ - (r : ℤ)) a₁ ∪ Finset.Ico (a₁ + (L : ℤ) - (r : ℤ)) (a₁ + (L : ℤ))
  have h1 : twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤ (B.card : ℝ) * (1 / (r : ℝ) ^ α) := by
    refine twoBodyDistanceEnergyDiff_le_card_mul hV_nonneg hV_le hX_gs a₁ a₂ L hr1 B
      fun i hi hnotB ↦ ?_
    simp only [B, Finset.mem_union, Finset.mem_Ico] at hi hnotB
    rw [patchExcitation_of_mem X a₁ a₂ L (by omega) (by omega),
      patchExcitation_of_mem X a₁ a₂ L (by omega) (by omega),
      show a₂ + (i + (r : ℤ) - a₁) = a₂ + (i - a₁) + (r : ℤ) by ring,
      hX_gs r hr1 (a₂ + (i - a₁)), hX_gs r hr1 i, sub_self]
  have hcard : B.card ≤ 2 * r :=
    (Finset.card_union_le _ _).trans_eq (by rw [Int.card_Ico, Int.card_Ico]; omega)
  have hr_nonneg : (0 : ℝ) ≤ 1 / (r : ℝ) ^ α := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1; positivity
  calc twoBodyDistanceEnergyDiff V X a₁ a₂ L r
      ≤ (B.card : ℝ) * (1 / (r : ℝ) ^ α) := h1
    _ ≤ ((2 * r : ℕ) : ℝ) * (1 / (r : ℝ) ^ α) := by gcongr
    _ = 2 * ((r : ℝ) / (r : ℝ) ^ α) := by push_cast; ring

/-- Long-range distance-$r$ energy bound ($r \ge 1$, `main.tex:159–167`): at most $2L$ pairs of
distance $r$ have an endpoint in $S_1 = [a_1, a_1 + L)$. -/
theorem twoBodyDistanceEnergyDiff_le_longRange {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool}
    {α : ℝ} (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (a₁ a₂ : ℤ) (L : ℕ) {r : ℕ} (hr1 : 1 ≤ r) :
    twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤ 2 * (L : ℝ) * (1 / (r : ℝ) ^ α) := by
  set B := Finset.Ico a₁ (a₁ + (L : ℤ)) ∪ Finset.Ico (a₁ - (r : ℤ)) (a₁ + (L : ℤ) - (r : ℤ))
  have h1 : twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤ (B.card : ℝ) * (1 / (r : ℝ) ^ α) := by
    refine twoBodyDistanceEnergyDiff_le_card_mul hV_nonneg hV_le hX_gs a₁ a₂ L hr1 B
      fun i hi hnotB ↦ ?_
    simp only [B, Finset.mem_union, Finset.mem_Ico] at hi hnotB
    rw [patchExcitation_of_not_mem X a₁ a₂ L (by omega),
      patchExcitation_of_not_mem X a₁ a₂ L (by omega), sub_self]
  have hcard : B.card ≤ 2 * L :=
    (Finset.card_union_le _ _).trans_eq (by rw [Int.card_Ico, Int.card_Ico]; omega)
  have hr_nonneg : (0 : ℝ) ≤ 1 / (r : ℝ) ^ α := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1; positivity
  calc twoBodyDistanceEnergyDiff V X a₁ a₂ L r
      ≤ (B.card : ℝ) * (1 / (r : ℝ) ^ α) := h1
    _ ≤ ((2 * L : ℕ) : ℝ) * (1 / (r : ℝ) ^ α) := by gcongr
    _ = 2 * (L : ℝ) * (1 / (r : ℝ) ^ α) := by push_cast; ring

/-- Total two-body interaction energy difference across all pair distances $r \ge 1$ when patching
$X(S_2)$ into $S_1 = [a_1, a_1 + L)$, split into short-range distances $1 \le r \le L$ and
long-range distances $r = L + 1 + k$ ($k \ge 0$) (`main.tex:158–168`). -/
noncomputable def twoBodyPatchEnergyDiff (V : ℕ → Bool → Bool → ℝ) (X : ℤ → Bool)
    (a₁ a₂ : ℤ) (L : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 L, twoBodyDistanceEnergyDiff V X a₁ a₂ L r +
    ∑' k : ℕ, twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k)

theorem twoBodyPatchEnergyDiff_def (V : ℕ → Bool → Bool → ℝ) (X : ℤ → Bool)
    (a₁ a₂ : ℤ) (L : ℕ) :
    twoBodyPatchEnergyDiff V X a₁ a₂ L =
      ∑ r ∈ Finset.Icc 1 L, twoBodyDistanceEnergyDiff V X a₁ a₂ L r +
        ∑' k : ℕ, twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k) := by
  rfl

/-- For any non-frustrated two-body interaction $0 \le V_r(u, v) \le 1 / r^\alpha$ ($\alpha > 1$)
on which $X$ has zero interaction energy ($V_r(X(i), X(i + r)) = 0$), the two-body energy increase
of $Y = \mathrm{patchExcitation}\ X\ a_1\ a_2\ L$ is bounded above by
`shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L` (`main.tex:158–168`). -/
theorem twoBodyPatchEnergyDiff_le {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool} {α : ℝ}
    (hα : 1 < α)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (a₁ a₂ : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    twoBodyPatchEnergyDiff V X a₁ a₂ L ≤
      shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L := by
  rw [twoBodyPatchEnergyDiff_def, shortRangeBoundaryEnergy_def, longRangeBoundaryEnergy_def]
  have hshort :
      ∑ r ∈ Finset.Icc 1 L, twoBodyDistanceEnergyDiff V X a₁ a₂ L r ≤
        2 * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) / (r : ℝ) ^ α := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦
      twoBodyDistanceEnergyDiff_le_shortRange hV_nonneg hV_le hX_gs a₁ a₂ (Finset.mem_Icc.mp hr).1
  have hterm_le : ∀ k : ℕ,
      twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k) ≤
        2 * (L : ℝ) * (1 / ((L + k : ℕ) : ℝ) ^ α) := by
    intro k
    refine (twoBodyDistanceEnergyDiff_le_longRange hV_nonneg hV_le hX_gs a₁ a₂ L
      (r := L + 1 + k) (by omega)).trans ?_
    have hpos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_cast : ((L + k : ℕ) : ℝ) ≤ ((L + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hrpow : ((L + k : ℕ) : ℝ) ^ α ≤ ((L + 1 + k : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow hpos.le hle_cast (by linarith)
    gcongr
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k) := by
    intro k; rw [twoBodyDistanceEnergyDiff_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hX_gs (L + 1 + k) (by omega) i, sub_zero]; exact hV_nonneg (L + 1 + k) (by omega) _ _
  have hsum_dom : Summable (fun k : ℕ ↦ 2 * (L : ℝ) * (1 / ((L + k : ℕ) : ℝ) ^ α)) :=
    (summable_longRangeBoundaryTerm hα hL).mul_left (2 * (L : ℝ))
  have hsum_diff : Summable (fun k : ℕ ↦ twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k)) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hsum_dom
  have hlong : (∑' k : ℕ, twoBodyDistanceEnergyDiff V X a₁ a₂ L (L + 1 + k)) ≤
      2 * (L : ℝ) * ∑' k : ℕ, 1 / ((L + k : ℕ) : ℝ) ^ α := by
    rw [← tsum_mul_left]; exact hsum_diff.tsum_le_tsum hterm_le hsum_dom
  exact add_le_add hshort hlong

/-! ### Section 2.4: Exact $\mathbb{Z}$-Wide Word-Count Change and Theorem 2.2 -/

/-- For any finite set `T : Finset ℤ` containing the full support window
`[a₁ - (w.length - 1), a₁ + L)`, `patchWordCountDiff X w a₁ a₂ L` equals the difference of
occurrences of `w` in `patchExcitation X a₁ a₂ L` and `X` over `T`. -/
theorem patchWordCountDiff_eq_of_subset (X : ℤ → Bool) (w : List Bool) (a₁ a₂ : ℤ) (L : ℕ)
    {T : Finset ℤ}
    (hT : Finset.Ico (a₁ - ((w.length - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ)) ⊆ T) :
    patchWordCountDiff X w a₁ a₂ L =
      ((T.filter (fun n : ℤ ↦ biSlice (patchExcitation X a₁ a₂ L) n w.length = w)).card : ℤ) -
        ((T.filter (fun n : ℤ ↦ biSlice X n w.length = w)).card : ℤ) := by
  set S := Finset.Ico (a₁ - ((w.length - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))
  set Y := patchExcitation X a₁ a₂ L
  have hYsplit : (T.filter (fun n : ℤ ↦ biSlice Y n w.length = w)).card =
      (S.filter (fun n : ℤ ↦ biSlice Y n w.length = w)).card +
        ((T \ S).filter (fun n : ℤ ↦ biSlice Y n w.length = w)).card := by
    have hunion : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hT).symm
    conv_lhs => rw [hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have hXsplit : (T.filter (fun n : ℤ ↦ biSlice X n w.length = w)).card =
      (S.filter (fun n : ℤ ↦ biSlice X n w.length = w)).card +
        ((T \ S).filter (fun n : ℤ ↦ biSlice X n w.length = w)).card := by
    have hunion : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hT).symm
    conv_lhs => rw [hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have hrest : (T \ S).filter (fun n : ℤ ↦ biSlice Y n w.length = w) =
      (T \ S).filter (fun n : ℤ ↦ biSlice X n w.length = w) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [Finset.mem_sdiff] at hn
    rw [biSlice_patchExcitation_eq_of_not_mem X a₁ a₂ L w.length hn.2]
  rw [patchWordCountDiff_def, hYsplit, hXsplit, hrest]
  push_cast
  ring

private theorem segmentWordCount_eq_card_Ico_filter (X : ℤ → Bool) {w : List Bool} (hw : w ≠ [])
    (a : ℤ) (L : ℕ) :
    segmentWordCount X w a L =
      ((Finset.Ico a (a + ((L + 1 - w.length : ℕ) : ℤ))).filter
        (fun n : ℤ ↦ biSlice X n w.length = w)).card := by
  rw [segmentWordCount_eq_card_filter X hw a L]
  refine Finset.card_bij (fun (j : ℕ) _ ↦ a + (j : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    refine ⟨(n - a).toNat, ⟨by omega, ?_⟩, by omega⟩
    have heq : a + (((n - a).toNat : ℕ) : ℤ) = n := by omega
    rw [heq]; exact hn.2

/-- For the single-particle word `w = [true]`, there are no boundary-straddling occurrences, so
`patchWordCountDiff X [true] a₁ a₂ L` equals the exact particle-count difference
`segmentParticleCount X a₂ L - segmentParticleCount X a₁ L`. -/
@[simp]
theorem patchWordCountDiff_singleton_true (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) :
    patchWordCountDiff X [true] a₁ a₂ L =
      (segmentParticleCount X a₂ L : ℤ) - (segmentParticleCount X a₁ L : ℤ) := by
  rw [patchWordCountDiff_def]
  have h1 : segmentParticleCount X a₂ L =
      segmentWordCount (patchExcitation X a₁ a₂ L) [true] a₁ L := by
    rw [segmentWordCount_patchExcitation_self, segmentWordCount_singleton_true]
  have h2 : segmentParticleCount X a₁ L = segmentWordCount X [true] a₁ L := by
    rw [segmentWordCount_singleton_true]
  rw [h1, h2, segmentWordCount_eq_card_Ico_filter _ (by simp),
    segmentWordCount_eq_card_Ico_filter _ (by simp)]
  simp

/-- Lower bound on the exact $\mathbb{Z}$-wide word-count change of a patch excitation:
at most `2 * (w.length - 1)` occurrences of `w` straddling the two endpoints of `[a₁, a₁ + L)`
can be lost, so
`n_w(X(S₂)) - n_w(X(S₁)) - 2 * (|w| - 1) ≤ patchWordCountDiff X w a₁ a₂ L`. -/
theorem sub_two_mul_le_patchWordCountDiff (X : ℤ → Bool) {w : List Bool} (hw : w ≠ [])
    (a₁ a₂ : ℤ) (L : ℕ) :
    (segmentWordCount X w a₂ L : ℤ) - (segmentWordCount X w a₁ L : ℤ) -
        2 * ((w.length - 1 : ℕ) : ℤ) ≤
      patchWordCountDiff X w a₁ a₂ L := by
  rw [patchWordCountDiff_def]
  set k : ℕ := w.length
  have hk : 1 ≤ k := List.length_pos_of_ne_nil hw
  set Y := patchExcitation X a₁ a₂ L
  set S := Finset.Ico (a₁ - ((k - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))
  by_cases hLk : k ≤ L
  · set M := Finset.Ico a₁ (a₁ + ((L + 1 - k : ℕ) : ℤ))
    have hMS : M ⊆ S := by
      intro n hn
      simp only [M, S, Finset.mem_Ico] at hn ⊢
      omega
    have hYM : (M.filter (fun n : ℤ ↦ biSlice Y n k = w)).card = segmentWordCount X w a₂ L := by
      rw [← segmentWordCount_patchExcitation_self X w a₁ a₂ L,
        segmentWordCount_eq_card_Ico_filter Y hw a₁ L]
    have hXM : (M.filter (fun n : ℤ ↦ biSlice X n k = w)).card = segmentWordCount X w a₁ L :=
      (segmentWordCount_eq_card_Ico_filter X hw a₁ L).symm
    have hY_ge : (M.filter (fun n : ℤ ↦ biSlice Y n k = w)).card ≤
        (S.filter (fun n : ℤ ↦ biSlice Y n k = w)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hMS)
    have hX_split : (S.filter (fun n : ℤ ↦ biSlice X n k = w)).card =
        (M.filter (fun n : ℤ ↦ biSlice X n k = w)).card +
          ((S \ M).filter (fun n : ℤ ↦ biSlice X n k = w)).card := by
      have hunion : S = M ∪ (S \ M) := (Finset.union_sdiff_of_subset hMS).symm
      conv_lhs => rw [hunion]
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
    have hSM_card : (S \ M).card = 2 * (k - 1) := by
      rw [Finset.card_sdiff_of_subset hMS]
      have hScard : S.card = L + (k - 1) := by
        dsimp [S]; rw [Int.card_Ico]; omega
      have hMcard : M.card = L + 1 - k := by
        dsimp [M]; rw [Int.card_Ico]; omega
      omega
    have hX_rest : ((S \ M).filter (fun n : ℤ ↦ biSlice X n k = w)).card ≤ 2 * (k - 1) :=
      (Finset.card_filter_le _ _).trans hSM_card.le
    rw [hYM] at hY_ge
    rw [hXM] at hX_split
    omega
  · have hseg1 : segmentWordCount X w a₁ L = 0 := by
      rw [segmentWordCount_def]
      exact wordOccCountList_eq_zero_of_lt (by rw [length_biSlice]; omega)
    have hseg2 : segmentWordCount X w a₂ L = 0 := by
      rw [segmentWordCount_def]
      exact wordOccCountList_eq_zero_of_lt (by rw [length_biSlice]; omega)
    have hScard : S.card ≤ 2 * (k - 1) := by
      dsimp [S]; rw [Int.card_Ico]; omega
    have hXle : (S.filter (fun n : ℤ ↦ biSlice X n k = w)).card ≤ 2 * (k - 1) :=
      (Finset.card_filter_le _ _).trans hScard
    rw [hseg1, hseg2]
    omega

/-- General single-word instability theorem (`main.tex:142–171`, Theorem 2.2): if $X$ has word
frequency for a nonempty word $w$, violates `HasWordStrictBoundaryCondition X w`, and $\alpha > 2$,
then for every chemical potential $\mu > 0$ favoring $w$ there exist equal-length segments
$S_1 = [a_1, a_1 + L)$ and $S_2 = [a_2, a_2 + L)$ ($L \ge 1$) such that the finite patch excitation
$Y = \mathrm{patchExcitation}\ X\ a_1\ a_2\ L$ has strictly more total $\mathbb{Z}$-wide
occurrences of $w$ than $X$ (`0 < patchWordCountDiff X w a₁ a₂ L`), strictly more interior
occurrences on $S_1$, and strictly negative relative Hamiltonian
`relativeBoundaryHamiltonian X w α μ a₁ a₂ L < 0`. -/
theorem instability_of_not_hasWordStrictBoundaryCondition {X : ℤ → Bool} {w : List Bool}
    (hw : w ≠ []) (hfreq : ∃ ξ : ℝ, HasWordFrequency X w ξ)
    (hnot : ¬ HasWordStrictBoundaryCondition X w)
    {α : ℝ} (hα : 2 < α) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (a₁ a₂ : ℤ) (L : ℕ),
      1 ≤ L ∧
      IsFiniteExcitation X (patchExcitation X a₁ a₂ L) ∧
      0 < patchWordCountDiff X w a₁ a₂ L ∧
      segmentWordCount X w a₁ L < segmentWordCount (patchExcitation X a₁ a₂ L) w a₁ L ∧
      relativeBoundaryHamiltonian X w α μ a₁ a₂ L < 0 := by
  set B : ℝ := 2 * (α - 1) / (α - 2) + 2 * α / (α - 1)
  have hB_pos : 0 < B := by
    have : 0 < α - 2 := by linarith
    have : 0 < α - 1 := by linarith
    positivity
  set C : ℝ := B / μ + 2 * ((w.length - 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 < B / μ := div_pos hB_pos hμ
    positivity
  rcases exists_unbounded_fluctuations_of_not_hasWordStrictBoundaryCondition hw hfreq hnot
      C hC_pos with ⟨a₁, a₂, L, hL, hfluc⟩
  have hdiff_ge :
      (segmentWordCount X w a₂ L : ℝ) - (segmentWordCount X w a₁ L : ℝ) -
          2 * ((w.length - 1 : ℕ) : ℝ) ≤
        (patchWordCountDiff X w a₁ a₂ L : ℝ) := by
    exact_mod_cast sub_two_mul_le_patchWordCountDiff X hw a₁ a₂ L
  have hBμ_lt : B / μ < (patchWordCountDiff X w a₁ a₂ L : ℝ) := by
    dsimp [C] at hfluc
    linarith
  refine ⟨a₁, a₂, L, hL, isFiniteExcitation_patchExcitation X a₁ a₂ L, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (patchWordCountDiff X w a₁ a₂ L : ℝ) :=
      (div_pos hB_pos hμ).trans hBμ_lt
    exact_mod_cast hpos
  · rw [segmentWordCount_patchExcitation_self]
    exact_mod_cast sub_pos.mp (hC_pos.trans hfluc)
  · rw [relativeBoundaryHamiltonian_def]
    have hE := shortRangeBoundaryEnergy_add_longRangeBoundaryEnergy_lt hα hL
    have hμC : B < μ * (patchWordCountDiff X w a₁ a₂ L : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hBμ_lt hμ
      rwa [mul_div_cancel₀ B hμ.ne'] at h1
    linarith

/-- Theorem 2.2 (one-body particle chemical potential form, `main.tex:142–171`): if $X$ has a
particle frequency, does not satisfy `HasParticleStrictBoundaryCondition X`, and $\alpha > 2$, then
for every chemical potential $\mu > 0$ there exist segments $S_1 = [a_1, a_1 + L)$ and
$S_2 = [a_2, a_2 + L)$ of length $L \ge 1$ such that the finite excitation
$Y = \mathrm{patchExcitation}\ X\ a_1\ a_2\ L$ satisfies `IsFiniteExcitation X Y`, has strictly
more particles on $S_1$ than $X$, and has strictly negative relative Hamiltonian
`relativeBoundaryHamiltonian X [true] α μ a₁ a₂ L < 0`. -/
theorem instability_of_not_hasParticleStrictBoundaryCondition {X : ℤ → Bool}
    (hfreq : ∃ ξ : ℝ, HasWordFrequency X [true] ξ)
    (hnot : ¬ HasParticleStrictBoundaryCondition X)
    {α : ℝ} (hα : 2 < α) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (a₁ a₂ : ℤ) (L : ℕ),
      1 ≤ L ∧
      IsFiniteExcitation X (patchExcitation X a₁ a₂ L) ∧
      segmentParticleCount X a₁ L < segmentParticleCount (patchExcitation X a₁ a₂ L) a₁ L ∧
      relativeBoundaryHamiltonian X [true] α μ a₁ a₂ L < 0 := by
  rw [hasParticleStrictBoundaryCondition_def] at hnot
  rcases instability_of_not_hasWordStrictBoundaryCondition (by simp) hfreq hnot hα hμ with
    ⟨a₁, a₂, L, hL, hfin, _, hcount, hham⟩
  simp only [segmentWordCount_singleton_true] at hcount
  exact ⟨a₁, a₂, L, hL, hfin, hcount, hham⟩

/-- Theorem 2.2 (general strict boundary condition form, `main.tex:130–145`): if $X$ has word
frequencies for all nonempty words, does not satisfy `HasStrictBoundaryCondition X`, and
$\alpha > 2$, then there exists a nonempty finite word $w$ such that for every chemical potential
$\mu > 0$ there exist segments $S_1 = [a_1, a_1 + L)$ and $S_2 = [a_2, a_2 + L)$ of length
$L \ge 1$ for which the finite excitation $Y = \mathrm{patchExcitation}\ X\ a_1\ a_2\ L$ satisfies
`IsFiniteExcitation X Y`, has strictly more total $\mathbb{Z}$-wide occurrences of $w$ than $X$,
and has strictly negative relative Hamiltonian
`relativeBoundaryHamiltonian X w α μ a₁ a₂ L < 0`. -/
theorem instability_of_not_hasStrictBoundaryCondition {X : ℤ → Bool}
    (hfreq : ∀ w : List Bool, w ≠ [] → ∃ ξ : ℝ, HasWordFrequency X w ξ)
    (hnot : ¬ HasStrictBoundaryCondition X)
    {α : ℝ} (hα : 2 < α) :
    ∃ w : List Bool, w ≠ [] ∧
      ∀ {μ : ℝ}, 0 < μ →
        ∃ (a₁ a₂ : ℤ) (L : ℕ),
          1 ≤ L ∧
          IsFiniteExcitation X (patchExcitation X a₁ a₂ L) ∧
          0 < patchWordCountDiff X w a₁ a₂ L ∧
          segmentWordCount X w a₁ L < segmentWordCount (patchExcitation X a₁ a₂ L) w a₁ L ∧
          relativeBoundaryHamiltonian X w α μ a₁ a₂ L < 0 := by
  rw [hasStrictBoundaryCondition_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨w, hw, hnot_w⟩
  exact ⟨w, hw, fun hμ ↦
    instability_of_not_hasWordStrictBoundaryCondition hw (hfreq w hw) hnot_w hα hμ⟩

/-- Theorem 2.2 (explicit two-body interaction form for one-body chemical potential,
`main.tex:142–171`): for any non-frustrated two-body interaction $V$ decaying as $1 / r^\alpha$
with $\alpha > 2$ on which $X$ is a zero-energy ground state, if $X$ has a particle frequency and
violates `HasParticleStrictBoundaryCondition X`, then for every $\mu > 0$ there exists a finite
patch excitation with strictly negative exact relative energy
`twoBodyPatchEnergyDiff V X a₁ a₂ L - μ * (patchWordCountDiff X [true] a₁ a₂ L : ℝ) < 0`. -/
theorem twoBody_instability_of_not_hasParticleStrictBoundaryCondition
    {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool} {α : ℝ}
    (hα : 2 < α)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (hfreq : ∃ ξ : ℝ, HasWordFrequency X [true] ξ)
    (hnot : ¬ HasParticleStrictBoundaryCondition X)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (a₁ a₂ : ℤ) (L : ℕ),
      1 ≤ L ∧
      IsFiniteExcitation X (patchExcitation X a₁ a₂ L) ∧
      segmentParticleCount X a₁ L < segmentParticleCount (patchExcitation X a₁ a₂ L) a₁ L ∧
      twoBodyPatchEnergyDiff V X a₁ a₂ L - μ * (patchWordCountDiff X [true] a₁ a₂ L : ℝ) < 0 := by
  rcases instability_of_not_hasParticleStrictBoundaryCondition hfreq hnot hα hμ with
    ⟨a₁, a₂, L, hL, hfin, hcount, hham⟩
  have hle := twoBodyPatchEnergyDiff_le (by linarith) hV_nonneg hV_le hX_gs a₁ a₂ hL
  rw [relativeBoundaryHamiltonian_def] at hham
  exact ⟨a₁, a₂, L, hL, hfin, hcount, by linarith⟩

/-- Theorem 2.2 (explicit two-body interaction form for general strict boundary condition,
`main.tex:130–171`): for any non-frustrated two-body interaction $V$ decaying as $1 / r^\alpha$
with $\alpha > 2$ on which $X$ is a zero-energy ground state, if $X$ has word frequencies for all
nonempty words and violates `HasStrictBoundaryCondition X`, then there exists a nonempty word $w$
such that for every $\mu > 0$ favoring $w$, some finite patch excitation has strictly more total
$\mathbb{Z}$-wide occurrences of $w$ and strictly negative exact relative energy
`twoBodyPatchEnergyDiff V X a₁ a₂ L - μ * (patchWordCountDiff X w a₁ a₂ L : ℝ) < 0`. -/
theorem twoBody_instability_of_not_hasStrictBoundaryCondition
    {V : ℕ → Bool → Bool → ℝ} {X : ℤ → Bool} {α : ℝ}
    (hα : 2 < α)
    (hV_nonneg : ∀ r ≥ 1, ∀ u v, 0 ≤ V r u v)
    (hV_le : ∀ r ≥ 1, ∀ u v, V r u v ≤ 1 / (r : ℝ) ^ α)
    (hX_gs : ∀ r ≥ 1, ∀ i : ℤ, V r (X i) (X (i + (r : ℤ))) = 0)
    (hfreq : ∀ w : List Bool, w ≠ [] → ∃ ξ : ℝ, HasWordFrequency X w ξ)
    (hnot : ¬ HasStrictBoundaryCondition X) :
    ∃ w : List Bool, w ≠ [] ∧
      ∀ {μ : ℝ}, 0 < μ →
        ∃ (a₁ a₂ : ℤ) (L : ℕ),
          1 ≤ L ∧
          IsFiniteExcitation X (patchExcitation X a₁ a₂ L) ∧
          0 < patchWordCountDiff X w a₁ a₂ L ∧
          twoBodyPatchEnergyDiff V X a₁ a₂ L - μ * (patchWordCountDiff X w a₁ a₂ L : ℝ) < 0 := by
  rcases instability_of_not_hasStrictBoundaryCondition hfreq hnot hα with ⟨w, hw, hinst⟩
  refine ⟨w, hw, fun hμ ↦ ?_⟩
  rcases hinst hμ with ⟨a₁, a₂, L, hL, hfin, hdiff, _, hham⟩
  have hle := twoBodyPatchEnergyDiff_le (by linarith) hV_nonneg hV_le hX_gs a₁ a₂ hL
  rw [relativeBoundaryHamiltonian_def] at hham
  exact ⟨a₁, a₂, L, hL, hfin, hdiff, by linarith⟩

end Papers.arxiv_2401_11594
