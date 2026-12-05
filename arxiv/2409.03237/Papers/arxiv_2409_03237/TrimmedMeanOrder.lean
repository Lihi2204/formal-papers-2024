module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.Defs

/-!
# Deterministic Order-Statistic and Clamping Bounds for the Trimmed Mean

Universal concentration constant and deterministic order-statistic and truncation bounds for the
sample-splitting univariate trimmed-mean estimator (`Algorithm 1` of Maity and Mitra,
`arXiv:2409.03237v1`, Section 4).

## Main declarations

* `Papers.«arxiv-2409.03237».trimMeanConst`: explicit universal concentration constant (`256`).
* `Papers.«arxiv-2409.03237».trimMeanConst_def`: definitional unfolding of `trimMeanConst`.
* `Papers.«arxiv-2409.03237».one_le_trimMeanConst`: positivity lower bound `1 ≤ trimMeanConst`.
* `Papers.«arxiv-2409.03237».trimQuantiles_subset_Icc`: containment of empirical trimmed quantiles
  inside `[a, b]` when at most `⌊ζ m⌋` sample points lie outside `[a, b]`.
* `Papers.«arxiv-2409.03237».abs_trimMeanSplit_sub_le`: deterministic error decomposition for
  `trimMeanSplit` around a target center `μ_Z`.

## Source correspondence

* Section 4 (`\label{sec:Algorithm}`), `Algorithm 1` (`\label{alg:trim}`), Theorem 3
  (`\label{thm:lugosi}`): `trimMeanConst`, `one_le_trimMeanConst`,
  `trimQuantiles_subset_Icc`, `abs_trimMeanSplit_sub_le`.
-/

public section
noncomputable section

open scoped BigOperators MeasureTheory
open MeasureTheory

namespace Papers.arxiv_2409_03237

/-- Explicit universal constant in the univariate trimmed-mean concentration bound
(`arXiv:2409.03237v1`, Section 4). -/
@[expose] def trimMeanConst : ℝ := 256

/-- Definitional unfolding of `trimMeanConst`. -/
lemma trimMeanConst_def : trimMeanConst = 256 := rfl

/-- The universal trimmed-mean constant satisfies `1 ≤ trimMeanConst`. -/
lemma one_le_trimMeanConst : (1 : ℝ) ≤ trimMeanConst := by
  norm_num [trimMeanConst_def]

/-! ### Deterministic Order-Statistic and Clamping Bounds -/

section Deterministic

/-- Borel measurability of the interval clamping map `clampInterval a b`. -/
lemma measurable_clampInterval (a b : ℝ) : Measurable (clampInterval a b) := by
  have heq : clampInterval a b =
      fun x : ℝ ↦ if x ∈ Set.Ioi b then b else if x ∈ Set.Iio a then a else x := by
    ext x; simp [clampInterval_def]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_id)

/-- Clamping `x` to `[γ, β]` fixes any point `x ∈ Set.Icc γ β`. -/
lemma clampInterval_of_mem_Icc {γ β x : ℝ} (hx : x ∈ Set.Icc γ β) :
    clampInterval γ β x = x := by
  simp only [clampInterval_def, Set.mem_Icc, gt_iff_lt] at hx ⊢
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hx.2 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hx.1 h))]

/-- Clamping to `[a, b]` with `a ≤ 0 ≤ b` does not increase absolute value. -/
lemma abs_clampInterval_sub_le_abs_sub {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (x : ℝ) :
    |clampInterval a b x| ≤ |x| := by
  simp only [clampInterval_def, gt_iff_lt]
  split_ifs with h1 h2
  · rw [abs_of_nonneg hb, abs_of_pos (hb.trans_lt h1)]; exact h1.le
  · rw [abs_of_nonpos ha, abs_of_neg (h2.trans_le ha)]; linarith
  · exact le_rfl

/-- Sorting a finite real sample preserves the count of entries satisfying any predicate `P`. -/
lemma card_sortSample_filter {m : ℕ} (y : Fin m → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun j : Fin m ↦ P (sortSample y j))).card =
      (Finset.univ.filter (fun i : Fin m ↦ P (y i))).card := by
  refine Finset.card_bij (fun j _ ↦ Tuple.sort y j) ?_
    (fun _ _ _ _ h ↦ (Tuple.sort y).injective h) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [sortSample_def] using hj
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(Tuple.sort y).symm i, ?_, (Tuple.sort y).apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [sortSample_def] using hi

private lemma two_mul_floor_trimZeta_lt {ε δ : ℝ} {m : ℕ} (hm : 0 < m)
    (hζ₀ : 0 ≤ trimZeta ε δ (2 * m)) (hζ₁ : trimZeta ε δ (2 * m) < 1 / 2) :
    2 * ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ < m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_real : (⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ : ℝ) ≤ trimZeta ε δ (2 * m) * (m : ℝ) :=
    Nat.floor_le (mul_nonneg hζ₀ hm_pos.le)
  have hζm_lt : trimZeta ε δ (2 * m) * (m : ℝ) < (1 / 2) * (m : ℝ) :=
    mul_lt_mul_of_pos_right hζ₁ hm_pos
  exact_mod_cast (show 2 * (⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ : ℝ) < (m : ℝ) by linarith)

private lemma trimQuantiles_eq_sortSample {ε δ : ℝ} {m : ℕ} (hm : 0 < m)
    (hζ₀ : 0 ≤ trimZeta ε δ (2 * m)) (hζ₁ : trimZeta ε δ (2 * m) < 1 / 2)
    (y : Fin m → ℝ) :
    trimQuantiles ε δ hm y =
      (sortSample y ⟨⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊,
          by have := two_mul_floor_trimZeta_lt hm hζ₀ hζ₁; omega⟩,
        sortSample y ⟨m - 1 - ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊,
          by have := two_mul_floor_trimZeta_lt hm hζ₀ hζ₁; omega⟩) := by
  have h2k_lt : 2 * ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ < m :=
    two_mul_floor_trimZeta_lt hm hζ₀ hζ₁
  set k := ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊
  simp only [trimQuantiles_def, k, Nat.min_eq_left (by omega : k ≤ m - 1),
    Nat.max_eq_right (by omega : k ≤ m - 1 - k)]

/-- If at most `⌊ζ m⌋` entries of `y` lie outside `[a, b]` and `0 ≤ ζ < 1 / 2`, both empirical
trimmed quantiles lie inside `[a, b]`. -/
lemma trimQuantiles_subset_Icc {ε δ a b : ℝ} {m : ℕ} (hm : 0 < m)
    (hζ₀ : 0 ≤ trimZeta ε δ (2 * m)) (hζ₁ : trimZeta ε δ (2 * m) < 1 / 2)
    {y : Fin m → ℝ}
    (hout : (Finset.univ.filter (fun i : Fin m ↦ y i ∉ Set.Icc a b)).card ≤
      ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊) :
    a ≤ (trimQuantiles ε δ hm y).1 ∧ (trimQuantiles ε δ hm y).2 ≤ b := by
  classical
  have h2k_lt := two_mul_floor_trimZeta_lt hm hζ₀ hζ₁
  set k := ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊
  have hk_lt_m : k < m := by omega
  have hout_zs : (Finset.univ.filter (fun j : Fin m ↦ sortSample y j ∉ Set.Icc a b)).card ≤ k :=
    (card_sortSample_filter y (fun x ↦ x ∉ Set.Icc a b)).trans_le hout
  rw [trimQuantiles_eq_sortSample hm hζ₀ hζ₁ y]
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hsub : Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1) ⊆
        Finset.univ.filter (fun j : Fin m ↦ sortSample y j ∉ Set.Icc a b) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, not_and_or,
        not_le] at hj ⊢
      left; exact ((monotone_sortSample y) (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj))).trans_lt hlt
    have hcard : k + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1)).card := by
      set emb : Fin (k + 1) ↪ Fin m :=
        ⟨fun x ↦ ⟨x.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp x.2) hk_lt_m⟩,
          fun x₁ x₂ h ↦ Fin.ext (by
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact hv)⟩
      calc
        k + 1 = (Finset.univ.map emb).card := by simp
        _ ≤ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1)).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          rcases Finset.mem_map.mp hj with ⟨x, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
          exact x.2
    have := (hcard.trans (Finset.card_le_card hsub)).trans hout_zs; omega
  · by_contra hlt; push Not at hlt
    have hsub : Finset.univ.filter (fun j : Fin m ↦ m - 1 - k ≤ j.1) ⊆
        Finset.univ.filter (fun j : Fin m ↦ sortSample y j ∉ Set.Icc a b) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, not_and_or,
        not_le] at hj ⊢
      right; exact hlt.trans_le ((monotone_sortSample y) (Fin.mk_le_mk.mpr hj))
    have hcard : k + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ m - 1 - k ≤ j.1)).card := by
      set emb : Fin (k + 1) ↪ Fin m :=
        ⟨fun x ↦ ⟨m - 1 - k + x.1, by have hx := x.2; omega⟩,
          fun x₁ x₂ h ↦ by
            simp only [Fin.mk.injEq] at h
            exact Fin.ext (by omega)⟩
      calc
        k + 1 = (Finset.univ.map emb).card := by simp
        _ ≤ (Finset.univ.filter (fun j : Fin m ↦ m - 1 - k ≤ j.1)).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          rcases Finset.mem_map.mp hj with ⟨x, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
          change m - 1 - k ≤ m - 1 - k + x.1
          omega
    have := (hcard.trans (Finset.card_le_card hsub)).trans hout_zs; omega

/-- If at least `⌊ζ m⌋ + 1` entries of `y` are `≤ q`, the lower trimmed quantile satisfies
`(trimQuantiles ε δ hm y).1 ≤ q`. -/
lemma trimQuantiles_fst_le_of_card_le {ε δ q : ℝ} {m : ℕ} (hm : 0 < m)
    (hζ₀ : 0 ≤ trimZeta ε δ (2 * m)) (hζ₁ : trimZeta ε δ (2 * m) < 1 / 2)
    {y : Fin m → ℝ}
    (hle : ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ + 1 ≤
      (Finset.univ.filter (fun i : Fin m ↦ y i ≤ q)).card) :
    (trimQuantiles ε δ hm y).1 ≤ q := by
  classical
  rw [trimQuantiles_eq_sortSample hm hζ₀ hζ₁ y]
  have h2k_lt := two_mul_floor_trimZeta_lt hm hζ₀ hζ₁
  set k := ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊
  have hk_lt_m : k < m := by omega
  have hle_zs : k + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ sortSample y j ≤ q)).card := by
    rw [card_sortSample_filter y (fun x ↦ x ≤ q)]; exact hle
  by_contra hgt; push Not at hgt
  have hsub : Finset.univ.filter (fun j : Fin m ↦ sortSample y j ≤ q) ⊆
      Finset.univ.filter (fun j : Fin m ↦ j.1 < k) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hjk; push Not at hjk
    have hle_j : (⟨k, hk_lt_m⟩ : Fin m) ≤ j := Fin.mk_le_mk.mpr hjk
    have := hgt.trans_le ((monotone_sortSample y) hle_j); linarith
  have hcard_lt : (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)).card ≤ k := by
    set emb : Fin k ↪ Fin m :=
      ⟨fun x ↦ ⟨x.1, lt_trans x.2 hk_lt_m⟩, fun x₁ x₂ h ↦ Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact hv)⟩
    calc
      (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)).card ≤ (Finset.univ.map emb).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      _ = k := by simp
  have := (hle_zs.trans (Finset.card_le_card hsub)).trans hcard_lt; omega

/-- If at least `⌊ζ m⌋ + 1` entries of `y` are `≥ q`, the upper trimmed quantile satisfies
`q ≤ (trimQuantiles ε δ hm y).2`. -/
lemma le_trimQuantiles_snd_of_card_le {ε δ q : ℝ} {m : ℕ} (hm : 0 < m)
    (hζ₀ : 0 ≤ trimZeta ε δ (2 * m)) (hζ₁ : trimZeta ε δ (2 * m) < 1 / 2)
    {y : Fin m → ℝ}
    (hge : ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ + 1 ≤
      (Finset.univ.filter (fun i : Fin m ↦ q ≤ y i)).card) :
    q ≤ (trimQuantiles ε δ hm y).2 := by
  classical
  rw [trimQuantiles_eq_sortSample hm hζ₀ hζ₁ y]
  have h2k_lt := two_mul_floor_trimZeta_lt hm hζ₀ hζ₁
  set k := ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊
  have hzs_mono : Monotone (sortSample y) := monotone_sortSample y
  have hge_zs : k + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ q ≤ sortSample y j)).card := by
    rw [card_sortSample_filter y (fun x ↦ q ≤ x)]; exact hge
  by_contra hlt; push Not at hlt
  have hsub : Finset.univ.filter (fun j : Fin m ↦ q ≤ sortSample y j) ⊆
      Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hjk; push Not at hjk
    have hle_j : j ≤ (⟨m - 1 - k, by omega⟩ : Fin m) := Fin.mk_le_mk.mpr (by omega)
    have := (hzs_mono hle_j).trans_lt hlt; linarith
  have hcard_lt : (Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.1)).card ≤ k := by
    set emb : Fin k ↪ Fin m :=
      ⟨fun x ↦ ⟨m - k + x.1, by have hx := x.2; omega⟩,
        fun x₁ x₂ h ↦ by
          simp only [Fin.mk.injEq] at h
          exact Fin.ext (by omega)⟩
    calc
      (Finset.univ.filter (fun j : Fin m ↦ m - k ≤ j.1)).card ≤ (Finset.univ.map emb).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj2 := j.2
        refine Finset.mem_map.mpr ⟨⟨j.1 - (m - k), by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [emb]
        change m - k + (j.1 - (m - k)) = j.1
        omega
      _ = k := by simp
  have := (hge_zs.trans (Finset.card_le_card hsub)).trans hcard_lt; omega

/-- Deterministic decomposition of `|trimMeanSplit ε δ hm y₁ y₂ - μ_Z|` into the clamped clean
sample mean plus corruption and quantile-boundary remainder terms. -/
lemma abs_trimMeanSplit_sub_le {ε δ μ_Z τ q_lo q_hi : ℝ} {m : ℕ} (hm : 0 < m)
    {y₁ z₂ y₂ : Fin m → ℝ}
    (hγ_lo : μ_Z - τ ≤ (trimQuantiles ε δ hm y₁).1)
    (hγ_hi : (trimQuantiles ε δ hm y₁).1 ≤ q_lo)
    (hβ_lo : q_hi ≤ (trimQuantiles ε δ hm y₁).2)
    (hβ_hi : (trimQuantiles ε δ hm y₁).2 ≤ μ_Z + τ) :
    |trimMeanSplit ε δ hm y₁ y₂ - μ_Z| ≤
      |(1 / (m : ℝ)) * ∑ i : Fin m, (clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i) - μ_Z)| +
      (1 / (m : ℝ)) * (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ) +
        ((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) * (2 * τ)) := by
  classical
  set γ := (trimQuantiles ε δ hm y₁).1
  set β := (trimQuantiles ε δ hm y₁).2
  have hγβ : γ ≤ β := trimQuantiles_fst_le_snd ε δ hm y₁
  have hτ : 0 ≤ τ := by linarith
  have hlo_hi : μ_Z - τ ≤ μ_Z + τ := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbnd_full : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
      (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)) =
      ∑ i : Fin m, (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)]
    suffices h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬z₂ i ∉ Set.Icc q_lo q_hi),
        (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmem : z₂ i ∈ Set.Icc q_lo q_hi := not_not.mp (Finset.mem_filter.mp hi).2
    have hmem1 : z₂ i ∈ Set.Icc γ β := Set.Icc_subset_Icc hγ_hi hβ_lo hmem
    have hmem2 : z₂ i ∈ Set.Icc (μ_Z - τ) (μ_Z + τ) := Set.Icc_subset_Icc hγ_lo hβ_hi hmem1
    rw [clampInterval_of_mem_Icc hmem1, clampInterval_of_mem_Icc hmem2, sub_self]
  have hadv_full : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
      (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)) =
      ∑ i : Fin m, (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ y₂ i ≠ z₂ i)]
    suffices h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬y₂ i ≠ z₂ i),
        (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [not_not.mp (Finset.mem_filter.mp hi).2, sub_self]
  have hsplit : trimMeanSplit ε δ hm y₁ y₂ - μ_Z =
      (1 / (m : ℝ)) * ∑ i : Fin m, (clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i) - μ_Z) +
      ((1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
          (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)) +
        (1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
          (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i))) := by
    rw [trimMeanSplit_def, hbnd_full, hadv_full]
    have hμ : μ_Z = (1 / (m : ℝ)) * ∑ _i : Fin m, μ_Z := by simp [hm_pos.ne']
    conv_lhs => rw [hμ]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← mul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [γ, β]; ring
  have hadv : |(1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
      (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i))| ≤
      (1 / (m : ℝ)) *
        (((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ)) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hm_pos.le)
    calc
      |∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
          (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i))|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
            |clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i), (2 * τ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hy := Set.Icc_subset_Icc hγ_lo hβ_hi (clampInterval_mem_Icc hγβ (y₂ i))
          have hz := Set.Icc_subset_Icc hγ_lo hβ_hi (clampInterval_mem_Icc hγβ (z₂ i))
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
      _ = ((Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i)).card : ℝ) * (2 * τ) := by simp
  have hbnd : |(1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
      (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i))| ≤
      (1 / (m : ℝ)) *
        (((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) * (2 * τ)) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hm_pos.le)
    calc
      |∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
          (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i))|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
            |clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi), (2 * τ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hz1 := Set.Icc_subset_Icc hγ_lo hβ_hi (clampInterval_mem_Icc hγβ (z₂ i))
          have hz2 := clampInterval_mem_Icc hlo_hi (z₂ i)
          rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
      _ = ((Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi)).card : ℝ) * (2 * τ) := by
          simp
  rw [hsplit]
  have h1 := abs_add_le
    ((1 / (m : ℝ)) * ∑ i : Fin m, (clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i) - μ_Z))
    ((1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
        (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)) +
      (1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
        (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)))
  have h2 := abs_add_le
    ((1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ z₂ i ∉ Set.Icc q_lo q_hi),
        (clampInterval γ β (z₂ i) - clampInterval (μ_Z - τ) (μ_Z + τ) (z₂ i)))
    ((1 / (m : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ z₂ i),
        (clampInterval γ β (y₂ i) - clampInterval γ β (z₂ i)))
  linarith

end Deterministic

end Papers.arxiv_2409_03237
