module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirabel Hu, Daniel Sleator, and William
   Tsin, "Wythoff's Nim with Finite Alterations", arXiv:2408.02851,
   https://arxiv.org/abs/2408.02851. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2408_02851.Asymptotic
public import Papers.arxiv_2408_02851.Bitstrings
public import Papers.arxiv_2408_02851.Defs
public import Papers.arxiv_2408_02851.Saturation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step Aperiodicity, Unique Offset Theorem, General Offset Theorem, and Box Offset

Formalization of the upper-beam step aperiodicity (`introduction.tex` lines 32–34) and Section 5
(`offset.tex` lines 32–207) of Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim with
Finite Alterations"* (`arXiv:2408.02851`).

## Main declarations

* `WythoffNim.wythoffStep`, `WythoffNim.wythoffStep_eq_one_two_or_two_three`,
  `WythoffNim.not_periodic_wythoffStep`: non-periodicity of the `(1, 2)` / `(2, 3)` upper-beam step
  sequence via the irrationality of `φ`.
* `WythoffNim.wythoffIntSet_eq_pPositionsInt_natural`,
  `WythoffNim.exists_asymptoticallyEqual_offsetSet_of_differByDefects`,
  `WythoffNim.existsUnique_offset_asymptoticallyEqual`: the **Unique Offset Theorem**.
* `WythoffNim.prefixPPositions`, `WythoffNim.coveredRows`, `WythoffNim.coveredDiags`,
  `WythoffNim.coveredCols`, `WythoffNim.coveredRowCount`, `WythoffNim.coveredDiagCount`,
  `WythoffNim.coveredColCount`, `WythoffNim.coveredColCount_eq`,
  `WythoffNim.asymptoticallyEqual_general_offset`: the **General Offset Theorem**.
* `WythoffNim.asymptoticallyEqual_box_offset`, `WythoffNim.asymptoticallyEqual_box_eight_thirteen`:
  the **Offset of a Box** theorem and the `8 × 13` box example.

## Source correspondence

* `introduction.tex` lines 32–34: `wythoffStep`, `wythoffStep_eq_one_two_or_two_three`,
  `not_periodic_wythoffStep`.
* `offset.tex` lines 32–118:
  `exists_asymptoticallyEqual_offsetSet_of_differByDefects`,
  `existsUnique_offset_asymptoticallyEqual`.
* `offset.tex` lines 147–200:
  `prefixPPositions`, `coveredRows`, `coveredDiags`, `coveredCols`, `coveredRowCount`,
  `coveredDiagCount`, `coveredColCount`, `coveredColCount_eq`, `asymptoticallyEqual_general_offset`.
* `offset.tex` lines 124–133, 135–145, 202–207:
  `asymptoticallyEqual_box_offset`, `asymptoticallyEqual_box_eight_thirteen`.

## Formalization Notes

All theorem statements in `offset.tex` hold under the non-empty box convention (`0 < a`, `0 < b`
in `theorem:box-offset`).
-/

@[expose] public section

namespace WythoffNim

open Filter

/-! ## Aperiodicity of Wythoff Upper-Beam Steps -/
section StepAperiodicity

/-- Consecutive step `(Δx, Δy)` along the upper Wythoff Beatty beam. -/
noncomputable def wythoffStep (n : ℕ) : ℕ × ℕ :=
  (Beatty.natSeq Real.goldenRatio (n + 1) - Beatty.natSeq Real.goldenRatio n,
    Beatty.natSeq (Real.goldenRatio ^ 2) (n + 1) - Beatty.natSeq (Real.goldenRatio ^ 2) n)

/-- Definitional unfolding of `wythoffStep`. -/
theorem wythoffStep_def (n : ℕ) : wythoffStep n =
    (Beatty.natSeq Real.goldenRatio (n + 1) - Beatty.natSeq Real.goldenRatio n,
      Beatty.natSeq (Real.goldenRatio ^ 2) (n + 1) -
        Beatty.natSeq (Real.goldenRatio ^ 2) n) := rfl

/-- Every step along the upper Wythoff beam is `(1, 2)` or `(2, 3)`. -/
theorem wythoffStep_eq_one_two_or_two_three (n : ℕ) :
    wythoffStep n = (1, 2) ∨ wythoffStep n = (2, 3) := by
  rcases wythoffBeatty_step_cases n with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [wythoffStep_def, h1, h2]
    ext <;> dsimp <;> omega
  · right
    rw [wythoffStep_def, h1, h2]
    ext <;> dsimp <;> omega

/-- Because `φ` is irrational, the `(1, 2)` / `(2, 3)` step sequence is not eventually periodic. -/
theorem not_periodic_wythoffStep :
    ¬ ∃ n₀ p : ℕ, 0 < p ∧ ∀ n ≥ n₀, wythoffStep (n + p) = wythoffStep n := by
  rintro ⟨n₀, p, hp, hper⟩
  have hα_mono := Beatty.natSeq_strictMono Real.one_lt_goldenRatio
  let stepX : ℕ → ℕ := fun n ↦ (wythoffStep n).1
  have hstep_sum : ∀ m k : ℕ, (∑ i ∈ Finset.range k, stepX (m + i)) +
      Beatty.natSeq Real.goldenRatio m = Beatty.natSeq Real.goldenRatio (m + k) := by
    intro m k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_assoc (∑ i ∈ Finset.range k, stepX (m + i)),
        Nat.add_comm (stepX (m + k)), ← Nat.add_assoc, ih]
      have hle := hα_mono.monotone (Nat.le_succ (m + k))
      dsimp only [stepX, wythoffStep]
      exact Nat.add_sub_of_le hle
  let q : ℕ := ∑ i ∈ Finset.range p, stepX (n₀ + i)
  have hper_block : ∀ k : ℕ, ∑ i ∈ Finset.range p, stepX (n₀ + k * p + i) = q := by
    intro k; induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [← ih]; apply Finset.sum_congr rfl; intro i _
      have h1 := hper (n₀ + k * p + i) (by omega)
      have h1' : (wythoffStep (n₀ + k * p + i + p)).1 = (wythoffStep (n₀ + k * p + i)).1 :=
        congrArg Prod.fst h1
      dsimp only [stepX] at h1' ⊢
      rw [show n₀ + (k + 1) * p + i = n₀ + k * p + i + p by ring, h1']
  have hdiff_k : ∀ k : ℕ,
      Beatty.natSeq Real.goldenRatio (n₀ + k * p) - Beatty.natSeq Real.goldenRatio n₀ = k * q := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hle_k : Beatty.natSeq Real.goldenRatio n₀ ≤
          Beatty.natSeq Real.goldenRatio (n₀ + k * p) := hα_mono.monotone (by omega)
      have hstep := hstep_sum (n₀ + k * p) p
      rw [hper_block k, show n₀ + k * p + p = n₀ + (k + 1) * p by ring] at hstep
      have hmul : (k + 1) * q = k * q + q := by ring
      omega
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hbound : ∀ k : ℕ, 0 < k →
      |(p : ℝ) * Real.goldenRatio - (q : ℝ)| ≤
        ((n₀ : ℝ) * Real.goldenRatio + 2) / (k : ℝ) := by
    intro k hk
    have hdk := hdiff_k k
    have hle_k : Beatty.natSeq Real.goldenRatio n₀ ≤
        Beatty.natSeq Real.goldenRatio (n₀ + k * p) := hα_mono.monotone (by omega)
    have hfl1 : (Beatty.natSeq Real.goldenRatio (n₀ + k * p) : ℝ) ≤
        ((n₀ + k * p : ℕ) : ℝ) * Real.goldenRatio := by
      rw [Beatty.natSeq_def]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hφ_pos.le)
    have hfl2 : ((n₀ + k * p : ℕ) : ℝ) * Real.goldenRatio - 1 <
        (Beatty.natSeq Real.goldenRatio (n₀ + k * p) : ℝ) := by
      have := Nat.lt_floor_add_one (((n₀ + k * p : ℕ) : ℝ) * Real.goldenRatio)
      rw [← Beatty.natSeq_def] at this; linarith
    have h0_le : (0 : ℝ) ≤ (Beatty.natSeq Real.goldenRatio n₀ : ℝ) := Nat.cast_nonneg _
    have h0_ub : (Beatty.natSeq Real.goldenRatio n₀ : ℝ) ≤ (n₀ : ℝ) * Real.goldenRatio := by
      rw [Beatty.natSeq_def]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hφ_pos.le)
    have hk_eq : (k : ℝ) * ((p : ℝ) * Real.goldenRatio - (q : ℝ)) =
        ((n₀ + k * p : ℕ) : ℝ) * Real.goldenRatio -
          (Beatty.natSeq Real.goldenRatio (n₀ + k * p) : ℝ) +
          ((Beatty.natSeq Real.goldenRatio n₀ : ℝ) - (n₀ : ℝ) * Real.goldenRatio) := by
      have hsum_nat : Beatty.natSeq Real.goldenRatio n₀ + k * q =
          Beatty.natSeq Real.goldenRatio (n₀ + k * p) := by omega
      have hsum_R : (Beatty.natSeq Real.goldenRatio n₀ : ℝ) + (k : ℝ) * (q : ℝ) =
          (Beatty.natSeq Real.goldenRatio (n₀ + k * p) : ℝ) := by exact_mod_cast hsum_nat
      push_cast; linarith
    have habs_k : (k : ℝ) * |(p : ℝ) * Real.goldenRatio - (q : ℝ)| ≤
        (n₀ : ℝ) * Real.goldenRatio + 2 := by
      have hmul_abs : (k : ℝ) * |(p : ℝ) * Real.goldenRatio - (q : ℝ)| =
          |(k : ℝ) * ((p : ℝ) * Real.goldenRatio - (q : ℝ))| := by
        rw [abs_mul, abs_of_pos (Nat.cast_pos (α := ℝ) |>.2 hk)]
      rw [hmul_abs, hk_eq, abs_le]
      constructor <;> linarith
    exact (le_div_iff₀ (Nat.cast_pos.2 hk)).2 (by linarith)
  have hzero : (p : ℝ) * Real.goldenRatio - (q : ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < |(p : ℝ) * Real.goldenRatio - (q : ℝ)| := abs_pos.2 hne
    obtain ⟨k, hk⟩ := exists_nat_gt (((n₀ : ℝ) * Real.goldenRatio + 2) /
      |(p : ℝ) * Real.goldenRatio - (q : ℝ)|)
    have hkpos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', Nat.cast_zero] at hk
      have hnn : 0 ≤ ((n₀ : ℝ) * Real.goldenRatio + 2) /
          |(p : ℝ) * Real.goldenRatio - (q : ℝ)| := div_nonneg (by positivity) hpos.le
      linarith
    have hb := hbound k hkpos
    have hlt : ((n₀ : ℝ) * Real.goldenRatio + 2) / (k : ℝ) <
        |(p : ℝ) * Real.goldenRatio - (q : ℝ)| := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hkpos)]
      have := (div_lt_iff₀ hpos).1 hk
      linarith
    linarith
  exact Real.goldenRatio_irrational.ne_rat (q / p) (by
    push_cast; exact eq_div_of_mul_eq (Nat.cast_ne_zero.2 hp.ne') (by linarith))

end StepAperiodicity

/-! ## Unique Offset Theorem (`theorem:unique-offset`) -/
section UniqueOffset

/-- `wythoffIntSet` coincides with `pPositionsInt WythoffAlteration.natural`. -/
theorem wythoffIntSet_eq_pPositionsInt_natural :
    wythoffIntSet = pPositionsInt WythoffAlteration.natural := by
  ext ⟨x, y⟩
  simp only [mem_wythoffIntSet_iff, mem_pPositionsInt_iff,
    pPositions_natural_eq_wythoffBeattySet, mem_wythoffBeattySet_iff]
  constructor
  · rintro ⟨n, heq | heq⟩
    · exact ⟨(_, _), ⟨n, Or.inl rfl⟩, heq⟩
    · exact ⟨(_, _), ⟨n, Or.inr rfl⟩, heq⟩
  · rintro ⟨⟨a, b⟩, ⟨n, heq | heq⟩, hxy⟩
    · exact ⟨n, Or.inl (hxy.trans (by rw [heq]))⟩
    · exact ⟨n, Or.inr (hxy.trans (by rw [heq]))⟩

/-- `pPositionsInt G` is always nonempty because every column contains a P-position. -/
theorem pPositionsInt_nonempty (G : WythoffAlteration) : (pPositionsInt G).Nonempty :=
  ⟨((0 : ℕ), (colP G 0 : ℤ)), ⟨(0, colP G 0), isPPosition_colP G 0, rfl⟩⟩

private lemma pPositionsInt_natural_col_iff (x y : ℕ) :
    ((x : ℤ), (y : ℤ)) ∈ wythoffIntSet ↔ y = colP WythoffAlteration.natural x := by
  rw [wythoffIntSet_eq_pPositionsInt_natural,
    natCast_mem_pPositionsInt_iff (p := (x, y)), mem_pPositions_iff,
    isPPosition_iff_eq_colP_of_isNaturalCol (by simp [isNaturalCol_iff])]

private lemma symmDiff_subset_bad_cols_and_rows {G : WythoffAlteration}
    {t_A t_B : ℕ} (htA : IsNaturalCol G t_A) (hsatA : IsSaturated G t_A)
    (hdiff : DifferByDefects (columnString G t_A) (columnString WythoffAlteration.natural t_B))
    {δ : ℤ × ℤ} (hδ1 : δ.1 = (t_B : ℤ) - (t_A : ℤ))
    (hδ2 : δ.2 = (lowerDiag WythoffAlteration.natural t_B : ℤ) - (lowerDiag G t_A : ℤ))
    {q : ℤ × ℤ} (hq : q ∈ symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet)
    (hq_col : (t_B : ℤ) + 1 ≤ q.1) (hq_row : (lowerDiag WythoffAlteration.natural t_B : ℤ) ≤ q.2) :
    let k := (q.1 - ((t_B : ℤ) + 1)).toNat
    ¬ headAndShiftMatch (columnString G t_A) (columnString WythoffAlteration.natural t_B) k := by
  intro k hmatch
  have hq1 : q.1 = ((t_B + k + 1 : ℕ) : ℤ) := by omega
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q.2)
  have hnat_B : IsNaturalCol WythoffAlteration.natural t_B := by simp [isNaturalCol_iff]
  have hcolA := colP_add_succ_of_isSaturated htA hsatA k
  have hcolB := colP_add_succ_of_isSaturated hnat_B (isSaturated_natural t_B) k
  have hlen0 : (columnString G t_A).length = (columnString WythoffAlteration.natural t_B).length :=
    hdiff.isBalanced.length_eq
  have hlen_k : (wythoffUpdate^[k] (columnString G t_A)).length =
      (wythoffUpdate^[k] (columnString WythoffAlteration.natural t_B)).length :=
    length_wythoffUpdate_iterate_eq hlen0 k
  have hneA : wythoffUpdate^[k] (columnString G t_A) ≠ [] := by
    rw [← columnString_add_eq_wythoffUpdate_iterate htA hsatA k]
    exact columnString_ne_nil G (t_A + k)
  have hmatch_head := hmatch.1
  have hmatch_th := hmatch.2
  have hshift_eq : (colP G (t_A + k + 1) : ℤ) + δ.2 =
      (colP WythoffAlteration.natural (t_B + k + 1) : ℤ) := by
    cases hhd : (wythoffUpdate^[k] (columnString G t_A)).head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hhd) hneA
    | some b =>
      have hhdB : (wythoffUpdate^[k] (columnString WythoffAlteration.natural t_B)).head? = some b :=
        hmatch_head.symm.trans hhd
      cases b with
      | false =>
        rw [hcolA.1 hhd, hcolB.1 hhdB, hmatch_th, hδ2]; push_cast; ring
      | true =>
        rw [hcolA.2 hhd, hcolB.2 hhdB, hmatch_th, hlen_k, hδ2]; push_cast; ring
  have hA_iff : q ∈ offsetSet (pPositionsInt G) δ ↔
      (y : ℤ) = (colP WythoffAlteration.natural (t_B + k + 1) : ℤ) := by
    constructor
    · intro hmem
      rw [mem_offsetSet_iff, mem_pPositionsInt_iff] at hmem
      obtain ⟨⟨ax, ay⟩, hay, hxy⟩ := hmem
      have hfx : q.1 - δ.1 = (ax : ℤ) := congrArg Prod.fst hxy
      have hfy : q.2 - δ.2 = (ay : ℤ) := congrArg Prod.snd hxy
      have hax : ax = t_A + k + 1 := by omega
      subst hax
      rw [mem_pPositions_iff, isPPosition_iff_eq_colP_of_isNaturalCol
        (htA.mono (by omega : t_A ≤ t_A + k + 1))] at hay
      rw [← hshift_eq, ← hay]; omega
    · intro hyB
      rw [mem_offsetSet_iff, mem_pPositionsInt_iff]
      refine ⟨(t_A + k + 1, colP G (t_A + k + 1)), isPPosition_colP G _, ?_⟩
      ext <;> simp only <;> omega
  have hB_iff : q ∈ wythoffIntSet ↔
      (y : ℤ) = (colP WythoffAlteration.natural (t_B + k + 1) : ℤ) := by
    rw [show q = (((t_B + k + 1 : ℕ) : ℤ), (y : ℤ)) from Prod.ext hq1 hy,
      pPositionsInt_natural_col_iff (t_B + k + 1) y, Int.natCast_inj]
  rw [Set.mem_symmDiff, hA_iff, hB_iff] at hq
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

private lemma tendsto_div_ballCount_of_bounded {f : ℕ → ℕ} {C : ℝ}
    (hf : ∀ n, (f n : ℝ) ≤ C) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / (ballCount wythoffIntSet n : ℝ)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (2 * max C 0))
    (by filter_upwards with n; positivity) ?_
  filter_upwards [eventually_ge_atTop 14] with n hn
  have hden := half_mul_le_ballCount_wythoffIntSet hn
  calc (f n : ℝ) / (ballCount wythoffIntSet n : ℝ)
      ≤ (max C 0) / ((1 / 2 : ℝ) * (n : ℝ)) :=
        div_le_div₀ (le_max_right C 0) ((hf n).trans (le_max_left C 0))
          (mul_pos (by norm_num) (Nat.cast_pos.2 (by omega))) hden
    _ = (2 * max C 0) / (n : ℝ) := by ring

private lemma finite_pPositions_snd_lt (G : WythoffAlteration) (Y : ℕ) :
    {p : ℕ × ℕ | p ∈ pPositions G ∧ p.2 < Y}.Finite := by
  have hleft : {p : ℕ × ℕ | p ∈ pPositions G ∧ p.2 < Y ∧ p.1 < alterationWidth G}.Finite :=
    ((Finset.range (alterationWidth G) ×ˢ Finset.range Y).finite_toSet).subset
      fun _ ⟨_, hy, hx⟩ ↦ Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩)
  have hright : {p : ℕ × ℕ | p ∈ pPositions G ∧ p.2 < Y ∧ alterationWidth G ≤ p.1}.Finite := by
    refine Set.Finite.of_finite_image (s := {p : ℕ × ℕ | p ∈ pPositions G ∧ p.2 < Y ∧
        alterationWidth G ≤ p.1}) (f := Prod.snd)
      ((Finset.range Y).finite_toSet.subset ?_) ?_
    · rintro y ⟨p, ⟨_, hy, _⟩, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_range.2 hy)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases lt_trichotomy p₁.1 p₂.1 with hlt | hx | hgt
      · have hP := isPPosition_eq_false_of_move_not_mem_forcedP
          (not_mem_forcedP_of_isNaturalCol hp₂.2.2 p₂.2)
          (by rw [← heq]; exact isWythoffMove_left hlt) hp₁.1
        rw [mem_pPositions_iff.1 hp₂.1] at hP; cases hP
      · have hnat : IsNaturalCol G p₁.1 := hp₁.2.2
        have h1 := colP_eq_of_isNaturalCol hnat (mem_pPositions_iff.1 hp₁.1)
        have h2 := colP_eq_of_isNaturalCol (hx ▸ hnat) (mem_pPositions_iff.1 hp₂.1)
        exact Prod.ext hx (by omega)
      · have hP := isPPosition_eq_false_of_move_not_mem_forcedP
          (not_mem_forcedP_of_isNaturalCol hp₁.2.2 p₁.2)
          (by rw [heq]; exact isWythoffMove_left hgt) hp₂.1
        rw [mem_pPositions_iff.1 hp₁.1] at hP; cases hP
  refine (hleft.union hright).subset fun p ⟨hp, hy⟩ ↦ ?_
  rcases lt_or_ge p.1 (alterationWidth G) with hx | hx
  · exact Or.inl ⟨hp, hy, hx⟩
  · exact Or.inr ⟨hp, hy, hx⟩

private lemma finite_pPositionsInt_small_col_or_row (G : WythoffAlteration) (δ : ℤ × ℤ)
    (C_x : ℤ) (C_y : ℤ) :
    (offsetSet (pPositionsInt G) δ ∩ {q : ℤ × ℤ | q.1 < C_x ∨ q.2 < C_y}).Finite := by
  have hfin_x : (offsetSet (pPositionsInt G) δ ∩ {q : ℤ × ℤ | q.1 < C_x}).Finite := by
    let xmax := (C_x - δ.1).toNat
    let ymax := alterationHeight G + 2 * xmax
    refine ((Finset.range (xmax + 1) ×ˢ Finset.range (ymax + 1)).image
      (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) + δ.1, (p.2 : ℤ) + δ.2))).finite_toSet.subset ?_
    intro q ⟨hqA, hqx⟩
    change q.1 < C_x at hqx
    rw [mem_offsetSet_iff, mem_pPositionsInt_iff] at hqA
    obtain ⟨⟨ax, ay⟩, hay, hxy⟩ := hqA
    have hfx : q.1 - δ.1 = (ax : ℤ) := congrArg Prod.fst hxy
    have hfy : q.2 - δ.2 = (ay : ℤ) := congrArg Prod.snd hxy
    have hax : ax ≤ xmax := le_of_lt (Int.lt_toNat.2 (by omega))
    have hay_le : ay ≤ ymax := by
      have := isPPosition_col_le_height_add_two_mul (mem_pPositions_iff.1 hay)
      dsimp [ymax]; omega
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(ax, ay), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩, ?_⟩
    ext <;> dsimp only <;> omega
  have hfin_y : (offsetSet (pPositionsInt G) δ ∩ {q : ℤ × ℤ | q.2 < C_y}).Finite := by
    let Y := (C_y - δ.2).toNat
    refine ((finite_pPositions_snd_lt G Y).image
      (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) + δ.1, (p.2 : ℤ) + δ.2))).subset ?_
    intro q ⟨hqA, hqy⟩
    change q.2 < C_y at hqy
    rw [mem_offsetSet_iff, mem_pPositionsInt_iff] at hqA
    obtain ⟨⟨ax, ay⟩, hay, hxy⟩ := hqA
    have hfx : q.1 - δ.1 = (ax : ℤ) := congrArg Prod.fst hxy
    have hfy : q.2 - δ.2 = (ay : ℤ) := congrArg Prod.snd hxy
    have hay_lt : ay < Y := Int.lt_toNat.2 (by omega)
    refine ⟨(ax, ay), ⟨hay, hay_lt⟩, ?_⟩
    ext <;> dsimp only <;> omega
  refine (hfin_x.union hfin_y).subset fun q ⟨hqA, hqxy⟩ ↦ ?_
  rcases hqxy with hqx | hqy
  · exact Or.inl ⟨hqA, hqx⟩
  · exact Or.inr ⟨hqA, hqy⟩

private lemma symmDiff_ballCount_small_col_or_row_bound {G : WythoffAlteration}
    (δ : ℤ × ℤ) (C_x C_y : ℤ) :
    ∃ K : ℕ, ∀ n : ℕ, ballCount
      (symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
        {q : ℤ × ℤ | q.1 < C_x ∨ q.2 < C_y}) n ≤ K := by
  have hfinA := finite_pPositionsInt_small_col_or_row G δ C_x C_y
  have hfinB : (wythoffIntSet ∩ {q : ℤ × ℤ | q.1 < C_x ∨ q.2 < C_y}).Finite := by
    simpa [wythoffIntSet_eq_pPositionsInt_natural, offsetSet_zero] using
      finite_pPositionsInt_small_col_or_row WythoffAlteration.natural (0, 0) C_x C_y
  have hfin : (symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
      {q : ℤ × ℤ | q.1 < C_x ∨ q.2 < C_y}).Finite := by
    refine (hfinA.union hfinB).subset fun q ⟨hq, hxy⟩ ↦ ?_
    rw [Set.mem_symmDiff] at hq
    rcases hq with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Or.inl ⟨hA, hxy⟩
    · exact Or.inr ⟨hB, hxy⟩
  exact ballCount_le_of_finite hfin

private lemma ballCount_symmDiff_large_le_mismatchCount {G : WythoffAlteration}
    {t_A t_B : ℕ} (htA : IsNaturalCol G t_A) (hsatA : IsSaturated G t_A)
    (hdiff : DifferByDefects (columnString G t_A) (columnString WythoffAlteration.natural t_B))
    {δ : ℤ × ℤ} (hδ1 : δ.1 = (t_B : ℤ) - (t_A : ℤ))
    (hδ2 : δ.2 = (lowerDiag WythoffAlteration.natural t_B : ℤ) - (lowerDiag G t_A : ℤ)) (n : ℕ) :
    ballCount (symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
      {q : ℤ × ℤ | (t_B : ℤ) + 1 ≤ q.1 ∧ (lowerDiag WythoffAlteration.natural t_B : ℤ) ≤ q.2}) n
      ≤ 2 * mismatchCount (columnString G t_A) (columnString WythoffAlteration.natural t_B)
        (n + 1) := by
  classical
  rw [ballCount_eq_card, mismatchCount_def]
  set S_bad := (latticeBall n).filter (· ∈ symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
    {q : ℤ × ℤ | (t_B : ℤ) + 1 ≤ q.1 ∧ (lowerDiag WythoffAlteration.natural t_B : ℤ) ≤ q.2})
  set F_k := (Finset.range (n + 1)).filter
    (fun k ↦
      ¬ headAndShiftMatch (columnString G t_A) (columnString WythoffAlteration.natural t_B) k)
  let enc : ℤ × ℤ → ℕ × ℕ := fun q ↦
    ((q.1 - ((t_B : ℤ) + 1)).toNat, if q ∈ wythoffIntSet then 1 else 0)
  have hrange2 : 2 * F_k.card = (F_k ×ˢ Finset.range 2).card := by
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
  change S_bad.card ≤ 2 * F_k.card
  rw [hrange2]
  refine Finset.card_le_card_of_injOn enc ?_ ?_
  · intro q hq
    simp only [S_bad, Finset.mem_coe, Finset.mem_filter, mem_latticeBall_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq] at hq
    rcases hq with ⟨hball, hsymm, hcol, hrow⟩
    have hq1_le : q.1 ≤ (n : ℤ) := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hbad := symmDiff_subset_bad_cols_and_rows htA hsatA hdiff hδ1 hδ2 hsymm hcol hrow
    simp only [Finset.mem_coe, Finset.mem_product, F_k, Finset.mem_filter, Finset.mem_range, enc]
    refine ⟨⟨by omega, hbad⟩, ?_⟩
    split_ifs <;> simp
  · intro q₁ hq₁ q₂ hq₂ henc
    simp only [S_bad, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff,
      Set.mem_ofPred_eq] at hq₁ hq₂
    rcases hq₁ with ⟨_, hsymm₁, hcol₁, hrow₁⟩
    rcases hq₂ with ⟨_, hsymm₂, hcol₂, hrow₂⟩
    have hfst : q₁.1 = q₂.1 := by
      have h1 := congrArg Prod.fst henc
      dsimp only [enc] at h1
      omega
    have hsnd_ite : (if q₁ ∈ wythoffIntSet then (1 : ℕ) else 0) =
        (if q₂ ∈ wythoffIntSet then 1 else 0) := congrArg Prod.snd henc
    have hy₁_nn : 0 ≤ q₁.2 := by omega
    have hy₂_nn : 0 ≤ q₂.2 := by omega
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q₁.1)
    obtain ⟨y₁, hy₁⟩ := Int.eq_ofNat_of_zero_le hy₁_nn
    obtain ⟨y₂, hy₂⟩ := Int.eq_ofNat_of_zero_le hy₂_nn
    have hq₁_eq : q₁ = ((x : ℤ), (y₁ : ℤ)) := Prod.ext hx hy₁
    have hq₂_eq : q₂ = ((x : ℤ), (y₂ : ℤ)) := Prod.ext (hfst.symm.trans hx) hy₂
    have hy_eq : y₁ = y₂ := by
      by_cases hB₁ : q₁ ∈ wythoffIntSet
      · have hB₂ : q₂ ∈ wythoffIntSet := by
          by_contra hnb; simp [hB₁, hnb] at hsnd_ite
        rw [hq₁_eq, pPositionsInt_natural_col_iff] at hB₁
        rw [hq₂_eq, pPositionsInt_natural_col_iff] at hB₂
        omega
      · have hnb₂ : q₂ ∉ wythoffIntSet := by
          intro hb₂; simp [hB₁, hb₂] at hsnd_ite
        rw [Set.mem_symmDiff] at hsymm₁ hsymm₂
        have hA₁ := (hsymm₁.resolve_right (fun h ↦ hB₁ h.1)).1
        have hA₂ := (hsymm₂.resolve_right (fun h ↦ hnb₂ h.1)).1
        rw [mem_offsetSet_iff, mem_pPositionsInt_iff] at hA₁ hA₂
        obtain ⟨⟨ax₁, ay₁⟩, hay₁, hxy₁⟩ := hA₁
        obtain ⟨⟨ax₂, ay₂⟩, hay₂, hxy₂⟩ := hA₂
        have hfx₁ : q₁.1 - δ.1 = (ax₁ : ℤ) := congrArg Prod.fst hxy₁
        have hfy₁ : q₁.2 - δ.2 = (ay₁ : ℤ) := congrArg Prod.snd hxy₁
        have hfx₂ : q₂.1 - δ.1 = (ax₂ : ℤ) := congrArg Prod.fst hxy₂
        have hfy₂ : q₂.2 - δ.2 = (ay₂ : ℤ) := congrArg Prod.snd hxy₂
        have hax_eq : ax₁ = ax₂ := by omega
        subst hax_eq
        have hnat₁ : IsNaturalCol G ax₁ := htA.mono (by omega : t_A ≤ ax₁)
        have hc₁ := colP_eq_of_isNaturalCol hnat₁ (mem_pPositions_iff.1 hay₁)
        have hc₂ := colP_eq_of_isNaturalCol hnat₁ (mem_pPositions_iff.1 hay₂)
        omega
    exact Prod.ext hfst (by omega)

/-- Existence of an asymptotically equal offset from a pair of saturated natural columns whose
column bitstrings differ by defects. -/
theorem exists_asymptoticallyEqual_offsetSet_of_differByDefects {G : WythoffAlteration}
    {t_A t_B : ℕ} (htA : IsNaturalCol G t_A) (hsatA : IsSaturated G t_A)
    (hdiff : DifferByDefects (columnString G t_A) (columnString WythoffAlteration.natural t_B)) :
    AsymptoticallyEqual
      (offsetSet (pPositionsInt G)
        ((t_B : ℤ) - (t_A : ℤ),
          (lowerDiag WythoffAlteration.natural t_B : ℤ) - (lowerDiag G t_A : ℤ)))
      wythoffIntSet := by
  let δ : ℤ × ℤ :=
    ((t_B : ℤ) - (t_A : ℤ), (lowerDiag WythoffAlteration.natural t_B : ℤ) - (lowerDiag G t_A : ℤ))
  refine asymptoticallyEqual_of_tendsto_symmDiff_div_right wythoffIntSet_nonempty ?_
  let sA := columnString G t_A
  let sB := columnString WythoffAlteration.natural t_B
  let S_sm := symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
    {q : ℤ × ℤ | q.1 < (t_B : ℤ) + 1 ∨ q.2 < (lowerDiag WythoffAlteration.natural t_B : ℤ)}
  let S_lg := symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ∩
    {q : ℤ × ℤ | (t_B : ℤ) + 1 ≤ q.1 ∧ (lowerDiag WythoffAlteration.natural t_B : ℤ) ≤ q.2}
  have hcov : symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet ⊆ S_sm ∪ S_lg := by
    intro q hq
    rcases lt_or_ge q.1 ((t_B : ℤ) + 1) with hx | hx
    · exact Or.inl ⟨hq, Or.inl hx⟩
    · rcases lt_or_ge q.2 (lowerDiag WythoffAlteration.natural t_B : ℤ) with hy | hy
      · exact Or.inl ⟨hq, Or.inr hy⟩
      · exact Or.inr ⟨hq, hx, hy⟩
  obtain ⟨K, hK⟩ := symmDiff_ballCount_small_col_or_row_bound (G := G) δ
    ((t_B : ℤ) + 1) (lowerDiag WythoffAlteration.natural t_B : ℤ)
  have hlim_sm : Tendsto (fun n : ℕ ↦ (ballCount S_sm n : ℝ) / (ballCount wythoffIntSet n : ℝ))
      atTop (nhds 0) :=
    tendsto_div_ballCount_of_bounded fun n ↦ (Nat.cast_le.2 (hK n) : (ballCount S_sm n : ℝ) ≤ K)
  have hlim_mis : Tendsto (fun n : ℕ ↦
      8 * ((mismatchCount sA sB (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
    have hcomp := (tendsto_mismatchCount_div (columnString_ne_nil G t_A) hdiff).comp
      (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.mul hcomp
  have hlim_lg : Tendsto (fun n : ℕ ↦ (ballCount S_lg n : ℝ) / (ballCount wythoffIntSet n : ℝ))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_mis
      (by filter_upwards with n; positivity) ?_
    filter_upwards [eventually_ge_atTop 14] with n hn
    have hlg := ballCount_symmDiff_large_le_mismatchCount htA hsatA hdiff (δ := δ) rfl rfl n
    have hden := half_mul_le_ballCount_wythoffIntSet hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdiv_le : (mismatchCount sA sB (n + 1) : ℝ) / (n : ℝ) ≤
        2 * ((mismatchCount sA sB (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos hn1_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (mismatchCount sA sB (n + 1))]
    calc (ballCount S_lg n : ℝ) / (ballCount wythoffIntSet n : ℝ)
        ≤ (2 * (mismatchCount sA sB (n + 1) : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ)) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hlg) (by positivity) hden
      _ = 4 * ((mismatchCount sA sB (n + 1) : ℝ) / (n : ℝ)) := by ring
      _ ≤ 8 * ((mismatchCount sA sB (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim_sm.add hlim_lg) (by filter_upwards with n; positivity) ?_
  filter_upwards with n
  have hsum := ballCount_union_add_inter S_sm S_lg n
  have hmono : ballCount (symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet) n ≤
      ballCount S_sm n + ballCount S_lg n := (ballCount_mono hcov n).trans (by omega)
  rw [← add_div]
  have hcast : (ballCount (symmDiff (offsetSet (pPositionsInt G) δ) wythoffIntSet) n : ℝ) ≤
      (ballCount S_sm n : ℝ) + (ballCount S_lg n : ℝ) := by
    exact_mod_cast hmono
  exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)

/-- **Unique Offset Theorem**: for every altered Wythoff's Nim game `G`, there exists a unique
integer offset `δ : ℤ × ℤ` such that `(pPositionsInt G)_δ` is asymptotically equal to
`wythoffIntSet`. -/
theorem existsUnique_offset_asymptoticallyEqual (G : WythoffAlteration) :
    ∃! δ : ℤ × ℤ, AsymptoticallyEqual (offsetSet (pPositionsInt G) δ) wythoffIntSet := by
  obtain ⟨t, ht, hsat⟩ := exists_isSaturated_of_isNaturalCol G
  let tB := upperDiag G t - lowerDiag G t
  have hlen : (columnString G t).length = (columnString WythoffAlteration.natural tB).length := by
    rw [length_columnString, length_columnString, upperDiag_sub_lowerDiag_natural]
  obtain ⟨k, hdiff⟩ := exists_differByDefects_wythoffUpdate_iterate hlen
  rw [← columnString_add_eq_wythoffUpdate_iterate ht (hsat t le_rfl) k,
    ← columnString_add_eq_wythoffUpdate_iterate (by simp [isNaturalCol_iff])
      (isSaturated_natural tB) k] at hdiff
  refine ⟨_, exists_asymptoticallyEqual_offsetSet_of_differByDefects
      (ht.mono (Nat.le_add_right t k)) (hsat (t + k) (Nat.le_add_right t k)) hdiff,
    fun δ' hδ' ↦ unique_offset_of_asymptoticallyEqual_wythoffIntSet hδ' ?_⟩
  exact exists_asymptoticallyEqual_offsetSet_of_differByDefects (ht.mono (Nat.le_add_right t k))
    (hsat (t + k) (Nat.le_add_right t k)) hdiff

end UniqueOffset

/-! ## General Offset Theorem (`theorem:general-offset`) -/
section GeneralOffset

/-- Finite set of all P-positions of `G` in columns `0, ..., t - 1`. -/
def prefixPPositions (G : WythoffAlteration) (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range t ×ˢ Finset.range (alterationHeight G + 2 * t + 1)).filter
    (fun p ↦ isPPosition G p = true)

/-- Definitional unfolding of `prefixPPositions`. -/
theorem prefixPPositions_def (G : WythoffAlteration) (t : ℕ) :
    prefixPPositions G t =
      (Finset.range t ×ˢ Finset.range (alterationHeight G + 2 * t + 1)).filter
        (fun p ↦ isPPosition G p = true) := rfl

/-- Membership characterization for `prefixPPositions`. -/
@[simp, grind =]
theorem mem_prefixPPositions_iff {G : WythoffAlteration} {t : ℕ} {p : ℕ × ℕ} :
    p ∈ prefixPPositions G t ↔ p.1 < t ∧ isPPosition G p = true := by
  simp only [prefixPPositions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun ⟨⟨hx, _⟩, hp⟩ ↦ ⟨hx, hp⟩, fun ⟨hx, hp⟩ ↦ ⟨⟨hx, ?_⟩, hp⟩⟩
  have := isPPosition_col_le_height_add_two_mul hp
  omega

/-- Rows covered by P-positions of `G` in columns `0, ..., t - 1`. -/
def coveredRows (G : WythoffAlteration) (t : ℕ) : Finset ℕ :=
  (prefixPPositions G t).image Prod.snd

/-- Slope-1 diagonal intercepts `y - x : ℤ` covered by P-positions of `G` in columns
`0, ..., t - 1`. -/
def coveredDiags (G : WythoffAlteration) (t : ℕ) : Finset ℤ :=
  (prefixPPositions G t).image (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ))

/-- Columns `< t` containing at least one P-position of `G`. -/
def coveredCols (G : WythoffAlteration) (t : ℕ) : Finset ℕ :=
  (prefixPPositions G t).image Prod.fst

/-- Number of rows covered by P-positions in columns `0, ..., t - 1` (`r`). -/
def coveredRowCount (G : WythoffAlteration) (t : ℕ) : ℕ := (coveredRows G t).card

/-- Number of slope-1 diagonals covered by P-positions in columns `0, ..., t - 1` (`d`). -/
def coveredDiagCount (G : WythoffAlteration) (t : ℕ) : ℕ := (coveredDiags G t).card

/-- Number of columns `< t` covered by P-positions of `G` (`c`). -/
def coveredColCount (G : WythoffAlteration) (t : ℕ) : ℕ := (coveredCols G t).card

/-- Definitional unfolding of `coveredRows`. -/
theorem coveredRows_def (G : WythoffAlteration) (t : ℕ) :
    coveredRows G t = (prefixPPositions G t).image Prod.snd := rfl

/-- Definitional unfolding of `coveredDiags`. -/
theorem coveredDiags_def (G : WythoffAlteration) (t : ℕ) :
    coveredDiags G t = (prefixPPositions G t).image (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)) := rfl

/-- Definitional unfolding of `coveredCols`. -/
theorem coveredCols_def (G : WythoffAlteration) (t : ℕ) :
    coveredCols G t = (prefixPPositions G t).image Prod.fst := rfl

/-- Definitional unfolding of `coveredRowCount`. -/
theorem coveredRowCount_def (G : WythoffAlteration) (t : ℕ) :
    coveredRowCount G t = (coveredRows G t).card := rfl

/-- Definitional unfolding of `coveredDiagCount`. -/
theorem coveredDiagCount_def (G : WythoffAlteration) (t : ℕ) :
    coveredDiagCount G t = (coveredDiags G t).card := rfl

/-- Definitional unfolding of `coveredColCount`. -/
theorem coveredColCount_def (G : WythoffAlteration) (t : ℕ) :
    coveredColCount G t = (coveredCols G t).card := rfl

/-- Membership characterization for `coveredRows`. -/
@[simp, grind =]
theorem mem_coveredRows_iff {G : WythoffAlteration} {t y : ℕ} :
    y ∈ coveredRows G t ↔ ∃ x < t, isPPosition G (x, y) = true := by
  simp only [coveredRows_def, Finset.mem_image, mem_prefixPPositions_iff, Prod.exists]
  exact ⟨fun ⟨x, y', ⟨hx, hp⟩, hy⟩ ↦ ⟨x, hx, hy ▸ hp⟩,
    fun ⟨x, hx, hp⟩ ↦ ⟨x, y, ⟨hx, hp⟩, rfl⟩⟩

/-- Membership characterization for `coveredDiags`. -/
@[simp, grind =]
theorem mem_coveredDiags_iff {G : WythoffAlteration} {t : ℕ} {d : ℤ} :
    d ∈ coveredDiags G t ↔ ∃ x y : ℕ, x < t ∧ isPPosition G (x, y) = true ∧
      (y : ℤ) - (x : ℤ) = d := by
  simp only [coveredDiags_def, Finset.mem_image, mem_prefixPPositions_iff, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hp⟩, hd⟩ ↦ ⟨x, y, hx, hp, hd⟩,
    fun ⟨x, y, hx, hp, hd⟩ ↦ ⟨x, y, ⟨hx, hp⟩, hd⟩⟩

/-- Membership characterization for `coveredCols`. -/
@[simp, grind =]
theorem mem_coveredCols_iff {G : WythoffAlteration} {t x : ℕ} :
    x ∈ coveredCols G t ↔ x < t ∧ ∃ y : ℕ, isPPosition G (x, y) = true := by
  simp only [coveredCols_def, Finset.mem_image, mem_prefixPPositions_iff, Prod.exists]
  exact ⟨fun ⟨x', y, ⟨hx, hp⟩, hxx⟩ ↦ ⟨hxx ▸ hx, y, hxx ▸ hp⟩,
    fun ⟨hx, y, hp⟩ ↦ ⟨x, y, ⟨hx, hp⟩, rfl⟩⟩

/-- `coveredCols G t` equals `Finset.range t` because every column contains a P-position. -/
theorem coveredCols_eq_range (G : WythoffAlteration) (t : ℕ) :
    coveredCols G t = Finset.range t := by
  ext x
  rw [mem_coveredCols_iff, Finset.mem_range]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, colP G x, isPPosition_colP G x⟩⟩

/-- Every column `< t` contains at least one P-position, so `coveredColCount G t = t` (`c = t`). -/
@[simp] theorem coveredColCount_eq (G : WythoffAlteration) (t : ℕ) :
    coveredColCount G t = t := by
  rw [coveredColCount, coveredCols_eq_range, Finset.card_range]

private lemma rowCovered_iff_mem_coveredRows_succ (G : WythoffAlteration) (s y : ℕ) :
    rowCovered G s y = true ↔ y ∈ coveredRows G (s + 1) := by
  rw [rowCovered_eq_true_iff, mem_coveredRows_iff]
  constructor <;> rintro ⟨x, hx, hp⟩ <;> exact ⟨x, by omega, hp⟩

private lemma diagCovered_iff_mem_coveredDiags_succ (G : WythoffAlteration) (s y : ℕ) :
    diagCovered G s y = true ↔ ((y : ℤ) - (s : ℤ)) ∈ coveredDiags G (s + 1) := by
  rw [diagCovered_eq_true_iff, mem_coveredDiags_iff]
  constructor
  · rintro ⟨x, hx, y', hy', hp⟩
    refine ⟨x, y', by omega, hp, ?_⟩
    omega
  · rintro ⟨x, y', hx, hp, hd⟩
    refine ⟨x, by omega, y', by omega, hp⟩

private lemma mem_coveredDiags_succ_le (G : WythoffAlteration) (s : ℕ) (d : ℤ)
    (hd : d ∈ coveredDiags G (s + 1)) :
    (lowerDiag G s : ℤ) - (s : ℤ) ≤ d ∧ d ≤ (upperDiag G s : ℤ) - (s : ℤ) := by
  rw [mem_coveredDiags_iff] at hd
  obtain ⟨x, y', hx, hp, rfl⟩ := hd
  have hcov : diagCovered G s (y' + (s - x)) = true :=
    diagCovered_eq_true_iff.2 ⟨x, by omega, y', rfl, hp⟩
  have hlo := lowerDiag_le_of_diagCovered hcov
  have hhi := le_upperDiag_of_diagCovered hcov
  omega

private lemma coveredRows_succ_of_isNaturalCol {G : WythoffAlteration} {s : ℕ}
    (hs : IsNaturalCol G s) :
    coveredRows G (s + 1) = insert (colP G s) (coveredRows G s) ∧
      colP G s ∉ coveredRows G s := by
  have hext : coveredRows G (s + 1) = insert (colP G s) (coveredRows G s) := by
    ext y; simp only [mem_coveredRows_iff, Finset.mem_insert]
    constructor
    · rintro ⟨x, hx, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
      · exact Or.inr ⟨x, hlt, hp⟩
      · exact Or.inl (colP_eq_of_isNaturalCol hs hp).symm
    · rintro (rfl | ⟨x, hx, hp⟩)
      · exact ⟨s, Nat.lt_succ_self s, isPPosition_colP G s⟩
      · exact ⟨x, Nat.lt_succ_of_lt hx, hp⟩
  have hnot : colP G s ∉ coveredRows G s := by
    rw [mem_coveredRows_iff]; rintro ⟨x, hx, hp⟩
    have hN := isPPosition_eq_false_of_move_not_mem_forcedP
      (not_mem_forcedP_of_isNaturalCol hs (colP G s)) (isWythoffMove_left hx) hp
    rw [isPPosition_colP G s] at hN; cases hN
  exact ⟨hext, hnot⟩

private lemma coveredDiags_succ_of_isNaturalCol {G : WythoffAlteration} {s : ℕ}
    (hs : IsNaturalCol G s) :
    coveredDiags G (s + 1) = insert ((colP G s : ℤ) - (s : ℤ)) (coveredDiags G s) ∧
      ((colP G s : ℤ) - (s : ℤ)) ∉ coveredDiags G s := by
  have hext : coveredDiags G (s + 1) = insert ((colP G s : ℤ) - (s : ℤ)) (coveredDiags G s) := by
    ext d; simp only [mem_coveredDiags_iff, Finset.mem_insert]
    constructor
    · rintro ⟨x, y, hx, hp, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
      · exact Or.inr ⟨x, y, hlt, hp, rfl⟩
      · rw [colP_eq_of_isNaturalCol hs hp]; exact Or.inl rfl
    · rintro (rfl | ⟨x, y, hx, hp, hd⟩)
      · exact ⟨s, colP G s, Nat.lt_succ_self s, isPPosition_colP G s, rfl⟩
      · exact ⟨x, y, Nat.lt_succ_of_lt hx, hp, hd⟩
  have hnot : ((colP G s : ℤ) - (s : ℤ)) ∉ coveredDiags G s := by
    rw [mem_coveredDiags_iff]; rintro ⟨x, y, hx, hp, hd⟩
    have hP : isPPosition G (s, colP G s) = false := by
      apply isPPosition_eq_false_of_move_not_mem_forcedP
        (not_mem_forcedP_of_isNaturalCol hs (colP G s)) _ hp
      exact isWythoffMove_diag (by omega : 0 < s - x) (by omega) (by omega)
    rw [isPPosition_colP G s] at hP; cases hP
  exact ⟨hext, hnot⟩

private lemma coveredCounts_add_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (k : ℕ) :
    coveredRowCount G (t + k) = coveredRowCount G t + k ∧
      coveredDiagCount G (t + k) = coveredDiagCount G t + k ∧
      coveredColCount G (t + k) = coveredColCount G t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htk := ht.mono (Nat.le_add_right t k)
    obtain ⟨hr, hnr⟩ := coveredRows_succ_of_isNaturalCol htk
    obtain ⟨hd, hnd⟩ := coveredDiags_succ_of_isNaturalCol htk
    rw [← Nat.add_assoc, coveredRowCount, hr, Finset.card_insert_of_notMem hnr,
      ← coveredRowCount, coveredDiagCount, hd, Finset.card_insert_of_notMem hnd,
      ← coveredDiagCount, ih.1, ih.2.1, coveredColCount_eq, coveredColCount_eq]
    omega

private lemma coveredDiagCount_succ_of_isSaturated {G : WythoffAlteration} {s : ℕ}
    (hsat : IsSaturated G s) :
    coveredDiagCount G (s + 1) = upperDiag G s - lowerDiag G s + 1 := by
  have heq : coveredDiags G (s + 1) =
      (Finset.Icc (lowerDiag G s) (upperDiag G s)).image (fun y : ℕ ↦ (y : ℤ) - (s : ℤ)) := by
    ext d; simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hd
      have hbd := mem_coveredDiags_succ_le G s d hd
      obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ d + (s : ℤ))
      refine ⟨y, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨hlo, hhi⟩, rfl⟩
      exact (diagCovered_iff_mem_coveredDiags_succ G s y).1 ((hsat y).2 ⟨hlo, hhi⟩)
  have hle := lowerDiag_le_upperDiag G s
  rw [coveredDiagCount, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Icc]
  omega

private lemma coveredRowCount_succ_of_isNaturalCol {G : WythoffAlteration} {s : ℕ}
    (hs : IsNaturalCol G s) :
    coveredRowCount G (s + 1) = lowerDiag G s + countOnes (columnString G s) := by
  let loSet := Finset.range (lowerDiag G s)
  let midSet := ((Finset.range (columnString G s).length).filter
    (fun i ↦ (columnString G s)[i]? = some true)).image (fun i ↦ lowerDiag G s + i)
  have heq : coveredRows G (s + 1) = loSet ∪ midSet := by
    ext y; simp only [← rowCovered_iff_mem_coveredRows_succ, Finset.mem_union, loSet,
      Finset.mem_range, midSet, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hy
      rcases lt_or_ge y (lowerDiag G s) with hlt | hge
      · exact Or.inl hlt
      · by_contra hnot
        have hgt : upperDiag G s < y := by
          by_contra hle; push Not at hle
          apply hnot; right
          refine ⟨y - lowerDiag G s, ⟨?_, ?_⟩, by omega⟩
          · rw [length_columnString]; omega
          · rw [getElem?_columnString]
            split_ifs with hle
            · simp [show lowerDiag G s + (y - lowerDiag G s) = y by omega, hy]
            · omega
        have hrf := rowCovered_eq_false_of_upperDiag_lt hgt
        rw [hrf] at hy; cases hy
    · rintro (hlt | ⟨i, ⟨hi_len, hi_bit⟩, rfl⟩)
      · exact rowCovered_eq_true_of_lt_lowerDiag hs hlt
      · rw [length_columnString] at hi_len
        rw [getElem?_columnString] at hi_bit
        split_ifs at hi_bit with hle
        exact Option.some.inj hi_bit
  have hdisj : Disjoint loSet midSet := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    simp only [loSet, Finset.mem_range, midSet, Finset.mem_image] at hy1 hy2
    rcases hy2 with ⟨i, _, rfl⟩; omega
  have hmid_card : midSet.card = countOnes (columnString G s) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    clear heq hdisj loSet midSet
    have hgen : ∀ (L : List Bool),
        ((Finset.range L.length).filter (fun i ↦ L[i]? = some true)).card = countOnes L := by
      intro L
      induction L with
      | nil => simp
      | cons b r ih =>
        let f : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
        have hmap : ((Finset.range (b :: r).length).filter (fun i ↦ (b :: r)[i]? = some true)) =
            (if b then {0} else ∅) ∪
              ((Finset.range r.length).filter (fun i ↦ r[i]? = some true)).map f := by
          ext i; cases i with
          | zero => cases b <;> simp [f]
          | succ j =>
            simp only [Finset.mem_filter, Finset.mem_range, List.length_cons,
              Nat.add_lt_add_iff_right, List.getElem?_cons_succ, Finset.mem_union,
              Finset.mem_map, f, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨hj, hb⟩; right; exact ⟨j, ⟨hj, hb⟩, rfl⟩
            · rintro (h | ⟨k, hk, hk_eq⟩)
              · cases b <;> simp at h
              · have : k = j := by omega
                subst this; exact hk
        rw [hmap, Finset.card_union_of_disjoint]
        · rw [Finset.card_map, ih, countOnes_cons]
          cases b <;> simp; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_map, f, Function.Embedding.coeFn_mk] at hx2
          rcases hx2 with ⟨k, _, rfl⟩
          cases b <;> simp at hx1
    exact hgen (columnString G s)
  rw [coveredRowCount, heq, Finset.card_union_of_disjoint hdisj, Finset.card_range, hmid_card]

/-- **General Offset Theorem**: for any altered Wythoff's Nim game `G` and any natural column
`t`, if `r`, `d`, `c` count the covered rows, diagonals, and columns among columns
`0, ..., t - 1`, then `(pPositionsInt G)_{(d - c, d - r)}` is asymptotically equal to
`wythoffIntSet`. -/
theorem asymptoticallyEqual_general_offset {G : WythoffAlteration} {t : ℕ} (ht : IsNaturalCol G t) :
    AsymptoticallyEqual
      (offsetSet (pPositionsInt G)
        ((coveredDiagCount G t : ℤ) - (coveredColCount G t : ℤ),
          (coveredDiagCount G t : ℤ) - (coveredRowCount G t : ℤ)))
      wythoffIntSet := by
  obtain ⟨s₀, _, hs₀⟩ := exists_isSaturated_of_isNaturalCol G
  let s := max t s₀
  have hts : t ≤ s := le_max_left t s₀
  have hs_nat : IsNaturalCol G s := ht.mono hts
  have hs_sat : IsSaturated G s := hs₀ s (le_max_right t s₀)
  let tB := upperDiag G s - lowerDiag G s
  have hlen : (columnString G s).length = (columnString WythoffAlteration.natural tB).length := by
    rw [length_columnString, length_columnString, upperDiag_sub_lowerDiag_natural]
  obtain ⟨k, hdiff⟩ := exists_differByDefects_wythoffUpdate_iterate hlen
  let tA := s + k
  let tB' := tB + k
  have htA_nat : IsNaturalCol G tA := hs_nat.mono (Nat.le_add_right s k)
  have htA_sat : IsSaturated G tA := hs_sat.add_of_isNaturalCol hs_nat k
  have htB'_nat : IsNaturalCol WythoffAlteration.natural tB' := by simp [isNaturalCol_iff]
  have hdiff' : DifferByDefects (columnString G tA)
      (columnString WythoffAlteration.natural tB') := by
    rw [columnString_add_eq_wythoffUpdate_iterate hs_nat hs_sat k,
      columnString_add_eq_wythoffUpdate_iterate (by simp [isNaturalCol_iff])
        (isSaturated_natural tB) k]
    exact hdiff
  have hinvA := coveredCounts_add_of_isNaturalCol ht (tA + 1 - t)
  rw [show t + (tA + 1 - t) = tA + 1 by omega] at hinvA
  have hdiagA := coveredDiagCount_succ_of_isSaturated htA_sat
  have hrowA := coveredRowCount_succ_of_isNaturalCol htA_nat
  have hcolA := coveredColCount_eq G (tA + 1)
  have hdiagB := coveredDiagCount_succ_of_isSaturated (isSaturated_natural tB')
  rw [upperDiag_sub_lowerDiag_natural] at hdiagB
  have hrowB := coveredRowCount_succ_of_isNaturalCol htB'_nat
  have hinvB := coveredCounts_add_of_isNaturalCol
    (by simp [isNaturalCol_iff] : IsNaturalCol WythoffAlteration.natural 0) (tB' + 1)
  rw [Nat.zero_add] at hinvB
  have hpre0 : prefixPPositions WythoffAlteration.natural 0 = ∅ := by
    ext p; simp [mem_prefixPPositions_iff]
  have hrowB0 : coveredRowCount WythoffAlteration.natural 0 = 0 := by
    simp [coveredRowCount, coveredRows, hpre0]
  have hdiagB0 : coveredDiagCount WythoffAlteration.natural 0 = 0 := by
    simp [coveredDiagCount, coveredDiags, hpre0]
  have hlen_s : (columnString G tA).length = (columnString WythoffAlteration.natural tB').length :=
    hdiff'.isBalanced.length_eq
  rw [length_columnString, length_columnString, upperDiag_sub_lowerDiag_natural] at hlen_s
  have hones_eq : countOnes (columnString G tA) =
      countOnes (columnString WythoffAlteration.natural tB') := hdiff'.isBalanced.countOnes_eq
  have hδ1 : (coveredDiagCount G t : ℤ) - (coveredColCount G t : ℤ) =
      (tB' : ℤ) - (tA : ℤ) := by omega
  have hδ2 : (coveredDiagCount G t : ℤ) - (coveredRowCount G t : ℤ) =
      (lowerDiag WythoffAlteration.natural tB' : ℤ) - (lowerDiag G tA : ℤ) := by omega
  rw [hδ1, hδ2]
  exact exists_asymptoticallyEqual_offsetSet_of_differByDefects htA_nat htA_sat hdiff'

end GeneralOffset

/-! ## Offset of a Box (`theorem:box-offset`) -/
section BoxOffset

private lemma isPPosition_box_mem {a b x y : ℕ} (hx : x < a) (hy : y < b) :
    isPPosition (WythoffAlteration.box a b) (x, y) = true :=
  isPPosition_of_mem_forcedP (by
    simp only [WythoffAlteration.forcedP_box, Finset.mem_product, Finset.mem_range]; exact ⟨hx, hy⟩)

private lemma isPPosition_box_prefix_iff {a b x y : ℕ} (hb : 0 < b) (hx : x < a) :
    isPPosition (WythoffAlteration.box a b) (x, y) = true ↔ y < b := by
  refine ⟨fun hp ↦ ?_, fun hy ↦ isPPosition_box_mem hx hy⟩
  by_contra hge; push Not at hge
  have hP0 := isPPosition_box_mem hx (Nat.zero_lt_of_ne_zero hb.ne')
  have hN := isPPosition_eq_false_of_move_not_mem_forcedP
    (G := WythoffAlteration.box a b) (p := (x, y))
    (by simp only [WythoffAlteration.forcedP_box, Finset.mem_product, Finset.mem_range]; omega)
    (isWythoffMove_down (by omega : 0 < y)) hP0
  rw [hp] at hN; cases hN

/-- **Offset of a Box**: for any nonempty box alteration `box a b` (`0 < a`, `0 < b`),
`(pPositionsInt (box a b))_{(b - 1, a - 1)}` is asymptotically equal to `wythoffIntSet`. -/
theorem asymptoticallyEqual_box_offset {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    AsymptoticallyEqual
      (offsetSet (pPositionsInt (WythoffAlteration.box a b)) ((b : ℤ) - 1, (a : ℤ) - 1))
      wythoffIntSet := by
  let G := WythoffAlteration.box a b
  have ha_nat : IsNaturalCol G a := by
    rw [isNaturalCol_iff, alterationWidth_box_of_pos a hb]
  have hgen := asymptoticallyEqual_general_offset ha_nat
  have hrows : coveredRows G a = Finset.range b := by
    ext y; simp only [mem_coveredRows_iff, Finset.mem_range]
    refine ⟨fun ⟨x, hx, hp⟩ ↦ (isPPosition_box_prefix_iff hb hx).1 hp,
      fun hy ↦ ⟨0, ha, isPPosition_box_mem ha hy⟩⟩
  have hdiags : coveredDiags G a = Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1) := by
    ext d; simp only [mem_coveredDiags_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨x, y, hx, hp, rfl⟩
      have hy := (isPPosition_box_prefix_iff hb hx).1 hp
      omega
    · rintro ⟨hlo, hhi⟩
      rcases le_or_gt 0 d with hd0 | hd0
      · refine ⟨0, d.toNat, ha, isPPosition_box_mem ha (by omega), by omega⟩
      · refine ⟨(-d).toNat, 0, by omega, isPPosition_box_mem (by omega) hb, by omega⟩
  have hrow_c : coveredRowCount G a = b := by rw [coveredRowCount, hrows, Finset.card_range]
  have hdiag_c : coveredDiagCount G a = a + b - 1 := by
    rw [coveredDiagCount, hdiags, Int.card_Icc]; omega
  have hcol_c : coveredColCount G a = a := coveredColCount_eq G a
  have hδ1 : (coveredDiagCount G a : ℤ) - (coveredColCount G a : ℤ) = (b : ℤ) - 1 := by omega
  have hδ2 : (coveredDiagCount G a : ℤ) - (coveredRowCount G a : ℤ) = (a : ℤ) - 1 := by omega
  rw [hδ1, hδ2] at hgen
  exact hgen

/-- Concrete box offset example: `box 8 13` has asymptotic offset `(12, 7)` relative to
`wythoffIntSet`. -/
theorem asymptoticallyEqual_box_eight_thirteen :
    AsymptoticallyEqual
      (offsetSet (pPositionsInt (WythoffAlteration.box 8 13)) (12, 7)) wythoffIntSet := by
  simpa using asymptoticallyEqual_box_offset (a := 8) (b := 13) (by omega) (by omega)

end BoxOffset

end WythoffNim
