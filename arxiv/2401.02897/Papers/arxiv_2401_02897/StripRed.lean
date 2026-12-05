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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.IntervalPly
public import Papers.arxiv_2401_02897.Envelopes
public import Papers.arxiv_2401_02897.SingleLine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Strip Properties (Lemma 3.1) and Red-Outlier Strip Classification (Theorem 5.1)

This module proves:
- `exists_nonVert_strip_le`: every vertical strip can be tilted into a non-vertical strip without
  increasing `k_B` or `k_R`.
- `lem_opt_strip`: **Lemma 3.1 (`lem:opt_strip`, `main.tex:400-403`)**, showing that for any strip
  there is a non-vertical strip with no more red or blue outliers whose boundary lines pass through
  at least two points on one line and at least one point on the other.
- `stripRedOutliersM` & `thm_strip_red_outliers`: **Theorem 5.1 (`main.tex:582-584`)**, computing a
  strip containing all blue points (`k_B = 0`) and minimizing red outliers `k_R` in `O(n log n)`
  time.

## Main definitions

- `stripRedOutliersM`: `O(n log n)` algorithm for Theorem 5.1 using `U(B^*)`, `-L(B^*)`, and
  `ply1DSweepM`.

## Main results

- `exists_nonVert_strip_le`: non-vertical perturbation for strips.
- `lem_opt_strip`: **Lemma 3.1 (`lem:opt_strip`, `main.tex:400-403`)**.
- `thm_strip_red_outliers`: **Theorem 5.1 (`main.tex:582-584`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Non-Vertical Strip Perturbation -/

/-- Any strip can be tilted into a non-vertical strip without increasing `k_B` or `k_R`, whenever
all `x`-coordinates in `B ∪ R` are distinct. -/
theorem exists_nonVert_strip_le {B R : Finset (ℝ × ℝ)}
    (hdx : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, p ≠ q → p.1 ≠ q.1) (S : Strip) :
    ∃ S' : Strip, S'.lower.IsNonVert ∧ S'.upper.IsNonVert ∧
      kB B S'.region ≤ kB B S.region ∧ kR R S'.region ≤ kR R S.region := by
  cases hl1 : S.lower with
  | nonVert a₁ b₁ =>
    cases hl2 : S.upper with
    | nonVert a₂ b₂ => exact ⟨S, by simp [hl1], by simp [hl2],
        le_rfl, le_rfl⟩
    | vert c₂ =>
      have hbp := S.belowParallel
      rw [hl1, hl2] at hbp
      exact False.elim hbp
  | vert c₁ =>
    cases hl2 : S.upper with
    | nonVert a₂ b₂ =>
      have hbp := S.belowParallel
      rw [hl1, hl2] at hbp
      exact False.elim hbp
    | vert c₂ =>
      have hc12 : c₁ ≤ c₂ := by
        have hbp := S.belowParallel
        simpa [hl1, hl2, Line.belowParallel_vert_vert] using hbp
      let y₁ : ℝ := if h : ∃ p ∈ B ∪ R, p.1 = c₁ then (Classical.choose h).2 else 0
      let y₂ : ℝ := if h : ∃ p ∈ B ∪ R, p.1 = c₂ then (Classical.choose h).2 else 0
      let S₁ := (B ∪ R).filter (fun p ↦ decProp (p.1 ≠ c₁))
      let S₂ := (B ∪ R).filter (fun p ↦ decProp (p.1 ≠ c₂))
      let gap : ℝ := if c₁ = c₂ then 0 else |y₂ - y₁| / (c₂ - c₁)
      let M : ℝ := 1 + gap + S₁.sum (fun p ↦ |p.2 - y₁| / |p.1 - c₁|) +
        S₂.sum (fun p ↦ |p.2 - y₂| / |p.1 - c₂|)
      have hgap_nn : 0 ≤ gap := by
        dsimp only [gap]
        split_ifs with heq
        · exact le_rfl
        · have hlt : 0 < c₂ - c₁ := sub_pos.mpr (lt_of_le_of_ne hc12 heq)
          positivity
      have hsum1_nn : 0 ≤ S₁.sum (fun p ↦ |p.2 - y₁| / |p.1 - c₁|) :=
        Finset.sum_nonneg (fun p _ ↦ by positivity)
      have hsum2_nn : 0 ≤ S₂.sum (fun p ↦ |p.2 - y₂| / |p.1 - c₂|) :=
        Finset.sum_nonneg (fun p _ ↦ by positivity)
      have hM_ge1 : ∀ p ∈ S₁, |p.2 - y₁| / |p.1 - c₁| < M := by
        intro p hp
        have hle : |p.2 - y₁| / |p.1 - c₁| ≤ S₁.sum (fun q ↦ |q.2 - y₁| / |q.1 - c₁|) :=
          Finset.single_le_sum (f := fun q ↦ |q.2 - y₁| / |q.1 - c₁|) (fun q _ ↦ by positivity) hp
        linarith
      have hM_ge2 : ∀ p ∈ S₂, |p.2 - y₂| / |p.1 - c₂| < M := by
        intro p hp
        have hle : |p.2 - y₂| / |p.1 - c₂| ≤ S₂.sum (fun q ↦ |q.2 - y₂| / |q.1 - c₂|) :=
          Finset.single_le_sum (f := fun q ↦ |q.2 - y₂| / |q.1 - c₂|) (fun q _ ↦ by positivity) hp
        linarith
      let ℓ₁ : Line := .nonVert (-M) (M * c₁ + y₁)
      let ℓ₂ : Line := .nonVert (-M) (M * c₂ + y₂)
      have hbp' : ℓ₁.BelowParallel ℓ₂ := by
        refine ⟨rfl, ?_⟩
        by_cases heq : c₁ = c₂
        · subst heq
          have hy : y₁ = y₂ := rfl
          linarith
        · have hpos : 0 < c₂ - c₁ := sub_pos.mpr (lt_of_le_of_ne hc12 heq)
          have hMgt : |y₂ - y₁| / (c₂ - c₁) < M := by
            have hgap_eq : gap = |y₂ - y₁| / (c₂ - c₁) := by simp [gap, heq]
            linarith
          rw [div_lt_iff₀ hpos] at hMgt
          have habs : -(y₂ - y₁) ≤ |y₂ - y₁| := neg_le_abs _
          nlinarith
      have hsign1 : ∀ p ∈ B ∪ R,
          (p.1 = c₁ → ℓ₁.signedVal p = 0) ∧
          (c₁ < p.1 → 0 < ℓ₁.signedVal p) ∧
          (p.1 < c₁ → ℓ₁.signedVal p < 0) := by
        intro p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hpc
          have hex : ∃ q ∈ B ∪ R, q.1 = c₁ := ⟨p, hp, hpc⟩
          have hch := Classical.choose_spec hex
          have hpeq : p = Classical.choose hex := by
            by_contra hne
            exact hdx p hp (Classical.choose hex) hch.1 hne (hpc.trans hch.2.symm)
          have hy : y₁ = p.2 := by
            dsimp only [y₁]; simp only [hex, ↓reduceDIte]
            exact congrArg Prod.snd hpeq.symm
          simp only [ℓ₁, Line.signedVal_nonVert, hpc, hy]; ring
        · intro hgt
          have hpS : p ∈ S₁ := by
            simp only [S₁, Finset.mem_filter, decProp_eq_true]; exact ⟨hp, ne_of_gt hgt⟩
          have hpos : 0 < p.1 - c₁ := sub_pos.mpr hgt
          have hlt := hM_ge1 p hpS
          rw [abs_of_pos hpos, div_lt_iff₀ hpos] at hlt
          have habs : -(p.2 - y₁) ≤ |p.2 - y₁| := neg_le_abs _
          simp only [ℓ₁, Line.signedVal_nonVert]; nlinarith
        · intro hlt_c
          have hpS : p ∈ S₁ := by
            simp only [S₁, Finset.mem_filter, decProp_eq_true]; exact ⟨hp, ne_of_lt hlt_c⟩
          have hneg : p.1 - c₁ < 0 := sub_neg.mpr hlt_c
          have hpos : 0 < -(p.1 - c₁) := neg_pos.mpr hneg
          have hlt := hM_ge1 p hpS
          rw [abs_of_neg hneg, div_lt_iff₀ hpos] at hlt
          have habs : p.2 - y₁ ≤ |p.2 - y₁| := le_abs_self _
          simp only [ℓ₁, Line.signedVal_nonVert]; nlinarith
      have hsign2 : ∀ p ∈ B ∪ R,
          (p.1 = c₂ → ℓ₂.signedVal p = 0) ∧
          (c₂ < p.1 → 0 < ℓ₂.signedVal p) ∧
          (p.1 < c₂ → ℓ₂.signedVal p < 0) := by
        intro p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hpc
          have hex : ∃ q ∈ B ∪ R, q.1 = c₂ := ⟨p, hp, hpc⟩
          have hch := Classical.choose_spec hex
          have hpeq : p = Classical.choose hex := by
            by_contra hne
            exact hdx p hp (Classical.choose hex) hch.1 hne (hpc.trans hch.2.symm)
          have hy : y₂ = p.2 := by
            dsimp only [y₂]; simp only [hex, ↓reduceDIte]
            exact congrArg Prod.snd hpeq.symm
          simp only [ℓ₂, Line.signedVal_nonVert, hpc, hy]; ring
        · intro hgt
          have hpS : p ∈ S₂ := by
            simp only [S₂, Finset.mem_filter, decProp_eq_true]; exact ⟨hp, ne_of_gt hgt⟩
          have hpos : 0 < p.1 - c₂ := sub_pos.mpr hgt
          have hlt := hM_ge2 p hpS
          rw [abs_of_pos hpos, div_lt_iff₀ hpos] at hlt
          have habs : -(p.2 - y₂) ≤ |p.2 - y₂| := neg_le_abs _
          simp only [ℓ₂, Line.signedVal_nonVert]; nlinarith
        · intro hlt_c
          have hpS : p ∈ S₂ := by
            simp only [S₂, Finset.mem_filter, decProp_eq_true]; exact ⟨hp, ne_of_lt hlt_c⟩
          have hneg : p.1 - c₂ < 0 := sub_neg.mpr hlt_c
          have hpos : 0 < -(p.1 - c₂) := neg_pos.mpr hneg
          have hlt := hM_ge2 p hpS
          rw [abs_of_neg hneg, div_lt_iff₀ hpos] at hlt
          have habs : p.2 - y₂ ≤ |p.2 - y₂| := le_abs_self _
          simp only [ℓ₂, Line.signedVal_nonVert]; nlinarith
      let S' : Strip := ⟨ℓ₁, ℓ₂, hbp'⟩
      refine ⟨S', trivial, trivial, ?_, ?_⟩
      · apply kB_le_of_imp_of_isClosed S'.isClosed_region S.isClosed_region
        intro b hb hmem
        simp only [S', Strip.region_eq_inter, Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
          Line.mem_lowerHalf_iff_signedVal] at hmem ⊢
        rw [hl1, hl2] at hmem
        simp only [Line.signedVal_vert] at hmem
        have hs1 := hsign1 b (Finset.mem_union_left R hb)
        have hs2 := hsign2 b (Finset.mem_union_left R hb)
        constructor
        · rcases lt_trichotomy b.1 c₁ with h | h | h
          · linarith
          · exact le_of_eq (hs1.1 h).symm
          · exact le_of_lt (hs1.2.1 h)
        · rcases lt_trichotomy b.1 c₂ with h | h | h
          · exact le_of_lt (hs2.2.2 h)
          · exact le_of_eq (hs2.1 h)
          · linarith
      · apply kR_le_of_imp
        intro r hr hmem
        rw [S'.interior_region] at hmem
        rw [S.interior_region]
        simp only [S', Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
          Line.mem_openLowerHalf_iff_signedVal] at hmem ⊢
        rw [hl1, hl2]
        simp only [Line.signedVal_vert]
        have hs1 := hsign1 r (Finset.mem_union_right B hr)
        have hs2 := hsign2 r (Finset.mem_union_right B hr)
        constructor
        · rcases lt_trichotomy r.1 c₁ with h | h | h
          · linarith [hs1.2.2 h]
          · linarith [hs1.1 h]
          · linarith
        · rcases lt_trichotomy r.1 c₂ with h | h | h
          · linarith
          · linarith [hs2.1 h]
          · linarith [hs2.2.1 h]

/-! ### Lemma 3.1 (`lem:opt_strip`, `main.tex:400-403`) -/

/-- A strip with identical bounding lines (`S.lower = S.upper`) has empty interior (`kR = 0`). -/
theorem kR_zero_width_strip (R : Finset (ℝ × ℝ)) {S : Strip} (heq : S.lower = S.upper) :
    kR R S.region = 0 := by
  rw [kR_eq_zero_iff]
  intro r _ hmem
  rw [S.interior_region, heq] at hmem
  simp only [Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
    Line.mem_openLowerHalf_iff_signedVal] at hmem
  linarith

/-- Linear sign preservation between `a₀` and `a*` when `a₀` is not the root and no root lies
strictly in between. -/
private lemma affine_sign_preserved {a₀ a_star p1 p2 b1 b2 : ℝ} (hdx : p1 ≠ b1)
    (hne0 : a₀ ≠ (p2 - b2) / (p1 - b1))
    (hno : ∀ t : ℝ, (a₀ < t ∧ t < a_star ∨ a_star < t ∧ t < a₀) →
      t ≠ (p2 - b2) / (p1 - b1)) :
    ((0 ≤ (p2 - b2) - a₀ * (p1 - b1) → 0 ≤ (p2 - b2) - a_star * (p1 - b1)) ∧
     ((p2 - b2) - a₀ * (p1 - b1) ≤ 0 → (p2 - b2) - a_star * (p1 - b1) ≤ 0)) := by
  have hne : p1 - b1 ≠ 0 := sub_ne_zero.mpr hdx
  set r := (p2 - b2) / (p1 - b1)
  have hval : ∀ a : ℝ, (p2 - b2) - a * (p1 - b1) = (r - a) * (p1 - b1) := by
    intro a; dsimp only [r]; field_simp [hne]
  rw [hval a₀, hval a_star]
  have hr_not : ¬ (a₀ < r ∧ r < a_star) ∧ ¬ (a_star < r ∧ r < a₀) :=
    ⟨fun h ↦ hno r (Or.inl h) rfl, fun h ↦ hno r (Or.inr h) rfl⟩
  constructor <;> intro h0
  · by_contra hneg
    have hlt : (r - a_star) * (p1 - b1) < 0 := lt_of_not_ge hneg
    rcases lt_or_gt_of_ne hne with hpn | hpp
    · have ha0 : r ≤ a₀ := by nlinarith
      have has : a_star < r := by nlinarith
      rcases eq_or_lt_of_le ha0 with heq | hgt
      · exact hne0 heq.symm
      · exact hr_not.2 ⟨has, hgt⟩
    · have ha0 : a₀ ≤ r := by nlinarith
      have has : r < a_star := by nlinarith
      rcases eq_or_lt_of_le ha0 with heq | hgt
      · exact hne0 heq
      · exact hr_not.1 ⟨hgt, has⟩
  · by_contra hpos
    have hgt : 0 < (r - a_star) * (p1 - b1) := lt_of_not_ge hpos
    rcases lt_or_gt_of_ne hne with hpn | hpp
    · have ha0 : a₀ ≤ r := by nlinarith
      have has : r < a_star := by nlinarith
      rcases eq_or_lt_of_le ha0 with heq | hlt'
      · exact hne0 heq
      · exact hr_not.1 ⟨hlt', has⟩
    · have ha0 : r ≤ a₀ := by nlinarith
      have has : a_star < r := by nlinarith
      rcases eq_or_lt_of_le ha0 with heq | hlt'
      · exact hne0 heq.symm
      · exact hr_not.2 ⟨has, hlt'⟩

/-- **Lemma 3.1 (`lem:opt_strip`, `main.tex:400-403`)**: Under general position, for every strip
`S` there exists a non-vertical strip `S'` with `k_B(S') ≤ k_B(S)` and `k_R(S') ≤ k_R(S)` (hence
optimal for `k_R`, `k_B`, and `k = k_R + k_B` simultaneously) such that one bounding line passes
through at least two distinct points of `B ∪ R` and the other passes through at least one point
of `B ∪ R`. -/
theorem lem_opt_strip {B R : Finset (ℝ × ℝ)} (hgp : GeneralPosition B R) (S : Strip) :
    ∃ S' : Strip, S'.lower.IsNonVert ∧ S'.upper.IsNonVert ∧
      kB B S'.region ≤ kB B S.region ∧ kR R S'.region ≤ kR R S.region ∧
      ((∃ p ∈ B ∪ R, ∃ q ∈ B ∪ R, p ≠ q ∧ p ∈ S'.lower.locus ∧ q ∈ S'.lower.locus ∧
          ∃ w ∈ B ∪ R, w ∈ S'.upper.locus) ∨
       (∃ p ∈ B ∪ R, ∃ q ∈ B ∪ R, p ≠ q ∧ p ∈ S'.upper.locus ∧ q ∈ S'.upper.locus ∧
          ∃ w ∈ B ∪ R, w ∈ S'.lower.locus)) := by
  -- First reduce to a non-vertical strip.
  obtain ⟨S₀, hnv1, hnv2, hkB0, hkR0⟩ := exists_nonVert_strip_le hgp.distinctX S
  cases hl1 : S₀.lower with
  | vert _ => simp [hl1] at hnv1
  | nonVert a₀ c₁ =>
    cases hl2 : S₀.upper with
    | vert _ => simp [hl2] at hnv2
    | nonVert a₂ c₂ =>
      have hbp0 := S₀.belowParallel
      rw [hl1, hl2] at hbp0
      rcases hbp0 with ⟨ha_eq, hc12⟩
      subst ha_eq
      -- Inspect the blue points captured by `S₀`.
      let Bin := B.filter (fun b ↦ decProp (b ∈ S₀.region))
      by_cases hcard : Bin.card ≤ 1
      · -- At most 1 blue point in `S₀`: take a zero-width strip through 2 points of `B ∪ R`
        -- containing that blue point (if any).
        have hex2 : ∃ p ∈ B ∪ R, ∃ q ∈ B ∪ R, p ≠ q ∧ ∀ b ∈ Bin, b = p := by
          by_cases hemp : Bin = ∅
          · have h2 : 1 < (B ∪ R).card := by have := hgp.three_le_card; omega
            obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
            exact ⟨p, hp, q, hq, hpq, fun b hb ↦ by simp [hemp] at hb⟩
          · obtain ⟨p, hpBin⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hpB : p ∈ B := (Finset.mem_filter.mp hpBin).1
            have hpU : p ∈ B ∪ R := Finset.mem_union_left R hpB
            have h2 : 1 < (B ∪ R).card := by have := hgp.three_le_card; omega
            obtain ⟨q, hqU, hpq⟩ : ∃ q ∈ B ∪ R, p ≠ q := by
              have hne : ((B ∪ R).erase p).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hpU]; omega
              obtain ⟨q, hq⟩ := hne
              exact ⟨q, Finset.mem_of_mem_erase hq, (Finset.ne_of_mem_erase hq).symm⟩
            refine ⟨p, hpU, q, hqU, hpq, fun b hb ↦ ?_⟩
            by_contra hbp_ne
            have hlt : 1 < Bin.card := Finset.one_lt_card.mpr ⟨b, hb, p, hpBin, hbp_ne⟩
            omega
        obtain ⟨p, hpU, q, hqU, hpq, hBin_sub⟩ := hex2
        have hxne : p.1 ≠ q.1 := hgp.distinctX p hpU q hqU hpq
        let ℓ := lineThrough p q
        have hℓ_nv : ℓ.IsNonVert := by
          simp [ℓ, lineThrough_eq_nonVert hxne]
        have hbp_eq : ℓ.BelowParallel ℓ := by
          simp [ℓ, lineThrough_eq_nonVert hxne, Line.belowParallel_nonVert_nonVert]
        let S' : Strip := ⟨ℓ, ℓ, hbp_eq⟩
        have hkB' : kB B S'.region ≤ kB B S₀.region := by
          apply kB_le_of_imp_of_isClosed S'.isClosed_region S₀.isClosed_region
          intro b hb hmem
          have hbBin : b ∈ Bin := by simp [Bin, hb, hmem]
          have hbeq : b = p := hBin_sub b hbBin
          subst hbeq
          have hp_on : b ∈ ℓ.locus := mem_lineThrough_left b q
          have hsv : ℓ.signedVal b = 0 := by
            dsimp only [ℓ] at hp_on ⊢
            rw [lineThrough_eq_nonVert hxne] at hp_on ⊢
            simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hp_on
            simp only [Line.signedVal_nonVert]; linarith
          simp only [S', Strip.region_eq_inter, Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
            Line.mem_lowerHalf_iff_signedVal, hsv, le_refl, and_self]
        have hkR' : kR R S'.region ≤ kR R S₀.region := by
          rw [kR_zero_width_strip R rfl]; exact Nat.zero_le _
        exact ⟨S', hℓ_nv, hℓ_nv, le_trans hkB' hkB0, le_trans hkR' hkR0,
          Or.inl ⟨p, hpU, q, hqU, hpq, mem_lineThrough_left p q, mem_lineThrough_right p q,
            p, hpU, mem_lineThrough_left p q⟩⟩
      · -- At least 2 blue points in `S₀`: shrink vertically to extreme blue points `b₁, b₂`
        -- and rotate toward `lineThrough b₁ b₂` until the first critical slope hits a point.
        have hBin_gt1 : 1 < Bin.card := by omega
        have hBin_ne : Bin.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b₁, hb₁_mem, hb₁_min⟩ :=
          Bin.exists_min_image (fun p ↦ p.2 - a₀ * p.1) hBin_ne
        obtain ⟨b₂, hb₂_mem, hb₂_max⟩ :=
          Bin.exists_max_image (fun p ↦ p.2 - a₀ * p.1) hBin_ne
        have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁_mem).1
        have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂_mem).1
        have hb₁U : b₁ ∈ B ∪ R := Finset.mem_union_left R hb₁B
        have hb₂U : b₂ ∈ B ∪ R := Finset.mem_union_left R hb₂B
        have hb₁_in : b₁ ∈ S₀.region := (decProp_eq_true _).mp (Finset.mem_filter.mp hb₁_mem).2
        have hb₂_in : b₂ ∈ S₀.region := (decProp_eq_true _).mp (Finset.mem_filter.mp hb₂_mem).2
        have hc1_le : c₁ ≤ b₁.2 - a₀ * b₁.1 := by
          simp only [Strip.region_eq_inter, hl1, Set.mem_inter_iff, Line.upperHalf_nonVert,
            Set.mem_ofPred_eq] at hb₁_in
          linarith
        have hc2_ge : b₂.2 - a₀ * b₂.1 ≤ c₂ := by
          simp only [Strip.region_eq_inter, hl2, Set.mem_inter_iff, Line.lowerHalf_nonVert,
            Set.mem_ofPred_eq] at hb₂_in
          linarith
        have h12_le : b₁.2 - a₀ * b₁.1 ≤ b₂.2 - a₀ * b₂.1 := hb₁_min b₂ hb₂_mem
        rcases eq_or_lt_of_le h12_le with heq12 | hlt12
        · -- All points of `Bin` lie on the single line `y = a₀ x + (b₁.2 - a₀ b₁.1)`.
          obtain ⟨p, hpBin, q, hqBin, hpq⟩ := Finset.one_lt_card.mp hBin_gt1
          let c₀ := b₁.2 - a₀ * b₁.1
          let ℓ : Line := .nonVert a₀ c₀
          let S' : Strip := ⟨ℓ, ℓ, ⟨rfl, le_rfl⟩⟩
          have hall_on : ∀ b ∈ Bin, b ∈ ℓ.locus := by
            intro b hb
            have hlo := hb₁_min b hb
            have hhi := hb₂_max b hb
            simp only [ℓ, Line.locus_nonVert, Set.mem_ofPred_eq, c₀]; linarith
          have hkB' : kB B S'.region ≤ kB B S₀.region := by
            apply kB_le_of_imp_of_isClosed S'.isClosed_region S₀.isClosed_region
            intro b hb hmem
            have hb_on := hall_on b (by simp [Bin, hb, hmem])
            simp only [ℓ, Line.locus_nonVert, Set.mem_ofPred_eq] at hb_on
            simp only [S', ℓ, Strip.region_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
              Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq]
            exact ⟨le_of_eq hb_on.symm, le_of_eq hb_on⟩
          have hkR' : kR R S'.region ≤ kR R S₀.region := by
            rw [kR_zero_width_strip R rfl]; exact Nat.zero_le _
          have hpU : p ∈ B ∪ R := Finset.mem_union_left R (Finset.mem_filter.mp hpBin).1
          have hqU : q ∈ B ∪ R := Finset.mem_union_left R (Finset.mem_filter.mp hqBin).1
          exact ⟨S', trivial, trivial, le_trans hkB' hkB0, le_trans hkR' hkR0,
            Or.inl ⟨p, hpU, q, hqU, hpq, hall_on p hpBin, hall_on q hqBin, p, hpU, hall_on p hpBin⟩⟩
        · -- Strictly positive width `b₁.2 - a₀ b₁.1 < b₂.2 - a₀ b₂.1`: rotate slope from `a₀`
          -- toward `a_crit = (b₂.2 - b₁.2) / (b₂.1 - b₁.1)`.
          have hb12_ne : b₁ ≠ b₂ := fun h ↦ by subst h; linarith
          have hdx12 : b₂.1 ≠ b₁.1 := hgp.distinctX b₂ hb₂U b₁ hb₁U hb12_ne.symm
          let a_crit : ℝ := (b₂.2 - b₁.2) / (b₂.1 - b₁.1)
          have ha_ne : a₀ ≠ a_crit := by
            intro h
            have hne : b₂.1 - b₁.1 ≠ 0 := sub_ne_zero.mpr hdx12
            have hval : a_crit * (b₂.1 - b₁.1) = b₂.2 - b₁.2 := by
              dsimp only [a_crit]; field_simp [hne]
            rw [← h] at hval; linarith
          let T1 := ((B ∪ R).erase b₁).image (fun p ↦ (p.2 - b₁.2) / (p.1 - b₁.1))
          let T2 := ((B ∪ R).erase b₂).image (fun p ↦ (p.2 - b₂.2) / (p.1 - b₂.1))
          let T := T1 ∪ T2
          have hcrit_mem : a_crit ∈ T := by
            apply Finset.mem_union_left
            rw [Finset.mem_image]
            exact ⟨b₂, Finset.mem_erase.mpr ⟨hb12_ne.symm, hb₂U⟩, rfl⟩
          -- If `a₀ ∈ T`, the vertically shrunk strip at slope `a₀` already has a line through 2
          -- points and the other through 1 point.
          by_cases ha0_mem : a₀ ∈ T
          · let ℓ₁' : Line := .nonVert a₀ (b₁.2 - a₀ * b₁.1)
            let ℓ₂' : Line := .nonVert a₀ (b₂.2 - a₀ * b₂.1)
            let S' : Strip := ⟨ℓ₁', ℓ₂', ⟨rfl, le_of_lt hlt12⟩⟩
            have hb1_on : b₁ ∈ ℓ₁'.locus := by simp [ℓ₁', Line.locus_nonVert]
            have hb2_on : b₂ ∈ ℓ₂'.locus := by simp [ℓ₂', Line.locus_nonVert]
            have hkB' : kB B S'.region ≤ kB B S₀.region := by
              apply kB_le_of_imp_of_isClosed S'.isClosed_region S₀.isClosed_region
              intro b hb hmem
              have hbBin : b ∈ Bin := by simp [Bin, hb, hmem]
              simp only [S', ℓ₁', ℓ₂', Strip.region_eq_inter, Set.mem_inter_iff,
                Line.upperHalf_nonVert,
                Line.lowerHalf_nonVert, Set.mem_ofPred_eq]
              exact ⟨by linarith [hb₁_min b hbBin], by linarith [hb₂_max b hbBin]⟩
            have hkR' : kR R S'.region ≤ kR R S₀.region := by
              apply kR_le_of_imp
              intro r _ hmem
              rw [S'.interior_region] at hmem
              rw [S₀.interior_region, hl1, hl2]
              simp only [S', ℓ₁', ℓ₂', Set.mem_inter_iff, Line.openUpperHalf_nonVert,
                Line.openLowerHalf_nonVert,
                Set.mem_ofPred_eq] at hmem ⊢
              exact ⟨by linarith, by linarith⟩
            refine ⟨S', trivial, trivial, le_trans hkB' hkB0, le_trans hkR' hkR0, ?_⟩
            rcases Finset.mem_union.mp ha0_mem with h1 | h2
            · rw [Finset.mem_image] at h1
              rcases h1 with ⟨p, hp, hpeq⟩
              have hp_ne : p ≠ b₁ := Finset.ne_of_mem_erase hp
              have hpU : p ∈ B ∪ R := Finset.mem_of_mem_erase hp
              have hdxp : p.1 - b₁.1 ≠ 0 := sub_ne_zero.mpr (hgp.distinctX p hpU b₁ hb₁U hp_ne)
              have hp_on : p ∈ ℓ₁'.locus := by
                simp only [ℓ₁', Line.locus_nonVert, Set.mem_ofPred_eq, ← hpeq]
                field_simp [hdxp]; ring
              exact Or.inl ⟨b₁, hb₁U, p, hpU, hp_ne.symm, hb1_on, hp_on, b₂, hb₂U, hb2_on⟩
            · rw [Finset.mem_image] at h2
              rcases h2 with ⟨p, hp, hpeq⟩
              have hp_ne : p ≠ b₂ := Finset.ne_of_mem_erase hp
              have hpU : p ∈ B ∪ R := Finset.mem_of_mem_erase hp
              have hdxp : p.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr (hgp.distinctX p hpU b₂ hb₂U hp_ne)
              have hp_on : p ∈ ℓ₂'.locus := by
                simp only [ℓ₂', Line.locus_nonVert, Set.mem_ofPred_eq, ← hpeq]
                field_simp [hdxp]; ring
              exact Or.inr ⟨b₂, hb₂U, p, hpU, hp_ne.symm, hb2_on, hp_on, b₁, hb₁U, hb1_on⟩
          -- Otherwise `a₀ ∉ T`: pick the first critical slope `a* ∈ T` encountered moving from
          -- `a₀` toward `a_crit`.
          obtain ⟨a_star, ha_star_mem, ha_between, hno_strict⟩ :
              ∃ a_star ∈ T,
                ((a₀ < a_crit → a₀ < a_star ∧ a_star ≤ a_crit) ∧
                 (a_crit < a₀ → a_crit ≤ a_star ∧ a_star < a₀)) ∧
                (∀ t ∈ T, ¬ (a₀ < t ∧ t < a_star ∨ a_star < t ∧ t < a₀)) := by
            rcases lt_or_gt_of_ne ha_ne with hlt | hgt
            · let T' := T.filter (fun t ↦ decProp (a₀ < t ∧ t ≤ a_crit))
              have hne' : T'.Nonempty :=
                ⟨a_crit, by simp [T', hcrit_mem, hlt]⟩
              let a_star := T'.min' hne'
              have hmem' : a_star ∈ T' := Finset.min'_mem T' hne'
              have hmemT : a_star ∈ T := (Finset.mem_filter.mp hmem').1
              have hcond : a₀ < a_star ∧ a_star ≤ a_crit :=
                (decProp_eq_true _).mp (Finset.mem_filter.mp hmem').2
              refine ⟨a_star, hmemT, ⟨fun _ ↦ hcond, fun h ↦ by linarith⟩, fun t ht hbet ↦ ?_⟩
              rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ht' : t ∈ T' := by
                  simp only [T', Finset.mem_filter, decProp_eq_true]
                  exact ⟨ht, h1, le_of_lt (lt_of_lt_of_le h2 hcond.2)⟩
                have hmin := Finset.min'_le T' t ht'
                linarith
              · linarith
            · let T' := T.filter (fun t ↦ decProp (a_crit ≤ t ∧ t < a₀))
              have hne' : T'.Nonempty :=
                ⟨a_crit, by simp [T', hcrit_mem, hgt]⟩
              let a_star := T'.max' hne'
              have hmem' : a_star ∈ T' := Finset.max'_mem T' hne'
              have hmemT : a_star ∈ T := (Finset.mem_filter.mp hmem').1
              have hcond : a_crit ≤ a_star ∧ a_star < a₀ :=
                (decProp_eq_true _).mp (Finset.mem_filter.mp hmem').2
              refine ⟨a_star, hmemT, ⟨fun h ↦ by linarith, fun _ ↦ hcond⟩, fun t ht hbet ↦ ?_⟩
              rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · linarith
              · have ht' : t ∈ T' := by
                  simp only [T', Finset.mem_filter, decProp_eq_true]
                  exact ⟨ht, le_of_lt (lt_of_le_of_lt hcond.1 h1), h2⟩
                have hmax := Finset.le_max' T' t ht'
                linarith
          let ℓ₁' : Line := .nonVert a_star (b₁.2 - a_star * b₁.1)
          let ℓ₂' : Line := .nonVert a_star (b₂.2 - a_star * b₂.1)
          have hbp' : ℓ₁'.BelowParallel ℓ₂' := by
            refine ⟨rfl, ?_⟩
            have h0 : 0 ≤ (b₂.2 - b₁.2) - a₀ * (b₂.1 - b₁.1) := by linarith
            have hpres := (affine_sign_preserved hdx12 ha_ne (fun t hbet heq ↦
              hno_strict t (heq ▸ hcrit_mem) hbet)).1 h0
            linarith
          let S' : Strip := ⟨ℓ₁', ℓ₂', hbp'⟩
          have hb1_on : b₁ ∈ ℓ₁'.locus := by simp [ℓ₁', Line.locus_nonVert]
          have hb2_on : b₂ ∈ ℓ₂'.locus := by simp [ℓ₂', Line.locus_nonVert]
          have hsign_all1 : ∀ p ∈ B ∪ R,
              (0 ≤ (p.2 - b₁.2) - a₀ * (p.1 - b₁.1) → 0 ≤ ℓ₁'.signedVal p) ∧
              ((p.2 - b₁.2) - a₀ * (p.1 - b₁.1) ≤ 0 → ℓ₁'.signedVal p ≤ 0) := by
            intro p hp
            by_cases hpb : p = b₁
            · subst hpb; simp [ℓ₁']
            · have hdxp : p.1 ≠ b₁.1 := hgp.distinctX p hp b₁ hb₁U hpb
              have hpT : (p.2 - b₁.2) / (p.1 - b₁.1) ∈ T := by
                apply Finset.mem_union_left
                rw [Finset.mem_image]
                exact ⟨p, Finset.mem_erase.mpr ⟨hpb, hp⟩, rfl⟩
              have hpres := affine_sign_preserved (a₀ := a₀) (a_star := a_star) (p2 := p.2)
                (b2 := b₁.2) hdxp (fun h ↦ ha0_mem (by rw [h]; exact hpT))
                (fun t hbet heq ↦ hno_strict t (heq ▸ hpT) hbet)
              have hsv : ℓ₁'.signedVal p = (p.2 - b₁.2) - a_star * (p.1 - b₁.1) := by
                simp only [ℓ₁', Line.signedVal_nonVert]; ring
              rw [hsv]; exact hpres
          have hsign_all2 : ∀ p ∈ B ∪ R,
              (0 ≤ (p.2 - b₂.2) - a₀ * (p.1 - b₂.1) → 0 ≤ ℓ₂'.signedVal p) ∧
              ((p.2 - b₂.2) - a₀ * (p.1 - b₂.1) ≤ 0 → ℓ₂'.signedVal p ≤ 0) := by
            intro p hp
            by_cases hpb : p = b₂
            · subst hpb; simp [ℓ₂']
            · have hdxp : p.1 ≠ b₂.1 := hgp.distinctX p hp b₂ hb₂U hpb
              have hpT : (p.2 - b₂.2) / (p.1 - b₂.1) ∈ T := by
                apply Finset.mem_union_right
                rw [Finset.mem_image]
                exact ⟨p, Finset.mem_erase.mpr ⟨hpb, hp⟩, rfl⟩
              have hpres := affine_sign_preserved (a₀ := a₀) (a_star := a_star) (p2 := p.2)
                (b2 := b₂.2) hdxp (fun h ↦ ha0_mem (by rw [h]; exact hpT))
                (fun t hbet heq ↦ hno_strict t (heq ▸ hpT) hbet)
              have hsv : ℓ₂'.signedVal p = (p.2 - b₂.2) - a_star * (p.1 - b₂.1) := by
                simp only [ℓ₂', Line.signedVal_nonVert]; ring
              rw [hsv]; exact hpres
          have hkB' : kB B S'.region ≤ kB B S₀.region := by
            apply kB_le_of_imp_of_isClosed S'.isClosed_region S₀.isClosed_region
            intro b hb hmem
            have hbBin : b ∈ Bin := by simp [Bin, hb, hmem]
            have h1 : 0 ≤ (b.2 - b₁.2) - a₀ * (b.1 - b₁.1) := by linarith [hb₁_min b hbBin]
            have h2 : (b.2 - b₂.2) - a₀ * (b.1 - b₂.1) ≤ 0 := by linarith [hb₂_max b hbBin]
            simp only [S', Strip.region_eq_inter, Set.mem_inter_iff,
              Line.mem_upperHalf_iff_signedVal,
              Line.mem_lowerHalf_iff_signedVal]
            exact ⟨(hsign_all1 b (Finset.mem_union_left R hb)).1 h1,
              (hsign_all2 b (Finset.mem_union_left R hb)).2 h2⟩
          have hkR' : kR R S'.region ≤ kR R S₀.region := by
            apply kR_le_of_imp
            intro r hr hmem
            rw [S'.interior_region] at hmem
            rw [S₀.interior_region]
            simp only [S', Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
              Line.mem_openLowerHalf_iff_signedVal] at hmem ⊢
            rw [hl1, hl2]; simp only [Line.signedVal_nonVert]
            have hs1 := (hsign_all1 r (Finset.mem_union_right B hr)).2
            have hs2 := (hsign_all2 r (Finset.mem_union_right B hr)).1
            have h1 : 0 < (r.2 - b₁.2) - a₀ * (r.1 - b₁.1) :=
              lt_of_not_ge (fun h ↦ not_le.mpr hmem.1 (hs1 h))
            have h2 : (r.2 - b₂.2) - a₀ * (r.1 - b₂.1) < 0 :=
              lt_of_not_ge (fun h ↦ not_le.mpr hmem.2 (hs2 h))
            constructor <;> linarith
          refine ⟨S', trivial, trivial, le_trans hkB' hkB0, le_trans hkR' hkR0, ?_⟩
          rcases Finset.mem_union.mp ha_star_mem with h1 | h2
          · rw [Finset.mem_image] at h1
            rcases h1 with ⟨p, hp, hpeq⟩
            have hp_ne : p ≠ b₁ := Finset.ne_of_mem_erase hp
            have hpU : p ∈ B ∪ R := Finset.mem_of_mem_erase hp
            have hdxp : p.1 - b₁.1 ≠ 0 := sub_ne_zero.mpr (hgp.distinctX p hpU b₁ hb₁U hp_ne)
            have hp_on : p ∈ ℓ₁'.locus := by
              simp only [ℓ₁', Line.locus_nonVert, Set.mem_ofPred_eq, ← hpeq]
              field_simp [hdxp]; ring
            exact Or.inl ⟨b₁, hb₁U, p, hpU, hp_ne.symm, hb1_on, hp_on, b₂, hb₂U, hb2_on⟩
          · rw [Finset.mem_image] at h2
            rcases h2 with ⟨p, hp, hpeq⟩
            have hp_ne : p ≠ b₂ := Finset.ne_of_mem_erase hp
            have hpU : p ∈ B ∪ R := Finset.mem_of_mem_erase hp
            have hdxp : p.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr (hgp.distinctX p hpU b₂ hb₂U hp_ne)
            have hp_on : p ∈ ℓ₂'.locus := by
              simp only [ℓ₂', Line.locus_nonVert, Set.mem_ofPred_eq, ← hpeq]
              field_simp [hdxp]; ring
            exact Or.inr ⟨b₂, hb₂U, p, hpU, hp_ne.symm, hb2_on, hp_on, b₁, hb₁U, hb1_on⟩

/-! ### Section 5.1: Strip Separation with Red Outliers (`thm_strip_red_outliers`) -/

/-- Helper checking that for any 3 distinct non-collinear blue points `B`, `-L(B^*)` lies strictly
below `U(B^*)` everywhere. -/
private lemma neg_refl_lt_upper_of_three_le {B R : List (ℝ × ℝ)} (hBnd : B.Nodup)
    (hgp : GeneralPosition B.toFinset R.toFinset) (h3 : 3 ≤ B.length) (a : ℝ) :
    -listMaxAff (B.map (fun b ↦ (-b.1, b.2))) a <
      listMaxAff (B.map (fun b ↦ (b.1, -b.2))) a := by
  have hbne : B ≠ [] := fun h ↦ by simp [h] at h3
  have hle : ∀ b ∈ B, -listMaxAff (B.map (fun p ↦ (-p.1, p.2))) a ≤ a * b.1 - b.2 ∧
      a * b.1 - b.2 ≤ listMaxAff (B.map (fun p ↦ (p.1, -p.2))) a := by
    intro b hb
    have hm1 : (-b.1, b.2) ∈ B.map (fun p ↦ (-p.1, p.2)) := List.mem_map.mpr ⟨b, hb, rfl⟩
    have hm2 : (b.1, -b.2) ∈ B.map (fun p ↦ (p.1, -p.2)) := List.mem_map.mpr ⟨b, hb, rfl⟩
    have h1 := le_listMaxAff hm1 a
    have h2 := le_listMaxAff hm2 a
    simp only [affEval_eq_mul_add] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil B hbne
  have hle0 : -listMaxAff (B.map (fun p ↦ (-p.1, p.2))) a ≤
      listMaxAff (B.map (fun p ↦ (p.1, -p.2))) a :=
    le_trans (hle b₀ hb₀).1 (hle b₀ hb₀).2
  by_contra hnot
  have heq : -listMaxAff (B.map (fun p ↦ (-p.1, p.2))) a =
      listMaxAff (B.map (fun p ↦ (p.1, -p.2))) a :=
    le_antisymm hle0 (not_lt.mp hnot)
  set y := listMaxAff (B.map (fun p ↦ (p.1, -p.2))) a
  have hall : ∀ b ∈ B, b.2 = a * b.1 - y := by
    intro b hb
    have ⟨h1, h2⟩ := hle b hb
    linarith
  match B, hBnd, h3, hall with
  | p :: q :: r :: rest, hnd, _, hall' =>
    rw [List.nodup_cons] at hnd
    have hpq : p ≠ q := fun h ↦ hnd.1 (by simp [h])
    have hpr : p ≠ r := fun h ↦ hnd.1 (by simp [h])
    rw [List.nodup_cons] at hnd
    have hqr : q ≠ r := fun h ↦ hnd.2.1 (by simp [h])
    have hpU : p ∈ (p :: q :: r :: rest).toFinset ∪ R.toFinset :=
      Finset.mem_union_left _ (by simp)
    have hqU : q ∈ (p :: q :: r :: rest).toFinset ∪ R.toFinset :=
      Finset.mem_union_left _ (by simp)
    have hrU : r ∈ (p :: q :: r :: rest).toFinset ∪ R.toFinset :=
      Finset.mem_union_left _ (by simp)
    have hcol : Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
      rw [collinear_iff_orient2D_eq_zero]
      simp only [orient2D_eq_det]
      rw [hall' p (by simp), hall' q (by simp), hall' r (by simp)]
      ring
    exact hgp.noThreeCollinear p hpU q hqU r hrU hpq hpr hqr hcol

/-- Appends two lists in linear time `|l₁| + 1`. -/
private def appendM {α : Type*} (l₁ l₂ : List α) : TimeM ℕ (List α) := do
  TimeM.tick (l₁.length + 1)
  pure (l₁ ++ l₂)

/-- Algorithm for Theorem 5.1 (`main.tex:582-584`): constructs a strip containing all points of `B`
(`k_B = 0`) and minimizing the number of red outliers `k_R` in `O(n log n)` time. -/
noncomputable def stripRedOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ Strip :=
  match B with
  | [] => do
    tick1
    pure ⟨.nonVert 0 0, .nonVert 0 0, ⟨rfl, le_rfl⟩⟩
  | [b] => do
    tick1
    pure ⟨.nonVert 0 b.2, .nonVert 0 b.2, ⟨rfl, le_rfl⟩⟩
  | [b₁, b₂] => do
    tick1
    let ℓ := lineThrough b₁ b₂
    have hbp : ℓ.BelowParallel ℓ := by
      cases h : ℓ <;> simp [Line.belowParallel_nonVert_nonVert]
    pure ⟨ℓ, ℓ, hbp⟩
  | b₁ :: b₂ :: b₃ :: bs => do
    let B' := b₁ :: b₂ :: b₃ :: bs
    let bDual ← dualLinesM B'
    let envU ← buildUpperEnvM bDual
    let rDual ← dualLinesM R
    let intsU ← queryLinesAboveEnvM envU rDual
    let bRefl ← reflectedDualLinesM B'
    let envL ← buildUpperEnvM bRefl
    let rRefl ← reflectedDualLinesM R
    let intsL ← queryLinesAboveEnvM envL rRefl
    let allInts ← appendM intsU intsL
    let res ← ply1DSweepM allInts
    let yU ← envU.evalM res.maxPoint
    let yLNeg ← envL.evalM res.maxPoint
    tick1
    if hle : -yLNeg ≤ yU then
      pure ⟨primalLine (res.maxPoint, yU), primalLine (res.maxPoint, -yLNeg),
        by simp [primalLine_eq_nonVert, Line.belowParallel_nonVert_nonVert]; linarith⟩
    else
      pure ⟨.nonVert 0 0, .nonVert 0 0, ⟨rfl, le_rfl⟩⟩

private lemma ply1D_map_eq_card_filter' {R : List (ℝ × ℝ)} (hnd : R.Nodup)
    (f : ℝ × ℝ → Interval1D) (x : ℝ) :
    ply1D (R.map f) x = (R.toFinset.filter (fun r ↦ decProp ((f r).mem x))).card := by
  induction R with
  | nil => simp
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, ply1D_cons, List.toFinset_cons, Finset.filter_insert]
    have hnot : r ∉ rest.toFinset.filter (fun q ↦ decProp ((f q).mem x)) := by simp [hnd.1]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot, ih hnd.2]; omega
    · rw [ih hnd.2]; omega

/-- **Theorem 5.1 (`main.tex:582-584`)**: Given point sets `B, R ⊂ ℝ²` in general position with
`|B|, |R| ≤ n`, `stripRedOutliersM B R` constructs a strip containing all points of `B`
(`k_B = 0`) and minimizing red outliers `k_R` over all strips in `O(n log n)` time. -/
theorem thm_strip_red_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → GeneralPosition B.toFinset R.toFinset →
      B.length ≤ n → R.length ≤ n →
      let res := stripRedOutliersM B R
      kB B.toFinset res.ret.region = 0 ∧
      (∀ S' : Strip, kB B.toFinset S'.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset S'.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  refine ⟨120, fun n B R hBnd hRnd hgp hBn hRn ↦ ?_⟩
  match B with
  | [] =>
    dsimp only
    simp only [stripRedOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    refine ⟨by simp, fun S' _ ↦ by rw [kR_zero_width_strip R.toFinset rfl]; exact Nat.zero_le _, ?_⟩
    have : 1 ≤ 120 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2 : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      nlinarith
    omega
  | [b] =>
    dsimp only
    simp only [stripRedOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    have hkB : kB ([b] : List (ℝ × ℝ)).toFinset
        (Strip.mk (.nonVert 0 b.2) (.nonVert 0 b.2) ⟨rfl, le_rfl⟩).region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed (Strip.isClosed_region _)]
      intro p hp
      have hpeq : p = b := by simpa using hp
      subst hpeq
      simp [Strip.region_eq_inter, Line.upperHalf_nonVert, Line.lowerHalf_nonVert]
    refine ⟨hkB, fun S' _ ↦ by rw [kR_zero_width_strip R.toFinset rfl]; exact Nat.zero_le _, ?_⟩
    have : 1 ≤ 120 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2 : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      nlinarith
    omega
  | [b₁, b₂] =>
    dsimp only
    simp only [stripRedOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    have hkB : kB ([b₁, b₂] : List (ℝ × ℝ)).toFinset
        (Strip.mk (lineThrough b₁ b₂) (lineThrough b₁ b₂) (by
          cases h : lineThrough b₁ b₂ <;>
            simp [Line.belowParallel_nonVert_nonVert])).region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed (Strip.isClosed_region _)]
      intro p hp
      have hmem : p = b₁ ∨ p = b₂ := by simpa using hp
      have hon : p ∈ (lineThrough b₁ b₂).locus := by
        rcases hmem with h1 | h2
        · rw [h1]; exact mem_lineThrough_left b₁ b₂
        · rw [h2]; exact mem_lineThrough_right b₁ b₂
      have hsv : (lineThrough b₁ b₂).signedVal p = 0 := by
        cases hℓ : lineThrough b₁ b₂ with
        | nonVert a c =>
          rw [hℓ] at hon; simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hon
          simp only [Line.signedVal_nonVert]; linarith
        | vert c =>
          rw [hℓ] at hon; simp only [Line.locus_vert, Set.mem_ofPred_eq] at hon
          simp only [Line.signedVal_vert]; linarith
      simp only [Strip.region_eq_inter, Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
        Line.mem_lowerHalf_iff_signedVal, hsv, le_refl, and_self]
    refine ⟨hkB, fun S' _ ↦ by rw [kR_zero_width_strip R.toFinset rfl]; exact Nat.zero_le _, ?_⟩
    have : 1 ≤ 120 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2 : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      nlinarith
    omega
  | b₁ :: b₂ :: b₃ :: bs =>
    set B' := b₁ :: b₂ :: b₃ :: bs
    dsimp only
    set bDual := (dualLinesM B').ret
    set envU := (buildUpperEnvM bDual).ret
    set rDual := (dualLinesM R).ret
    set intsU := (queryLinesAboveEnvM envU rDual).ret
    set bRefl := (reflectedDualLinesM B').ret
    set envL := (buildUpperEnvM bRefl).ret
    set rRefl := (reflectedDualLinesM R).ret
    set intsL := (queryLinesAboveEnvM envL rRefl).ret
    set allInts := (appendM intsU intsL).ret
    set res := (ply1DSweepM allInts).ret
    set yU := (envU.evalM res.maxPoint).ret
    set yLNeg := (envL.evalM res.maxPoint).ret
    have hbDual_eq : bDual = B'.map (fun b ↦ (b.1, -b.2)) := ret_dualLinesM B'
    have hrDual_eq : rDual = R.map (fun r ↦ (r.1, -r.2)) := ret_dualLinesM R
    have hbRefl_eq : bRefl = B'.map (fun b ↦ (-b.1, b.2)) := ret_reflectedDualLinesM B'
    have hrRefl_eq : rRefl = R.map (fun r ↦ (-r.1, r.2)) := ret_reflectedDualLinesM R
    have hbDual_ne : bDual ≠ [] := by simp [hbDual_eq, B']
    have hbRefl_ne : bRefl ≠ [] := by simp [hbRefl_eq, B']
    have hvU : envU.Valid := (buildUpperEnvM_spec hbDual_ne).1
    have hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff bDual x :=
      (buildUpperEnvM_spec hbDual_ne).2
    have hvL : envL.Valid := (buildUpperEnvM_spec hbRefl_ne).1
    have hmaxL : ∀ x, listMaxAff envL.lines.toList x = listMaxAff bRefl x :=
      (buildUpperEnvM_spec hbRefl_ne).2
    have hallInts_eq : allInts = intsU ++ intsL := by
      simp [allInts, appendM]
    have hintsU_eq : intsU = R.map (fun r ↦ (lineAboveUpperEnvM envU (r.1, -r.2)).ret) := by
      rw [show intsU = (queryLinesAboveEnvM envU rDual).ret from rfl,
        ret_queryLinesAboveEnvM, hrDual_eq, List.map_map]; rfl
    have hintsL_eq : intsL = R.map (fun r ↦ (lineAboveUpperEnvM envL (-r.1, r.2)).ret) := by
      rw [show intsL = (queryLinesAboveEnvM envL rRefl).ret from rfl,
        ret_queryLinesAboveEnvM, hrRefl_eq, List.map_map]; rfl
    have hyU_eq : yU = listMaxAff bDual res.maxPoint := by
      rw [show yU = (envU.evalM res.maxPoint).ret from rfl, envU.evalM_ret hvU, hmaxU]
    have hyL_eq : yLNeg = listMaxAff bRefl res.maxPoint := by
      rw [show yLNeg = (envL.evalM res.maxPoint).ret from rfl, envL.evalM_ret hvL, hmaxL]
    have hstrict_all : ∀ a : ℝ, -listMaxAff bRefl a < listMaxAff bDual a := by
      intro a
      rw [hbRefl_eq, hbDual_eq]
      exact neg_refl_lt_upper_of_three_le hBnd hgp (by simp [B']) a
    have hle_y : -yLNeg ≤ yU := by
      rw [hyU_eq, hyL_eq]; exact le_of_lt (hstrict_all res.maxPoint)
    let Sopt : Strip := ⟨primalLine (res.maxPoint, yU), primalLine (res.maxPoint, -yLNeg),
      by simp [primalLine_eq_nonVert, Line.belowParallel_nonVert_nonVert]; linarith⟩
    have hret_eq : (stripRedOutliersM B' R).ret = Sopt := by
      have hcond : -yLNeg ≤ yU := hle_y
      simp only [stripRedOutliersM, TimeM.ret_bind, bDual, envU, rDual, intsU,
        bRefl, envL, rRefl, intsL, allInts, res, yU, yLNeg, B', Sopt] at hcond ⊢
      simp only [hcond, ↓reduceDIte, TimeM.ret_pure]
    have hSopt_kB : kB B'.toFinset Sopt.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed Sopt.isClosed_region]
      intro b hb
      simp only [Sopt, Strip.region_eq_inter, Set.mem_inter_iff, mem_primal_upperHalf_iff_dual,
        mem_primal_lowerHalf_iff_dual, hyU_eq, hyL_eq]
      have h1 := le_listMaxAff
        (hbDual_eq ▸ List.mem_map.mpr ⟨b, List.mem_toFinset.mp hb, rfl⟩) res.maxPoint
      have h2 := le_listMaxAff
        (hbRefl_eq ▸ List.mem_map.mpr ⟨b, List.mem_toFinset.mp hb, rfl⟩) res.maxPoint
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    -- Exact ply identity at any slope `a : ℝ`: `ply1D allInts a` counts red points outside
    -- the open strip `(L(B^*)(a), U(B^*)(a))`.
    have hply_at : ∀ a : ℝ,
        ply1D allInts a = (R.toFinset.filter (fun r ↦
          decProp (listMaxAff bDual a ≤ dualEval r a ∨
            dualEval r a ≤ -listMaxAff bRefl a))).card := by
      intro a
      rw [hallInts_eq, ply1D_append, hintsU_eq, hintsL_eq,
        ply1D_map_eq_card_filter' hRnd, ply1D_map_eq_card_filter' hRnd]
      have hdisj : Disjoint
          (R.toFinset.filter (fun r ↦ decProp ((lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem a)))
          (R.toFinset.filter (fun r ↦
            decProp ((lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem a))) := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2
        simp only [decProp_eq_true, lineAboveUpperEnvM_spec hvU, lineAboveUpperEnvM_spec hvL,
          hmaxU, hmaxL, affEval_eq_mul_add] at h1 h2
        have hlt := hstrict_all a
        linarith
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, decProp_eq_true,
        lineAboveUpperEnvM_spec hvU, lineAboveUpperEnvM_spec hvL, hmaxU, hmaxL, affEval_eq_mul_add,
          dualEval_eq_mul_sub]
      constructor
      · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
        · exact ⟨hr, Or.inl (by linarith)⟩
        · exact ⟨hr, Or.inr (by linarith)⟩
      · rintro ⟨hr, h | h⟩
        · exact Or.inl ⟨hr, by linarith⟩
        · exact Or.inr ⟨hr, by linarith⟩
    have hply_spec := ply1DSweepM_spec allInts
    have hSopt_kR : kR R.toFinset Sopt.region + res.maxPly = R.toFinset.card := by
      have h1 : res.maxPly =
          (R.toFinset.filter (fun r ↦ decProp (r ∉ interior Sopt.region))).card := by
        rw [hply_spec.2.1, hply_at res.maxPoint]
        congr 1
        apply Finset.filter_congr
        intro r _
        have heq : (listMaxAff bDual res.maxPoint ≤ dualEval r res.maxPoint ∨
            dualEval r res.maxPoint ≤ -listMaxAff bRefl res.maxPoint) ↔
            r ∉ interior Sopt.region := by
          rw [Sopt.interior_region]
          simp only [Sopt, Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual,
            mem_primal_openLowerHalf_iff_dual, hyU_eq, hyL_eq, not_and_or, not_lt]
        by_cases h : r ∉ interior Sopt.region
        · simp [h, heq.mpr h]
        · simp [h, mt heq.mp h]
      rw [h1]
      exact kR_add_correct_eq_card R.toFinset Sopt.region
    refine ⟨by rw [hret_eq]; exact hSopt_kB, ?_, ?_⟩
    · intro S' hB'
      obtain ⟨Snv, hnv1, hnv2, hkB_nv, hkR_nv⟩ := exists_nonVert_strip_le hgp.distinctX S'
      have hBnv : kB B'.toFinset Snv.region = 0 := by omega
      cases hl1 : Snv.lower with
      | vert _ => simp [hl1] at hnv1
      | nonVert a c₁ =>
        cases hl2 : Snv.upper with
        | vert _ => simp [hl2] at hnv2
        | nonVert a₂ c₂ =>
          have hbp := Snv.belowParallel
          rw [hl1, hl2] at hbp
          rcases hbp with ⟨ha_eq, hc12⟩
          subst ha_eq
          rw [kB_eq_zero_iff_of_isClosed Snv.isClosed_region] at hBnv
          have hUle : listMaxAff bDual a ≤ -c₁ := by
            rw [listMaxAff_le_iff hbDual_ne]
            intro l hl
            rw [hbDual_eq, List.mem_map] at hl
            rcases hl with ⟨pt, hpt, rfl⟩
            have hm := hBnv pt (List.mem_toFinset.mpr hpt)
            simp only [Strip.region_eq_inter, hl1, Set.mem_inter_iff, Line.upperHalf_nonVert,
              Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢
            linarith
          have hLle : listMaxAff bRefl a ≤ c₂ := by
            rw [listMaxAff_le_iff hbRefl_ne]
            intro l hl
            rw [hbRefl_eq, List.mem_map] at hl
            rcases hl with ⟨pt, hpt, rfl⟩
            have hm := hBnv pt (List.mem_toFinset.mpr hpt)
            simp only [Strip.region_eq_inter, hl2, Set.mem_inter_iff, Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢
            linarith
          have hsub : R.toFinset.filter (fun r ↦ decProp (r ∉ interior Snv.region)) ⊆
              R.toFinset.filter (fun r ↦ decProp (listMaxAff bDual a ≤ dualEval r a ∨
                dualEval r a ≤ -listMaxAff bRefl a)) := by
            intro r hr
            simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
            refine ⟨hr.1, ?_⟩
            have hr' := hr.2
            rw [Snv.interior_region, hl1, hl2] at hr'
            simp only [Set.mem_inter_iff, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
              Set.mem_ofPred_eq, not_and_or, not_lt, dualEval_eq_mul_sub] at hr' ⊢
            rcases hr' with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          have hcard : (R.toFinset.filter (fun r ↦ decProp (r ∉ interior Snv.region))).card ≤
              res.maxPly := by
            calc (R.toFinset.filter (fun r ↦ decProp (r ∉ interior Snv.region))).card
                ≤ (R.toFinset.filter (fun r ↦ decProp (listMaxAff bDual a ≤ dualEval r a ∨
                    dualEval r a ≤ -listMaxAff bRefl a))).card := Finset.card_le_card hsub
              _ = ply1D allInts a := (hply_at a).symm
              _ ≤ ply1D allInts res.maxPoint := hply_spec.2.2.2 a
              _ = res.maxPly := hply_spec.2.1.symm
          have htot := kR_add_correct_eq_card R.toFinset Snv.region
          rw [hret_eq]
          omega
    · have htime_eq : (stripRedOutliersM B' R).time =
          (dualLinesM B').time + (buildUpperEnvM bDual).time + (dualLinesM R).time +
          (queryLinesAboveEnvM envU rDual).time + (reflectedDualLinesM B').time +
          (buildUpperEnvM bRefl).time + (reflectedDualLinesM R).time +
          (queryLinesAboveEnvM envL rRefl).time + (intsU.length + 1) +
          (ply1DSweepM allInts).time + (envU.evalM res.maxPoint).time +
          (envL.evalM res.maxPoint).time + 1 := by
        simp only [stripRedOutliersM, appendM, TimeM.time_bind, time_tick1, TimeM.time_tick,
          bDual, envU, rDual, intsU, bRefl, envL, rRefl, intsL, allInts, res, B']
        split_ifs <;> simp only [TimeM.time_pure, add_zero, add_assoc]
      rw [htime_eq]
      have ht_bD := time_dualLinesM B'
      have ht_rD := time_dualLinesM R
      have ht_bR := time_reflectedDualLinesM B'
      have ht_rR := time_reflectedDualLinesM R
      have ht_envU := buildUpperEnvM_time_le bDual
      have ht_envL := buildUpperEnvM_time_le bRefl
      have ht_qU : (queryLinesAboveEnvM envU rDual).time ≤
          rDual.length * (3 * Nat.log 2 envU.lines.size + 10) :=
        time_queryLinesAboveEnvM_le hvU rDual
      have ht_qL : (queryLinesAboveEnvM envL rRefl).time ≤
          rRefl.length * (3 * Nat.log 2 envL.lines.size + 10) :=
        time_queryLinesAboveEnvM_le hvL rRefl
      have ht_p := ply1DSweepM_time_le allInts
      have ht_eU := envU.evalM_time_le res.maxPoint
      have ht_eL := envL.evalM_time_le res.maxPoint
      have hbD_len : bDual.length ≤ n := by rw [hbDual_eq, List.length_map]; exact hBn
      have hbR_len : bRefl.length ≤ n := by rw [hbRefl_eq, List.length_map]; exact hBn
      have hrD_len : rDual.length ≤ n := by rw [hrDual_eq, List.length_map]; exact hRn
      have hrR_len : rRefl.length ≤ n := by rw [hrRefl_eq, List.length_map]; exact hRn
      have hiU_len : intsU.length ≤ n := by rw [hintsU_eq, List.length_map]; exact hRn
      have hiL_len : intsL.length ≤ n := by rw [hintsL_eq, List.length_map]; exact hRn
      have hall_len : allInts.length ≤ 2 * n := by
        rw [hallInts_eq, List.length_append]; omega
      have henvU_sz : envU.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bDual) (by omega)
      have henvL_sz : envL.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bRefl) (by omega)
      set L := Nat.clog 2 (2 * n + 1)
      have hlog_bD : Nat.clog 2 bDual.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_bR : Nat.clog 2 bRefl.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_eU : Nat.log 2 envU.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_eL : Nat.log 2 envL.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_brU : Nat.log 2 envU.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvU.breaks_size; omega)) hlog_eU
      have hlog_brL : Nat.log 2 envL.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvL.breaks_size; omega)) hlog_eL
      have hlog_all : Nat.clog 2 (2 * allInts.length + 1) ≤ L + 1 := by
        have h1 : 2 * allInts.length + 1 ≤ 2 * (2 * n + 1) := by omega
        calc Nat.clog 2 (2 * allInts.length + 1)
            ≤ Nat.clog 2 (2 * (2 * n + 1)) := Nat.clog_mono_right 2 h1
          _ = L + 1 := by
            rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < 2 * (2 * n + 1))]
            have hdiv : (2 * (2 * n + 1) + 2 - 1) / 2 = 2 * n + 1 := by omega
            rw [hdiv]
      have hm_bD : bDual.length * Nat.clog 2 bDual.length ≤ n * L := Nat.mul_le_mul hbD_len hlog_bD
      have hm_bR : bRefl.length * Nat.clog 2 bRefl.length ≤ n * L := Nat.mul_le_mul hbR_len hlog_bR
      have hm_qU : rDual.length * (3 * Nat.log 2 envU.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rDual.length * (3 * Nat.log 2 envU.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrD_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hm_qL : rRefl.length * (3 * Nat.log 2 envL.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rRefl.length * (3 * Nat.log 2 envL.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrR_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hm_p : 4 * (allInts.length + 1) * (Nat.clog 2 (2 * allInts.length + 1) + 7) ≤
          8 * (n * L) + 64 * n + 4 * L + 32 := by
        calc 4 * (allInts.length + 1) * (Nat.clog 2 (2 * allInts.length + 1) + 7)
            ≤ 4 * (2 * n + 1) * (L + 8) := Nat.mul_le_mul (by omega) (by omega)
          _ = 8 * (n * L) + 64 * n + 4 * L + 32 := by ring
      have hexp : 120 * (n + 1) * (L + 1) = 120 * (n * L) + 120 * n + 120 * L + 120 := by ring
      rw [hexp]
      omega

end Papers.arxiv_2401_02897
