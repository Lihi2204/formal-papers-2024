module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11787.KatokLimits
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# Base Rank-One Construction for Divergent $(p(n), q(n))$-Averages

Constructs the base cutting-and-stacking rank-one parameters `divergentParams` for Section 3 of
`arXiv:2410.11787v3`, combining:
1. Stages `j ≡ 0 (mod 4)` realizing binary half-identity stages (`HasBinaryHalfStages`).
2. Stages `j ≡ 3 (mod 4)` enumerating every multi-block Katok-spacer configuration infinitely often
   (`HasAllKatokStages`), ensuring simple singular continuous zero-mean spectrum of the Poisson
   suspension.
3. Stages `j ≡ 1 (mod 4)` and `j ≡ 2 (mod 4)` cutting into two columns with `s_j(0) = 0` and large
   second spacer `s_j(1)` accommodating disjoint `(p(n), q(n))` floor blocks on `n_j < n ≤ N_j`.

## Main declarations

- `Papers.«arxiv-2410.11787».HasDivergentDiffs`: condition `u(n + 1) - u(n) → +∞` in `ℤ`.
- `Papers.«arxiv-2410.11787».divergentParams`: rank-one parameters for the base automorphism
  $\mathbf{S}$.
- `Papers.«arxiv-2410.11787».divergentParams_hasBinaryHalfStages`,
  `Papers.«arxiv-2410.11787».divergentParams_hasAllKatokStages`.
- `Papers.«arxiv-2410.11787».blockStartIdx`, `Papers.«arxiv-2410.11787».blockEndIdx`,
  `Papers.«arxiv-2410.11787».permStage_cut_and_spacers`,
  `Papers.«arxiv-2410.11787».permStage_pq_bounds`.

## Source correspondence

Corresponds to Section 3 (`\bf Automorphisms \s, \t` and `\bf Modification`) of
`arXiv:2410.11787v3` (`main.tex` lines 97–175).

## Formalization notes

See `PoissonSimpleSpectrum.lean` and `KatokTwoBlock.lean` for the analysis of the literal
two-block Katok-spacer formula and the multi-block Katok–Stepin stage repair.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Gap Sequences `p(n+1) - p(n) → +∞` -/

section GapSeq

/-- Hypothesis on `u : ℕ → ℕ` that `u(n + 1) - u(n) → +∞` in `ℤ`. -/
def HasDivergentDiffs (u : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ (u (n + 1) : ℤ) - (u n : ℤ)) atTop atTop

/-- Unfolding lemma for `HasDivergentDiffs`. -/
lemma hasDivergentDiffs_def (u : ℕ → ℕ) :
    HasDivergentDiffs u = Tendsto (fun n : ℕ ↦ (u (n + 1) : ℤ) - (u n : ℤ)) atTop atTop := by
  rfl

/-- Logical characterization of `HasDivergentDiffs`. -/
@[simp, grind =]
theorem hasDivergentDiffs_iff (u : ℕ → ℕ) :
    HasDivergentDiffs u ↔ Tendsto (fun n : ℕ ↦ (u (n + 1) : ℤ) - (u n : ℤ)) atTop atTop := by
  rfl

lemma exists_gap_bound_of_hasDivergentDiffs {u : ℕ → ℕ} (hu : HasDivergentDiffs u) (G : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, G ≤ u n ∧ u n + G ≤ u (n + 1) := by
  have hev1 := hu.eventually (eventually_ge_atTop (max (G : ℤ) 1))
  rw [eventually_atTop] at hev1
  obtain ⟨m₀, hm₀⟩ := hev1
  have hstep : ∀ k : ℕ, u m₀ + k ≤ u (m₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := hm₀ (m₀ + k) (Nat.le_add_right m₀ k)
      have h1 : (1 : ℤ) ≤ (u (m₀ + k + 1) : ℤ) - (u (m₀ + k) : ℤ) :=
        le_trans (le_max_right _ _) hdiff
      have hadd : m₀ + (k + 1) = m₀ + k + 1 := by omega
      rw [hadd]
      omega
  refine ⟨m₀ + G, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have h1 := hstep (n - m₀)
    have hadd : m₀ + (n - m₀) = n := by omega
    rw [hadd] at h1
    omega
  · have hdiff := hm₀ n (by omega)
    have hG : (G : ℤ) ≤ (u (n + 1) : ℤ) - (u n : ℤ) := le_trans (le_max_left _ _) hdiff
    omega

lemma tendsto_atTop_of_hasDivergentDiffs {u : ℕ → ℕ} (hu : HasDivergentDiffs u) :
    Tendsto u atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro G
  obtain ⟨n₀, hn₀⟩ := exists_gap_bound_of_hasDivergentDiffs hu G
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).1⟩

/-- Joint threshold `n_j` above which `p_seq` and `q_seq` are at least `2 * h` and have consecutive
gaps at least `4 * h`. -/
def gapStartIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (h : ℕ) : ℕ :=
  max (exists_gap_bound_of_hasDivergentDiffs hp (4 * h)).choose
    (exists_gap_bound_of_hasDivergentDiffs hq (4 * h)).choose

lemma gapStartIdx_spec (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (h : ℕ) {n : ℕ}
    (hn : gapStartIdx p_seq q_seq hp hq h ≤ n) :
    2 * h ≤ p_seq n ∧ p_seq n + 4 * h ≤ p_seq (n + 1) ∧
    2 * h ≤ q_seq n ∧ q_seq n + 4 * h ≤ q_seq (n + 1) := by
  have hp_spec := (exists_gap_bound_of_hasDivergentDiffs hp (4 * h)).choose_spec n
    (le_trans (le_max_left _ _) hn)
  have hq_spec := (exists_gap_bound_of_hasDivergentDiffs hq (4 * h)).choose_spec n
    (le_trans (le_max_right _ _) hn)
  exact ⟨by omega, hp_spec.2, by omega, hq_spec.2⟩

lemma gap_sep_of_gapStartIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (h : ℕ) :
    (∀ {m n : ℕ}, gapStartIdx p_seq q_seq hp hq h ≤ m → m < n → p_seq m + 4 * h ≤ p_seq n) ∧
    (∀ {m n : ℕ}, gapStartIdx p_seq q_seq hp hq h ≤ m → m < n → q_seq m + 4 * h ≤ q_seq n) := by
  constructor
  · intro m n hm hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    induction k with
    | zero =>
      simpa using (gapStartIdx_spec p_seq q_seq hp hq h hm).2.1
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (gapStartIdx_spec p_seq q_seq hp hq h (n := m + k + 1) (by omega)).2.1
      have h3 : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
      rw [h3]
      omega
  · intro m n hm hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    induction k with
    | zero =>
      simpa using (gapStartIdx_spec p_seq q_seq hp hq h hm).2.2.2
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (gapStartIdx_spec p_seq q_seq hp hq h (n := m + k + 1) (by omega)).2.2.2
      have h3 : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
      rw [h3]
      omega

end GapSeq

/-! ### 2. Infinitely-Repeated Enumeration of Katok-Spacer Parameter Tuples -/

section KatokEnum

private abbrev RawKatokCode := ℕ × (ℕ × ℕ) × List (ℕ × ℕ)

private abbrev ValidKatokTuple :=
  { t : Σ K : ℕ, (Fin K → ℕ) × (Fin K → ℕ) × ℕ × ℕ //
    1 ≤ t.1 ∧ (∀ i, 1 ≤ t.2.2.1 i) ∧ (∑ i : Fin t.1, t.2.2.1 i < 2 ^ t.2.2.2.1) ∧
    1 ≤ t.2.2.2.2 }

private def defaultValidKatokTuple : ValidKatokTuple :=
  ⟨⟨1, fun _ ↦ 0, fun _ ↦ 1, 1, 1⟩, le_rfl, fun _ ↦ le_rfl, by decide, le_rfl⟩

private lemma exists_surjective_validKatokTuple :
    ∃ enum : ℕ → ValidKatokTuple, Function.Surjective enum := by
  classical
  have hcount_raw : Countable RawKatokCode := inferInstance
  obtain ⟨f_raw, hf_raw⟩ := countable_iff_exists_surjective.mp hcount_raw
  let toValid : RawKatokCode → ValidKatokTuple := fun ⟨K, ⟨M, q⟩, L⟩ ↦
    let n : Fin K → ℕ := fun i ↦ (L.getD i.1 (0, 1)).1
    let a : Fin K → ℕ := fun i ↦ (L.getD i.1 (0, 1)).2
    if h : 1 ≤ K ∧ (∀ i, 1 ≤ a i) ∧ (∑ i : Fin K, a i < 2 ^ M) ∧ 1 ≤ q then
      ⟨⟨K, n, a, M, q⟩, h⟩
    else defaultValidKatokTuple
  refine ⟨fun m ↦ toValid (f_raw m), fun ⟨⟨K, n, a, M, q⟩, hvalid⟩ ↦ ?_⟩
  let L : List (ℕ × ℕ) := List.ofFn fun i : Fin K ↦ (n i, a i)
  obtain ⟨m, hm⟩ := hf_raw ⟨K, ⟨M, q⟩, L⟩
  refine ⟨m, ?_⟩
  dsimp only [toValid]
  rw [hm]
  have hn_eq : (fun i : Fin K ↦ (L.getD i.1 (0, 1)).1) = n := by
    ext i
    simp [L]
  have ha_eq : (fun i : Fin K ↦ (L.getD i.1 (0, 1)).2) = a := by
    ext i
    simp [L]
  apply Subtype.ext
  dsimp only
  split_ifs with hcond
  · change (⟨K, (fun i ↦ (L.getD i.1 (0, 1)).1, fun i ↦ (L.getD i.1 (0, 1)).2, M, q)⟩ :
        Σ K : ℕ, (Fin K → ℕ) × (Fin K → ℕ) × ℕ × ℕ) = ⟨K, (n, a, M, q)⟩
    rw [hn_eq, ha_eq]
  · exfalso
    apply hcond
    have ha_i : ∀ i : Fin K, (L.getD i.1 (0, 1)).2 = a i := congrFun ha_eq
    simp only [ha_i]
    exact hvalid

private def katokBaseEnum : ℕ → ValidKatokTuple :=
  exists_surjective_validKatokTuple.choose

private def katokEnum (m : ℕ) : ValidKatokTuple :=
  katokBaseEnum (Nat.unpair m).1

private lemma katokEnum_exists_ge (v : ValidKatokTuple) (m₀ : ℕ) :
    ∃ m ≥ m₀, katokEnum m = v := by
  obtain ⟨a, ha⟩ := exists_surjective_validKatokTuple.choose_spec v
  refine ⟨Nat.pair a m₀, ?_, ?_⟩
  · exact Nat.right_le_pair a m₀
  · dsimp only [katokEnum]
    rw [Nat.unpair_pair]
    exact ha

private def katokStageCut (m : ℕ) : ℕ :=
  let t := (katokEnum m).1
  let M := t.2.2.2.1
  let q := max (t.2.2.2.2 + m) 1
  2 ^ M * 2 ^ q

private lemma katokStageCut_ge_two (m : ℕ) : 2 ≤ katokStageCut m := by
  dsimp only [katokStageCut]
  have h1 : 1 ≤ 2 ^ (katokEnum m).1.2.2.2.1 := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ max ((katokEnum m).1.2.2.2.2 + m) 1 := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ max ((katokEnum m).1.2.2.2.2 + m) 1 :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  nlinarith

private lemma katok_block_index_unique {K : ℕ} (a : Fin K → ℕ) (q : ℕ)
    {i₁ i₂ : Fin K} {u₁ u₂ : ℕ} (hu₁ : u₁ < a i₁ * 2 ^ q) (hu₂ : u₂ < a i₂ * 2 ^ q)
    (heq : (∑ i' ∈ Finset.univ.filter (· < i₁), a i' * 2 ^ q) + u₁ =
      (∑ i' ∈ Finset.univ.filter (· < i₂), a i' * 2 ^ q) + u₂) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hne' : i₁ ≠ i₂ := hne
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hx
        · exact hlt
        · exact hx.trans hlt
      have hs := Finset.sum_le_sum_of_subset hsub (f := fun i' ↦ a i' * 2 ^ q)
      rw [Finset.sum_insert (by simp)] at hs
      omega
    · have hsub : insert i₂ (Finset.univ.filter (· < i₂)) ⊆ Finset.univ.filter (· < i₁) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hx
        · exact hgt
        · exact hx.trans hgt
      have hs := Finset.sum_le_sum_of_subset hsub (f := fun i' ↦ a i' * 2 ^ q)
      rw [Finset.sum_insert (by simp)] at hs
      omega
  subst hi
  exact ⟨rfl, by omega⟩

private def katokStageSpacers (m h c : ℕ) : ℕ := by
  classical
  exact
    let v := katokEnum m
    let K := v.1.1
    let n := v.1.2.1
    let a := v.1.2.2.1
    let q := max (v.1.2.2.2.2 + m) 1
    let D := 2 * Finset.univ.sup n + 1
    if _hh : D ≤ h then
      if hex : ∃ p : Fin K × ℕ, p.2 < a p.1 * 2 ^ q ∧
          c = (∑ i' ∈ Finset.univ.filter (· < p.1), a i' * 2 ^ q) + p.2 then
        let p := Classical.choose hex
        if p.2 + 1 < a p.1 * 2 ^ q then D - n p.1 else h + D
      else h + D
    else h + 1

private lemma katokStageSpacers_top_pos (m h : ℕ) :
    1 ≤ katokStageSpacers m h (katokStageCut m - 1) := by
  classical
  dsimp only [katokStageSpacers]
  by_cases hh : 2 * Finset.univ.sup (katokEnum m).1.2.1 + 1 ≤ h
  · rw [dite_eq_left hh]
    by_cases hex : ∃ p : Fin (katokEnum m).1.1 × ℕ,
        p.2 < (katokEnum m).1.2.2.1 p.1 * 2 ^ max ((katokEnum m).1.2.2.2.2 + m) 1 ∧
        katokStageCut m - 1 =
          (∑ i' ∈ Finset.univ.filter (· < p.1),
            (katokEnum m).1.2.2.1 i' * 2 ^ max ((katokEnum m).1.2.2.2.2 + m) 1) + p.2
    · rw [dite_eq_left hex]
      by_cases hlt : (Classical.choose hex).2 + 1 <
          (katokEnum m).1.2.2.1 (Classical.choose hex).1 *
            2 ^ max ((katokEnum m).1.2.2.2.2 + m) 1
      · exfalso
        have hspec := Classical.choose_spec hex
        have hsum_lt : ∑ i' : Fin (katokEnum m).1.1, (katokEnum m).1.2.2.1 i' <
            2 ^ (katokEnum m).1.2.2.2.1 := (katokEnum m).2.2.2.1
        have hlt_cut := RankOneParams.katok_block_start_add_lt
          (katokEnum m).1.2.2.1 (max ((katokEnum m).1.2.2.2.2 + m) 1)
          (katokEnum m).1.2.2.2.1 (katokStageCut m) rfl hsum_lt (Classical.choose hex).1
          (u := (Classical.choose hex).2 + 1) hlt
        have hcut_pos : 2 ≤ katokStageCut m := katokStageCut_ge_two m
        omega
      · rw [ite_eq_right hlt]
        omega
    · rw [dite_eq_right hex]
      omega
  · rw [dite_eq_right hh]
    omega

end KatokEnum

/-! ### 3. Base Rank-One Parameters `divergentParams` -/

section DivergentParams

/-- Guaranteed upper-index target `N_j`, chosen so `gapStartIdx / targetEndIdx → 0`. -/
def targetEndIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j h : ℕ) : ℕ :=
  (j + 2) * (gapStartIdx p_seq q_seq hp hq h + 1)

/-- Second-column spacer count on permutation stages `j % 4 ∈ {1, 2}`. -/
def permStageSpacer (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j h : ℕ) : ℕ :=
  let M := targetEndIdx p_seq q_seq hp hq j h
  let B := (Finset.range (M + 1)).sup (fun n ↦ max (p_seq n) (q_seq n))
  B + 8 * h + j + 2

private def divCutCount (j : ℕ) : ℕ :=
  if j % 4 = 3 then katokStageCut (j / 4) else 2

private lemma divCutCount_ge_two (j : ℕ) : 2 ≤ divCutCount j := by
  dsimp only [divCutCount]
  split_ifs
  · exact katokStageCut_ge_two (j / 4)
  · exact le_rfl

private def divSpacers (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j h : ℕ) (c : Fin (divCutCount j)) : ℕ :=
  if j % 4 = 3 then
    katokStageSpacers (j / 4) h (c : ℕ)
  else if j % 4 = 0 then
    if (c : ℕ) = 0 then 0 else h + j + 2
  else
    if (c : ℕ) = 0 then 0 else permStageSpacer p_seq q_seq hp hq j h

private lemma divSpacers_top_pos (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j h : ℕ) :
    1 ≤ divSpacers p_seq q_seq hp hq j h
      ⟨divCutCount j - 1,
        Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two (divCutCount_ge_two j)) Nat.zero_lt_one⟩ := by
  let topFin : Fin (divCutCount j) := ⟨divCutCount j - 1,
    Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two (divCutCount_ge_two j)) Nat.zero_lt_one⟩
  change 1 ≤ divSpacers p_seq q_seq hp hq j h topFin
  dsimp only [divSpacers]
  by_cases h3 : j % 4 = 3
  · rw [ite_eq_left h3]
    have hcut : divCutCount j = katokStageCut (j / 4) := ite_eq_left h3
    have hval : (topFin : ℕ) = katokStageCut (j / 4) - 1 := by simp [topFin, hcut]
    rw [hval]
    exact katokStageSpacers_top_pos (j / 4) h
  · rw [ite_eq_right h3]
    have hcut : divCutCount j = 2 := ite_eq_right h3
    have hval : (topFin : ℕ) = 1 := by simp [topFin, hcut]
    by_cases h0 : j % 4 = 0
    · rw [ite_eq_left h0, hval, ite_eq_right Nat.one_ne_zero]
      omega
    · rw [ite_eq_right h0, hval, ite_eq_right Nat.one_ne_zero]
      dsimp only [permStageSpacer]
      omega

private def divHeightRec (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let h := divHeightRec p_seq q_seq hp hq j
    let r := divCutCount j
    r * h + ∑ c : Fin r, divSpacers p_seq q_seq hp hq j h c

private lemma divHeightRec_strictMono (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) :
    StrictMono (divHeightRec p_seq q_seq hp hq) := by
  have hpos : ∀ j, 1 ≤ divHeightRec p_seq q_seq hp hq j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j _ =>
      dsimp only [divHeightRec]
      have hr := divCutCount_ge_two j
      have hmul : 2 ≤ divCutCount j * divHeightRec p_seq q_seq hp hq j := by nlinarith
      omega
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  dsimp only [divHeightRec]
  have hr := divCutCount_ge_two j
  have hh := hpos j
  have hmul : 2 * divHeightRec p_seq q_seq hp hq j ≤
      divCutCount j * divHeightRec p_seq q_seq hp hq j := Nat.mul_le_mul_right _ hr
  omega

/-- Rank-one parameters for the base automorphism $\mathbf{S}$ in Section 3 of
`arXiv:2410.11787`. -/
def divergentParams (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) : RankOneParams :=
  let rfn : ℕ → ℕ := divCutCount
  let hfn := divHeightRec p_seq q_seq hp hq
  let sfn : ∀ j, Fin (rfn j) → ℕ := fun j ↦ divSpacers p_seq q_seq hp hq j (hfn j)
  { r := rfn
    hr := divCutCount_ge_two
    s := sfn
    hs_top := fun j ↦ divSpacers_top_pos p_seq q_seq hp hq j (hfn j)
    htend := by
      have hL_pos : ∀ j : ℕ, 0 < (stageRec rfn sfn j).floorLen := by
        intro j
        induction j with
        | zero => exact zero_lt_one
        | succ j ih =>
          change 0 < (stageRec rfn sfn j).floorLen / (rfn j : ℝ)
          have hr_pos : (0 : ℝ) < rfn j := by
            exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (divCutCount_ge_two j)
          exact div_pos ih hr_pos
      have htot_mono : Monotone (fun j ↦ (stageRec rfn sfn j).totalLen) := by
        refine monotone_nat_of_le_succ fun j ↦ ?_
        change (stageRec rfn sfn j).totalLen ≤
          (stageRec rfn sfn j).totalLen +
            ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) * (stageRec rfn sfn (j + 1)).floorLen
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hL_pos (j + 1)).le)
      have htot_eq : ∀ j : ℕ, (stageRec rfn sfn j).totalLen =
          (hfn j : ℝ) * (stageRec rfn sfn j).floorLen := by
        intro j
        induction j with
        | zero =>
          change (1 : ℝ) = (hfn 0 : ℝ) * 1
          simp [hfn, divHeightRec]
        | succ j ih =>
          have hr_ne : (rfn j : ℝ) ≠ 0 := by
            exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (divCutCount_ge_two j)).ne'
          change (stageRec rfn sfn j).totalLen +
            ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) * ((stageRec rfn sfn j).floorLen / (rfn j : ℝ)) =
            ((rfn j * hfn j + ∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) *
              ((stageRec rfn sfn j).floorLen / (rfn j : ℝ))
          rw [ih]
          push_cast
          have hcancel : (rfn j : ℝ) * (hfn j : ℝ) * ((stageRec rfn sfn j).floorLen / (rfn j : ℝ)) =
              (hfn j : ℝ) * (stageRec rfn sfn j).floorLen := by
            calc
              (rfn j : ℝ) * (hfn j : ℝ) * ((stageRec rfn sfn j).floorLen / (rfn j : ℝ)) =
                  (hfn j : ℝ) * ((rfn j : ℝ) * ((stageRec rfn sfn j).floorLen / (rfn j : ℝ))) := by
                ring
              _ = (hfn j : ℝ) * (stageRec rfn sfn j).floorLen := by
                rw [mul_div_cancel₀ _ hr_ne]
          rw [add_mul, hcancel]
      have hexp : ∀ k : ℕ, (3 / 2 : ℝ) ^ k ≤ (stageRec rfn sfn (4 * k)).totalLen := by
        intro k
        induction k with
        | zero =>
          change (3 / 2 : ℝ) ^ 0 ≤ 1
          norm_num
        | succ k ih =>
          let j := 4 * k
          have hj0 : j % 4 = 0 := by omega
          have hr2 : rfn j = 2 := by
            dsimp only [rfn, divCutCount]
            exact ite_eq_right (by omega)
          have hsum_ge : hfn j ≤ ∑ c : Fin (rfn j), sfn j c := by
            let c1 : Fin (rfn j) := ⟨1, by omega⟩
            have hc1_val : sfn j c1 = hfn j + j + 2 := by
              dsimp only [sfn, divSpacers]
              rw [ite_eq_right (by omega), ite_eq_left hj0, ite_eq_right (by simp [c1])]
            have hle := Finset.single_le_sum (fun c _ ↦ Nat.zero_le (sfn j c)) (Finset.mem_univ c1)
            omega
          have hstep : (3 / 2 : ℝ) * (stageRec rfn sfn j).totalLen ≤
              (stageRec rfn sfn (j + 1)).totalLen := by
            change (3 / 2 : ℝ) * (stageRec rfn sfn j).totalLen ≤
              (stageRec rfn sfn j).totalLen +
                ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) * (stageRec rfn sfn (j + 1)).floorLen
            have hL1 : (stageRec rfn sfn (j + 1)).floorLen = (stageRec rfn sfn j).floorLen / 2 := by
              change (stageRec rfn sfn j).floorLen / (rfn j : ℝ) = _
              rw [hr2]
              norm_num
            have hcast : (hfn j : ℝ) ≤ ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) := by
              exact_mod_cast hsum_ge
            have hmul := mul_le_mul_of_nonneg_right hcast (hL_pos (j + 1)).le
            rw [hL1] at hmul ⊢
            rw [htot_eq j]
            linarith
          have hmono4 : (stageRec rfn sfn (j + 1)).totalLen ≤
              (stageRec rfn sfn (4 * (k + 1))).totalLen := htot_mono (by omega)
          rw [pow_succ']
          exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (le_trans hstep hmono4)
      rw [tendsto_atTop_atTop]
      intro b
      have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
      obtain ⟨k, hk⟩ := (hpow.eventually (eventually_ge_atTop b)).exists
      exact ⟨4 * k, fun j hj ↦ le_trans hk (le_trans (hexp k) (htot_mono hj))⟩ }

private lemma divergentParams_height_eq_rec (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    (divergentParams p_seq q_seq hp hq).height j = divHeightRec p_seq q_seq hp hq j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [(divergentParams p_seq q_seq hp hq).height_succ, ih]
    rfl

/-- `divergentParams` satisfies `HasBinaryHalfStages` along `j = 4 * k`. -/
theorem divergentParams_hasBinaryHalfStages (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    (divergentParams p_seq q_seq hp hq).HasBinaryHalfStages := by
  let p := divergentParams p_seq q_seq hp hq
  refine ⟨fun k ↦ 4 * k, ?_, fun k ↦ ?_⟩
  · intro a b hab
    dsimp only
    omega
  · dsimp only
    have hmod3 : ¬ ((4 * k) % 4 = 3) := by omega
    have hmod0 : (4 * k) % 4 = 0 := by omega
    have hr2 : p.r (4 * k) = 2 := by
      dsimp only [p, divergentParams, divCutCount]
      exact ite_eq_right hmod3
    refine ⟨hr2, ?_, ?_⟩
    · dsimp only [p, divergentParams, divSpacers]
      rw [ite_eq_right hmod3, ite_eq_left hmod0]
      simp
    · rw [divergentParams_height_eq_rec]
      dsimp only [p, divergentParams, divSpacers]
      rw [ite_eq_right hmod3, ite_eq_left hmod0, ite_eq_right Nat.one_ne_zero]
      omega

private lemma katokStageSpacers_eq_of_tuple (m h : ℕ) {K : ℕ} (n a : Fin K → ℕ) (M : ℕ)
    (hK : 1 ≤ K) (ha_pos : ∀ i, 1 ≤ a i) (hsum_lt : ∑ i : Fin K, a i < 2 ^ M)
    (hm_eq : katokEnum m = ⟨⟨K, n, a, M, 1⟩, hK, ha_pos, hsum_lt, le_rfl⟩)
    (hD : 2 * Finset.univ.sup n + 1 ≤ h) :
    let q := max (1 + m) 1
    let D := 2 * Finset.univ.sup n + 1
    (∀ (i : Fin K) (u : ℕ), u < a i * 2 ^ q →
      katokStageSpacers m h ((∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q) + u) =
        if u + 1 < a i * 2 ^ q then D - n i else h + D) ∧
    (∀ c : ℕ, (∑ i : Fin K, a i) * 2 ^ q ≤ c →
      katokStageSpacers m h c = h + D) := by
  classical
  dsimp only [katokStageSpacers]
  generalize katokEnum m = w at hm_eq ⊢
  subst hm_eq
  dsimp only
  constructor
  · intro i u hu
    rw [dite_eq_left hD]
    let start : ℕ := ∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ max (1 + m) 1
    have hex : ∃ pr : Fin K × ℕ, pr.2 < a pr.1 * 2 ^ max (1 + m) 1 ∧
        start + u = (∑ i' ∈ Finset.univ.filter (· < pr.1), a i' * 2 ^ max (1 + m) 1) + pr.2 :=
      ⟨(i, u), hu, rfl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    obtain ⟨hi_eq, hu_eq⟩ := katok_block_index_unique a (max (1 + m) 1) hspec.1 hu hspec.2.symm
    rw [hi_eq, hu_eq]
  · intro c hc
    rw [dite_eq_left hD]
    have hnot : ¬ ∃ pr : Fin K × ℕ, pr.2 < a pr.1 * 2 ^ max (1 + m) 1 ∧
        c = (∑ i' ∈ Finset.univ.filter (· < pr.1), a i' * 2 ^ max (1 + m) 1) + pr.2 := by
      rintro ⟨⟨i', u'⟩, hu', hceq⟩
      dsimp only at hu' hceq
      have hsub : insert i' (Finset.univ.filter (· < i')) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset hsub (f := fun x : Fin K ↦ a x * 2 ^ max (1 + m) 1)
      rw [Finset.sum_insert (by simp), ← Finset.sum_mul (Finset.univ : Finset (Fin K))] at hs
      omega
    rw [dite_eq_right hnot]

/-- `divergentParams` satisfies `HasAllKatokStages` along `j = 4 * m + 3`. -/
theorem divergentParams_hasAllKatokStages (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    (divergentParams p_seq q_seq hp hq).HasAllKatokStages := by
  let p := divergentParams p_seq q_seq hp hq
  intro K n a M hK ha_pos hsum_lt q₀
  let D := 2 * Finset.univ.sup n + 1
  let v : ValidKatokTuple := ⟨⟨K, n, a, M, 1⟩, hK, ha_pos, hsum_lt, le_rfl⟩
  obtain ⟨m, hm_ge, hm_eq⟩ := katokEnum_exists_ge v (max q₀ D)
  let j := 4 * m + 3
  let q := max (1 + m) 1
  have hmod3 : j % 4 = 3 := by omega
  have hdiv4 : j / 4 = m := by omega
  have hmono_h := divHeightRec_strictMono p_seq q_seq hp hq
  have hh_ge_j : j + 1 ≤ p.height j := by
    rw [divergentParams_height_eq_rec]
    have hid : ∀ k, k + 1 ≤ divHeightRec p_seq q_seq hp hq k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hlt : divHeightRec p_seq q_seq hp hq k <
            divHeightRec p_seq q_seq hp hq (k + 1) := hmono_h (Nat.lt_succ_self k)
        omega
    exact hid j
  have hq0_le_j : q₀ ≤ j := by
    have : q₀ ≤ m := le_trans (le_max_left q₀ D) hm_ge
    omega
  have hq0_le_q : q₀ ≤ q := by
    have : q₀ ≤ m := le_trans (le_max_left q₀ D) hm_ge
    omega
  have hD_le_h : D ≤ p.height j := by
    have : D ≤ m := le_trans (le_max_right q₀ D) hm_ge
    omega
  have hD_rec : D ≤ divHeightRec p_seq q_seq hp hq j := by
    rwa [← divergentParams_height_eq_rec p_seq q_seq hp hq j]
  have hkat := katokStageSpacers_eq_of_tuple m (divHeightRec p_seq q_seq hp hq j)
    n a M hK ha_pos hsum_lt hm_eq hD_rec
  refine ⟨j, q, hq0_le_j, hq0_le_q, hD_le_h, ?_⟩
  have hr_eq : p.r j = 2 ^ M * 2 ^ q := by
    dsimp only [p, divergentParams, divCutCount]
    rw [ite_eq_left hmod3, hdiv4, katokStageCut, hm_eq]
  refine ⟨hr_eq, hK, ha_pos, hsum_lt, le_max_right _ _, ?_, ?_⟩
  · intro i u hu
    dsimp only
    let start : ℕ := ∑ i' ∈ Finset.univ.filter (· < i), a i' * 2 ^ q
    have hlt_cut := RankOneParams.katok_block_start_add_lt a q M (p.r j) hr_eq hsum_lt i hu
    have hs_eq : p.s j ⟨start + u, hlt_cut⟩ = katokStageSpacers m (divHeightRec p_seq q_seq hp hq j)
        (start + u) := by
      dsimp only [p, divergentParams, divSpacers]
      rw [ite_eq_left hmod3, hdiv4]
    rw [hs_eq, hkat.1 i u hu, ← divergentParams_height_eq_rec p_seq q_seq hp hq j]
  · intro c hc
    have hs_eq : p.s j c = katokStageSpacers m (divHeightRec p_seq q_seq hp hq j) (c : ℕ) := by
      dsimp only [p, divergentParams, divSpacers]
      rw [ite_eq_left hmod3, hdiv4]
    rw [hs_eq, hkat.2 (c : ℕ) hc, ← divergentParams_height_eq_rec p_seq q_seq hp hq j]

/-! ### 4. Permutation Stage Bounds (`n_j`, `N_j`, and Column Structure) -/

/-- Stage-`j` lower index `n_j = gapStartIdx ... (height j)`. -/
def blockStartIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : ℕ :=
  gapStartIdx p_seq q_seq hp hq ((divergentParams p_seq q_seq hp hq).height j)

lemma blockStartIdx_eq (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) :
    blockStartIdx p_seq q_seq hp hq j =
      gapStartIdx p_seq q_seq hp hq ((divergentParams p_seq q_seq hp hq).height j) := by
  rfl

/-- Stage-`j` upper index `N_j` for the `(p_seq, q_seq)` block on `j % 4 ∈ {1, 2}`. -/
def blockEndIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (j : ℕ) : ℕ :=
  if j % 4 = 1 ∨ j % 4 = 2 then
    targetEndIdx p_seq q_seq hp hq j ((divergentParams p_seq q_seq hp hq).height j)
  else 0

lemma blockStartIdx_lt_blockEndIdx (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    blockStartIdx p_seq q_seq hp hq j < blockEndIdx p_seq q_seq hp hq j := by
  dsimp only [blockStartIdx, blockEndIdx, targetEndIdx]
  rw [ite_eq_left hj]
  nlinarith

lemma blockStartIdx_div_blockEndIdx_le (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    (blockStartIdx p_seq q_seq hp hq j : ℝ) / (blockEndIdx p_seq q_seq hp hq j : ℝ) ≤
      1 / ((j + 2 : ℕ) : ℝ) := by
  dsimp only [blockStartIdx, blockEndIdx, targetEndIdx]
  rw [ite_eq_left hj]
  set n₀ := gapStartIdx p_seq q_seq hp hq ((divergentParams p_seq q_seq hp hq).height j)
  have hpos1 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
  have hpos2 : (0 : ℝ) < (n₀ + 1 : ℕ) := by positivity
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
  push_cast
  nlinarith

lemma blockEndIdx_ge_stage (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    j + 2 ≤ blockEndIdx p_seq q_seq hp hq j := by
  dsimp only [blockEndIdx, targetEndIdx]
  rw [ite_eq_left hj]
  nlinarith

lemma permStage_cut_and_spacers (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) :
    (divergentParams p_seq q_seq hp hq).r j = 2 ∧
    (∀ hc0 : 0 < (divergentParams p_seq q_seq hp hq).r j,
      (divergentParams p_seq q_seq hp hq).s j ⟨0, hc0⟩ = 0) ∧
    (divergentParams p_seq q_seq hp hq).height (j + 1) =
      2 * (divergentParams p_seq q_seq hp hq).height j +
        permStageSpacer p_seq q_seq hp hq j ((divergentParams p_seq q_seq hp hq).height j) := by
  let p := divergentParams p_seq q_seq hp hq
  have h3 : ¬ (j % 4 = 3) := by omega
  have h0 : ¬ (j % 4 = 0) := by omega
  have hr2 : p.r j = 2 := by
    dsimp only [p, divergentParams, divCutCount]
    exact ite_eq_right h3
  have hs0 : ∀ hc0 : 0 < p.r j, p.s j ⟨0, hc0⟩ = 0 := fun hc0 ↦ by
    dsimp only [p, divergentParams, divSpacers]
    rw [ite_eq_right h3, ite_eq_right h0]
    simp
  have hs1 : p.s j ⟨1, by omega⟩ = permStageSpacer p_seq q_seq hp hq j (p.height j) := by
    rw [divergentParams_height_eq_rec]
    dsimp only [p, divergentParams, divSpacers]
    rw [ite_eq_right h3, ite_eq_right h0, ite_eq_right Nat.one_ne_zero]
  refine ⟨hr2, hs0, ?_⟩
  rw [p.height_succ j]
  have hne01 : (⟨0, by omega⟩ : Fin (p.r j)) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hsum : ∑ c : Fin (p.r j), p.s j c =
      p.s j ⟨0, by omega⟩ + p.s j ⟨1, by omega⟩ := by
    have hfin : (Finset.univ : Finset (Fin (p.r j))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      omega
    rw [hfin, Finset.sum_pair hne01]
  change p.r j * p.height j + ∑ c : Fin (p.r j), p.s j c =
    2 * p.height j + permStageSpacer p_seq q_seq hp hq j (p.height j)
  rw [hsum, hs0 _, hs1, zero_add, hr2]

lemma permStage_pq_bounds (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) {j : ℕ} (hj : j % 4 = 1 ∨ j % 4 = 2) {n : ℕ}
    (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j) :
    2 * (divergentParams p_seq q_seq hp hq).height j ≤ p_seq n ∧
    p_seq n + 4 * (divergentParams p_seq q_seq hp hq).height j <
      (divergentParams p_seq q_seq hp hq).height (j + 1) ∧
    2 * (divergentParams p_seq q_seq hp hq).height j ≤ q_seq n ∧
    q_seq n + 4 * (divergentParams p_seq q_seq hp hq).height j <
      (divergentParams p_seq q_seq hp hq).height (j + 1) := by
  have hspec := gapStartIdx_spec p_seq q_seq hp hq
    ((divergentParams p_seq q_seq hp hq).height j) (le_of_lt hn1)
  have hM : n ≤ targetEndIdx p_seq q_seq hp hq j
      ((divergentParams p_seq q_seq hp hq).height j) := by
    dsimp only [blockEndIdx] at hn2
    rwa [ite_eq_left hj] at hn2
  have hsup : max (p_seq n) (q_seq n) ≤
      (Finset.range (targetEndIdx p_seq q_seq hp hq j
        ((divergentParams p_seq q_seq hp hq).height j) + 1)).sup
        (fun m ↦ max (p_seq m) (q_seq m)) :=
    Finset.le_sup (f := fun m ↦ max (p_seq m) (q_seq m)) (Finset.mem_range.mpr (by omega))
  have hh' := (permStage_cut_and_spacers p_seq q_seq hp hq hj).2.2
  have hp_le : p_seq n ≤ (Finset.range (targetEndIdx p_seq q_seq hp hq j
      ((divergentParams p_seq q_seq hp hq).height j) + 1)).sup
        (fun m ↦ max (p_seq m) (q_seq m)) :=
    le_trans (le_max_left (p_seq n) (q_seq n)) hsup
  have hq_le : q_seq n ≤ (Finset.range (targetEndIdx p_seq q_seq hp hq j
      ((divergentParams p_seq q_seq hp hq).height j) + 1)).sup
        (fun m ↦ max (p_seq m) (q_seq m)) :=
    le_trans (le_max_right (p_seq n) (q_seq n)) hsup
  dsimp only [permStageSpacer] at hh'
  exact ⟨hspec.1, by omega, hspec.2.2.1, by omega⟩

end DivergentParams

end Papers.arxiv_2410_11787
