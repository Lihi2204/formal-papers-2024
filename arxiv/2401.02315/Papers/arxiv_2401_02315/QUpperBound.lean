module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Floor.Div
public import Papers.arxiv_2401_02315.TwoAndThreeColourBounds

/-!
# Upper Bounds on the Maximum Unbounded Flip Prefix `q(k)`

Colour-merging reductions for flip graphs and flip sequences, ruling out unbounded flip prefixes
above `k / 3` when `3 ∣ k` and above `⌈k / 2⌉` for general `k ≥ 2`, yielding the upper bound
on `q(k) = maxUnboundedFlipPrefix k` from Section 4.1 of `arXiv:2401.02315`. All declarations
live inside `namespace Papers.«arxiv-2401.02315»`.

## Main declarations

- **Ceiling-half equivalences**: `ceilDiv_two_eq`, `natCeil_half_eq`, `natCeil_half_eq_ceilDiv`.
- **Colour-merging degree bounds**: `threeBlock_isFlipSeq`, `last_lt_two_mul_sq_of_dvd_three`,
  `twoBlock_isFlipSeq_of_lt`, `last_le_choose_of_isFlipSeq`.
- **Unbounded-prefix exclusions**: `not_isUnboundedFlipPrefix_of_dvd_three`,
  `not_isUnboundedFlipPrefix_of_half_le`, `not_isUnboundedFlipPrefix_of_ceilHalf_le`,
  `not_isUnboundedFlipPrefix_of_natCeil_half_le`.
- **Main upper bound**: `maxUnboundedFlipPrefix_lt_upperBound`, `qKUpperBound`,
  `maxUnboundedFlipPrefix_lt_upperBound_div`, `maxUnboundedFlipPrefix_lt_upperBound_natCeil`,
  `maxUnboundedFlipPrefix_two`, `maxUnboundedFlipPrefix_three`.

## Source correspondence

Section 4.1 (`sections/section4.tex`) of `arXiv:2401.02315v3`:
- Theorem 4.1 (`qKUpperBound`, `sections/section4.tex:15`): `maxUnboundedFlipPrefix_lt_upperBound`
  (`qKUpperBound`), together with `not_isUnboundedFlipPrefix_of_dvd_three` and
  `not_isUnboundedFlipPrefix_of_ceilHalf_le`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph

section CeilHalfHelpers

/-- Ceiling division of `k : ℕ` by `2` equals `(k + 1) / 2`. -/
theorem ceilDiv_two_eq (k : ℕ) : k ⌈/⌉ 2 = (k + 1) / 2 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  rfl

/-- Natural ceiling `⌈(k : ℝ) / 2⌉₊` equals `(k + 1) / 2`. -/
theorem natCeil_half_eq (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2 := by
  cases k with
  | zero => simp
  | succ n =>
    set t := (n + 1 + 1) / 2
    have ht_pos : 0 < t := by omega
    have hlow_r : ((t - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by
      have h1 : ((2 * (t - 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((2 * (t - 1) : ℕ) : ℝ) = 2 * ((t - 1 : ℕ) : ℝ) := by push_cast; rfl
      linarith
    have hhigh_r : ((n + 1 : ℕ) : ℝ) / 2 ≤ (t : ℝ) := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; rfl
      linarith
    rw [Nat.ceil_eq_iff ht_pos.ne']
    exact ⟨hlow_r, hhigh_r⟩

/-- Natural ceiling `⌈(k : ℝ) / 2⌉₊` equals ceiling division `k ⌈/⌉ 2`. -/
theorem natCeil_half_eq_ceilDiv (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = k ⌈/⌉ 2 :=
  (natCeil_half_eq k).trans (ceilDiv_two_eq k).symm

end CeilHalfHelpers

section ThreeBlockRecoloring

private lemma sum_filter_threeBlock {k p : ℕ} (hp : 0 < p) (hpk : 3 * p = k)
    (f : Fin k → ℕ) (j : Fin 3) :
    (∑ i : Fin k with i.1 / p = j.1, f i) =
      ∑ s : Fin p, f ⟨j.1 * p + s.1, by nlinarith [j.isLt, s.isLt]⟩ := by
  symm
  refine Finset.sum_bij (fun s _ ↦ ⟨j.1 * p + s.1, by nlinarith [j.isLt, s.isLt]⟩) ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt s.isLt, zero_add]
  · intro _ _ _ _ h
    simpa [Fin.ext_iff] using h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 % p, Nat.mod_lt _ hp⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [← hi, mul_comm (i.1 / p) p, Nat.div_add_mod]
  · intro _ _
    rfl

private lemma strictMono_threeBlock_sum {k p : ℕ} (hp : 0 < p) (hpk : 3 * p = k)
    {f : Fin k → ℕ} (hf : StrictMono f) :
    StrictMono (fun j : Fin 3 ↦ ∑ i : Fin k with i.1 / p = j.1, f i) := by
  intro j₁ j₂ hj
  dsimp only
  rw [sum_filter_threeBlock hp hpk f j₁, sum_filter_threeBlock hp hpk f j₂]
  have hlt : ∀ s : Fin p, f ⟨j₁.1 * p + s.1, by nlinarith [j₁.isLt, s.isLt]⟩ <
      f ⟨j₂.1 * p + s.1, by nlinarith [j₂.isLt, s.isLt]⟩ := fun s ↦ hf <| by
    change j₁.1 * p + s.1 < j₂.1 * p + s.1
    nlinarith [show j₁.1 < j₂.1 from hj]
  exact Finset.sum_lt_sum (fun s _ ↦ (hlt s).le) ⟨⟨0, hp⟩, Finset.mem_univ _, hlt ⟨0, hp⟩⟩

private lemma strictAnti_threeBlock_sum {k p : ℕ} (hp : 0 < p) (hpk : 3 * p = k)
    {f : Fin k → ℕ} (hf : StrictAnti f) :
    StrictAnti (fun j : Fin 3 ↦ ∑ i : Fin k with i.1 / p = j.1, f i) := by
  intro j₁ j₂ hj
  dsimp only
  rw [sum_filter_threeBlock hp hpk f j₁, sum_filter_threeBlock hp hpk f j₂]
  have hlt : ∀ s : Fin p, f ⟨j₂.1 * p + s.1, by nlinarith [j₂.isLt, s.isLt]⟩ <
      f ⟨j₁.1 * p + s.1, by nlinarith [j₁.isLt, s.isLt]⟩ := fun s ↦ hf <| by
    change j₁.1 * p + s.1 < j₂.1 * p + s.1
    nlinarith [show j₁.1 < j₂.1 from hj]
  exact Finset.sum_lt_sum (fun s _ ↦ (hlt s).le) ⟨⟨0, hp⟩, Finset.mem_univ _, hlt ⟨0, hp⟩⟩

/-- Merging consecutive blocks of `p = k / 3` colours in a `k`-flip sequence with `3 ∣ k` and
`3 ≤ k` produces a `3`-flip sequence. -/
theorem threeBlock_isFlipSeq {k : ℕ} (hk : 3 ≤ k) (h3 : 3 ∣ k) {a : Fin k → ℕ}
    (ha : IsFlipSeq a) :
    let p := k / 3
    IsFlipSeq ![∑ i : Fin k with i.1 / p = 0, a i,
      ∑ i : Fin k with i.1 / p = 1, a i,
      ∑ i : Fin k with i.1 / p = 2, a i] := by
  intro p
  have hp : 0 < p := Nat.div_pos hk (by decide)
  have hpk : 3 * p = k := Nat.mul_div_cancel' h3
  rw [isFlipSeq_iff] at ha ⊢
  obtain ⟨V, hft, hne, G, hG⟩ := ha
  rw [isFlipGraph_iff] at hG
  rcases hG with ⟨_, hmono, hpos, hfin, _, C, hC⟩
  rw [isFlipColoring_iff] at hC
  let g : Fin k → Fin 3 := fun i ↦ ⟨i.1 / p, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Fin 3 → ℕ := fun j ↦ ∑ i : Fin k with i.1 / p = j.1, a i
  have hb_eq : ![∑ i : Fin k with i.1 / p = 0, a i, ∑ i : Fin k with i.1 / p = 1, a i,
      ∑ i : Fin k with i.1 / p = 2, a i] = b := by
    ext j; fin_cases j <;> rfl
  have hb_pos : ∀ j : Fin 3, 0 < b j := fun j ↦ by
    dsimp only [b]; rw [sum_filter_threeBlock hp hpk a j]
    exact lt_of_lt_of_le (hpos ⟨j.1 * p + 0, by nlinarith [j.isLt]⟩)
      (Finset.single_le_sum
        (f := fun s : Fin p ↦ a ⟨j.1 * p + s.1, by nlinarith [j.isLt, s.isLt]⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hp⟩ : Fin p)))
  have hfilt : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin k ↦ g i = j) =
      Finset.univ.filter fun i : Fin k ↦ i.1 / p = j.1 := fun j ↦ by
    ext i; simp [g, Fin.ext_iff]
  have hdeg : ∀ (j : Fin 3) (v : V), labelDegree (C.compRight g) j v = b j := fun j v ↦ by
    rw [labelDegree_compRight, hfilt j]; exact Finset.sum_congr rfl fun i _ ↦ hC.1 i v
  have hclosed : ∀ v : V,
      StrictAnti fun j : Fin 3 ↦ closedNbhdColorCount (C.compRight g) v j := fun v j₁ j₂ hj ↦ by
    dsimp only
    rw [closedNbhdColorCount_compRight, closedNbhdColorCount_compRight, hfilt j₁, hfilt j₂]
    exact strictAnti_threeBlock_sum hp hpk (hC.2 v) hj
  refine ⟨V, hft, hne, G, ?_⟩
  rw [isFlipGraph_iff, hb_eq]
  refine ⟨by decide, strictMono_threeBlock_sum hp hpk hmono, hb_pos, hfin, hne, C.compRight g, ?_⟩
  rw [isFlipColoring_iff]
  exact ⟨hdeg, hclosed⟩

/-- In any `k`-flip sequence with `3 ∣ k` and `3 ≤ k`, the largest colour degree satisfies
`a_{k-1} < 2 ((k / 3) * a_{k/3 - 1}) ^ 2`. -/
theorem last_lt_two_mul_sq_of_dvd_three {k : ℕ} (hk : 3 ≤ k) (h3 : 3 ∣ k) {a : Fin k → ℕ}
    (ha : IsFlipSeq a) :
    a ⟨k - 1, by omega⟩ <
      2 * ((k / 3) * a ⟨k / 3 - 1, by have := Nat.div_pos hk (by decide); omega⟩) ^ 2 := by
  set p := k / 3
  have hp : 0 < p := Nat.div_pos hk (by decide)
  have hpk : 3 * p = k := Nat.mul_div_cancel' h3
  have hb3 := threeFlipSeq_last_lt_two_mul_sq (threeBlock_isFlipSeq hk h3 ha)
  have hsum2 : (∑ i : Fin k with i.1 / p = 2, a i) =
      ∑ s : Fin p, a ⟨(2 : Fin 3).1 * p + s.1, by nlinarith [(2 : Fin 3).isLt, s.isLt]⟩ := by
    simpa [Fin.val_two] using sum_filter_threeBlock hp hpk a 2
  have hsum0 : (∑ i : Fin k with i.1 / p = 0, a i) =
      ∑ s : Fin p, a ⟨(0 : Fin 3).1 * p + s.1, by nlinarith [(0 : Fin 3).isLt, s.isLt]⟩ := by
    simpa [Fin.val_zero] using sum_filter_threeBlock hp hpk a 0
  have ha_last_le : a ⟨k - 1, by omega⟩ ≤ ∑ i : Fin k with i.1 / p = 2, a i := by
    rw [hsum2, show (⟨k - 1, by omega⟩ : Fin k) =
        ⟨(2 : Fin 3).1 * p + (p - 1), by rw [Fin.val_two]; omega⟩ from by
      ext; change k - 1 = (2 : Fin 3).1 * p + (p - 1); rw [Fin.val_two]; omega]
    exact Finset.single_le_sum
      (f := fun s : Fin p ↦
        a ⟨(2 : Fin 3).1 * p + s.1, by nlinarith [(2 : Fin 3).isLt, s.isLt]⟩)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin p))
  have hb0_le : (∑ i : Fin k with i.1 / p = 0, a i) ≤ p * a ⟨p - 1, by omega⟩ := by
    rw [hsum0]
    calc
      ∑ s : Fin p, a ⟨(0 : Fin 3).1 * p + s.1, by nlinarith [(0 : Fin 3).isLt, s.isLt]⟩
        ≤ ∑ _s : Fin p, a ⟨p - 1, by omega⟩ := Finset.sum_le_sum fun s _ ↦
          ha.strictMono.monotone <| by
            change (0 : Fin 3).1 * p + s.1 ≤ p - 1; rw [Fin.val_zero]; omega
      _ = p * a ⟨p - 1, by omega⟩ := by simp
  have hsq : 2 * (∑ i : Fin k with i.1 / p = 0, a i) ^ 2 ≤ 2 * (p * a ⟨p - 1, by omega⟩) ^ 2 := by
    gcongr
  exact lt_of_le_of_lt ha_last_le (lt_of_lt_of_le hb3 hsq)

end ThreeBlockRecoloring

section TwoBlockRecoloring

private lemma sum_filter_lt_eq {k t : ℕ} (ht : t < k) (f : Fin k → ℕ) :
    (∑ i : Fin k with i.1 < t, f i) = ∑ s : Fin t, f ⟨s.1, lt_trans s.isLt ht⟩ := by
  symm
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1, lt_trans s.isLt ht⟩) ?_ ?_ ?_ ?_
  · intro s _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact s.isLt
  · intro _ _ _ _ h; simpa [Fin.ext_iff] using h
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_filter_ge_eq {k t : ℕ} (f : Fin k → ℕ) :
    (∑ i : Fin k with t ≤ i.1, f i) = ∑ r : Fin (k - t), f ⟨t + r.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun r _ ↦ ⟨t + r.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right t r.1
  · intro _ _ _ _ h; ext; have hval := congrArg (Fin.val (n := k)) h; dsimp only at hval; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 - t, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩; dsimp only; omega
  · intro _ _; rfl

private lemma sum_ge_lt_sum_lt_of_strictAnti {k t : ℕ} (ht_lt : t < k) (hkt : k - t ≤ t)
    {e : Fin k → ℕ} (he : StrictAnti e) :
    (∑ i : Fin k with t ≤ i.1, e i) < ∑ i : Fin k with i.1 < t, e i := by
  rw [sum_filter_ge_eq, sum_filter_lt_eq ht_lt]
  have hpos : 0 < k - t := by omega
  have hpoint : ∀ r : Fin (k - t),
      e ⟨t + r.1, by omega⟩ < e ⟨r.1, lt_trans (lt_of_lt_of_le r.isLt hkt) ht_lt⟩ := fun r ↦
    he (by change r.1 < t + r.1; omega)
  have hlt1 : (∑ r : Fin (k - t), e ⟨t + r.1, by omega⟩) <
      ∑ r : Fin (k - t), e ⟨r.1, lt_trans (lt_of_lt_of_le r.isLt hkt) ht_lt⟩ :=
    Finset.sum_lt_sum (fun r _ ↦ (hpoint r).le) ⟨⟨0, hpos⟩, Finset.mem_univ _, hpoint ⟨0, hpos⟩⟩
  have hle2 : (∑ r : Fin (k - t), e ⟨r.1, lt_trans (lt_of_lt_of_le r.isLt hkt) ht_lt⟩) ≤
      ∑ s : Fin t, e ⟨s.1, lt_trans s.isLt ht_lt⟩ := by
    rw [show (∑ r : Fin (k - t), e ⟨r.1, lt_trans (lt_of_lt_of_le r.isLt hkt) ht_lt⟩) =
        ∑ s ∈ Finset.univ.image (Fin.castLE hkt), e ⟨s.1, lt_trans s.isLt ht_lt⟩ from by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun _ _ ↦ rfl
      · intro r₁ _ r₂ _ h; exact Fin.castLE_injective hkt h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact lt_of_lt_of_le hlt1 hle2

/-- Merging colours `< (k + 1) / 2` and `≥ (k + 1) / 2` in a `k`-flip sequence (`k ≥ 2`) yields
a `2`-flip sequence whenever the upper sum `c₁` strictly exceeds the lower sum `c₀`. -/
theorem twoBlock_isFlipSeq_of_lt {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : IsFlipSeq a)
    (hlt : (∑ i : Fin k with i.1 < (k + 1) / 2, a i) <
      ∑ i : Fin k with (k + 1) / 2 ≤ i.1, a i) :
    IsFlipSeq ![∑ i : Fin k with i.1 < (k + 1) / 2, a i,
      ∑ i : Fin k with (k + 1) / 2 ≤ i.1, a i] := by
  set t := (k + 1) / 2
  have ht_pos : 0 < t := by omega
  have ht_lt : t < k := by omega
  have hkt : k - t ≤ t := by omega
  rw [isFlipSeq_iff] at ha ⊢
  obtain ⟨V, hft, hne, G, hG⟩ := ha
  rw [isFlipGraph_iff] at hG
  rcases hG with ⟨_, hmono, hpos, hfin, _, C, hC⟩
  rw [isFlipColoring_iff] at hC
  let g : Fin k → Fin 2 := fun i ↦ if i.1 < t then 0 else 1
  let c : Fin 2 → ℕ := ![∑ i : Fin k with i.1 < t, a i, ∑ i : Fin k with t ≤ i.1, a i]
  have hc_mono : StrictMono c := fun j₁ j₂ hj ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd hj (by decide) | exact hlt
  have hc0_pos : 0 < c 0 := by
    change 0 < ∑ i : Fin k with i.1 < t, a i
    rw [sum_filter_lt_eq ht_lt]
    exact lt_of_lt_of_le (hpos ⟨0, lt_trans ht_pos ht_lt⟩)
      (Finset.single_le_sum (f := fun s : Fin t ↦ a ⟨s.1, lt_trans s.isLt ht_lt⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, ht_pos⟩ : Fin t)))
  have hc_pos : ∀ j : Fin 2, 0 < c j := fun j ↦ by
    fin_cases j
    · exact hc0_pos
    · exact lt_trans hc0_pos hlt
  have hfilt0 : (Finset.univ.filter fun i : Fin k ↦ g i = 0) =
      Finset.univ.filter fun i : Fin k ↦ i.1 < t := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs with hi <;> [exact iff_of_true rfl hi; exact iff_of_false (by decide) hi]
  have hfilt1 : (Finset.univ.filter fun i : Fin k ↦ g i = 1) =
      Finset.univ.filter fun i : Fin k ↦ t ≤ i.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs with hi
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by omega)⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  have hdeg : ∀ (j : Fin 2) (v : V), labelDegree (C.compRight g) j v = c j := fun j v ↦ by
    rw [labelDegree_compRight]
    fin_cases j
    · change (∑ i : Fin k with g i = 0, labelDegree C i v) = c 0
      rw [hfilt0]; exact Finset.sum_congr rfl fun i _ ↦ hC.1 i v
    · change (∑ i : Fin k with g i = 1, labelDegree C i v) = c 1
      rw [hfilt1]; exact Finset.sum_congr rfl fun i _ ↦ hC.1 i v
  have hclosed : ∀ v : V,
      StrictAnti fun j : Fin 2 ↦ closedNbhdColorCount (C.compRight g) v j := fun v j₁ j₂ hj ↦ by
    dsimp only
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd hj (by decide)
    · change closedNbhdColorCount (C.compRight g) v 1 <
          closedNbhdColorCount (C.compRight g) v 0
      rw [closedNbhdColorCount_compRight, closedNbhdColorCount_compRight, hfilt0, hfilt1]
      exact sum_ge_lt_sum_lt_of_strictAnti ht_lt hkt (hC.2 v)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  refine ⟨V, hft, hne, G, ?_⟩
  rw [isFlipGraph_iff]
  refine ⟨le_rfl, hc_mono, hc_pos, hfin, hne, C.compRight g, ?_⟩
  rw [isFlipColoring_iff]
  exact ⟨hdeg, hclosed⟩

private lemma le_choose_two_succ (n : ℕ) : n ≤ (n + 1).choose 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_one_sub_one]
    exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)

/-- In any `k`-flip sequence (`k ≥ 2`), letting `t = (k + 1) / 2`, the largest colour degree
satisfies `a_{k-1} ≤ (t * a_{t-1} + 1).choose 2`. -/
theorem last_le_choose_of_isFlipSeq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : IsFlipSeq a) :
    a ⟨k - 1, by omega⟩ ≤ ((k + 1) / 2 * a ⟨(k + 1) / 2 - 1, by omega⟩ + 1).choose 2 := by
  set t := (k + 1) / 2
  have ht_pos : 0 < t := by omega
  have ht_lt : t < k := by omega
  let c₀ := ∑ i : Fin k with i.1 < t, a i
  let c₁ := ∑ i : Fin k with t ≤ i.1, a i
  have ha_last_le : a ⟨k - 1, by omega⟩ ≤ c₁ := by
    dsimp only [c₁]; rw [sum_filter_ge_eq]
    rw [show (⟨k - 1, by omega⟩ : Fin k) = ⟨t + (k - t - 1), by omega⟩ from by
      ext; dsimp only; omega]
    exact Finset.single_le_sum (f := fun r : Fin (k - t) ↦ a ⟨t + r.1, by omega⟩)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨k - t - 1, by omega⟩ : Fin (k - t)))
  have hc₀_le : c₀ ≤ t * a ⟨t - 1, by omega⟩ := by
    dsimp only [c₀]; rw [sum_filter_lt_eq ht_lt]
    calc
      ∑ s : Fin t, a ⟨s.1, lt_trans s.isLt ht_lt⟩
        ≤ ∑ _s : Fin t, a ⟨t - 1, by omega⟩ := Finset.sum_le_sum fun s _ ↦
          ha.strictMono.monotone (by change s.1 ≤ t - 1; omega)
      _ = t * a ⟨t - 1, by omega⟩ := by simp
  by_cases hlt : c₀ < c₁
  · have h2 := bounds_of_isTwoFlipSeq (twoBlock_isFlipSeq_of_lt hk ha hlt)
    have hc₁_le : c₁ ≤ (c₀ + 1).choose 2 := le_trans h2.2.2 (Nat.sub_le _ _)
    exact ha_last_le.trans (hc₁_le.trans (Nat.choose_le_choose 2 (Nat.add_le_add_right hc₀_le 1)))
  · exact ha_last_le.trans ((Nat.le_of_not_lt hlt).trans (hc₀_le.trans (le_choose_two_succ _)))

end TwoBlockRecoloring

section UpperBound

/-- When `3 ∣ k` and `k ≥ 3`, no prefix length `q ≥ k / 3` can be an unbounded flip prefix. -/
theorem not_isUnboundedFlipPrefix_of_dvd_three {k q : ℕ} (hk : 3 ≤ k) (h3 : 3 ∣ k)
    (hq : k / 3 ≤ q) : ¬ IsUnboundedFlipPrefix k q := by
  intro h
  rw [isUnboundedFlipPrefix_iff] at h
  rcases h with ⟨_, hqk, m, hm⟩
  obtain ⟨a, hk', hq', hflip, hqm, hgt⟩ := hm (2 * ((k / 3) * m) ^ 2)
  have hp_pos : 0 < k / 3 := Nat.div_pos hk (by decide)
  have hp_le : a ⟨k / 3 - 1, by omega⟩ ≤ m := by
    rw [← hqm]; exact hflip.strictMono.monotone (by change k / 3 - 1 ≤ q - 1; omega)
  have hbound := last_lt_two_mul_sq_of_dvd_three hk h3 hflip
  have hsq : 2 * ((k / 3) * a ⟨k / 3 - 1, by omega⟩) ^ 2 ≤ 2 * ((k / 3) * m) ^ 2 := by gcongr
  have hlast_eq : a ⟨k - 1, hk'⟩ = a ⟨k - 1, by omega⟩ := rfl
  omega

/-- For `k ≥ 2`, no prefix length `q ≥ (k + 1) / 2` can be an unbounded flip prefix. -/
theorem not_isUnboundedFlipPrefix_of_half_le {k q : ℕ} (hk : 2 ≤ k) (hq : (k + 1) / 2 ≤ q) :
    ¬ IsUnboundedFlipPrefix k q := by
  intro h
  rw [isUnboundedFlipPrefix_iff] at h
  rcases h with ⟨_, hqk, m, hm⟩
  set t := (k + 1) / 2
  obtain ⟨a, hk', hq', hflip, hqm, hgt⟩ := hm ((t * m + 1).choose 2)
  have ht_pos : 0 < t := by omega
  have ht_le : a ⟨t - 1, by omega⟩ ≤ m := by
    rw [← hqm]; exact hflip.strictMono.monotone (by change t - 1 ≤ q - 1; omega)
  have hbound : a ⟨k - 1, hk'⟩ ≤ (t * a ⟨t - 1, by omega⟩ + 1).choose 2 :=
    last_le_choose_of_isFlipSeq hk hflip
  have hch : (t * a ⟨t - 1, by omega⟩ + 1).choose 2 ≤ (t * m + 1).choose 2 :=
    Nat.choose_le_choose 2 (Nat.add_le_add_right (Nat.mul_le_mul_left t ht_le) 1)
  omega

/-- For `k ≥ 2`, no prefix length `q ≥ k ⌈/⌉ 2` can be an unbounded flip prefix. -/
theorem not_isUnboundedFlipPrefix_of_ceilHalf_le {k q : ℕ} (hk : 2 ≤ k) (hq : k ⌈/⌉ 2 ≤ q) :
    ¬ IsUnboundedFlipPrefix k q := by
  rw [ceilDiv_two_eq] at hq
  exact not_isUnboundedFlipPrefix_of_half_le hk hq

/-- For `k ≥ 2`, no prefix length `q ≥ ⌈(k : ℝ) / 2⌉₊` can be an unbounded flip prefix. -/
theorem not_isUnboundedFlipPrefix_of_natCeil_half_le {k q : ℕ} (hk : 2 ≤ k)
    (hq : ⌈(k : ℝ) / 2⌉₊ ≤ q) : ¬ IsUnboundedFlipPrefix k q := by
  rw [natCeil_half_eq] at hq
  exact not_isUnboundedFlipPrefix_of_half_le hk hq

/-- Upper bound on the maximum unbounded flip prefix `q(k)` for `k ≥ 2`: `q(k) < k / 3` when
`3 ∣ k`, and `q(k) < k ⌈/⌉ 2` otherwise. -/
theorem maxUnboundedFlipPrefix_lt_upperBound {k : ℕ} (hk : 2 ≤ k) :
    maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2 := by
  refine maxUnboundedFlipPrefix_lt_of_forall ?_ ?_
  · split_ifs with hmod
    · exact Nat.div_pos (by omega) (by decide)
    · rw [ceilDiv_two_eq]; omega
  · intro q hq
    by_contra hnot
    have hle : (if k % 3 = 0 then k / 3 else k ⌈/⌉ 2) ≤ q := Nat.le_of_not_lt hnot
    split_ifs at hle with hmod
    · exact not_isUnboundedFlipPrefix_of_dvd_three (by omega) (Nat.dvd_of_mod_eq_zero hmod) hle hq
    · exact not_isUnboundedFlipPrefix_of_ceilHalf_le hk hle hq

/-- Upper bound on `q(k)` for `k ≥ 2`: `q(k) < k / 3` when `k % 3 = 0`, and `q(k) < k ⌈/⌉ 2`
otherwise. -/
theorem qKUpperBound {k : ℕ} (hk : 2 ≤ k) :
    maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else k ⌈/⌉ 2 :=
  maxUnboundedFlipPrefix_lt_upperBound hk

/-- Upper bound on `q(k)` for `k ≥ 2` using `(k + 1) / 2` in the non-multiple-of-three branch. -/
theorem maxUnboundedFlipPrefix_lt_upperBound_div {k : ℕ} (hk : 2 ≤ k) :
    maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else (k + 1) / 2 := by
  simpa [ceilDiv_two_eq] using maxUnboundedFlipPrefix_lt_upperBound hk

/-- Upper bound on `q(k)` for `k ≥ 2` using `⌈(k : ℝ) / 2⌉₊` in the non-multiple-of-three
branch. -/
theorem maxUnboundedFlipPrefix_lt_upperBound_natCeil {k : ℕ} (hk : 2 ≤ k) :
    maxUnboundedFlipPrefix k < if k % 3 = 0 then k / 3 else ⌈(k : ℝ) / 2⌉₊ := by
  simpa [natCeil_half_eq_ceilDiv] using maxUnboundedFlipPrefix_lt_upperBound hk

/-- For `k = 2`, there are no unbounded flip prefixes (`q(2) = 0`). -/
theorem maxUnboundedFlipPrefix_two : maxUnboundedFlipPrefix 2 = 0 := by
  have h := maxUnboundedFlipPrefix_lt_upperBound_div (k := 2) (by decide)
  norm_num at h
  omega

/-- For `k = 3`, there are no unbounded flip prefixes (`q(3) = 0`). -/
theorem maxUnboundedFlipPrefix_three : maxUnboundedFlipPrefix 3 = 0 := by
  have h := maxUnboundedFlipPrefix_lt_upperBound_div (k := 3) (by decide)
  norm_num at h
  omega

end UpperBound

end Papers.arxiv_2401_02315
