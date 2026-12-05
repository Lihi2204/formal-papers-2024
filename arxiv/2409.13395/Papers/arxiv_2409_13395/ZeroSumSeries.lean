module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.DFiniteClosure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13395.SegmentSeries

/-!
# Zero-Sum `ℓ¹`-Norm Generating Series `G_1, G_2, G_3, G_4`

This module defines the zero-sum `ℓ¹`-norm tuple finsets `zeroSumTuples k n`, counts
`zeroSumCount k n`, and formal generating series `zeroSumSeries k = ∑_{n ≥ 0} zeroSumCount k n Xⁿ`
for `k = 1, 2, 3, 4`, proving exact closed-form rational equations and integer D-finiteness
for `G_1, G_2, G_3, G_4` used in Section 3.3 of Corentin Bodart, *A virtually nilpotent group
whose Green series is not D-finite* (`arXiv:2409.13395`).

## Main declarations

* `Papers.arxiv_2409_13395.zeroSumTuples`, `Papers.arxiv_2409_13395.zeroSumCount`,
  `Papers.arxiv_2409_13395.zeroSumSeries`, `Papers.arxiv_2409_13395.zeroSumCount_odd`,
  `Papers.arxiv_2409_13395.zeroSumCount_one`, `Papers.arxiv_2409_13395.zeroSumCount_two_even`,
  `Papers.arxiv_2409_13395.zeroSumCount_three_even`,
  `Papers.arxiv_2409_13395.zeroSumCount_four_even`,
  `Papers.arxiv_2409_13395.zeroSumSeries_one`,
  `Papers.arxiv_2409_13395.one_sub_X_sq_mul_zeroSumSeries_two`,
  `Papers.arxiv_2409_13395.one_sub_X_sq_sq_mul_zeroSumSeries_three`,
  `Papers.arxiv_2409_13395.one_sub_X_sq_cube_mul_zeroSumSeries_four`,
  `Papers.arxiv_2409_13395.isIntDFinite_zeroSumSeries_one`,
  `Papers.arxiv_2409_13395.isIntDFinite_zeroSumSeries_two`,
  `Papers.arxiv_2409_13395.isIntDFinite_zeroSumSeries_three`,
  `Papers.arxiv_2409_13395.isIntDFinite_zeroSumSeries_four`.

## Source correspondence

* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.3 (rationality and D-finiteness of the zero-sum block pieces for `R_1`):
    `Papers.arxiv_2409_13395.zeroSumSeries` and its closed forms and D-finiteness for `k = 1, 2,
    3, 4`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### Zero-Sum `ℓ¹`-Norm Generating Series `G_k(X)` (`k = 1, 2, 3, 4`) -/

section ZeroSumSeries

/-- The finite set of integer `k`-tuples summing to `0` with `ℓ¹`-norm equal to `n`. -/
def zeroSumTuples (k n : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun a ↦ (∑ i : Fin k, a i = 0) ∧ (∑ i : Fin k, (a i).natAbs = n)

/-- Membership characterization for `zeroSumTuples`. -/
theorem mem_zeroSumTuples {k n : ℕ} {a : Fin k → ℤ} :
    a ∈ zeroSumTuples k n ↔ (∑ i : Fin k, a i = 0) ∧ (∑ i : Fin k, (a i).natAbs = n) := by
  rw [zeroSumTuples, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, h⟩
    have hi : (a i).natAbs ≤ n :=
      (Finset.single_le_sum (f := fun j ↦ (a j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans h.2.le
    constructor <;> omega

/-- Number of integer `k`-tuples summing to `0` with `ℓ¹`-norm equal to `n`. -/
def zeroSumCount (k n : ℕ) : ℕ :=
  (zeroSumTuples k n).card

/-- Definitional unfolding of `zeroSumCount`. -/
theorem zeroSumCount_def (k n : ℕ) : zeroSumCount k n = (zeroSumTuples k n).card := rfl

/-- Generating series `G_k(X) = ∑_{n ≥ 0} zeroSumCount k n * Xⁿ` in `ℤ⟦X⟧`. -/
noncomputable def zeroSumSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (zeroSumCount k n : ℤ)

/-- Coefficient formula for `zeroSumSeries`. -/
@[simp]
theorem coeff_zeroSumSeries (k n : ℕ) :
    PowerSeries.coeff n (zeroSumSeries k) = (zeroSumCount k n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Every zero-sum tuple has even `ℓ¹`-norm, so `zeroSumCount k (2 * n + 1) = 0`. -/
theorem zeroSumCount_odd (k n : ℕ) : zeroSumCount k (2 * n + 1) = 0 := by
  rw [zeroSumCount]
  have hemp : zeroSumTuples k (2 * n + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨hsum, hnorm⟩ := mem_zeroSumTuples.mp ha
    have hev : (2 : ℤ) ∣ ∑ i : Fin k, (((a i).natAbs : ℤ) - a i) := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      rcases le_or_gt 0 (a i) with h | h
      · rw [Int.natAbs_of_nonneg h, sub_self]; exact dvd_zero 2
      · have habs : ((a i).natAbs : ℤ) = -a i := by omega
        rw [habs, show -a i - a i = 2 * (-a i) by ring]
        exact dvd_mul_right 2 _
    rw [Finset.sum_sub_distrib, hsum, sub_zero, ← Nat.cast_sum, hnorm] at hev
    omega
  rw [hemp, Finset.card_empty]

/-- Exact formula for `zeroSumCount 1 n`. -/
theorem zeroSumCount_one (n : ℕ) : zeroSumCount 1 n = if n = 0 then 1 else 0 := by
  rw [zeroSumCount]
  by_cases hn : n = 0
  · subst hn
    have hsing : zeroSumTuples 1 0 = {fun _ ↦ 0} := by
      ext a
      rw [mem_zeroSumTuples, Finset.mem_singleton]
      constructor
      · intro ⟨hsum, _⟩
        funext i; fin_cases i
        simpa using hsum
      · rintro rfl; simp
    rw [ite_eq_left rfl, hsing, Finset.card_singleton]
  · have hemp : zeroSumTuples 1 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨hsum, hnorm⟩ := mem_zeroSumTuples.mp ha
      simp only [Fin.sum_univ_one] at hsum hnorm
      rw [hsum, Int.natAbs_zero] at hnorm
      exact hn hnorm.symm
    rw [ite_eq_right hn, hemp, Finset.card_empty]

/-- Exact formula for `zeroSumCount 2 (2 * n)`. -/
theorem zeroSumCount_two_even (n : ℕ) :
    zeroSumCount 2 (2 * n) = if n = 0 then 1 else 2 := by
  rw [zeroSumCount]
  by_cases hn : n = 0
  · subst hn
    have hsing : zeroSumTuples 2 0 = {fun _ ↦ 0} := by
      ext a
      rw [mem_zeroSumTuples, Finset.mem_singleton]
      constructor
      · intro ⟨_, hnorm⟩
        simp only [Fin.sum_univ_two] at hnorm
        funext i; fin_cases i
        · change a 0 = 0; omega
        · change a 1 = 0; omega
      · rintro rfl; simp
    rw [ite_eq_left rfl, mul_zero, hsing, Finset.card_singleton]
  · let t₁ : Fin 2 → ℤ := ![((n : ℤ)), -(n : ℤ)]
    let t₂ : Fin 2 → ℤ := ![-(n : ℤ), ((n : ℤ))]
    have hne : t₁ ≠ t₂ := fun h ↦ by
      have h0 := congrFun h 0
      simp only [t₁, t₂, Matrix.cons_val_zero] at h0
      omega
    have hpair : zeroSumTuples 2 (2 * n) = {t₁, t₂} := by
      ext a
      rw [mem_zeroSumTuples, Finset.mem_insert, Finset.mem_singleton]
      simp only [Fin.sum_univ_two]
      constructor
      · intro ⟨hsum, hnorm⟩
        have ha1 : a 1 = -a 0 := by omega
        have habs : (a 0).natAbs = n := by rw [ha1, Int.natAbs_neg] at hnorm; omega
        rcases le_or_gt 0 (a 0) with h | h
        · left
          funext i; fin_cases i
          · change a 0 = (n : ℤ); omega
          · change a 1 = -(n : ℤ); omega
        · right
          funext i; fin_cases i
          · change a 0 = -(n : ℤ); omega
          · change a 1 = (n : ℤ); omega
      · rintro (rfl | rfl)
        · simp only [t₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            add_neg_cancel, Int.natAbs_neg, Int.natAbs_natCast, true_and]
          omega
        · simp only [t₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            neg_add_cancel, Int.natAbs_neg, Int.natAbs_natCast, true_and]
          omega
    rw [ite_eq_right hn, hpair, Finset.card_pair hne]

/-! #### Pair-Count Lemma for `k = 3` and `k = 4` -/

private def pairSet (s : ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    fun p ↦ p.1 + p.2 = s ∧ p.1.natAbs + p.2.natAbs = L

private theorem mem_pairSet {s : ℤ} {L : ℕ} {p : ℤ × ℤ} :
    p ∈ pairSet s L ↔ p.1 + p.2 = s ∧ p.1.natAbs + p.2.natAbs = L := by
  rw [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩

private theorem card_pairSet (s : ℤ) (L : ℕ) :
    (pairSet s L).card =
      if L < s.natAbs ∨ ¬ Even (L - s.natAbs) then 0
      else if L = s.natAbs then s.natAbs + 1
      else 2 := by
  by_cases hbad : L < s.natAbs ∨ ¬ Even (L - s.natAbs)
  · rw [ite_eq_left hbad]
    have hemp : pairSet s L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hsum, hnorm⟩ := mem_pairSet.mp hp
      rcases hbad with hlt | hodd
      · omega
      · apply hodd
        rw [Nat.even_iff]
        omega
    rw [hemp, Finset.card_empty]
  · rw [ite_eq_right hbad]
    push Not at hbad
    obtain ⟨hle, hev⟩ := hbad
    by_cases heq : L = s.natAbs
    · rw [ite_eq_left heq]
      subst heq
      rcases le_or_gt 0 s with hs | hs
      · have hbij : (pairSet s s.natAbs).card = (Finset.Icc (0 : ℤ) s).card := by
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hsum, hnorm⟩ := mem_pairSet.mp hp
            rw [Finset.mem_Icc]; omega
          · intro p₁ hp₁ p₂ hp₂ h1
            have hs1 := (mem_pairSet.mp hp₁).1
            have hs2 := (mem_pairSet.mp hp₂).1
            exact Prod.ext h1 (by omega)
          · intro u hu
            rw [Finset.mem_Icc] at hu
            refine ⟨(u, s - u), mem_pairSet.mpr ⟨by ring, by omega⟩, rfl⟩
        rw [hbij, Int.card_Icc]
        omega
      · have hbij : (pairSet s s.natAbs).card = (Finset.Icc s (0 : ℤ)).card := by
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hsum, hnorm⟩ := mem_pairSet.mp hp
            rw [Finset.mem_Icc]; omega
          · intro p₁ hp₁ p₂ hp₂ h1
            have hs1 := (mem_pairSet.mp hp₁).1
            have hs2 := (mem_pairSet.mp hp₂).1
            exact Prod.ext h1 (by omega)
          · intro u hu
            rw [Finset.mem_Icc] at hu
            refine ⟨(u, s - u), mem_pairSet.mpr ⟨by ring, by omega⟩, rfl⟩
        rw [hbij, Int.card_Icc]
        omega
    · rw [ite_eq_right heq]
      have hgt : s.natAbs < L := lt_of_le_of_ne hle (Ne.symm heq)
      obtain ⟨r, hr⟩ : ∃ r : ℕ, L = s.natAbs + 2 * r ∧ 0 < r := by
        rw [Nat.even_iff] at hev
        exact ⟨(L - s.natAbs) / 2, by omega, by omega⟩
      have hpos : 0 < r := hr.2
      let u₁ : ℤ := if 0 ≤ s then -(r : ℤ) else s - (r : ℤ)
      let u₂ : ℤ := if 0 ≤ s then s + (r : ℤ) else (r : ℤ)
      have hne : (u₁, s - u₁) ≠ (u₂, s - u₂) := by
        intro h
        have h1 := congrArg Prod.fst h
        dsimp only [u₁, u₂] at h1
        split_ifs at h1 <;> omega
      have hpair : pairSet s L = {(u₁, s - u₁), (u₂, s - u₂)} := by
        ext ⟨u, v⟩
        rw [mem_pairSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
        dsimp only [u₁, u₂]
        split_ifs with hs
        · constructor
          · intro ⟨hsum, hnorm⟩
            have hv : v = s - u := by omega
            subst hv
            by_cases hu : u < 0
            · left; exact ⟨by omega, by omega⟩
            · right; exact ⟨by omega, by omega⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by ring, by omega⟩
        · constructor
          · intro ⟨hsum, hnorm⟩
            have hv : v = s - u := by omega
            subst hv
            by_cases hu : u < s
            · left; exact ⟨by omega, by omega⟩
            · right; exact ⟨by omega, by omega⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by ring, by omega⟩
      rw [hpair, Finset.card_pair hne]

/-- Exact formula for `zeroSumCount 3 (2 * n)`. -/
theorem zeroSumCount_three_even (n : ℕ) :
    zeroSumCount 3 (2 * n) = if n = 0 then 1 else 6 * n := by
  rw [zeroSumCount]
  by_cases hn : n = 0
  · subst hn
    have hsing : zeroSumTuples 3 0 = {fun _ ↦ 0} := by
      ext a
      rw [mem_zeroSumTuples, Finset.mem_singleton]
      constructor
      · intro ⟨_, hnorm⟩
        simp only [Fin.sum_univ_three] at hnorm
        funext i; fin_cases i
        · change a 0 = 0; omega
        · change a 1 = 0; omega
        · change a 2 = 0; omega
      · rintro rfl; simp
    rw [ite_eq_left rfl, mul_zero, hsing, Finset.card_singleton]
  · rw [ite_eq_right hn]
    have hcard : (zeroSumTuples 3 (2 * n)).card =
        ∑ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (pairSet (-s) (2 * n - s.natAbs)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun a _ ↦ ⟨a 0, (a 1, a 2)⟩)
        ?_ ?_ ?_
      · intro a ha
        obtain ⟨hsum, hnorm⟩ := mem_zeroSumTuples.mp ha
        simp only [Fin.sum_univ_three] at hsum hnorm
        rw [Finset.mem_sigma, Finset.mem_Icc, mem_pairSet]
        dsimp only
        refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · intro a₁ _ a₂ _ h
        have h0 : a₁ 0 = a₂ 0 := congrArg Sigma.fst h
        have h12 : (a₁ 1, a₁ 2) = (a₂ 1, a₂ 2) := by
          have := (Sigma.mk.inj_iff.mp h).2
          exact eq_of_heq this
        funext i
        fin_cases i
        · exact h0
        · exact congrArg Prod.fst h12
        · exact congrArg Prod.snd h12
      · rintro ⟨s, ⟨u, v⟩⟩ h
        rw [Finset.mem_sigma, Finset.mem_Icc, mem_pairSet] at h
        dsimp only at h
        refine ⟨![s, u, v], mem_zeroSumTuples.mpr ?_, rfl⟩
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact ⟨by omega, by omega⟩
    rw [hcard]
    have hterm : ∀ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (pairSet (-s) (2 * n - s.natAbs)).card =
          if s = (n : ℤ) ∨ s = -(n : ℤ) then n + 1 else 2 := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [card_pairSet, Int.natAbs_neg]
      have hle : s.natAbs ≤ 2 * n - s.natAbs := by omega
      have hev : Even (2 * n - s.natAbs - s.natAbs) := by rw [Nat.even_iff]; omega
      rw [ite_eq_right (by push Not; exact ⟨hle, hev⟩)]
      by_cases habs : s.natAbs = n
      · have hcond : 2 * n - s.natAbs = s.natAbs := by omega
        have hor : s = (n : ℤ) ∨ s = -(n : ℤ) := by omega
        rw [ite_eq_left hcond, ite_eq_left hor, habs]
      · have hcond : 2 * n - s.natAbs ≠ s.natAbs := by omega
        have hor : ¬ (s = (n : ℤ) ∨ s = -(n : ℤ)) := by omega
        rw [ite_eq_right hcond, ite_eq_right hor]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
        insert (n : ℤ) (insert (-(n : ℤ)) (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1))) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hne_pm : (n : ℤ) ≠ -(n : ℤ) := by omega
    have hnot1 : (n : ℤ) ∉ insert (-(n : ℤ)) (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -(n : ℤ) ∉ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    simp only [true_or, or_true, ↓reduceIte]
    have hmid : ∑ s ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1),
        (if s = (n : ℤ) ∨ s = -(n : ℤ) then n + 1 else 2) =
        ∑ _s ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1), 2 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        rw [ite_eq_right (by omega)]
    rw [hmid, Finset.sum_const, smul_eq_mul, Int.card_Icc]
    have hcard_mid : ((n : ℤ) - 1 + 1 - (-(n : ℤ) + 1)).toNat = 2 * n - 1 := by omega
    rw [hcard_mid]
    omega

/-- Exact formula for `zeroSumCount 4 (2 * n)`. -/
theorem zeroSumCount_four_even (n : ℕ) :
    zeroSumCount 4 (2 * n) = if n = 0 then 1 else 10 * n ^ 2 + 2 := by
  rw [zeroSumCount]
  by_cases hn : n = 0
  · subst hn
    have hsing : zeroSumTuples 4 0 = {fun _ ↦ 0} := by
      ext a
      rw [mem_zeroSumTuples, Finset.mem_singleton]
      constructor
      · intro ⟨_, hnorm⟩
        simp only [Fin.sum_univ_four] at hnorm
        funext i; fin_cases i
        · change a 0 = 0; omega
        · change a 1 = 0; omega
        · change a 2 = 0; omega
        · change a 3 = 0; omega
      · rintro rfl; simp
    rw [ite_eq_left rfl, mul_zero, hsing, Finset.card_singleton]
  · rw [ite_eq_right hn]
    have hcard : (zeroSumTuples 4 (2 * n)).card =
        ∑ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ j ∈ Finset.range (n - s.natAbs + 1),
            (pairSet s (s.natAbs + 2 * j)).card *
              (pairSet (-s) (2 * n - (s.natAbs + 2 * j))).card := by
      have hsig :
          ∑ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ∑ j ∈ Finset.range (n - s.natAbs + 1),
              (pairSet s (s.natAbs + 2 * j)).card *
                (pairSet (-s) (2 * n - (s.natAbs + 2 * j))).card =
          ((Finset.Icc (-(n : ℤ)) (n : ℤ)).sigma fun s ↦
            (Finset.range (n - s.natAbs + 1)).sigma fun j ↦
              pairSet s (s.natAbs + 2 * j) ×ˢ
                pairSet (-s) (2 * n - (s.natAbs + 2 * j))).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_product]
      rw [hsig]
      refine Finset.card_bij
        (fun a _ ↦
          ⟨a 0 + a 1, ⟨((a 0).natAbs + (a 1).natAbs - (a 0 + a 1).natAbs) / 2,
            ((a 0, a 1), (a 2, a 3))⟩⟩)
        ?_ ?_ ?_
      · intro a ha
        obtain ⟨hsum, hnorm⟩ := mem_zeroSumTuples.mp ha
        simp only [Fin.sum_univ_four] at hsum hnorm
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_product, mem_pairSet, mem_pairSet]
        dsimp only
        have hev1 : ((a 0).natAbs + (a 1).natAbs - (a 0 + a 1).natAbs) % 2 = 0 := by omega
        have hle1 : (a 0 + a 1).natAbs ≤ (a 0).natAbs + (a 1).natAbs := by omega
        have hle2 : (a 0 + a 1).natAbs ≤ (a 2).natAbs + (a 3).natAbs := by omega
        have hs_le : (a 0 + a 1).natAbs ≤ n := by omega
        refine ⟨⟨by omega, by omega⟩, by omega, ⟨rfl, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro a₁ _ a₂ _ h
        have h1 : (a₁ 0 + a₁ 1) = (a₂ 0 + a₂ 1) := congrArg Sigma.fst h
        have htail : HEq
            (⟨((a₁ 0).natAbs + (a₁ 1).natAbs - (a₁ 0 + a₁ 1).natAbs) / 2,
              ((a₁ 0, a₁ 1), (a₁ 2, a₁ 3))⟩ :
              Σ _ : ℕ, (ℤ × ℤ) × (ℤ × ℤ))
            (⟨((a₂ 0).natAbs + (a₂ 1).natAbs - (a₂ 0 + a₂ 1).natAbs) / 2,
              ((a₂ 0, a₂ 1), (a₂ 2, a₂ 3))⟩ :
              Σ _ : ℕ, (ℤ × ℤ) × (ℤ × ℤ)) :=
          (Sigma.mk.inj_iff.mp h).2
        have hpair : ((a₁ 0, a₁ 1), (a₁ 2, a₁ 3)) = ((a₂ 0, a₂ 1), (a₂ 2, a₂ 3)) :=
          eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq htail)).2
        funext i
        fin_cases i
        · exact congrArg (fun p ↦ p.1.1) hpair
        · exact congrArg (fun p ↦ p.1.2) hpair
        · exact congrArg (fun p ↦ p.2.1) hpair
        · exact congrArg (fun p ↦ p.2.2) hpair
      · rintro ⟨s, ⟨j, ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩⟩⟩ h
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_product, mem_pairSet, mem_pairSet] at h
        dsimp only at h
        rcases h with ⟨hs, hj, ⟨huv1, hnorm1⟩, ⟨huv2, hnorm2⟩⟩
        refine ⟨![u₁, v₁, u₂, v₂], mem_zeroSumTuples.mpr ?_, ?_⟩
        · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          exact ⟨by omega, by omega⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          refine Sigma.ext huv1 ?_
          rw [huv1]
          refine heq_of_eq (Sigma.ext ?_ (heq_of_eq rfl))
          change (u₁.natAbs + v₁.natAbs - s.natAbs) / 2 = j
          omega
    rw [hcard]
    have hinner : ∀ s ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∑ j ∈ Finset.range (n - s.natAbs + 1),
          (pairSet s (s.natAbs + 2 * j)).card *
            (pairSet (-s) (2 * n - (s.natAbs + 2 * j))).card =
        if s = (n : ℤ) ∨ s = -(n : ℤ) then (n + 1) ^ 2 else 4 * n := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hs_le : s.natAbs ≤ n := by omega
      have hterm : ∀ j ∈ Finset.range (n - s.natAbs + 1),
          (pairSet s (s.natAbs + 2 * j)).card *
            (pairSet (-s) (2 * n - (s.natAbs + 2 * j))).card =
          (if j = 0 then s.natAbs + 1 else 2) *
            (if j = n - s.natAbs then s.natAbs + 1 else 2) := by
        intro j hj
        have hj_le : j ≤ n - s.natAbs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [card_pairSet, card_pairSet, Int.natAbs_neg]
        have h1 : ¬ (s.natAbs + 2 * j < s.natAbs ∨
            ¬ Even (s.natAbs + 2 * j - s.natAbs)) := by
          push Not
          exact ⟨by omega, by rw [Nat.even_iff]; omega⟩
        have h2 : ¬ (2 * n - (s.natAbs + 2 * j) < s.natAbs ∨
            ¬ Even (2 * n - (s.natAbs + 2 * j) - s.natAbs)) := by
          push Not
          exact ⟨by omega, by rw [Nat.even_iff]; omega⟩
        rw [ite_eq_right h1, ite_eq_right h2]
        have heq1 : (s.natAbs + 2 * j = s.natAbs) ↔ (j = 0) := by omega
        have heq2 : (2 * n - (s.natAbs + 2 * j) = s.natAbs) ↔ (j = n - s.natAbs) := by omega
        simp only [heq1, heq2]
      rw [Finset.sum_congr rfl hterm]
      by_cases hr : n - s.natAbs = 0
      · have habs : s.natAbs = n := by omega
        have hor : s = (n : ℤ) ∨ s = -(n : ℤ) := by omega
        rw [hr, ite_eq_left hor, Finset.sum_range_one]
        simp [habs, sq]
      · have hr_pos : 0 < n - s.natAbs := Nat.pos_of_ne_zero hr
        have hor : ¬ (s = (n : ℤ) ∨ s = -(n : ℤ)) := by omega
        rw [ite_eq_right hor]
        set r := n - s.natAbs with hr_def
        have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
        have hmid : ∑ k ∈ Finset.range (r - 1),
            (if k + 1 = 0 then s.natAbs + 1 else 2) *
              (if k + 1 = r then s.natAbs + 1 else 2) = (r - 1) * 4 := by
          have h4 : ∑ k ∈ Finset.range (r - 1),
              (if k + 1 = 0 then s.natAbs + 1 else 2) *
                (if k + 1 = r then s.natAbs + 1 else 2) =
              ∑ _k ∈ Finset.range (r - 1), 4 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk_lt := Finset.mem_range.mp hk
              have hk_ne : k + 1 ≠ r := by omega
              simp [hk_ne]
          rw [h4, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have h0 : ∑ x ∈ Finset.range r,
            (if x = 0 then s.natAbs + 1 else 2) *
              (if x = r then s.natAbs + 1 else 2) =
            (s.natAbs + 1) * 2 + (r - 1) * 4 := by
          rw [← hr_sub, Finset.sum_range_succ']
          simp only [↓reduceIte]
          have hmid_sub : ∑ k ∈ Finset.range (r - 1),
              (if k + 1 = 0 then s.natAbs + 1 else 2) *
                (if k + 1 = r - 1 + 1 then s.natAbs + 1 else 2) = (r - 1) * 4 := by
            simpa only [hr_sub] using hmid
          have hzero_ne : (0 : ℕ) ≠ r - 1 + 1 := by omega
          rw [hmid_sub, ite_eq_right hzero_ne, add_comm]
          simp [hr_sub]
        rw [Finset.sum_range_succ, h0]
        simp only [ite_eq_right hr_pos.ne', ↓reduceIte]
        omega
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
        insert (n : ℤ) (insert (-(n : ℤ)) (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1))) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (n : ℤ) ∉ insert (-(n : ℤ)) (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -(n : ℤ) ∉ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    simp only [true_or, or_true, ↓reduceIte]
    have hmid : ∑ s ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1),
        (if s = (n : ℤ) ∨ s = -(n : ℤ) then (n + 1) ^ 2 else 4 * n) =
        ∑ _s ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1), (4 * n) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        rw [ite_eq_right (by omega)]
    rw [hmid, Finset.sum_const, smul_eq_mul, Int.card_Icc]
    have hcard_mid : ((n : ℤ) - 1 + 1 - (-(n : ℤ) + 1)).toNat = 2 * n - 1 := by omega
    rw [hcard_mid]
    have hpos : 1 ≤ 2 * n := by omega
    zify [hpos]
    ring

/-! #### Rational Identities and Integer D-Finiteness for `G₁, G₂, G₃, G₄` -/

/-- `G₁(X) = 1`. -/
theorem zeroSumSeries_one : zeroSumSeries 1 = 1 := by
  ext n
  rw [coeff_zeroSumSeries, zeroSumCount_one, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- `(1 - X²) * G₂(X) = 1 + X²`. -/
theorem one_sub_X_sq_mul_zeroSumSeries_two :
    (1 - PowerSeries.X ^ 2) * zeroSumSeries 2 = 1 + PowerSeries.X ^ 2 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | _ | k
    · simp only [mul_zero, ↓reduceIte, coeff_zeroSumSeries]
      rw [show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_two_even]; simp
    · simp only [zero_add, mul_one, OfNat.ofNat_ne_zero, ↓reduceIte, le_refl, Nat.sub_self,
        coeff_zeroSumSeries]
      rw [show (2 : ℕ) = 2 * 1 by rfl, show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_two_even,
        zeroSumCount_two_even]; norm_num
    · have hle : 2 ≤ 2 * (k + 2) := by omega
      rw [ite_eq_left hle, ite_eq_right (by omega : 2 * (k + 2) ≠ 0),
        ite_eq_right (by omega : 2 * (k + 2) ≠ 2), add_zero, coeff_zeroSumSeries,
        coeff_zeroSumSeries, show 2 * (k + 2) - 2 = 2 * (k + 1) by omega,
        zeroSumCount_two_even, zeroSumCount_two_even]
      simp
  · by_cases hle : 2 ≤ 2 * k + 1
    · rw [ite_eq_left hle, ite_eq_right (by omega : 2 * k + 1 ≠ 0),
        ite_eq_right (by omega : 2 * k + 1 ≠ 2), add_zero, coeff_zeroSumSeries,
        coeff_zeroSumSeries, show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega,
        zeroSumCount_odd, zeroSumCount_odd, Nat.cast_zero, sub_self]
    · rw [ite_eq_right hle, sub_zero, ite_eq_right (by omega : 2 * k + 1 ≠ 0),
        ite_eq_right (by omega : 2 * k + 1 ≠ 2), add_zero,
        coeff_zeroSumSeries, zeroSumCount_odd, Nat.cast_zero]

/-- `(1 - X²)² * G₃(X) = 1 + 4 X² + X⁴`. -/
theorem one_sub_X_sq_sq_mul_zeroSumSeries_three :
    (1 - PowerSeries.X ^ 2) ^ 2 * zeroSumSeries 3 =
      1 + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  have hexp : (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 2 * zeroSumSeries 3 =
      zeroSumSeries 3 - PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 2 * zeroSumSeries 3) +
      PowerSeries.X ^ 4 * zeroSumSeries 3 := by
    simp only [map_ofNat]; ring
  rw [hexp]
  ext n
  rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul', map_add, map_add, PowerSeries.coeff_one,
    show (4 : ℤ⟦X⟧) * PowerSeries.X ^ 2 = PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 2 by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | _ | _ | k
    · simp only [mul_zero, ↓reduceIte, OfNat.zero_ne_ofNat, coeff_zeroSumSeries]
      rw [show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_three_even]; norm_num
    · simp only [zero_add, mul_one, OfNat.ofNat_ne_zero, ↓reduceIte, le_refl, Nat.sub_self,
        show ¬ (4 ≤ 2) by decide, add_zero, coeff_zeroSumSeries]
      rw [show (2 : ℕ) = 2 * 1 by rfl, show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_three_even,
        zeroSumCount_three_even]; norm_num
    · simp only [show 2 * 2 = 4 by rfl, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, zero_add, mul_zero, coeff_zeroSumSeries]
      rw [show (4 : ℕ) = 2 * 2 by rfl, show (2 : ℕ) = 2 * 1 by rfl, show (0 : ℕ) = 2 * 0 by rfl,
        zeroSumCount_three_even, zeroSumCount_three_even, zeroSumCount_three_even]; norm_num
    · rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 3)), ite_eq_left (by omega : 4 ≤ 2 * (k + 3)),
        ite_eq_right (by omega : 2 * (k + 3) ≠ 0), ite_eq_right (by omega : 2 * (k + 3) ≠ 2),
        ite_eq_right (by omega : 2 * (k + 3) ≠ 4)]
      simp only [mul_zero, add_zero, coeff_zeroSumSeries,
        show 2 * (k + 3) - 2 = 2 * (k + 2) by omega,
        show 2 * (k + 3) - 4 = 2 * (k + 1) by omega, zeroSumCount_three_even,
        Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      ring
  · have hodd_c : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) (zeroSumSeries 3) = 0 := fun m ↦ by
      rw [coeff_zeroSumSeries, zeroSumCount_odd, Nat.cast_zero]
    rw [hodd_c k, ite_eq_right (by omega : 2 * k + 1 ≠ 0),
      ite_eq_right (by omega : 2 * k + 1 ≠ 2), ite_eq_right (by omega : 2 * k + 1 ≠ 4)]
    simp only [mul_zero, add_zero]
    have h2 : (if 2 ≤ 2 * k + 1 then PowerSeries.coeff (2 * k + 1 - 2) (zeroSumSeries 3) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega]; exact hodd_c _
      · rfl
    have h4 : (if 4 ≤ 2 * k + 1 then PowerSeries.coeff (2 * k + 1 - 4) (zeroSumSeries 3) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega]; exact hodd_c _
      · rfl
    rw [h2, h4]; ring

/-- `(1 - X²)³ * G₄(X) = 1 + 9 X² + 9 X⁴ + X⁶`. -/
theorem one_sub_X_sq_cube_mul_zeroSumSeries_four :
    (1 - PowerSeries.X ^ 2) ^ 3 * zeroSumSeries 4 =
      1 + 9 * PowerSeries.X ^ 2 + 9 * PowerSeries.X ^ 4 + PowerSeries.X ^ 6 := by
  have hexp : (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 3 * zeroSumSeries 4 =
      zeroSumSeries 4 - PowerSeries.C (3 : ℤ) * (PowerSeries.X ^ 2 * zeroSumSeries 4) +
      PowerSeries.C (3 : ℤ) * (PowerSeries.X ^ 4 * zeroSumSeries 4) -
      PowerSeries.X ^ 6 * zeroSumSeries 4 := by
    simp only [map_ofNat]; ring
  rw [hexp]
  ext n
  rw [map_sub, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    map_add, map_add, map_add, PowerSeries.coeff_one,
    show (9 : ℤ⟦X⟧) * PowerSeries.X ^ 2 = PowerSeries.C (9 : ℤ) * PowerSeries.X ^ 2 by simp,
    show (9 : ℤ⟦X⟧) * PowerSeries.X ^ 4 = PowerSeries.C (9 : ℤ) * PowerSeries.X ^ 4 by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | _ | _ | _ | k
    · simp only [mul_zero, ↓reduceIte, Nat.reduceLeDiff, sub_zero, mul_zero,
        add_zero, OfNat.zero_ne_ofNat, coeff_zeroSumSeries]
      rw [show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_four_even]; norm_num
    · simp only [zero_add, mul_one, OfNat.ofNat_ne_zero, ↓reduceIte, le_refl, Nat.sub_self,
        show ¬ (4 ≤ 2) by decide, show ¬ (6 ≤ 2) by decide, sub_zero, add_zero, mul_zero,
        coeff_zeroSumSeries]
      rw [show (2 : ℕ) = 2 * 1 by rfl, show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_four_even,
        zeroSumCount_four_even]; norm_num
    · simp only [show 2 * 2 = 4 by rfl, Nat.reduceSub, Nat.reduceLeDiff, show ¬ (6 ≤ 4) by decide,
        ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, sub_zero, mul_zero, add_zero,
        coeff_zeroSumSeries]
      rw [show (4 : ℕ) = 2 * 2 by rfl, show (2 : ℕ) = 2 * 1 by rfl, show (0 : ℕ) = 2 * 0 by rfl,
        zeroSumCount_four_even, zeroSumCount_four_even, zeroSumCount_four_even]; norm_num
    · simp only [show 2 * 3 = 6 by rfl, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, mul_zero, add_zero, coeff_zeroSumSeries]
      rw [show (6 : ℕ) = 2 * 3 by rfl, show (4 : ℕ) = 2 * 2 by rfl, show (2 : ℕ) = 2 * 1 by rfl,
        show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_four_even, zeroSumCount_four_even,
        zeroSumCount_four_even, zeroSumCount_four_even]; norm_num
    · rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 4)), ite_eq_left (by omega : 4 ≤ 2 * (k + 4)),
        ite_eq_left (by omega : 6 ≤ 2 * (k + 4)),
        ite_eq_right (by omega : 2 * (k + 4) ≠ 0), ite_eq_right (by omega : 2 * (k + 4) ≠ 2),
        ite_eq_right (by omega : 2 * (k + 4) ≠ 4), ite_eq_right (by omega : 2 * (k + 4) ≠ 6)]
      simp only [mul_zero, add_zero, coeff_zeroSumSeries,
        show 2 * (k + 4) - 2 = 2 * (k + 3) by omega,
        show 2 * (k + 4) - 4 = 2 * (k + 2) by omega,
        show 2 * (k + 4) - 6 = 2 * (k + 1) by omega, zeroSumCount_four_even,
        Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      ring
  · have hodd_c : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) (zeroSumSeries 4) = 0 := fun m ↦ by
      rw [coeff_zeroSumSeries, zeroSumCount_odd, Nat.cast_zero]
    rw [hodd_c k, ite_eq_right (by omega : 2 * k + 1 ≠ 0),
      ite_eq_right (by omega : 2 * k + 1 ≠ 2), ite_eq_right (by omega : 2 * k + 1 ≠ 4),
      ite_eq_right (by omega : 2 * k + 1 ≠ 6)]
    simp only [mul_zero, add_zero]
    have h2 : (if 2 ≤ 2 * k + 1 then PowerSeries.coeff (2 * k + 1 - 2) (zeroSumSeries 4) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega]; exact hodd_c _
      · rfl
    have h4 : (if 4 ≤ 2 * k + 1 then PowerSeries.coeff (2 * k + 1 - 4) (zeroSumSeries 4) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega]; exact hodd_c _
      · rfl
    have h6 : (if 6 ≤ 2 * k + 1 then PowerSeries.coeff (2 * k + 1 - 6) (zeroSumSeries 4) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * k + 1 - 6 = 2 * (k - 3) + 1 by omega]; exact hodd_c _
      · rfl
    rw [h2, h4, h6]
    ring

/-- `zeroSumSeries 1` is integer D-finite. -/
theorem isIntDFinite_zeroSumSeries_one : PowerSeries.IsIntDFinite (zeroSumSeries 1) := by
  rw [zeroSumSeries_one]
  exact PowerSeries.IsIntDFinite.one

/-- `zeroSumSeries 2` is integer D-finite. -/
theorem isIntDFinite_zeroSumSeries_two : PowerSeries.IsIntDFinite (zeroSumSeries 2) := by
  refine PowerSeries.IsIntDFinite.of_isAlgebraic
    (isAlgebraic_of_poly_mul_eq (p := 1 - Polynomial.X ^ 2) (q := 1 + Polynomial.X ^ 2) ?_ ?_)
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp at h
  · simpa only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X] using one_sub_X_sq_mul_zeroSumSeries_two

/-- `zeroSumSeries 3` is integer D-finite. -/
theorem isIntDFinite_zeroSumSeries_three : PowerSeries.IsIntDFinite (zeroSumSeries 3) := by
  refine PowerSeries.IsIntDFinite.of_isAlgebraic
    (isAlgebraic_of_poly_mul_eq (p := (1 - Polynomial.X ^ 2) ^ 2)
      (q := 1 + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 4) ?_ ?_)
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp [pow_two, Polynomial.coeff_mul] at h
  · have hq : ((1 + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 4 : ℤ[X]) : ℤ⟦X⟧) =
        1 + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X]
      congr 1; congr 1; congr 1
      change (((4 : ℤ) : ℤ[X]) : ℤ⟦X⟧) = 4
      rw [← Polynomial.C_eq_intCast, Polynomial.coe_C]
      rfl
    have hp : (((1 - Polynomial.X ^ 2) ^ 2 : ℤ[X]) : ℤ⟦X⟧) = (1 - PowerSeries.X ^ 2) ^ 2 := by
      simp
    rw [hp, hq]
    exact one_sub_X_sq_sq_mul_zeroSumSeries_three

/-- `zeroSumSeries 4` is integer D-finite. -/
theorem isIntDFinite_zeroSumSeries_four : PowerSeries.IsIntDFinite (zeroSumSeries 4) := by
  refine PowerSeries.IsIntDFinite.of_isAlgebraic
    (isAlgebraic_of_poly_mul_eq (p := (1 - Polynomial.X ^ 2) ^ 3)
      (q := 1 + 9 * Polynomial.X ^ 2 + 9 * Polynomial.X ^ 4 + Polynomial.X ^ 6) ?_ ?_)
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp [pow_succ, Polynomial.coeff_mul] at h
  · have hq : ((1 + 9 * Polynomial.X ^ 2 + 9 * Polynomial.X ^ 4 + Polynomial.X ^ 6 : ℤ[X]) :
        ℤ⟦X⟧) = 1 + 9 * PowerSeries.X ^ 2 + 9 * PowerSeries.X ^ 4 + PowerSeries.X ^ 6 := by
      have h9 : (((9 : ℤ) : ℤ[X]) : ℤ⟦X⟧) = 9 := by
        rw [← Polynomial.C_eq_intCast, Polynomial.coe_C]
        rfl
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X]
      have h9nat : ((9 : ℤ[X]) : ℤ⟦X⟧) = 9 := h9
      rw [h9nat]
    have hp : (((1 - Polynomial.X ^ 2) ^ 3 : ℤ[X]) : ℤ⟦X⟧) = (1 - PowerSeries.X ^ 2) ^ 3 := by
      simp
    rw [hp, hq]
    exact one_sub_X_sq_cube_mul_zeroSumSeries_four

end ZeroSumSeries

end Papers.arxiv_2409_13395
