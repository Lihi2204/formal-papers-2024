module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 (Part 1): Unified LDL Engine and Theorem 4 (`th:ldl`)

This module provides the unified Linear Decision List anchor construction (`ldl_engine`) and
formalizes Theorem 4 (`theorem_ldl`) of Kilic–Sima–Bruck (`arXiv:2402.08751`).
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

/-- Partial geometric sum bound: `∑_{t > k} (1 / K^(t + 1)) ≤ (2 / K) * (1 / K^(k + 1))` for
`K ≥ 2`. -/
private lemma geom_tail_sum_le {m : ℕ} (K : ℚ) (hK : 2 ≤ K) (k : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => k < t.val),
      1 / K ^ (t.val + 1)) ≤ (2 / K) * (1 / K ^ (k + 1)) := by
  have hKpos : 0 < K := by linarith
  have hKne : K ≠ 0 := ne_of_gt hKpos
  have htel : ∀ N : ℕ, (K - 1) *
      (∑ t ∈ (Finset.range N).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1)) =
      if k + 1 ≤ N then 1 / K ^ (k + 1) - 1 / K ^ N else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hlt : k < N
      · simp only [hlt, ↓reduceIte, Finset.sum_insert (show N ∉ (Finset.range N).filter _ by simp),
          mul_add, ih]
        have h1 : k + 1 ≤ N := hlt
        have h2 : k + 1 ≤ N + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hstep : (K - 1) * (1 / K ^ (N + 1)) = 1 / K ^ N - 1 / K ^ (N + 1) := by
          rw [pow_succ]; field_simp [hKne]
        linarith
      · simp only [hlt, ↓reduceIte, ih]
        by_cases heq : k = N
        · subst heq
          have h1 : ¬ (k + 1 ≤ k) := by omega
          have h2 : k + 1 ≤ k + 1 := le_refl _
          simp only [h1, h2, ↓reduceIte, sub_self]
        · have h1 : ¬ (k + 1 ≤ N) := by omega
          have h2 : ¬ (k + 1 ≤ N + 1) := by omega
          simp only [h1, h2, ↓reduceIte]
  have hbij : (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => k < t.val),
      (1 : ℚ) / K ^ (t.val + 1)) =
      ∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1) := by
    refine Finset.sum_bij (fun t _ => t.val)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt, (Finset.mem_filter.mp ht).2⟩)
      (fun a _ b _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hmul_le : (K - 1) *
      (∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1)) ≤
      1 / K ^ (k + 1) := by
    rw [htel m]
    split_ifs
    · have : (0 : ℚ) ≤ 1 / K ^ m := by positivity
      linarith
    · positivity
  have hsum_nn : 0 ≤ ∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hhalf : K / 2 ≤ K - 1 := by linarith
  have hstep : (K / 2) *
      (∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1)) ≤
      1 / K ^ (k + 1) :=
    le_trans (mul_le_mul_of_nonneg_right hhalf hsum_nn) hmul_le
  have h2K : (0 : ℚ) < 2 / K := by positivity
  calc
    ∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1)
      = (2 / K) * ((K / 2) *
          ∑ t ∈ (Finset.range m).filter (fun t => k < t), (1 : ℚ) / K ^ (t + 1)) := by
        field_simp [hKne]
    _ ≤ (2 / K) * (1 / K ^ (k + 1)) := mul_le_mul_of_nonneg_left hstep (le_of_lt h2K)

/-- Unified LDL anchor construction engine serving both Theorem 4 and Theorem 5. -/
lemma ldl_engine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (labels : Fin m → Bool) (defaultLabel : Bool)
    (M : ℕ) (hM_pos : 1 ≤ M)
    (hnorm : ∀ i : Fin m, ∑ r : Fin n, (W i r) ^ 2 ≤ (M : ℤ))
    (hb_bound : ∀ i : Fin m, |b i| ≤ 2 * (M : ℤ))
    (hmargin : ∀ i : Fin m, ∀ x : BitString n,
      1 ≤ dotBit (W i) x - b i ∨ dotBit (W i) x - b i ≤ -1)
    (xStar : Fin n → ℚ)
    (hfeas : ∀ i : Fin m,
      ∑ r : Fin n, (W i r : ℚ) *
        (xStar r - ∑ j : Fin m, if j.val < i.val then
          (1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) * (W j r : ℚ) else 0) = (b i : ℚ)) :
    let K : ℚ := ((8 * M : ℕ) : ℚ)
    let c : Fin m → ℚ := fun j => 1 / K ^ (j.val + 1)
    let xLoc : ℕ → Fin n → ℚ := fun k r =>
      xStar r - ∑ j : Fin m, if j.val < k then c j * (W j r : ℚ) else 0
    let anchor : Fin (m + 1) → Fin n → ℚ := fun k r =>
      if h : k.val < m then xLoc k.val r + c ⟨k.val, h⟩ * (W ⟨k.val, h⟩ r : ℚ) else xLoc m r
    ∃ r : RationalNNRep (LinearDecisionList.eval ⟨W, b, labels, defaultLabel⟩),
      r.size ≤ m + 1 ∧ ∀ a ∈ r.pos ∪ r.neg, ∃ k : Fin (m + 1), anchor k = a := by
  classical
  intro K c xLoc anchor
  let label : Fin (m + 1) → Bool := fun k =>
    if h : k.val < m then labels ⟨k.val, h⟩ else defaultLabel
  have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_pos
  have hK_eq : K = 8 * (M : ℚ) := by simp [K]
  have hK_ge : (8 : ℚ) ≤ K := by rw [hK_eq]; linarith
  have hK_pos : 0 < K := by linarith
  have hc_pos : ∀ j : Fin m, 0 < c j := fun j => by dsimp only [c]; positivity
  have hc_le_one : ∀ j : Fin m, c j ≤ 1 := by
    intro j
    dsimp only [c]
    rw [div_le_one (pow_pos hK_pos _)]
    exact one_le_pow₀ (by linarith)
  have hS_le : ∀ j : Fin m, (∑ r : Fin n, (W j r : ℚ) ^ 2) ≤ (M : ℚ) := by
    intro j; exact_mod_cast hnorm j
  have hD_le : ∀ (x : BitString n) (j : Fin m),
      |((dotBit (W j) x - b j : ℤ) : ℚ)| ≤ 3 * (M : ℚ) := by
    intro x j
    have hdot_le : |dotBit (W j) x| ≤ (M : ℤ) := by
      calc
        |dotBit (W j) x| ≤ ∑ r : Fin n, |W j r * bitVal (x r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin n, (W j r) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          have hb1 : |bitVal (R := ℤ) (x r)| ≤ 1 := by cases x r <;> simp [bitVal_eq]
          have habs_le_sq : |W j r| ≤ (W j r) ^ 2 := by
            rcases eq_or_ne (W j r) 0 with h0 | h0
            · simp [h0]
            · have hge := Int.one_le_abs h0
              have : |W j r| ≤ |W j r| * |W j r| := by nlinarith
              simpa [sq_abs, sq] using this
          have h1 : |W j r| * |bitVal (R := ℤ) (x r)| ≤ |W j r| := by
            nlinarith [abs_nonneg (W j r)]
          exact le_trans h1 habs_le_sq
        _ ≤ (M : ℤ) := hnorm j
    have habs_int : |dotBit (W j) x - b j| ≤ 3 * (M : ℤ) := by
      have := abs_sub (dotBit (W j) x) (b j)
      have := hb_bound j
      linarith
    exact_mod_cast habs_int
  have hxLoc_step : ∀ (j : Fin m) (r : Fin n),
      xLoc (j.val + 1) r = xLoc j.val r - c j * (W j r : ℚ) := by
    intro j r
    simp only [xLoc]
    have hsum : (∑ t : Fin m, if t.val < j.val + 1 then c t * (W t r : ℚ) else 0) =
        (∑ t : Fin m, if t.val < j.val then c t * (W t r : ℚ) else 0) + c j * (W j r : ℚ) := by
      have hsplit : ∀ t : Fin m,
          (if t.val < j.val + 1 then c t * (W t r : ℚ) else 0) =
            (if t.val < j.val then c t * (W t r : ℚ) else 0) +
              if t = j then c j * (W j r : ℚ) else 0 := by
        intro t
        by_cases htj : t = j
        · subst htj; simp
        · have hne : t.val ≠ j.val := fun h => htj (Fin.ext h)
          have hiff : t.val < j.val + 1 ↔ t.val < j.val := by omega
          simp [htj, hiff]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum]; ring
  have hstep_sq : ∀ (x : BitString n) (j : Fin m),
      sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1)) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc j.val) =
        2 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) +
          (c j) ^ 2 * (∑ r : Fin n, (W j r : ℚ) ^ 2) := by
    intro x j
    simp only [sqDist_eq]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin n,
        (bitVal (R := ℚ) (x r) - xLoc (j.val + 1) r) ^ 2 -
          (bitVal (R := ℚ) (x r) - xLoc j.val r) ^ 2 =
        2 * c j * ((W j r : ℚ) * bitVal (R := ℚ) (x r) - (W j r : ℚ) * xLoc j.val r) +
          (c j) ^ 2 * (W j r : ℚ) ^ 2 := by
      intro r; rw [hxLoc_step j r]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hdot : (∑ r : Fin n, (W j r : ℚ) * bitVal (R := ℚ) (x r)) = (dotBit (W j) x : ℚ) := by
      simp only [dotBit_eq]; push_cast
      refine Finset.sum_congr rfl fun r _ => by cases x r <;> simp [bitVal_eq]
    rw [hdot, hfeas j]
    push_cast; ring
  have hanc_sq : ∀ (x : BitString n) (j : Fin m),
      sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor ⟨j.val, by omega⟩) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc j.val) =
        -2 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) +
          (c j) ^ 2 * (∑ r : Fin n, (W j r : ℚ) ^ 2) := by
    intro x j
    simp only [sqDist_eq]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin n,
        (bitVal (R := ℚ) (x r) - anchor ⟨j.val, by omega⟩ r) ^ 2 -
          (bitVal (R := ℚ) (x r) - xLoc j.val r) ^ 2 =
        -2 * c j * ((W j r : ℚ) * bitVal (R := ℚ) (x r) - (W j r : ℚ) * xLoc j.val r) +
          (c j) ^ 2 * (W j r : ℚ) ^ 2 := by
      intro r
      have hanc : anchor ⟨j.val, by omega⟩ r = xLoc j.val r + c j * (W j r : ℚ) := by
        simp only [anchor, j.isLt, ↓reduceDIte]
      rw [hanc]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hdot : (∑ r : Fin n, (W j r : ℚ) * bitVal (R := ℚ) (x r)) = (dotBit (W j) x : ℚ) := by
      simp only [dotBit_eq]; push_cast
      refine Finset.sum_congr rfl fun r _ => by cases x r <;> simp [bitVal_eq]
    rw [hdot, hfeas j]
    push_cast; ring
  have hterm_bound : ∀ (x : BitString n) (t : Fin m) (s : ℚ), |s| = 1 →
      |2 * s * c t * ((dotBit (W t) x - b t : ℤ) : ℚ) +
        (c t) ^ 2 * (∑ r : Fin n, (W t r : ℚ) ^ 2)| ≤ 7 * (M : ℚ) * c t := by
    intro x t s hs
    have h1 : |2 * s * c t * ((dotBit (W t) x - b t : ℤ) : ℚ)| ≤ 6 * (M : ℚ) * c t := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2), hs,
        abs_of_pos (hc_pos t)]
      nlinarith [hD_le x t, hc_pos t]
    have h2 : |(c t) ^ 2 * (∑ r : Fin n, (W t r : ℚ) ^ 2)| ≤ (M : ℚ) * c t := by
      have hnn : 0 ≤ ∑ r : Fin n, (W t r : ℚ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hnn]
      have hcsq : (c t) ^ 2 ≤ c t := by nlinarith [hc_pos t, hc_le_one t]
      nlinarith [hS_le t, hc_pos t]
    have htri := abs_add_le (2 * s * c t * ((dotBit (W t) x - b t : ℤ) : ℚ))
      ((c t) ^ 2 * (∑ r : Fin n, (W t r : ℚ) ^ 2))
    linarith
  have htail_bound : ∀ (x : BitString n) (j : Fin m) (l : Fin (m + 1)), j.val < l.val →
      |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| ≤ (7 / 4 : ℚ) * c j := by
    intro x j l hjl
    have hxLoc_diff : ∀ b : ℕ, b ≤ m → j.val + 1 ≤ b →
        |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b) -
          sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| ≤
          ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val ∧ t.val < b),
            7 * (M : ℚ) * c t := by
      intro b
      induction b with
      | zero => intro _ h; omega
      | succ b ih =>
        intro hb hjb
        by_cases heq : j.val + 1 = b + 1
        · rw [heq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun t _ => by have := hc_pos t; positivity
        · have hjb' : j.val + 1 ≤ b := by omega
          have hih := ih (by omega) hjb'
          let tb : Fin m := ⟨b, by omega⟩
          have hstep := hstep_sq x tb
          have htb : |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (b + 1)) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b)| ≤ 7 * (M : ℚ) * c tb := by
            have := hterm_bound x tb 1 (by norm_num)
            simpa [tb, hstep] using this
          have htri : |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (b + 1)) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| ≤
              |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b) -
                sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| +
              |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (b + 1)) -
                sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b)| := by
            have := abs_add_le
              (sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b) -
                sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1)))
              (sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (b + 1)) -
                sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc b))
            simpa [sub_add_sub_cancel'] using this
          have hfilt :
              (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val ∧ t.val < b + 1) =
              insert tb ((Finset.univ : Finset (Fin m)).filter
                (fun t => j.val < t.val ∧ t.val < b)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, tb]
            omega
          have hnot : tb ∉ (Finset.univ : Finset (Fin m)).filter
              (fun t => j.val < t.val ∧ t.val < b) := by
            simp [tb]
          rw [hfilt, Finset.sum_insert hnot]
          linarith
    have htotal : |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| ≤
        ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val),
          7 * (M : ℚ) * c t := by
      by_cases hlm : l.val < m
      · let tl : Fin m := ⟨l.val, hlm⟩
        have hloc := hxLoc_diff l.val (le_of_lt hlm) (by omega)
        have hanc := hanc_sq x tl
        have hlast : |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
            sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc l.val)| ≤ 7 * (M : ℚ) * c tl := by
          have hl_eq : (⟨tl.val, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
          rw [hl_eq] at hanc
          have : -2 * c tl * ((dotBit (W tl) x - b tl : ℤ) : ℚ) =
              2 * (-1) * c tl * ((dotBit (W tl) x - b tl : ℤ) : ℚ) := by ring
          rw [hanc, this]; exact hterm_bound x tl (-1) (by norm_num)
        have htri : |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
            sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| ≤
            |sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc l.val) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))| +
            |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc l.val)| := by
          have := abs_add_le
            (sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc l.val) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1)))
            (sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
              sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc l.val))
          simpa [sub_add_sub_cancel'] using this
        have hnot : tl ∉ (Finset.univ : Finset (Fin m)).filter
            (fun t => j.val < t.val ∧ t.val < l.val) := by
          simp [tl]
        have hsub : insert tl ((Finset.univ : Finset (Fin m)).filter
            (fun t => j.val < t.val ∧ t.val < l.val)) ⊆
            (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with rfl | h
          · exact hjl
          · exact h.1
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun t => 7 * (M : ℚ) * c t) hsub
          (fun t _ _ => by have := hc_pos t; positivity)
        rw [Finset.sum_insert hnot] at hsum_le
        linarith
      · have hanc_eq : anchor l = xLoc m := by
          funext r; simp only [anchor, hlm, ↓reduceDIte]
        rw [hanc_eq]
        have hloc := hxLoc_diff m (le_refl m) (by omega)
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val ∧ t.val < m) =
            (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val) := by
          ext t; simp
        rw [hfilt] at hloc
        exact hloc
    have hgeom := geom_tail_sum_le (m := m) K (by linarith) j.val
    calc
      |sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) -
          sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1))|
        ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val),
            7 * (M : ℚ) * c t := htotal
      _ = 7 * (M : ℚ) * ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => j.val < t.val),
            1 / K ^ (t.val + 1) := by rw [Finset.mul_sum]
      _ ≤ 7 * (M : ℚ) * ((2 / K) * c j) :=
        mul_le_mul_of_nonneg_left hgeom (by linarith)
      _ = (7 / 4 : ℚ) * c j := by
        have hMne : (M : ℚ) ≠ 0 := by linarith
        rw [hK_eq]; field_simp [hMne]; ring
  have hcomp_true : ∀ (x : BitString n) (j : Fin m) (l : Fin (m + 1)), j.val < l.val →
      1 ≤ dotBit (W j) x - b j →
      sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor ⟨j.val, by omega⟩) <
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) := by
    intro x j l hjl hpos
    have h1 := hstep_sq x j
    have h2 := hanc_sq x j
    have htail_lo := (abs_le.mp (htail_bound x j l hjl)).1
    have hpos_q : (1 : ℚ) ≤ ((dotBit (W j) x - b j : ℤ) : ℚ) := by exact_mod_cast hpos
    have h4 : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor ⟨j.val, by omega⟩) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1)) =
        -4 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) := by linarith
    have hmul : 4 * c j ≤ 4 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) := by
      nlinarith [hc_pos j]
    linarith [hc_pos j]
  have hcomp_false : ∀ (x : BitString n) (j : Fin m) (l : Fin (m + 1)), j.val < l.val →
      dotBit (W j) x - b j ≤ -1 →
      sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) <
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor ⟨j.val, by omega⟩) := by
    intro x j l hjl hneg
    have h1 := hstep_sq x j
    have h2 := hanc_sq x j
    have htail_hi := (abs_le.mp (htail_bound x j l hjl)).2
    have hneg_q : ((dotBit (W j) x - b j : ℤ) : ℚ) ≤ -1 := by exact_mod_cast hneg
    have h4 : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor ⟨j.val, by omega⟩) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (xLoc (j.val + 1)) =
        -4 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) := by linarith
    have hmul : 4 * c j ≤ -4 * c j * ((dotBit (W j) x - b j : ℤ) : ℚ) := by
      nlinarith [hc_pos j]
    linarith [hc_pos j]
  have hinj : Function.Injective anchor := by
    intro k₁ k₂ hEq
    by_contra hne
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    let x0 : BitString n := fun _ => false
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · let j : Fin m := ⟨k₁.val, by omega⟩
      have hk1 : (⟨j.val, by omega⟩ : Fin (m + 1)) = k₁ := Fin.ext rfl
      rcases hmargin j x0 with h1 | h1
      · have hdist := hcomp_true x0 j k₂ hlt h1
        rw [hk1, hEq] at hdist; exact lt_irrefl _ hdist
      · have hdist := hcomp_false x0 j k₂ hlt h1
        rw [hk1, hEq] at hdist; exact lt_irrefl _ hdist
    · let j : Fin m := ⟨k₂.val, by omega⟩
      have hk2 : (⟨j.val, by omega⟩ : Fin (m + 1)) = k₂ := Fin.ext rfl
      rcases hmargin j x0 with h1 | h1
      · have hdist := hcomp_true x0 j k₁ hgt h1
        rw [hk2, hEq] at hdist; exact lt_irrefl _ hdist
      · have hdist := hcomp_false x0 j k₁ hgt h1
        rw [hk2, hEq] at hdist; exact lt_irrefl _ hdist
  have hdisj : ∀ i j, label i = true → label j = false → anchor i ≠ anchor j := by
    intro i j hi hj hEq
    have := hinj hEq; subst this; rw [hi] at hj; exact Bool.noConfusion hj
  have hsep : ∀ x : BitString n, ∃ k : Fin (m + 1),
      label k = LinearDecisionList.eval ⟨W, b, labels, defaultLabel⟩ x ∧
      ∀ l : Fin (m + 1), label l ≠ LinearDecisionList.eval ⟨W, b, labels, defaultLabel⟩ x →
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor k) <
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor l) := by
    intro x
    have hlt_pos : ∀ j : Fin m, linearThresholdFn (W j) (b j) x = true →
        1 ≤ dotBit (W j) x - b j := by
      intro j hj
      have hge : b j ≤ dotBit (W j) x := by simpa [linearThresholdFn_eq] using hj
      rcases hmargin j x with h | h
      · exact h
      · omega
    have hlt_neg : ∀ j : Fin m, linearThresholdFn (W j) (b j) x = false →
        dotBit (W j) x - b j ≤ -1 := by
      intro j hj
      have hlt : dotBit (W j) x < b j := by
        have : ¬ (b j ≤ dotBit (W j) x) := by simpa [linearThresholdFn_eq] using hj
        omega
      omega
    rcases evalDecisionListAux_spec (fun i => linearThresholdFn (W i) (b i) x) labels defaultLabel
      with ⟨k, hprev, hk, heval⟩ | ⟨hall, heval⟩
    · refine ⟨⟨k.val, by omega⟩, ?_, fun l hl => ?_⟩
      · change (if h : k.val < m then labels ⟨k.val, h⟩ else defaultLabel) = _
        simp only [k.isLt, ↓reduceDIte]; exact heval.symm
      · have hne : l.val ≠ k.val := by
          intro hEq
          apply hl
          have hl_eq : l = ⟨k.val, by omega⟩ := Fin.ext hEq
          rw [hl_eq]
          change (if h : k.val < m then labels ⟨k.val, h⟩ else defaultLabel) = _
          simp only [k.isLt, ↓reduceDIte]; exact heval.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let jl : Fin m := ⟨l.val, by omega⟩
          have hl_eq : (⟨jl.val, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
          have hdist := hcomp_false x jl ⟨k.val, by omega⟩ hlt
            (hlt_neg jl (hprev jl (Fin.mk_lt_mk.mpr hlt)))
          rw [hl_eq] at hdist; exact hdist
        · exact hcomp_true x k l hgt (hlt_pos k hk)
    · refine ⟨Fin.last m, ?_, fun l hl => ?_⟩
      · change (if h : m < m then labels ⟨m, h⟩ else defaultLabel) = _
        simp only [Nat.lt_irrefl, ↓reduceDIte]; exact heval.symm
      · have hlm : l.val < m := by
          by_contra hge
          apply hl
          have hl_eq : l = Fin.last m := Fin.ext (by simp; omega)
          rw [hl_eq]
          change (if h : m < m then labels ⟨m, h⟩ else defaultLabel) = _
          simp only [Nat.lt_irrefl, ↓reduceDIte]; exact heval.symm
        let jl : Fin m := ⟨l.val, hlm⟩
        have hl_eq : (⟨jl.val, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
        have hdist := hcomp_false x jl (Fin.last m) hlm (hlt_neg jl (hall jl))
        rw [hl_eq] at hdist; exact hdist
  let r := RationalNNRep.ofIndexed anchor label hdisj hsep
  refine ⟨r, ?_, fun a ha => RationalNNRep.mem_pos_union_neg_ofIndexed anchor label hdisj hsep ha⟩
  have hsize := RationalNNRep.size_ofIndexed_le anchor label hdisj hsep
  simpa using hsize

/-- **Theorem 4 (`th:ldl`)**: Any `n`-input Linear Decision List of depth `m` obeying the
regularity conditions admits a rational NN representation of size at most `m + 1` and resolution
`O((m + 1) (RES(diag(W Wᵀ)) + 1))`. -/
theorem theorem_ldl {m n : ℕ} (L : LinearDecisionList m n)
    (hreg : RegularityConditions L.weights L.biases) :
    ∃ r : RationalNNRep L.eval,
      r.size ≤ m + 1 ∧
      r.resolution ≤ 6 * (m + 1) * (vecResolution (diagGram L.weights) + 5) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString n, L.eval x = L.defaultLabel := fun _ => rfl
    refine ⟨(RationalNNRep.const L.defaultLabel).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp [RationalNNRep.size_const]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let i0 : Fin m := ⟨0, hm⟩
    let S : ℤ := ∑ r : Fin n, (L.weights i0 r) ^ 2
    have hnorm : ∀ i : Fin m, ∑ r : Fin n, (L.weights i r) ^ 2 = S := fun i => hreg.same_norm i i0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : S = 0
    · obtain ⟨xStar, hxStar⟩ := hreg.feasible
      have hW0 : ∀ i : Fin m, ∀ r : Fin n, L.weights i r = 0 := by
        intro i r
        have hsq : (L.weights i r) ^ 2 ≤ S := by
          rw [← hnorm i]
          exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ r)
        nlinarith
      have hb0 : ∀ i : Fin m, L.biases i = 0 := by
        intro i; rw [← hxStar i]; simp [dotBit_eq, hW0]
      have hconst : ∀ x : BitString n, L.eval x = L.labels i0 := by
        intro x
        cases m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ k =>
          simp only [LinearDecisionList.eval_eq, evalDecisionListAux_succ]
          have h0 : linearThresholdFn (L.weights 0) (L.biases 0) x = true := by
            simp [linearThresholdFn_eq, dotBit_eq, hW0, hb0]
          simp [h0, i0]
      refine ⟨(RationalNNRep.const (L.labels i0)).congr (fun x => (hconst x).symm), ?_, ?_⟩
      · simp [RationalNNRep.size_const]
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by nlinarith)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hS_nat_pos : 0 < S.natAbs := by omega
      have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
      obtain ⟨xStar, hxStar⟩ := hreg.feasible
      let W' : Matrix (Fin m) (Fin n) ℤ := fun i r => 2 * L.weights i r
      let b' : Fin m → ℤ := fun i => 2 * L.biases i - 1
      let M : ℕ := 4 * S.natAbs
      have hM_pos : 1 ≤ M := by omega
      have hM_eq : (M : ℤ) = 4 * S := by
        simp only [M, Nat.cast_mul, Nat.cast_ofNat, hS_eq_nat]
      have hnorm' : ∀ i : Fin m, ∑ r : Fin n, (W' i r) ^ 2 ≤ (M : ℤ) := by
        intro i
        rw [hM_eq, ← hnorm i, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun r _ => by simp only [W']; ring)
      have hb_bound' : ∀ i : Fin m, |b' i| ≤ 2 * (M : ℤ) := by
        intro i
        have hb_le : |L.biases i| ≤ S := by
          rw [← hxStar i]
          calc
            |dotBit (L.weights i) xStar|
              ≤ ∑ r : Fin n, |L.weights i r * bitVal (xStar r)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin n, (L.weights i r) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul]
              have hb1 : |bitVal (R := ℤ) (xStar r)| ≤ 1 := by cases xStar r <;> simp [bitVal_eq]
              have habs : |L.weights i r| ≤ (L.weights i r) ^ 2 := by
                rcases eq_or_ne (L.weights i r) 0 with h0 | h0
                · simp [h0]
                · have := Int.one_le_abs h0
                  have : |L.weights i r| ≤ |L.weights i r| * |L.weights i r| := by nlinarith
                  simpa [sq_abs, sq] using this
              nlinarith [abs_nonneg (L.weights i r)]
            _ = S := hnorm i
        have : |2 * L.biases i - 1| ≤ 2 * |L.biases i| + 1 := by
          have := abs_sub (2 * L.biases i) 1
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_one] at this
          linarith
        dsimp only [b']; rw [hM_eq]; linarith
      have hmargin' : ∀ i : Fin m, ∀ x : BitString n,
          1 ≤ dotBit (W' i) x - b' i ∨ dotBit (W' i) x - b' i ≤ -1 := by
        intro i x
        have hdot : dotBit (W' i) x = 2 * dotBit (L.weights i) x := by
          simp only [dotBit_eq, W', Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hdot]; dsimp only [b']; omega
      let x' : Fin n → ℚ := fun r =>
        bitVal (xStar r) - (1 / (2 * (S : ℚ))) * ∑ i : Fin m, (L.weights i r : ℚ)
      have hfeas' : ∀ i : Fin m,
          ∑ r : Fin n, (W' i r : ℚ) *
            (x' r - ∑ j : Fin m, if j.val < i.val then
              (1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) * (W' j r : ℚ) else 0) = (b' i : ℚ) := by
        intro i
        have hW'_orth : ∀ j : Fin m, j ≠ i →
            ∑ r : Fin n, (W' i r : ℚ) * (W' j r : ℚ) = 0 := by
          intro j hji
          have h0 : ∑ r : Fin n, L.weights i r * L.weights j r = 0 :=
            hreg.orthogonal i j (Ne.symm hji)
          have h0q : (∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ)) = 0 := by
            exact_mod_cast h0
          calc
            ∑ r : Fin n, (W' i r : ℚ) * (W' j r : ℚ)
              = 4 * ∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by simp [W']; ring
            _ = 0 := by rw [h0q, mul_zero]
        have hsum_zero : (∑ r : Fin n, (W' i r : ℚ) *
            ∑ j : Fin m, if j.val < i.val then
              (1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) * (W' j r : ℚ) else 0) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hji : j.val < i.val
          · simp only [hji, ↓reduceIte]
            have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hji
            calc
              ∑ r : Fin n, (W' i r : ℚ) * ((1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) * (W' j r : ℚ))
                = (1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) *
                    ∑ r : Fin n, (W' i r : ℚ) * (W' j r : ℚ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
              _ = 0 := by rw [hW'_orth j hne, mul_zero]
          · simp [hji]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsum_zero, sub_zero]
        have hx'_dot : ∑ r : Fin n, (L.weights i r : ℚ) * x' r = (L.biases i : ℚ) - 1 / 2 := by
          have h1 : ∀ r : Fin n, (L.weights i r : ℚ) * x' r =
              (L.weights i r : ℚ) * bitVal (xStar r) -
                (1 / (2 * (S : ℚ))) * ∑ j : Fin m, (L.weights i r : ℚ) * (L.weights j r : ℚ) := by
            intro r
            simp only [x', mul_sub]
            congr 1
            rw [mul_left_comm, Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hdot : (∑ r : Fin n, (L.weights i r : ℚ) * bitVal (xStar r)) = (L.biases i : ℚ) := by
            rw [← hxStar i]; simp only [dotBit_eq]; push_cast
            refine Finset.sum_congr rfl fun r _ => by cases xStar r <;> simp [bitVal_eq]
          have hsum_orth : (∑ r : Fin n, ∑ j : Fin m, (L.weights i r : ℚ) * (L.weights j r : ℚ)) =
              (S : ℚ) := by
            rw [Finset.sum_comm]
            have hterm : ∀ j : Fin m, (∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ)) =
                if j = i then (S : ℚ) else 0 := by
              intro j
              by_cases hji : j = i
              · subst hji; simp only [↓reduceIte, ← hnorm j]; push_cast
                refine Finset.sum_congr rfl fun r _ => by ring
              · simp only [hji, ↓reduceIte]; exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
            rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
            simp
          rw [hdot, hsum_orth]
          have hSq_ne : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
          field_simp [hSq_ne]
        calc
          ∑ r : Fin n, (W' i r : ℚ) * x' r
            = 2 * ∑ r : Fin n, (L.weights i r : ℚ) * x' r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by simp [W']; ring
          _ = 2 * ((L.biases i : ℚ) - 1 / 2) := by rw [hx'_dot]
          _ = (b' i : ℚ) := by simp only [b']; push_cast; ring
      obtain ⟨r, hsize, hform⟩ := ldl_engine W' b' L.labels L.defaultLabel M hM_pos
        hnorm' hb_bound' hmargin' x' hfeas'
      have hcongr : ∀ x : BitString n,
          LinearDecisionList.eval ⟨W', b', L.labels, L.defaultLabel⟩ x = L.eval x := by
        intro x
        simp only [LinearDecisionList.eval_eq]
        congr 1; funext i
        simp only [linearThresholdFn_eq]
        have hdot : dotBit (W' i) x = 2 * dotBit (L.weights i) x := by
          simp only [dotBit_eq, W', Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hdot, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        dsimp only [b']; omega
      refine ⟨r.congr hcongr, by rw [RationalNNRep.size_congr]; exact hsize, ?_⟩
      rw [RationalNNRep.resolution_congr]
      let K_nat : ℕ := 8 * M
      have hK_nat_pos : 0 < K_nat := by omega
      have hS_pow : S.natAbs + 1 ≤ 2 ^ vecResolution (diagGram L.weights) := by
        have h := row_sqNorm_add_one_le_two_pow_vecResolution L.weights i0
        have heq : S.natAbs = ∑ j : Fin n, (L.weights i0 j).natAbs ^ 2 := by
          have hcast : ((∑ j : Fin n, (L.weights i0 j).natAbs ^ 2 : ℕ) : ℤ) = S := by
            push_cast
            refine Finset.sum_congr rfl fun j _ => sq_abs (L.weights i0 j)
          exact_mod_cast hS_eq_nat.trans hcast.symm
        rw [heq]; exact h
      have hK_pow : K_nat ≤ 2 ^ (vecResolution (diagGram L.weights) + 5) := by
        calc
          K_nat = 32 * S.natAbs := by dsimp only [K_nat, M]; ring
          _ ≤ 32 * (S.natAbs + 1) := by omega
          _ ≤ 32 * 2 ^ vecResolution (diagGram L.weights) := Nat.mul_le_mul_left 32 hS_pow
          _ = 2 ^ (vecResolution (diagGram L.weights) + 5) := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; ring_nf
      have hres_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin n,
          ratResolution (a j) ≤ 6 * (m + 1) * (vecResolution (diagGram L.weights) + 5) := by
        intro a ha j
        obtain ⟨k, rfl⟩ := hform a ha
        let den : ℕ := 2 * S.natAbs * K_nat ^ m
        have hden_pos : 0 < den := Nat.mul_pos (by omega) (pow_pos hK_nat_pos m)
        let tailInt : ℤ :=
          ∑ t : Fin m, if t.val < k.val then (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0
        let lastInt : ℤ :=
          if h : k.val < m then (K_nat : ℤ) ^ (m - 1 - k.val) * W' ⟨k.val, h⟩ j else 0
        let num : ℤ :=
          2 * S * (K_nat : ℤ) ^ m * bitVal (xStar j) -
            (K_nat : ℤ) ^ m * (∑ i : Fin m, L.weights i j) -
            2 * S * tailInt + 2 * S * lastInt
        have ha_eq : (if h : k.val < m then
            (x' j - ∑ t : Fin m, if t.val < k.val then
              (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) +
              (1 / (K_nat : ℚ) ^ (k.val + 1)) * (W' ⟨k.val, h⟩ j : ℚ)
          else
            x' j - ∑ t : Fin m, if t.val < m then
              (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) =
            (num : ℚ) / (den : ℚ) := by
          have hSq_ne : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
          have hKq_ne : (K_nat : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hK_nat_pos
          have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
            calc
              (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
              _ = (S : ℚ) := by rw [hS_eq_nat]
          have hden_q : (den : ℚ) = 2 * (S : ℚ) * (K_nat : ℚ) ^ m := by
            simp only [den, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hS_q]
          rw [hden_q, eq_div_iff (by positivity)]
          have hmul_sum : ∀ b : ℕ, b ≤ m →
              (∑ t : Fin m, if t.val < b then
                (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m =
                ((∑ t : Fin m, if t.val < b then
                  (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
            intro b _
            rw [Finset.sum_mul]
            push_cast
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs
            · have hexp : (K_nat : ℚ) ^ m =
                  (K_nat : ℚ) ^ (t.val + 1) * (K_nat : ℚ) ^ (m - 1 - t.val) := by
                rw [← pow_add]; congr 1; omega
              rw [hexp]; field_simp [hKq_ne]
            · simp
          have hx'_mul : x' j * (2 * (S : ℚ) * (K_nat : ℚ) ^ m) =
              2 * (S : ℚ) * (K_nat : ℚ) ^ m * bitVal (R := ℚ) (xStar j) -
                (K_nat : ℚ) ^ m * (∑ i : Fin m, (L.weights i j : ℚ)) := by
            simp only [x']; field_simp [hSq_ne]
          by_cases hkm : k.val < m
          · simp only [hkm, ↓reduceDIte, num, tailInt, lastInt]
            have h1 := hmul_sum k.val (le_of_lt hkm)
            have hexp : (K_nat : ℚ) ^ m =
                (K_nat : ℚ) ^ (k.val + 1) * (K_nat : ℚ) ^ (m - 1 - k.val) := by
              rw [← pow_add]; congr 1; omega
            have h2 : (1 / (K_nat : ℚ) ^ (k.val + 1)) * (W' ⟨k.val, hkm⟩ j : ℚ) *
                (2 * (S : ℚ) * (K_nat : ℚ) ^ m) =
                2 * (S : ℚ) * ((K_nat : ℚ) ^ (m - 1 - k.val) * (W' ⟨k.val, hkm⟩ j : ℚ)) := by
              rw [hexp]; field_simp [hKq_ne]
            have h3 : (∑ t : Fin m, if t.val < k.val then
                (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) *
                (2 * (S : ℚ) * (K_nat : ℚ) ^ m) =
                2 * (S : ℚ) * ((∑ t : Fin m, if t.val < k.val then
                  (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
              calc
                _ = 2 * (S : ℚ) * ((∑ t : Fin m, if t.val < k.val then
                    (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m) := by
                  ring
                _ = _ := by rw [h1]
            rw [add_mul, sub_mul, hx'_mul, h3, h2]
            cases xStar j <;> simp [bitVal_eq]
          · have hkm_eq : k.val = m := by omega
            simp only [hkm, ↓reduceDIte, num, tailInt, lastInt]
            rw [hkm_eq]
            have h1 := hmul_sum m (le_refl m)
            have h3 : (∑ t : Fin m, if t.val < m then
                (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) *
                (2 * (S : ℚ) * (K_nat : ℚ) ^ m) =
                2 * (S : ℚ) * ((∑ t : Fin m, if t.val < m then
                  (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
              calc
                _ = 2 * (S : ℚ) * ((∑ t : Fin m, if t.val < m then
                    (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m) := by
                  ring
                _ = _ := by rw [h1]
            rw [sub_mul, hx'_mul, h3]
            cases xStar j <;> simp [bitVal_eq]
        dsimp only
        dsimp only [K_nat] at ha_eq
        rw [ha_eq]
        have hW_le : ∀ i : Fin m, |L.weights i j| ≤ S := by
          intro i
          have hsq : (L.weights i j) ^ 2 ≤ S := by
            rw [← hnorm i]
            exact Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)
          rcases eq_or_ne (L.weights i j) 0 with h0 | h0
          · simp [h0, le_of_lt hS_pos]
          · have := Int.one_le_abs h0
            have : |L.weights i j| ≤ |L.weights i j| * |L.weights i j| := by nlinarith
            exact le_trans (by simpa [sq_abs, sq] using this) hsq
        have hW'_le : ∀ i : Fin m, |W' i j| ≤ 2 * S := by
          intro i; simp only [W', abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
          linarith [hW_le i]
        have hsumW : |∑ i : Fin m, L.weights i j| ≤ (m : ℤ) * S := by
          calc
            |∑ i : Fin m, L.weights i j| ≤ ∑ i : Fin m, |L.weights i j| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin m, S := Finset.sum_le_sum fun i _ => hW_le i
            _ = (m : ℤ) * S := by simp
        have htail_le : |tailInt| ≤ (m : ℤ) * (K_nat : ℤ) ^ m * (2 * S) := by
          calc
            |tailInt| ≤ ∑ t : Fin m,
                |if t.val < k.val then (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t : Fin m, (K_nat : ℤ) ^ m * (2 * S) := by
              refine Finset.sum_le_sum fun t _ => ?_
              split_ifs
              · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
                have hpow : (K_nat : ℤ) ^ (m - 1 - t.val) ≤ (K_nat : ℤ) ^ m :=
                  pow_le_pow_right₀ (by exact_mod_cast hK_nat_pos) (by omega)
                exact mul_le_mul hpow (hW'_le t) (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
              · rw [abs_zero]; positivity
            _ = (m : ℤ) * ((K_nat : ℤ) ^ m * (2 * S)) := by simp
            _ = (m : ℤ) * (K_nat : ℤ) ^ m * (2 * S) := by ring
        have hlast_le : |lastInt| ≤ (K_nat : ℤ) ^ m * (2 * S) := by
          dsimp only [lastInt]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
            have hpow : (K_nat : ℤ) ^ (m - 1 - k.val) ≤ (K_nat : ℤ) ^ m :=
              pow_le_pow_right₀ (by exact_mod_cast hK_nat_pos) (by omega)
            exact mul_le_mul hpow (hW'_le _) (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
          · rw [abs_zero]; positivity
        have hnum_abs : |num| ≤ (5 * (m : ℤ) + 6) * S ^ 2 * (K_nat : ℤ) ^ m := by
          have hK_nn : (0 : ℤ) ≤ (K_nat : ℤ) ^ m := pow_nonneg (Nat.cast_nonneg _) _
          have h1 : |2 * S * (K_nat : ℤ) ^ m * bitVal (xStar j)| ≤ 2 * S * (K_nat : ℤ) ^ m := by
            cases xStar j
            · simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero]
              exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hS_pos)) hK_nn
            · simp only [bitVal_eq, ↓reduceIte, mul_one, abs_mul,
                abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hS_pos,
                abs_of_nonneg hK_nn, le_refl]
          have h2 : |(K_nat : ℤ) ^ m * ∑ i : Fin m, L.weights i j| ≤
              (m : ℤ) * S * (K_nat : ℤ) ^ m := by
            rw [abs_mul, abs_of_nonneg hK_nn]
            nlinarith [hK_nn]
          have h3 : |2 * S * tailInt| ≤ 4 * (m : ℤ) * S ^ 2 * (K_nat : ℤ) ^ m := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hS_pos]
            nlinarith [hS_pos]
          have h4 : |2 * S * lastInt| ≤ 4 * S ^ 2 * (K_nat : ℤ) ^ m := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hS_pos]
            nlinarith [hS_pos]
          have hS_le_sq : S ≤ S ^ 2 := by nlinarith
          have hS1 : 2 * S * (K_nat : ℤ) ^ m ≤ 2 * S ^ 2 * (K_nat : ℤ) ^ m :=
            mul_le_mul_of_nonneg_right (by linarith) hK_nn
          have hS2 : (m : ℤ) * S * (K_nat : ℤ) ^ m ≤ (m : ℤ) * S ^ 2 * (K_nat : ℤ) ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_le_sq (Nat.cast_nonneg m)) hK_nn
          have htri1 := abs_add_le
            (2 * S * (K_nat : ℤ) ^ m * bitVal (xStar j) -
              (K_nat : ℤ) ^ m * ∑ i : Fin m, L.weights i j - 2 * S * tailInt)
            (2 * S * lastInt)
          have htri2 := abs_sub
            (2 * S * (K_nat : ℤ) ^ m * bitVal (xStar j) -
              (K_nat : ℤ) ^ m * ∑ i : Fin m, L.weights i j)
            (2 * S * tailInt)
          have htri3 := abs_sub
            (2 * S * (K_nat : ℤ) ^ m * bitVal (xStar j))
            ((K_nat : ℤ) ^ m * ∑ i : Fin m, L.weights i j)
          dsimp only [num]
          linarith
        have hnum_nat : num.natAbs ≤ (5 * m + 6) * S.natAbs ^ 2 * K_nat ^ m := by
          have hcast :
              (num.natAbs : ℤ) ≤ (((5 * m + 6) * S.natAbs ^ 2 * K_nat ^ m : ℕ) : ℤ) := by
            zify; rw [abs_of_pos hS_pos]; exact hnum_abs
          exact_mod_cast hcast
        have hm_pow : 5 * m + 7 ≤ 2 ^ (3 * (m + 1)) := by
          have hlt : m < 2 ^ m := Nat.lt_two_pow_self
          have hpow : 2 ^ (3 * (m + 1)) = 8 * (2 ^ m) ^ 3 := by
            rw [mul_add, mul_one, pow_add, mul_comm 3 m, pow_mul]; ring
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have h3 : 2 ^ m ≤ (2 ^ m) ^ 3 := le_self_pow₀ h1 (by omega)
          omega
        let R := vecResolution (diagGram L.weights)
        apply ratResolution_div_le num den hden_pos
        · calc
            num.natAbs + 1 ≤ (5 * m + 6) * S.natAbs ^ 2 * K_nat ^ m + 1 := by omega
            _ ≤ (5 * m + 7) * (S.natAbs + 1) ^ 2 * K_nat ^ m := by
              have h1 : 1 ≤ (S.natAbs + 1) ^ 2 * K_nat ^ m :=
                Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (pow_pos hK_nat_pos m)
              have h2 : (5 * m + 6) * S.natAbs ^ 2 * K_nat ^ m ≤
                  (5 * m + 6) * (S.natAbs + 1) ^ 2 * K_nat ^ m :=
                Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2))
              have h3 : (5 * m + 7) * (S.natAbs + 1) ^ 2 * K_nat ^ m =
                  (5 * m + 6) * (S.natAbs + 1) ^ 2 * K_nat ^ m +
                    (S.natAbs + 1) ^ 2 * K_nat ^ m := by ring
              omega
            _ ≤ 2 ^ (3 * (m + 1)) * (2 ^ R) ^ 2 * (2 ^ (R + 5)) ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul hm_pow (Nat.pow_le_pow_left hS_pow 2))
                (Nat.pow_le_pow_left hK_pow m)
            _ = 2 ^ (3 * (m + 1) + 2 * R + m * (R + 5)) := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (6 * (m + 1) * (R + 5)) :=
              Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        · calc
            den + 1 = 2 * S.natAbs * K_nat ^ m + 1 := rfl
            _ ≤ 4 * (S.natAbs + 1) * K_nat ^ m := by
              have h1 : 1 ≤ (S.natAbs + 1) * K_nat ^ m :=
                Nat.mul_pos (Nat.succ_pos _) (pow_pos hK_nat_pos m)
              have h2 : 2 * S.natAbs * K_nat ^ m ≤ 2 * (S.natAbs + 1) * K_nat ^ m :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
              have h3 : 4 * (S.natAbs + 1) * K_nat ^ m =
                  2 * (S.natAbs + 1) * K_nat ^ m + 2 * ((S.natAbs + 1) * K_nat ^ m) := by ring
              omega
            _ ≤ 4 * 2 ^ R * (2 ^ (R + 5)) ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hS_pow) (Nat.pow_le_pow_left hK_pow m)
            _ = 2 ^ (2 + R + m * (R + 5)) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (6 * (m + 1) * (R + 5)) :=
              Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact RationalNNRep.resolution_le r
        (fun p hp j => hres_entry p (Finset.mem_union_left _ hp) j)
        (fun q hq j => hres_entry q (Finset.mem_union_right _ hq) j)

end Papers.arxiv_2402_08751
