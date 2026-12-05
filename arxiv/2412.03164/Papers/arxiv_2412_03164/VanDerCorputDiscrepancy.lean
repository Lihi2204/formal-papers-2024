module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.DiscrepancyDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star Discrepancy of the van der Corput Sequence

Proves the binary block decomposition of the first `n` van der Corput points, nonnegativity of
the discrepancy function `Δ_{Y^{vdC}, n}` on `[0, 1]`, the Proïnov–Atanassov integral formula
`d_n = 2 n ∫_0^1 Δ_{Y^{vdC}, n}(t) dt = 2 ∑_{k < n} (1/2 - y_k)`, the Béjian–Faure recurrences
for `d_n`, and the exact Fine-type binary representation for `d_n` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.03164».vanDerCorput_image_range_eq_iUnion`,
  `Papers.«arxiv-2412.03164».sum_vanDerCorput_range_eq_blocks`: binary block decomposition.
- `Papers.«arxiv-2412.03164».card_filter_vanDerCorput_lt_ge`,
  `Papers.«arxiv-2412.03164».seqDiscrepancyFun_vanDerCorput_nonneg`: discrepancy nonnegativity.
- `Papers.«arxiv-2412.03164».integral_mul_seqDiscrepancyFun_vanDerCorput`,
  `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_eq_two_sum`,
  `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_eq_two_integral`: Proïnov–Atanassov formula.
- `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_two_mul`,
  `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_two_mul_add_one`: recurrences for `d_n`.
- `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_eq_fine_sum`,
  `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc_two_pow_add`: Fine-type sum for `d_n`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), proof of Theorem 2 (L118–133).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set Filter
open scoped BigOperators

/-! ### 1. Binary Block Decomposition -/

private lemma sum_Iic_eq_sum_Iio_add {ν : ℕ} (f : Fin ν → ℕ) (i : Fin ν) :
    ∑ j ∈ Finset.Iic i, f j = (∑ j ∈ Finset.Iio i, f j) + f i := by
  rw [show Finset.Iic i = insert i (Finset.Iio i) from by ext; simp [le_iff_eq_or_lt],
    Finset.sum_insert (by simp), add_comm]

private lemma sum_Iic_le_sum_Iio_of_lt {ν : ℕ} (f : Fin ν → ℕ) {i₁ i₂ : Fin ν} (h : i₁ < i₂) :
    ∑ j ∈ Finset.Iic i₁, f j ≤ ∑ j ∈ Finset.Iio i₂, f j :=
  Finset.sum_le_sum_of_subset fun _ hj ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt h)

private lemma exists_block_of_lt_sum {ν : ℕ} (f : Fin ν → ℕ) {l : ℕ}
    (hl : l < ∑ i : Fin ν, f i) :
    ∃ (i : Fin ν) (r : ℕ), r < f i ∧ (∑ j ∈ Finset.Iio i, f j) + r = l := by
  have hν : 0 < ν := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hl
  let last : Fin ν := ⟨ν - 1, Nat.sub_lt hν one_pos⟩
  let S : Finset (Fin ν) := Finset.univ.filter fun i ↦ l < ∑ j ∈ Finset.Iic i, f j
  have hlast : last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [show Finset.Iic last = Finset.univ from
      Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_Iic.mpr (Nat.le_pred_of_lt j.isLt)]⟩
  let i : Fin ν := S.min' ⟨last, hlast⟩
  have hi_gt : l < ∑ j ∈ Finset.Iic i, f j := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
  have hi_le : ∑ j ∈ Finset.Iio i, f j ≤ l := by
    by_cases hi0 : i.val = 0
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_Iio, Fin.lt_def, hi0] at hj; omega]
      exact Nat.zero_le _
    · let i' : Fin ν := ⟨i.val - 1, by omega⟩
      have hi'_nmem : i' ∉ S :=
        fun h ↦ not_lt_of_ge (Finset.min'_le S i' h) (by simp only [Fin.lt_def, i']; omega)
      have hIio : Finset.Iio i = Finset.Iic i' := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, i']; omega
      rw [hIio]; simpa [S, not_lt] using hi'_nmem
  rw [sum_Iic_eq_sum_Iio_add] at hi_gt
  exact ⟨i, l - ∑ j ∈ Finset.Iio i, f j, by omega, by omega⟩

private lemma vanDerCorput_block_point {ν : ℕ} (exps : Fin ν → ℕ) (hexps : StrictAnti exps)
    (i : Fin ν) {k : ℕ} (hk : k < 2 ^ exps i) :
    vanDerCorput ((∑ j ∈ Finset.Iio i, 2 ^ exps j) + revBinary (exps i) k) =
      (k : ℝ) / (2 : ℝ) ^ exps i + ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1) := by
  let q : ℕ := ∑ j ∈ Finset.Iio i, 2 ^ (exps j - exps i)
  have hq_mul : q * 2 ^ exps i = ∑ j ∈ Finset.Iio i, 2 ^ exps j := by
    dsimp [q]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← pow_add, Nat.sub_add_cancel (hexps (Finset.mem_Iio.mp hj)).le]
  rw [← hq_mul, vanDerCorput_add_mul_pow (revBinary_lt (exps i) k) q,
    vanDerCorput_lt_pow_eq_div_revBinary (revBinary_lt (exps i) k), revBinary_revBinary hk]
  congr 1
  let s : Finset ℕ := (Finset.Iio i).image fun j ↦ exps j - exps i
  have hinj : Set.InjOn (fun j ↦ exps j - exps i) (Finset.Iio i : Set (Fin ν)) :=
    fun j₁ hj₁ j₂ hj₂ heq ↦ hexps.injective (by
      dsimp only at heq
      have h1 := hexps (Finset.mem_Iio.mp (Finset.mem_coe.mp hj₁))
      have h2 := hexps (Finset.mem_Iio.mp (Finset.mem_coe.mp hj₂)); omega)
  have hq_eq : q = ∑ a ∈ s, 2 ^ a := by dsimp [q, s]; rw [Finset.sum_image hinj]
  rw [hq_eq, vanDerCorput_sum_two_pow s, Finset.sum_div]
  dsimp [s]; rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : exps i < exps j := hexps (Finset.mem_Iio.mp hj)
  rw [div_div, show (2 : ℝ) ^ (exps j - exps i + 1) * (2 : ℝ) ^ exps i =
    (2 : ℝ) ^ (exps j + 1) by rw [← pow_add]; congr 1; omega]

private lemma block_add_lt_sum {ν : ℕ} (f : Fin ν → ℕ) (i : Fin ν) {r : ℕ} (hr : r < f i) :
    (∑ j ∈ Finset.Iio i, f j) + r < ∑ j : Fin ν, f j :=
  calc
    (∑ j ∈ Finset.Iio i, f j) + r < (∑ j ∈ Finset.Iio i, f j) + f i := Nat.add_lt_add_left hr _
    _ = ∑ j ∈ Finset.Iic i, f j := (sum_Iic_eq_sum_Iio_add _ i).symm
    _ ≤ ∑ j : Fin ν, f j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma block_add_lt_of_lt {ν : ℕ} (f : Fin ν → ℕ) {i₁ i₂ : Fin ν} (h : i₁ < i₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < f i₁) :
    (∑ j ∈ Finset.Iio i₁, f j) + r₁ < (∑ j ∈ Finset.Iio i₂, f j) + r₂ :=
  calc
    (∑ j ∈ Finset.Iio i₁, f j) + r₁ < (∑ j ∈ Finset.Iio i₁, f j) + f i₁ :=
      Nat.add_lt_add_left hr₁ _
    _ = ∑ j ∈ Finset.Iic i₁, f j := (sum_Iic_eq_sum_Iio_add _ i₁).symm
    _ ≤ ∑ j ∈ Finset.Iio i₂, f j := sum_Iic_le_sum_Iio_of_lt _ h
    _ ≤ (∑ j ∈ Finset.Iio i₂, f j) + r₂ := Nat.le_add_right _ _

/-- Binary block decomposition of the image `{y_0, ..., y_{n-1}}` of the first `n` terms of the
van der Corput sequence. -/
theorem vanDerCorput_image_range_eq_iUnion {n ν : ℕ} (exps : Fin ν → ℕ)
    (hexps : StrictAnti exps) (hn : n = ∑ i : Fin ν, 2 ^ exps i) :
    vanDerCorput '' (Finset.range n : Set ℕ) =
      ⋃ i : Fin ν,
        (fun k : ℕ ↦
          (k : ℝ) / (2 : ℝ) ^ exps i + ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1)) ''
          (Finset.range (2 ^ exps i) : Set ℕ) := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range, hn] at hl
    obtain ⟨i, r, hr, hsum⟩ := exists_block_of_lt_sum (fun j ↦ 2 ^ exps j) hl
    refine Set.mem_iUnion.mpr ⟨i, revBinary (exps i) r,
      Finset.mem_coe.mpr (Finset.mem_range.mpr (revBinary_lt (exps i) r)), ?_⟩
    have hpt := vanDerCorput_block_point exps hexps i (revBinary_lt (exps i) r)
    rw [revBinary_revBinary hr, hsum] at hpt
    exact hpt.symm
  · rintro ⟨_, ⟨i, rfl⟩, k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨(∑ j ∈ Finset.Iio i, 2 ^ exps j) + revBinary (exps i) k, ?_,
      vanDerCorput_block_point exps hexps i hk⟩
    rw [Finset.mem_coe, Finset.mem_range, hn]
    exact block_add_lt_sum (fun j ↦ 2 ^ exps j) i (revBinary_lt (exps i) k)

/-- Binary block decomposition of the sum `∑_{l < n} y_l` over the first `n` terms of the van
der Corput sequence. -/
theorem sum_vanDerCorput_range_eq_blocks {n ν : ℕ} (exps : Fin ν → ℕ)
    (hexps : StrictAnti exps) (hn : n = ∑ i : Fin ν, 2 ^ exps i) :
    ∑ l ∈ Finset.range n, vanDerCorput l =
      ∑ i : Fin ν, ∑ k ∈ Finset.range (2 ^ exps i),
        ((k : ℝ) / (2 : ℝ) ^ exps i + ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1)) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ ↦ (∑ j ∈ Finset.Iio p.1, 2 ^ exps j) + revBinary (exps p.1) p.2)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range] at hp; rw [Finset.mem_range, hn]
      exact block_add_lt_sum (fun j ↦ 2 ^ exps j) p.1 (revBinary_lt (exps p.1) p.2))
    (fun ⟨i₁, k₁⟩ hp₁ ⟨i₂, k₂⟩ hp₂ heq ↦ by
      rw [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hf : i₁ = i₂ := by
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact absurd heq
            (block_add_lt_of_lt (fun j ↦ 2 ^ exps j) hlt (revBinary_lt (exps i₁) k₁)).ne
        · rfl
        · exact absurd heq.symm
            (block_add_lt_of_lt (fun j ↦ 2 ^ exps j) hgt (revBinary_lt (exps i₂) k₂)).ne
      subst hf
      have hrev : revBinary (exps i₁) k₁ = revBinary (exps i₁) k₂ := by
        dsimp only at heq; omega
      dsimp only at hp₁ hp₂
      have hk : k₁ = k₂ := by rw [← revBinary_revBinary hp₁.2, ← revBinary_revBinary hp₂.2, hrev]
      subst hk; rfl)
    (fun l hl ↦ by
      rw [Finset.mem_range, hn] at hl
      obtain ⟨i, r, hr, hsum⟩ := exists_block_of_lt_sum (fun j ↦ 2 ^ exps j) hl
      exact ⟨⟨i, revBinary (exps i) r⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (revBinary_lt (exps i) r)⟩,
        by dsimp only; rw [revBinary_revBinary hr, hsum]⟩)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range] at hp
      exact (vanDerCorput_block_point exps hexps p.1 hp.2).symm)

/-! ### 2. Nonnegativity of the Discrepancy Function -/

private lemma card_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) :
    (@Finset.filter α p h₁ s).card = (@Finset.filter α p h₂ s).card :=
  congrArg Finset.card (by ext x; simp)

private lemma card_filter_range_even_odd (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card =
      ((Finset.range ((n + 1) / 2)).filter fun j ↦ P (2 * j)).card +
        ((Finset.range (n / 2)).filter fun j ↦ P (2 * j + 1)).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hm : m = 2 * q := by omega
      subst hm
      rw [show (2 * q + 1) / 2 = q by omega, show (2 * q) / 2 = q by omega] at ih
      rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
      conv_rhs => lhs; rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem, ih]; omega
    · have hm : m = 2 * q + 1 := by omega
      subst hm
      rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega] at ih
      rw [show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega,
        show (2 * q + 1 + 1) / 2 = q + 1 by omega]
      conv_rhs => rhs; rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem, ih]; omega

private lemma card_filter_vanDerCorput_lt_split (n : ℕ) (t : ℝ)
    [DecidablePred fun k : ℕ ↦ vanDerCorput k < t]
    [DecidablePred fun j : ℕ ↦ vanDerCorput j < 2 * t]
    [DecidablePred fun j : ℕ ↦ vanDerCorput j < 2 * t - 1] :
    ((Finset.range n).filter fun k ↦ vanDerCorput k < t).card =
      if t ≤ 1 / 2 then
        ((Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput j < 2 * t).card
      else
        (n + 1) / 2 +
          ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput j < 2 * t - 1).card := by
  rw [card_filter_range_even_odd]
  split_ifs with ht
  · rw [show ((Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput (2 * j) < t) =
        (Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput j < 2 * t from
      Finset.filter_congr fun j _ ↦ by
        rw [vanDerCorput_two_mul, div_lt_iff₀ zero_lt_two, mul_comm],
      show ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput (2 * j + 1) < t) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ by
          rw [vanDerCorput_two_mul_add_one, not_lt]; linarith [vanDerCorput_nonneg j],
      Finset.card_empty, add_zero]
  · push Not at ht
    rw [Finset.filter_true_of_mem fun j _ ↦ by
        rw [vanDerCorput_two_mul]; linarith [vanDerCorput_lt_one j],
      show ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput (2 * j + 1) < t) =
        (Finset.range (n / 2)).filter fun j ↦ vanDerCorput j < 2 * t - 1 from
      Finset.filter_congr fun j _ ↦ by
        rw [vanDerCorput_two_mul_add_one]; constructor <;> intro h <;> linarith,
      Finset.card_range]

/-- Lower bound `n * t ≤ #{k < n : y_k < t}` for all `n` and `t ∈ [0, 1]`. -/
theorem card_filter_vanDerCorput_lt_ge (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    [inst : DecidablePred fun k : ℕ ↦ vanDerCorput k < t] :
    (n : ℝ) * t ≤ (((Finset.range n).filter fun k ↦ vanDerCorput k < t).card : ℝ) := by
  classical
  have hmain : ∀ m : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (m : ℝ) * u ≤ (((Finset.range m).filter fun k ↦ vanDerCorput k < u).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu
      rcases lt_trichotomy m 1 with hm0 | rfl | hm2
      · obtain rfl : m = 0 := by omega
        simp
      · by_cases hu0 : 0 < u
        · have hcardR : (1 : ℝ) ≤
              (((Finset.range 1).filter fun k ↦ vanDerCorput k < u).card : ℝ) :=
            mod_cast Finset.card_pos.mpr ⟨0, by simp [vanDerCorput_zero, hu0]⟩
          simp only [Nat.cast_one, one_mul]; nlinarith [hu.2]
        · obtain rfl : u = 0 := by linarith [hu.1]
          simp
      · rw [card_filter_vanDerCorput_lt_split]
        split_ifs with hu_half
        · have ih1 := ih ((m + 1) / 2) (by omega) (2 * u) ⟨by linarith [hu.1], by linarith⟩
          have hm_leR : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) :=
            mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
          nlinarith [hu.1]
        · push Not at hu_half
          have ih2 := ih (m / 2) (by omega) (2 * u - 1) ⟨by linarith, by linarith [hu.2]⟩
          have hm_eqR : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) :=
            mod_cast (by omega : m = 2 * (m / 2) + m % 2)
          have hm_halfR : (((m + 1) / 2 : ℕ) : ℝ) = ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) :=
            mod_cast (by omega : (m + 1) / 2 = m / 2 + m % 2)
          have hm_modR : (0 : ℝ) ≤ ((m % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [Nat.cast_add]; nlinarith [hu.2]
  have hres := hmain n t ht
  have hcard := card_filter_congr_dec (Finset.range n) (fun k ↦ vanDerCorput k < t)
    inst (fun _ ↦ Classical.propDecidable _)
  rwa [← hcard] at hres

/-- Nonnegativity of the `n`-th discrepancy function `Δ_{Y^{vdC}, n}(t)` on `[0, 1]`. -/
theorem seqDiscrepancyFun_vanDerCorput_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ seqDiscrepancyFun vanDerCorput n t := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [seqDiscrepancyFun_zero]
  · rw [seqDiscrepancyFun_eq vanDerCorput hn ht.1]
    have hfilt : ((Finset.range n).filter fun k ↦ vanDerCorput k ∈ Set.Ico 0 t) =
        (Finset.range n).filter fun k ↦ vanDerCorput k < t :=
      Finset.filter_congr fun k _ ↦ by simp [Set.mem_Ico, vanDerCorput_nonneg k]
    rw [hfilt, sub_nonneg, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact card_filter_vanDerCorput_lt_ge n ht

/-! ### 3. Proïnov–Atanassov Integral Formula and Recurrences -/

private lemma monotone_indicator_Ioi (a : ℝ) :
    Monotone (Set.indicator (Set.Ioi a) (1 : ℝ → ℝ)) := fun _ _ hxy ↦ by
  simp only [Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
  split_ifs with hx hy hy <;> first | exact le_rfl | exact zero_le_one |
    exact absurd (lt_of_lt_of_le hx hxy) hy

private lemma integral_indicator_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ t in (0 : ℝ)..1, Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) t = 1 - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (monotone_indicator_Ioi a).intervalIntegrable (monotone_indicator_Ioi a).intervalIntegrable,
    show ∫ t in (0 : ℝ)..a, Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) t = 0 from by
      rw [intervalIntegral.integral_of_le ha0]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [Set.indicator_of_notMem, not_lt.mpr (Set.mem_Ioc.mp ht).2], zero_add,
    intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le ha1] at ht
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht.1), Pi.one_apply]),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Integral formula `n ∫_0^1 Δ_{Y^{vdC}, n}(t) dt = ∑_{k < n} (1/2 - y_k)`. -/
theorem integral_mul_seqDiscrepancyFun_vanDerCorput (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (n : ℝ) * seqDiscrepancyFun vanDerCorput n t =
      ∑ k ∈ Finset.range n, (1 / 2 - vanDerCorput k) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcongr : ∫ t in (0 : ℝ)..1, (n : ℝ) * seqDiscrepancyFun vanDerCorput n t =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range n,
          (Set.indicator (Set.Ioi (vanDerCorput k)) (1 : ℝ → ℝ) t - t) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [seqDiscrepancyFun_eq vanDerCorput hn ht.1.le, mul_sub,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hfilt : ((Finset.range n).filter fun k ↦ vanDerCorput k ∈ Set.Ico 0 t) =
          (Finset.range n).filter fun k ↦ vanDerCorput k < t :=
        Finset.filter_congr fun k _ ↦ by simp [Set.mem_Ico, vanDerCorput_nonneg k]
      rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      simp_rw [show ∀ k, Set.indicator (Set.Ioi (vanDerCorput k)) (1 : ℝ → ℝ) t =
        if vanDerCorput k < t then 1 else 0 from fun k ↦ by
        simp [Set.indicator_apply, Set.mem_Ioi], Finset.sum_boole]
    have hint_id : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_finsetSum fun k _ ↦
      (monotone_indicator_Ioi _).intervalIntegrable.sub hint_id]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_sub (monotone_indicator_Ioi _).intervalIntegrable hint_id,
      integral_indicator_Ioi (vanDerCorput_nonneg k) (vanDerCorput_lt_one k).le,
      show ∫ t in (0 : ℝ)..1, t = 1 / 2 by simp]
    ring

private noncomputable def vdcDoubleSum (n : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.range n, (1 / 2 - vanDerCorput k)

private lemma vdcDoubleSum_zero : vdcDoubleSum 0 = 0 := by simp [vdcDoubleSum]

private lemma vdcDoubleSum_one : vdcDoubleSum 1 = 1 := by
  simp [vdcDoubleSum, vanDerCorput_zero]

private lemma vdcDoubleSum_succ (q : ℕ) :
    vdcDoubleSum (q + 1) = vdcDoubleSum q + 1 - 2 * vanDerCorput q := by
  simp only [vdcDoubleSum, Finset.sum_range_succ]; ring

private lemma vdcDoubleSum_two_mul (q : ℕ) : vdcDoubleSum (2 * q) = vdcDoubleSum q := by
  simp only [vdcDoubleSum]; congr 1
  induction q with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, vanDerCorput_two_mul, vanDerCorput_two_mul_add_one]
    ring

private lemma vdcDoubleSum_two_mul_add_one (q : ℕ) :
    vdcDoubleSum (2 * q + 1) = (1 + vdcDoubleSum q + vdcDoubleSum (q + 1)) / 2 := by
  rw [vdcDoubleSum_succ (2 * q), vdcDoubleSum_two_mul, vdcDoubleSum_succ q,
    vanDerCorput_two_mul]
  ring

private lemma vdcDoubleSum_two_mul_add_one_eq_sub (q : ℕ) :
    vdcDoubleSum (2 * q + 1) = vdcDoubleSum q + 1 - vanDerCorput q := by
  rw [vdcDoubleSum_two_mul_add_one, vdcDoubleSum_succ]; ring

private lemma vdcDoubleSum_two_mul_add_one_eq_succ_add (q : ℕ) :
    vdcDoubleSum (2 * q + 1) = vdcDoubleSum (q + 1) + vanDerCorput q := by
  rw [vdcDoubleSum_two_mul_add_one, vdcDoubleSum_succ]; ring

private lemma card_filter_vanDerCorput_le_split (n : ℕ) (t : ℝ)
    [DecidablePred fun k : ℕ ↦ vanDerCorput k ≤ t]
    [DecidablePred fun j : ℕ ↦ vanDerCorput j ≤ 2 * t]
    [DecidablePred fun j : ℕ ↦ vanDerCorput j ≤ 2 * t - 1] :
    ((Finset.range n).filter fun k ↦ vanDerCorput k ≤ t).card =
      if t < 1 / 2 then
        ((Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput j ≤ 2 * t).card
      else
        (n + 1) / 2 +
          ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput j ≤ 2 * t - 1).card := by
  rw [card_filter_range_even_odd]
  split_ifs with ht
  · rw [show ((Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput (2 * j) ≤ t) =
        (Finset.range ((n + 1) / 2)).filter fun j ↦ vanDerCorput j ≤ 2 * t from
      Finset.filter_congr fun j _ ↦ by
        rw [vanDerCorput_two_mul, div_le_iff₀ zero_lt_two, mul_comm],
      show ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput (2 * j + 1) ≤ t) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ by
          rw [vanDerCorput_two_mul_add_one, not_le]; linarith [vanDerCorput_nonneg j],
      Finset.card_empty, add_zero]
  · push Not at ht
    rw [Finset.filter_true_of_mem fun j _ ↦ by
        rw [vanDerCorput_two_mul]; linarith [vanDerCorput_lt_one j],
      show ((Finset.range (n / 2)).filter fun j ↦ vanDerCorput (2 * j + 1) ≤ t) =
        (Finset.range (n / 2)).filter fun j ↦ vanDerCorput j ≤ 2 * t - 1 from
      Finset.filter_congr fun j _ ↦ by
        rw [vanDerCorput_two_mul_add_one]; constructor <;> intro h <;> linarith,
      Finset.card_range]

private lemma vanDerCorput_of_mod_zero {r : ℕ} (h : r % 2 = 0) :
    vanDerCorput r = vanDerCorput (r / 2) / 2 := by
  conv_lhs => rw [show r = 2 * (r / 2) by omega, vanDerCorput_two_mul]

private lemma vanDerCorput_of_mod_one {r : ℕ} (h : r % 2 = 1) :
    vanDerCorput r = (1 + vanDerCorput (r / 2)) / 2 := by
  conv_lhs => rw [show r = 2 * (r / 2) + 1 by omega, vanDerCorput_two_mul_add_one]

private lemma card_filter_vanDerCorput_le_mid (n : ℕ)
    [inst : DecidablePred fun k : ℕ ↦ vanDerCorput k ≤ vanDerCorput (n / 2)] :
    (((Finset.range n).filter fun k ↦ vanDerCorput k ≤ vanDerCorput (n / 2)).card : ℝ) -
      (n : ℝ) * vanDerCorput (n / 2) = vdcDoubleSum n := by
  classical
  have hmain : ∀ m : ℕ,
      ((((Finset.range m).filter fun k ↦ vanDerCorput k ≤ vanDerCorput (m / 2)).card : ℝ) -
        (m : ℝ) * vanDerCorput (m / 2) = vdcDoubleSum m) ∧
      (1 ≤ m →
        (((Finset.range m).filter fun k ↦
          vanDerCorput k ≤ vanDerCorput ((m - 1) / 2)).card : ℝ) -
          (m : ℝ) * vanDerCorput ((m - 1) / 2) = vdcDoubleSum m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_trichotomy m 1 with hm0 | rfl | hm2
      · obtain rfl : m = 0 := by omega
        simp [vdcDoubleSum_zero]
      · refine ⟨?_, fun _ ↦ ?_⟩ <;>
          simp [vanDerCorput_zero, vdcDoubleSum_one, Finset.filter_singleton]
      · rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hm : m = 2 * q := by omega
          have hq_ge : 1 ≤ q := by omega
          have hStep : ∀ r : ℕ,
              (((Finset.range (2 * q)).filter fun k ↦ vanDerCorput k ≤ vanDerCorput r).card : ℝ) -
                ((2 * q : ℕ) : ℝ) * vanDerCorput r =
              (((Finset.range q).filter fun j ↦ vanDerCorput j ≤ vanDerCorput (r / 2)).card : ℝ) -
                (q : ℝ) * vanDerCorput (r / 2) := fun r ↦ by
            rw [card_filter_vanDerCorput_le_split, show (2 * q + 1) / 2 = q by omega,
              show (2 * q) / 2 = q by omega]
            rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
            · have hval := vanDerCorput_of_mod_zero hr0
              have hlt : vanDerCorput r < 1 / 2 := by
                rw [hval]; linarith [vanDerCorput_lt_one (r / 2)]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
                show 2 * vanDerCorput r = vanDerCorput (r / 2) by rw [hval]; ring, hval]
              push_cast; ring
            · have hval := vanDerCorput_of_mod_one hr1
              have hge : ¬ vanDerCorput r < 1 / 2 := by
                rw [hval, not_lt]; linarith [vanDerCorput_nonneg (r / 2)]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge,
                show 2 * vanDerCorput r - 1 = vanDerCorput (r / 2) by rw [hval]; ring,
                hval, Nat.cast_add]
              push_cast; ring
          constructor
          · rw [hm, show (2 * q) / 2 = q by omega, hStep q, vdcDoubleSum_two_mul]
            rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
            · exact (ih q (by omega)).1
            · rw [show q / 2 = (q - 1) / 2 by omega]; exact (ih q (by omega)).2 hq_ge
          · intro _
            rw [hm, show (2 * q - 1) / 2 = q - 1 by omega, hStep (q - 1), vdcDoubleSum_two_mul]
            exact (ih q (by omega)).2 hq_ge
        · have hm : m = 2 * q + 1 := by omega
          have hStep : (((Finset.range (2 * q + 1)).filter fun k ↦
              vanDerCorput k ≤ vanDerCorput q).card : ℝ) -
              ((2 * q + 1 : ℕ) : ℝ) * vanDerCorput q = vdcDoubleSum (2 * q + 1) := by
            rw [card_filter_vanDerCorput_le_split, show (2 * q + 1 + 1) / 2 = q + 1 by omega,
              show (2 * q + 1) / 2 = q by omega]
            rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
            · have hval := vanDerCorput_of_mod_zero hq0
              have hlt : vanDerCorput q < 1 / 2 := by
                rw [hval]; linarith [vanDerCorput_lt_one (q / 2)]
              have ih_val := (ih (q + 1) (by omega)).2 (by omega)
              rw [show ((q + 1) - 1) / 2 = q / 2 by omega] at ih_val
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
                show 2 * vanDerCorput q = vanDerCorput (q / 2) by rw [hval]; ring,
                vdcDoubleSum_two_mul_add_one_eq_succ_add, ← ih_val, hval]
              push_cast; ring
            · have hval := vanDerCorput_of_mod_one hq1
              have hge : ¬ vanDerCorput q < 1 / 2 := by
                rw [hval, not_lt]; linarith [vanDerCorput_nonneg (q / 2)]
              have ih_val := (ih q (by omega)).1
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge,
                show 2 * vanDerCorput q - 1 = vanDerCorput (q / 2) by rw [hval]; ring,
                vdcDoubleSum_two_mul_add_one_eq_sub, ← ih_val, hval]
              push_cast; ring
          exact ⟨by rw [hm, show (2 * q + 1) / 2 = q by omega]; exact hStep,
            fun _ ↦ by rw [hm, show (2 * q + 1 - 1) / 2 = q by omega]; exact hStep⟩
  have hres := (hmain n).1
  have hcard := card_filter_congr_dec (Finset.range n)
    (fun k ↦ vanDerCorput k ≤ vanDerCorput (n / 2)) inst (fun _ ↦ Classical.propDecidable _)
  rwa [← hcard] at hres

private lemma vdcDoubleSum_le_nonnormDisc (n : ℕ) :
    vdcDoubleSum n ≤ vanDerCorputNonnormDisc n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vdcDoubleSum_zero]
  · let t₀ : ℝ := vanDerCorput (n / 2)
    have ht₀_ge : 0 ≤ t₀ := vanDerCorput_nonneg (n / 2)
    have ht₀_lt : t₀ < 1 := vanDerCorput_lt_one (n / 2)
    let pts : Finset ℝ :=
      insert 1 (((Finset.range n).filter fun k ↦ t₀ < vanDerCorput k).image vanDerCorput)
    have hpts_ne : pts.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let M : ℝ := pts.min' hpts_ne
    have hM_le_one : M ≤ 1 := Finset.min'_le pts 1 (Finset.mem_insert_self _ _)
    have ht₀_lt_M : t₀ < M := by
      dsimp only [M]
      rcases Finset.mem_insert.mp (Finset.min'_mem pts hpts_ne) with h1 | himg
      · rw [h1]; exact ht₀_lt
      · rcases Finset.mem_image.mp himg with ⟨k, hk, hkeq⟩
        rw [← hkeq]; exact (Finset.mem_filter.mp hk).2
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let δ : ℝ := min ((M - t₀) / 2) (ε / (n : ℝ))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hn_pos)
    let t : ℝ := t₀ + δ
    have ht_lt_M : t < M := by
      have := min_le_left ((M - t₀) / 2) (ε / (n : ℝ))
      dsimp [t]; linarith
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcard_filt : ((Finset.range n).filter fun k ↦ vanDerCorput k ∈ Set.Ico 0 t).card =
        ((Finset.range n).filter fun k ↦ vanDerCorput k ≤ t₀).card := by
      refine congrArg Finset.card (Finset.filter_congr fun k hk ↦ ⟨fun hkt ↦ ?_, fun hk_le ↦
        ⟨vanDerCorput_nonneg k, lt_of_le_of_lt hk_le (by linarith : t₀ < t)⟩⟩)
      by_contra hnot; push Not at hnot
      have hM_le : M ≤ vanDerCorput k := Finset.min'_le pts _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hnot⟩, rfl⟩))
      linarith [(Set.mem_Ico.mp hkt).2]
    have hle_disc : |(((Finset.range n).filter fun k ↦
        vanDerCorput k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t| ≤ vanDerCorputNonnormDisc n := by
      rw [vanDerCorputNonnormDisc_def, nonnormStarDisc_def, ← pointCount_seqPrefix0_axisBox_zero]
      have hld := NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy
        (seqPrefix0 vanDerCorput n) (t := fun _ : Fin 1 ↦ t) ⟨fun _ ↦ ht_mem.1, fun _ ↦ ht_mem.2⟩
      rw [NumberTheory.Discrepancy.localDiscrepancy_def,
        NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ ht_mem.1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hld
      exact hld
    have hmid := card_filter_vanDerCorput_le_mid n
    have hnδ : (n : ℝ) * δ ≤ ε := (le_div_iff₀' hn_pos).mp (min_le_right _ _)
    have h1 : vdcDoubleSum n - (n : ℝ) * δ = (((Finset.range n).filter fun k ↦
        vanDerCorput k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t := by
      rw [hcard_filt]; dsimp [t]; linarith
    linarith [le_abs_self ((((Finset.range n).filter fun k ↦
      vanDerCorput k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t)]

private lemma card_filter_range_succ_le (q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (q + 1)).filter P).card ≤ ((Finset.range q).filter P).card + 1 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

private lemma card_filter_lt_sub_le_vdcDoubleSum (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    [inst : DecidablePred fun k : ℕ ↦ vanDerCorput k < t] :
    (((Finset.range n).filter fun k ↦ vanDerCorput k < t).card : ℝ) - (n : ℝ) * t ≤
      vdcDoubleSum n := by
  classical
  have hmain : ∀ m : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (((Finset.range m).filter fun k ↦ vanDerCorput k < u).card : ℝ) - (m : ℝ) * u ≤
        vdcDoubleSum m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu
      rcases lt_trichotomy m 1 with hm0 | rfl | hm2
      · have hm : m = 0 := by omega
        subst hm; simp [vdcDoubleSum_zero]
      · have hcard : (((Finset.range 1).filter fun k ↦ vanDerCorput k < u).card : ℝ) ≤ 1 :=
          mod_cast (Finset.card_filter_le (Finset.range 1) _).trans (by simp)
        rw [vdcDoubleSum_one]; nlinarith [hu.1]
      · rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hm : m = 2 * q := by omega
          rw [hm, vdcDoubleSum_two_mul, card_filter_vanDerCorput_lt_split,
            show (2 * q + 1) / 2 = q by omega, show (2 * q) / 2 = q by omega]
          split_ifs with hu_half
          · have := ih q (by omega) (2 * u) ⟨by linarith [hu.1], by linarith⟩
            push_cast; linarith
          · push Not at hu_half
            have := ih q (by omega) (2 * u - 1) ⟨by linarith, by linarith [hu.2]⟩
            push_cast; linarith
        · have hm : m = 2 * q + 1 := by omega
          rw [hm, vdcDoubleSum_two_mul_add_one, card_filter_vanDerCorput_lt_split,
            show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega]
          split_ifs with hu_half
          · have h2u : 2 * u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
            have ih1 := ih (q + 1) (by omega) (2 * u) h2u
            have ih0 := ih q (by omega) (2 * u) h2u
            have hcard_leR : (((Finset.range (q + 1)).filter fun j ↦
                vanDerCorput j < 2 * u).card : ℝ) ≤
                (((Finset.range q).filter fun j ↦ vanDerCorput j < 2 * u).card : ℝ) + 1 :=
              mod_cast card_filter_range_succ_le q _
            push_cast at ih1 ⊢; linarith
          · push Not at hu_half
            have h2u : 2 * u - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
            have ih1 := ih (q + 1) (by omega) (2 * u - 1) h2u
            have ih0 := ih q (by omega) (2 * u - 1) h2u
            have hcard_leR : (((Finset.range q).filter fun j ↦
                vanDerCorput j < 2 * u - 1).card : ℝ) ≤
                (((Finset.range (q + 1)).filter fun j ↦
                  vanDerCorput j < 2 * u - 1).card : ℝ) :=
              mod_cast Finset.card_le_card
                (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ q)))
            push_cast at ih1 ⊢; linarith
  have hres := hmain n t ht
  have hcard := card_filter_congr_dec (Finset.range n) (fun k ↦ vanDerCorput k < t)
    inst (fun _ ↦ Classical.propDecidable _)
  rwa [← hcard] at hres

/-- Proïnov–Atanassov formula for the non-normalized star discrepancy of the van der Corput
sequence: `d_n = 2 ∑_{k < n} (1/2 - y_k)`. -/
theorem vanDerCorputNonnormDisc_eq_two_sum (n : ℕ) :
    vanDerCorputNonnormDisc n = 2 * ∑ k ∈ Finset.range n, (1 / 2 - vanDerCorput k) := by
  classical
  change vanDerCorputNonnormDisc n = vdcDoubleSum n
  refine le_antisymm ?_ (vdcDoubleSum_le_nonnormDisc n)
  rw [vanDerCorputNonnormDisc_def, nonnormStarDisc_eq_sSup]
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have hfilt : ((Finset.range n).filter fun k ↦ vanDerCorput k ∈ Set.Ico 0 t) =
      (Finset.range n).filter fun k ↦ vanDerCorput k < t :=
    Finset.filter_congr fun k _ ↦ by simp [Set.mem_Ico, vanDerCorput_nonneg k]
  rw [hfilt, abs_of_nonneg (sub_nonneg.mpr (card_filter_vanDerCorput_lt_ge n ht))]
  exact card_filter_lt_sub_le_vdcDoubleSum n ht

/-- Proïnov–Atanassov integral formula: `d_n = 2 n ∫_0^1 Δ_{Y^{vdC}, n}(t) dt`. -/
theorem vanDerCorputNonnormDisc_eq_two_integral (n : ℕ) :
    vanDerCorputNonnormDisc n =
      2 * ∫ t in (0 : ℝ)..1, (n : ℝ) * seqDiscrepancyFun vanDerCorput n t := by
  rw [vanDerCorputNonnormDisc_eq_two_sum, integral_mul_seqDiscrepancyFun_vanDerCorput]

/-- Even recurrence `d_{2n} = d_n` for the non-normalized star discrepancy of the van der Corput
sequence. -/
theorem vanDerCorputNonnormDisc_two_mul (n : ℕ) :
    vanDerCorputNonnormDisc (2 * n) = vanDerCorputNonnormDisc n := by
  rw [vanDerCorputNonnormDisc_eq_two_sum, vanDerCorputNonnormDisc_eq_two_sum]
  exact vdcDoubleSum_two_mul n

/-- Odd recurrence `d_{2n+1} = (1 + d_n + d_{n+1}) / 2` for the non-normalized star discrepancy
of the van der Corput sequence. -/
theorem vanDerCorputNonnormDisc_two_mul_add_one (n : ℕ) :
    vanDerCorputNonnormDisc (2 * n + 1) =
      (1 + vanDerCorputNonnormDisc n + vanDerCorputNonnormDisc (n + 1)) / 2 := by
  simp only [vanDerCorputNonnormDisc_eq_two_sum]
  exact vdcDoubleSum_two_mul_add_one n

/-! ### 4. Fine-Type Formula and Block Shift Identity for `d_n` -/

private lemma sum_range_cast_eq (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact Fine-type formula for `d_n`: for `n = ∑_{i=1}^ν 2^{n_i}` with `n_1 > ⋯ > n_ν ≥ 0`,
`d_n = ν - ∑_{1 ≤ j < i ≤ ν} 2^{n_i - n_j}`. -/
theorem vanDerCorputNonnormDisc_eq_fine_sum {n ν : ℕ} (exps : Fin ν → ℕ)
    (hexps : StrictAnti exps) (hn : n = ∑ i : Fin ν, 2 ^ exps i) :
    vanDerCorputNonnormDisc n =
      (ν : ℝ) - ∑ j : Fin ν, ∑ i ∈ Finset.Ioi j, (2 : ℝ) ^ ((exps i : ℤ) - (exps j : ℤ)) := by
  rw [vanDerCorputNonnormDisc_eq_two_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sum_vanDerCorput_range_eq_blocks exps hexps hn]
  have hblk : ∀ i : Fin ν,
      ∑ k ∈ Finset.range (2 ^ exps i),
        ((k : ℝ) / (2 : ℝ) ^ exps i + ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1)) =
      ((2 : ℝ) ^ exps i - 1) / 2 +
        (2 : ℝ) ^ exps i * ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1) := fun i ↦ by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_range_cast_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [pow_ne_zero _ two_ne_zero]
  simp_rw [hblk, Finset.sum_add_distrib]
  have hfirst : ∑ i : Fin ν, ((2 : ℝ) ^ exps i - 1) / 2 = ((n : ℝ) - (ν : ℝ)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, show (n : ℝ) = ∑ i : Fin ν, (2 : ℝ) ^ exps i by
        rw [hn]; push_cast; rfl]
  have hsecond : 2 * ∑ i : Fin ν,
      (2 : ℝ) ^ exps i * ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1) =
      ∑ j : Fin ν, ∑ i ∈ Finset.Ioi j, (2 : ℝ) ^ ((exps i : ℤ) - (exps j : ℤ)) := by
    rw [Finset.mul_sum]
    have h1 : ∑ i : Fin ν, 2 * ((2 : ℝ) ^ exps i *
        ∑ j ∈ Finset.Iio i, (1 : ℝ) / (2 : ℝ) ^ (exps j + 1)) =
        ∑ i : Fin ν, ∑ j ∈ Finset.Iio i, (2 : ℝ) ^ ((exps i : ℤ) - (exps j : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_succ]; field_simp
    rw [h1]
    simp_rw [show ∀ i : Fin ν, Finset.Iio i = Finset.univ.filter (· < i) from
      fun _ ↦ by ext; simp, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, show ∀ j : Fin ν, Finset.univ.filter (j < ·) = Finset.Ioi j
      from fun _ ↦ by ext; simp]
  rw [hfirst]; linarith [hsecond]

/-- Exact value `d_{2^m + r} = 1 + d_r - r / 2^m` for `r ≤ 2^m`. -/
theorem vanDerCorputNonnormDisc_two_pow_add {m r : ℕ} (hr : r ≤ 2 ^ m) :
    vanDerCorputNonnormDisc (2 ^ m + r) =
      1 + vanDerCorputNonnormDisc r - (r : ℝ) / (2 : ℝ) ^ m := by
  have hd_pow : ∀ k : ℕ, vanDerCorputNonnormDisc (2 ^ k) = 1 := fun k ↦ by
    induction k with
    | zero => simp [vanDerCorputNonnormDisc_eq_two_sum, vanDerCorput_zero]
    | succ k ih => rw [pow_succ', vanDerCorputNonnormDisc_two_mul, ih]
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [show 2 ^ m + 2 ^ m = 2 * 2 ^ m by ring, vanDerCorputNonnormDisc_two_mul, hd_pow,
      Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero _ two_ne_zero)]
    ring
  · rw [vanDerCorputNonnormDisc_eq_two_sum, Finset.sum_range_add, mul_add]
    have hhead : 2 * ∑ k ∈ Finset.range (2 ^ m), (1 / 2 - vanDerCorput k) = 1 := by
      rw [← vanDerCorputNonnormDisc_eq_two_sum, hd_pow]
    have hy1 : vanDerCorput 1 = 1 / 2 := by simpa using vanDerCorput_two_mul_add_one 0
    have hterm : ∀ j ∈ Finset.range r, 1 / 2 - vanDerCorput (2 ^ m + j) =
        (1 / 2 - vanDerCorput j) - (1 / 2) / (2 : ℝ) ^ m := fun j hj ↦ by
      have hadd := vanDerCorput_add_mul_pow ((Finset.mem_range.mp hj).trans hr_lt) 1
      rw [one_mul, hy1] at hadd; linarith
    rw [hhead, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub, ← vanDerCorputNonnormDisc_eq_two_sum]
    ring

end Papers.arxiv_2412_03164
