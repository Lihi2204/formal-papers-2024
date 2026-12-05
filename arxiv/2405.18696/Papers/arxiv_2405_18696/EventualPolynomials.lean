module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Letter frequency vs factor
   frequency in pure morphic words", arXiv:2405.18696, https://arxiv.org/abs/2405.18696, DOI:
   https://doi.org/10.1016/j.aam.2024.102834. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorFrequency

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Eventually Periodic Factor Frequencies and Eventual Polynomial Calculus

This module establishes two reusable ingredients for the bounded-dominant ($\alpha = 1$) regime of
Theorem 1 of Shuo Li, *Letter frequency vs factor frequency in pure morphic words*
(`factorfrequency.tex`, `arXiv:2405.18696`):

1. Every eventually periodic one-sided infinite word admits an ordinary factor frequency for every
   finite word `v`.
2. An eventual discrete-difference polynomial calculus `IsEventuallyPoly d f` for integer-valued
   sequences `f : ℕ → ℤ`, including binomial representation, asymptotic degree dichotomy, ratio
   convergence, and vanishing of `f k / ∑ j < k, f j` and `k / ∑ j < k, f j` when `f k → +∞`.

## Main declarations

* `exists_factorFrequency_of_isEventuallyPeriodicOneSided`: ordinary factor frequency existence for
  eventually periodic one-sided words.
* `IsEventuallyPoly`: predicate asserting that the `d`-fold forward difference of `f : ℕ → ℤ` is
  eventually constant.
* `isEventuallyPoly_zero`, `isEventuallyPoly_succ`, `isEventuallyPoly_congr`,
  `isEventuallyPoly_add`, `isEventuallyPoly_neg`, `isEventuallyPoly_shift`,
  `isEventuallyPoly_of_shift`, `isEventuallyPoly_mono`, `isEventuallyPoly_const`,
  `isEventuallyPoly_sum_range`: closure properties of `IsEventuallyPoly`.
* `tendsto_div_of_isEventuallyPoly`: convergence of ratios `(g k : ℝ) / (f k : ℝ)` of dominated
  nonnegative eventually polynomial sequences.
* `tendsto_self_div_sum_of_isEventuallyPoly`: vanishing of `(f k : ℝ) / S k` and `(k : ℝ) / S k`
  for diverging nonnegative eventually polynomial sequences.

## Source correspondence

* `factorfrequency.tex`:
  supporting eventual-periodicity and polynomial-growth ratio lemmas for the $\alpha = 1$ regime.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18696

open Filter InfiniteWord

/-! ### 1. Eventually Periodic Words -/

section EventuallyPeriodic

private lemma infSlice_add_mul_period {A : Type*} {w : ℕ → A} {p N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → w (i + p) = w i) {i : ℕ} (hi : N ≤ i) (q m : ℕ) :
    infSlice w (i + q * p) m = infSlice w i m := by
  have hper : ∀ k j : ℕ, N ≤ j → w (j + k * p) = w j := fun k ↦ by
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      rw [Nat.add_one_mul, ← Nat.add_assoc, hN _ (hj.trans (Nat.le_add_right _ _)), ih j hj]
  refine List.ext_getElem (by simp) fun r _ _ ↦ ?_
  rw [getElem_infSlice, getElem_infSlice, Nat.add_right_comm]
  exact hper q (i + r) (hi.trans (Nat.le_add_right _ _))

private lemma card_filter_Ico_period {A : Type*} [DecidableEq A] (w : ℕ → A) (v : List A)
    {p N : ℕ} (hN : ∀ i : ℕ, N ≤ i → w (i + p) = w i) (q : ℕ) :
    ((Finset.Ico N (N + q * p)).filter fun i ↦ infSlice w i v.length = v).card =
      q * ((Finset.range p).filter fun j ↦ infSlice w (N + j) v.length = v).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle₁ : N ≤ N + q * p := Nat.le_add_right N (q * p)
    have hle₂ : N + q * p ≤ N + (q + 1) * p := by
      rw [Nat.add_one_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _
    have hdisj := Finset.Ico_disjoint_Ico_consecutive N (N + q * p) (N + (q + 1) * p)
    rw [← Finset.Ico_union_Ico_eq_Ico hle₁ hle₂, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
    have himg : (Finset.Ico (N + q * p) (N + (q + 1) * p)).filter
        (fun i ↦ infSlice w i v.length = v) =
        ((Finset.range p).filter fun j ↦ infSlice w (N + j) v.length = v).image
          (fun j ↦ N + q * p + j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨⟨hi1, hi2⟩, heq⟩ ↦ ⟨i - (N + q * p), ⟨?_, ?_⟩, by omega⟩, ?_⟩
      · rw [Nat.add_one_mul] at hi2; omega
      · rw [← infSlice_add_mul_period hN (Nat.le_add_right N _) q v.length, Nat.add_right_comm,
          show N + q * p + (i - (N + q * p)) = i by omega]; exact heq
      · rintro ⟨j, ⟨hj, heq⟩, rfl⟩
        refine ⟨⟨Nat.le_add_right _ _, by rw [Nat.add_one_mul, ← Nat.add_assoc]; omega⟩, ?_⟩
        rwa [Nat.add_right_comm, infSlice_add_mul_period hN (Nat.le_add_right N _) q v.length]
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h), Nat.add_one_mul]

/-- Every eventually periodic one-sided infinite word admits an ordinary factor frequency for
every finite word `v`. -/
theorem exists_factorFrequency_of_isEventuallyPeriodicOneSided {A : Type*} {w : ℕ → A}
    (hw : IsEventuallyPeriodicOneSided w) (v : List A) : ∃ r : ℝ, HasFactorFrequency w v r := by
  classical
  rw [isEventuallyPeriodicOneSided_iff] at hw; obtain ⟨p, hp, N, hN⟩ := hw
  let c : ℕ := ((Finset.range p).filter fun j ↦ infSlice w (N + j) v.length = v).card
  refine ⟨(c : ℝ) / (p : ℝ), ?_⟩; rw [hasFactorFrequency_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_tend : Tendsto (fun n : ℕ ↦ (((n - N) / p : ℕ) : ℝ) / (n : ℝ)) atTop
      (nhds (1 / (p : ℝ))) := by
    have hlow : Tendsto (fun n : ℕ ↦ 1 / (p : ℝ) - ((N + p : ℕ) : ℝ) / (p : ℝ) * (1 / (n : ℝ)))
        atTop (nhds (1 / (p : ℝ))) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub
        (tendsto_one_div_atTop_nhds_zero_nat.const_mul (((N + p : ℕ) : ℝ) / (p : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((n - N : ℕ) : ℝ) < ((((n - N) / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ (n - N) hp)
      rw [Nat.cast_sub (by omega)] at h1
      have hcalc : (1 / (p : ℝ) - ((N + p : ℕ) : ℝ) / (p : ℝ) * (1 / (n : ℝ))) * (n : ℝ) =
          ((n : ℝ) - (N : ℝ) - (p : ℝ)) / (p : ℝ) := by
        field_simp [hp_pos.ne', hn_pos.ne']; push_cast; ring
      rw [le_div_iff₀ hn_pos, hcalc, div_le_iff₀ hp_pos]; linarith
    · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (((n - N) / p : ℕ) : ℝ) * (p : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.div_mul_le_self (n - N) p).trans (Nat.sub_le n N)
      rwa [div_le_div_iff₀ hn_pos hp_pos, one_mul]
  have hfreq_low : Tendsto (fun n : ℕ ↦ (((n - N) / p : ℕ) : ℝ) / (n : ℝ) * (c : ℝ)) atTop
      (nhds ((c : ℝ) / (p : ℝ))) := by
    simpa only [one_div, inv_mul_eq_div, mul_comm (c : ℝ)] using hq_tend.mul_const (c : ℝ)
  have hfreq_hi : Tendsto
      (fun n : ℕ ↦ (((n - N) / p : ℕ) : ℝ) / (n : ℝ) * (c : ℝ) + ((N + p : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds ((c : ℝ) / (p : ℝ))) := by
    have hzero : Tendsto (fun n : ℕ ↦ ((N + p : ℕ) : ℝ) * (1 / (n : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((N + p : ℕ) : ℝ)
    simpa only [add_zero, mul_one_div] using hfreq_low.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfreq_low hfreq_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := Nat.div_mul_le_self (n - N) p
    have hcard_le : ((n - N) / p) * c ≤ windowOccCount v w n := by
      rw [← card_filter_Ico_period w v hN ((n - N) / p), windowOccCount_def]
      exact Finset.card_le_card (Finset.filter_subset_filter _ fun i hi ↦ by
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
    rw [windowFrequency_def]
    calc (((n - N) / p : ℕ) : ℝ) / (n : ℝ) * (c : ℝ)
        = ((((n - N) / p) * c : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
      _ ≤ (windowOccCount v w n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hnr.le
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv1 := Nat.div_mul_le_self (n - N) p
    have hdiv2 := Nat.lt_mul_div_succ (n - N) hp; rw [mul_comm, Nat.add_one_mul] at hdiv2
    have hcard_le : windowOccCount v w n ≤ N + ((n - N) / p) * c + p := by
      rw [windowOccCount_def]
      have h1 : ((Finset.range N).filter fun i ↦ infSlice w i v.length = v).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 := card_filter_Ico_period w v hN ((n - N) / p)
      have h3 : ((Finset.Ico (N + ((n - N) / p) * p) n).filter
          fun i ↦ infSlice w i v.length = v).card ≤ p :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
      have hsub := Finset.card_le_card (Finset.filter_subset_filter
        (fun i ↦ infSlice w i v.length = v) (fun i hi ↦ by
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hi ⊢; omega :
            Finset.range n ⊆ Finset.range N ∪ Finset.Ico N (N + ((n - N) / p) * p) ∪
              Finset.Ico (N + ((n - N) / p) * p) n))
      simp only [Finset.filter_union] at hsub
      have hu := (Finset.card_union_le
        ((Finset.range N).filter (fun i ↦ infSlice w i v.length = v) ∪
          (Finset.Ico N (N + ((n - N) / p) * p)).filter (fun i ↦ infSlice w i v.length = v))
        ((Finset.Ico (N + ((n - N) / p) * p) n).filter
          (fun i ↦ infSlice w i v.length = v))).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      dsimp only [c] at h2 ⊢; omega
    rw [windowFrequency_def]
    calc (windowOccCount v w n : ℝ) / (n : ℝ)
        ≤ ((N + ((n - N) / p) * c + p : ℕ) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hnr.le
      _ = (((n - N) / p : ℕ) : ℝ) / (n : ℝ) * (c : ℝ) + ((N + p : ℕ) : ℝ) / (n : ℝ) := by
          push_cast; ring

end EventuallyPeriodic

/-! ### 2. Eventual Polynomial Calculus -/

section EventuallyPoly

/-- `IsEventuallyPoly d f` holds when the `d`-fold forward discrete difference of `f : ℕ → ℤ`
is eventually constant along `Filter.atTop`. -/
def IsEventuallyPoly : ℕ → (ℕ → ℤ) → Prop
  | 0, f => ∃ c : ℤ, ∀ᶠ k in atTop, f k = c
  | d + 1, f => IsEventuallyPoly d (fun k ↦ f (k + 1) - f k)

/-- Characterization of `IsEventuallyPoly 0` as eventual constancy. -/
@[simp, grind =]
theorem isEventuallyPoly_zero {f : ℕ → ℤ} :
    IsEventuallyPoly 0 f ↔ ∃ c : ℤ, ∀ᶠ k in atTop, f k = c := Iff.rfl

/-- Characterization of `IsEventuallyPoly (d + 1)` via the forward discrete difference. -/
@[simp, grind =]
theorem isEventuallyPoly_succ {d : ℕ} {f : ℕ → ℤ} :
    IsEventuallyPoly (d + 1) f ↔ IsEventuallyPoly d (fun k ↦ f (k + 1) - f k) := Iff.rfl

/-- `IsEventuallyPoly d` is invariant under eventual equality of sequences. -/
theorem isEventuallyPoly_congr {d : ℕ} {f g : ℕ → ℤ} (h : ∀ᶠ k in atTop, f k = g k) :
    IsEventuallyPoly d f → IsEventuallyPoly d g := by
  induction d generalizing f g with
  | zero => rintro ⟨c, hc⟩; exact ⟨c, (hc.and h).mono fun k ⟨h1, h2⟩ ↦ h2.symm.trans h1⟩
  | succ d ih =>
    exact ih (((tendsto_add_atTop_nat 1).eventually h).and h |>.mono fun k ⟨h1, h2⟩ ↦ by
      rw [h1, h2])

/-- Pointwise sums preserve `IsEventuallyPoly d`. -/
theorem isEventuallyPoly_add {d : ℕ} {f g : ℕ → ℤ} (hf : IsEventuallyPoly d f)
    (hg : IsEventuallyPoly d g) : IsEventuallyPoly d (fun k ↦ f k + g k) := by
  induction d generalizing f g with
  | zero =>
    obtain ⟨c₁, hc₁⟩ := hf; obtain ⟨c₂, hc₂⟩ := hg
    exact ⟨c₁ + c₂, (hc₁.and hc₂).mono fun k ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]⟩
  | succ d ih =>
    exact isEventuallyPoly_congr (f := fun k ↦ (f (k + 1) - f k) + (g (k + 1) - g k))
      (g := fun k ↦ (f (k + 1) + g (k + 1)) - (f k + g k))
      (Eventually.of_forall fun k ↦ by ring) (ih hf hg)

/-- Pointwise negation preserves `IsEventuallyPoly d`. -/
theorem isEventuallyPoly_neg {d : ℕ} {f : ℕ → ℤ} (hf : IsEventuallyPoly d f) :
    IsEventuallyPoly d (fun k ↦ -f k) := by
  induction d generalizing f with
  | zero => obtain ⟨c, hc⟩ := hf; exact ⟨-c, hc.mono fun k h ↦ by dsimp only; rw [h]⟩
  | succ d ih =>
    exact isEventuallyPoly_congr (f := fun k ↦ -(f (k + 1) - f k))
      (g := fun k ↦ -f (k + 1) - -f k) (Eventually.of_forall fun k ↦ by ring) (ih hf)

/-- Forward shifting by `1` preserves `IsEventuallyPoly d`. -/
theorem isEventuallyPoly_shift {d : ℕ} {f : ℕ → ℤ} (hf : IsEventuallyPoly d f) :
    IsEventuallyPoly d (fun k ↦ f (k + 1)) := by
  induction d generalizing f with
  | zero => obtain ⟨c, hc⟩ := hf; exact ⟨c, (tendsto_add_atTop_nat 1).eventually hc⟩
  | succ d ih => exact ih hf

/-- If `k ↦ f (k + 1)` satisfies `IsEventuallyPoly d`, then `f` satisfies `IsEventuallyPoly d`. -/
theorem isEventuallyPoly_of_shift {d : ℕ} {f : ℕ → ℤ}
    (hf : IsEventuallyPoly d (fun k ↦ f (k + 1))) : IsEventuallyPoly d f := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := hf; obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    exact ⟨c, eventually_atTop.mpr ⟨N + 1, fun k hk ↦ by
      rw [show k = (k - 1) + 1 by omega]; exact hN (k - 1) (by omega)⟩⟩
  | succ d ih => exact ih hf

/-- `IsEventuallyPoly` is monotone in the degree bound `d`. -/
theorem isEventuallyPoly_mono {d d' : ℕ} (hle : d ≤ d') {f : ℕ → ℤ}
    (hf : IsEventuallyPoly d f) : IsEventuallyPoly d' f := by
  induction d', hle using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih =>
    exact isEventuallyPoly_congr (f := fun k ↦ f (k + 1) + -f k)
      (g := fun k ↦ f (k + 1) - f k) (Eventually.of_forall fun k ↦ by ring)
      (isEventuallyPoly_add (isEventuallyPoly_shift ih) (isEventuallyPoly_neg ih))

/-- Constant sequences satisfy `IsEventuallyPoly d` for every degree `d`. -/
theorem isEventuallyPoly_const (d : ℕ) (c : ℤ) : IsEventuallyPoly d (fun _ ↦ c) :=
  isEventuallyPoly_mono (Nat.zero_le d) ⟨c, Eventually.of_forall fun _ ↦ rfl⟩

/-- Partial sums `k ↦ ∑ j ∈ Finset.range k, f j` raise the eventual-polynomial degree by `1`. -/
theorem isEventuallyPoly_sum_range {d : ℕ} {f : ℕ → ℤ} (hf : IsEventuallyPoly d f) :
    IsEventuallyPoly (d + 1) (fun k ↦ ∑ j ∈ Finset.range k, f j) :=
  isEventuallyPoly_congr (f := f)
    (g := fun k ↦ (∑ j ∈ Finset.range (k + 1), f j) - ∑ j ∈ Finset.range k, f j)
    (Eventually.of_forall fun k ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]) hf

private lemma isEventuallyPoly_eq_choose (d : ℕ) :
    ∀ {f : ℕ → ℤ}, IsEventuallyPoly d f →
      ∃ c : Fin (d + 1) → ℤ, ∀ᶠ k in atTop,
        f k = ∑ i : Fin (d + 1), c i * (Nat.choose k i.1 : ℤ) := by
  induction d with
  | zero =>
    intro f hf; obtain ⟨c₀, hc₀⟩ := hf; exact ⟨fun _ ↦ c₀, hc₀.mono fun k hk ↦ by simp [hk]⟩
  | succ d ih =>
    intro f hf; obtain ⟨c', hc'⟩ := ih hf; obtain ⟨N, hN⟩ := eventually_atTop.mp hc'
    let g : ℕ → ℤ := fun k ↦ ∑ i : Fin (d + 1), c' i * (Nat.choose k (i.1 + 1) : ℤ)
    have hdiff_g : ∀ k : ℕ, g (k + 1) - g k =
        ∑ i : Fin (d + 1), c' i * (Nat.choose k i.1 : ℤ) := fun k ↦ by
      simp only [g, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
    have hconst : ∀ k : ℕ, N ≤ k → f k - g k = f N - g N := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => simp
      | succ m ih_m =>
        have hsub := hN (N + m) (by omega); have hsub_g := hdiff_g (N + m)
        have h2 := ih_m (Nat.le_add_right N m)
        rw [show N + (m + 1) = N + m + 1 by omega]; linarith
    refine ⟨Fin.cases (f N - g N) c', eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Fin.cases_zero,
      Fin.val_succ, Fin.cases_succ]
    have hk_eq := hconst k hk; dsimp only [g] at hk_eq; linarith

private lemma tendsto_one_div_pow_nhds_zero {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α := ℝ) hm.ne').comp
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop))).congr
    fun _ ↦ by simp [one_div]

private lemma tendsto_div_pow_zero_of_lt {f : ℕ → ℝ} {a b : ℕ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ a) atTop (nhds L)) (hab : a < b) :
    Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ b) atTop (nhds 0) := by
  have hmul : Tendsto (fun k : ℕ ↦ (f k / (k : ℝ) ^ a) * (1 / (k : ℝ) ^ (b - a))) atTop
      (nhds (L * 0)) := hf.mul (tendsto_one_div_pow_nhds_zero (by omega))
  rw [mul_zero] at hmul
  refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (k : ℝ) ^ b = (k : ℝ) ^ a * (k : ℝ) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab.le]
  dsimp only; rw [hpow]; field_simp [hk_pos.ne']

private lemma tendsto_choose_div_pow (i : ℕ) :
    Tendsto (fun n : ℕ ↦ (Nat.choose n i : ℝ) / (n : ℝ) ^ i) atTop
      (nhds (1 / (i.factorial : ℝ))) := by
  have hprod : Tendsto (fun n : ℕ ↦
      ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ))) atTop (nhds 1) := by
    have heach : ∀ j ∈ Finset.range i,
        Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ)) atTop (nhds 1) := fun j _ ↦ by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) * (1 / (n : ℝ))) atTop
          (nhds (1 - (j : ℝ) * 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul (j : ℝ))
      rw [mul_zero, sub_zero] at h0; exact h0.congr fun n ↦ by rw [mul_one_div]
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range i) heach
  refine (hprod.div_const (i.factorial : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop (max i 1)] with n hn
  have hni : i ≤ n := (le_max_left i 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right i 1).trans hn)
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hdesc : (i.factorial : ℝ) * (Nat.choose n i : ℝ) =
      ∏ j ∈ Finset.range i, ((n : ℝ) - (j : ℝ)) := by
    have h1 : i.factorial * Nat.choose n i = ∏ j ∈ Finset.range i, (n - j) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have h2 : ((i.factorial * Nat.choose n i : ℕ) : ℝ) =
        ((∏ j ∈ Finset.range i, (n - j) : ℕ) : ℝ) := congrArg Nat.cast h1
    rw [Nat.cast_mul, Nat.cast_prod] at h2
    exact h2.trans (Finset.prod_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hni)])
  have hpow : (n : ℝ) ^ i = ∏ _ ∈ Finset.range i, (n : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  calc (∏ j ∈ Finset.range i, (1 - (j : ℝ) / (n : ℝ))) / (i.factorial : ℝ)
      = (∏ j ∈ Finset.range i, (((n : ℝ) - (j : ℝ)) / (n : ℝ))) / (i.factorial : ℝ) := by
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hn_pos.ne']
    _ = ((∏ j ∈ Finset.range i, ((n : ℝ) - (j : ℝ))) / (n : ℝ) ^ i) / (i.factorial : ℝ) := by
        rw [Finset.prod_div_distrib, hpow]
    _ = (Nat.choose n i : ℝ) / (n : ℝ) ^ i := by rw [← hdesc]; field_simp [hfac_pos.ne']

private lemma isEventuallyPoly_dichotomy {d : ℕ} {f : ℕ → ℤ} (hf : IsEventuallyPoly d f) :
    (∀ᶠ k in atTop, f k = 0) ∨
      ∃ e ≤ d, ∃ a : ℝ, a ≠ 0 ∧
        Tendsto (fun k : ℕ ↦ (f k : ℝ) / (k : ℝ) ^ e) atTop (nhds a) := by
  obtain ⟨c, hc⟩ := isEventuallyPoly_eq_choose d hf
  by_cases hzero : ∀ i : Fin (d + 1), c i = 0
  · exact Or.inl (hc.mono fun k hk ↦ by simp [hk, hzero])
  · push Not at hzero
    let S : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hzero; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.max' hS; let e : ℕ := i₀.1
    have hc_i₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hmax : ∀ i : Fin (d + 1), c i ≠ 0 → i.1 ≤ e := fun i hi ↦
      Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    refine Or.inr ⟨e, Nat.lt_succ_iff.mp i₀.2, (c i₀ : ℝ) / (e.factorial : ℝ),
      div_ne_zero (Int.cast_ne_zero.mpr hc_i₀) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)), ?_⟩
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i : Fin (d + 1),
        (c i : ℝ) * ((Nat.choose k i.1 : ℝ) / (k : ℝ) ^ e)) atTop
        (nhds ((c i₀ : ℝ) / (e.factorial : ℝ))) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
          Tendsto (fun k : ℕ ↦ (c i : ℝ) * ((Nat.choose k i.1 : ℝ) / (k : ℝ) ^ e)) atTop
            (nhds (if i = i₀ then (c i₀ : ℝ) / (e.factorial : ℝ) else 0)) := fun i _ ↦ by
        by_cases hie : i = i₀
        · simp only [hie, ↓reduceIte]
          simpa only [mul_one_div] using (tendsto_choose_div_pow e).const_mul (c i₀ : ℝ)
        · by_cases hci : c i = 0
          · simp [hci, hie]
          · simpa only [mul_zero, hie, ↓reduceIte] using
              (tendsto_div_pow_zero_of_lt (tendsto_choose_div_pow i.1)
                (lt_of_le_of_ne (hmax i hci) (fun h ↦ hie (Fin.ext h)))).const_mul (c i : ℝ)
      simpa using tendsto_finsetSum Finset.univ hterm
    refine hsum_lim.congr' (hc.mono fun k hk ↦ ?_)
    dsimp only; rw [hk]; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Ratios `(g k : ℝ) / (f k : ℝ)` of eventually polynomial sequences satisfying `0 ≤ g k ≤ C * f k`
and `0 < f k` eventually converge to a finite real limit. -/
theorem tendsto_div_of_isEventuallyPoly {d : ℕ} {f g : ℕ → ℤ} (hf : IsEventuallyPoly d f)
    (hg : IsEventuallyPoly d g) (hpos : ∀ᶠ k in atTop, 0 ≤ g k ∧ 0 < f k)
    (hbound : ∃ C : ℤ, ∀ᶠ k in atTop, g k ≤ C * f k) :
    ∃ r : ℝ, Tendsto (fun k : ℕ ↦ (g k : ℝ) / (f k : ℝ)) atTop (nhds r) := by
  rcases isEventuallyPoly_dichotomy hf with hf0 | ⟨ef, _, af, haf_ne, hft⟩
  · exfalso; obtain ⟨_, hk0, _, hfk⟩ := (hf0.and hpos).exists; omega
  have haf_pos : 0 < af := lt_of_le_of_ne (ge_of_tendsto hft (hpos.mono fun k hk ↦
    div_nonneg (by exact_mod_cast hk.2.le) (pow_nonneg (Nat.cast_nonneg k) _))) haf_ne.symm
  rcases isEventuallyPoly_dichotomy hg with hg0 | ⟨eg, _, ag, hag_ne, hgt⟩
  · exact ⟨0, tendsto_const_nhds.congr' (hg0.mono fun k hk ↦ by simp [hk])⟩
  have hag_pos : 0 < ag := lt_of_le_of_ne (ge_of_tendsto hgt (hpos.mono fun k hk ↦
    div_nonneg (by exact_mod_cast hk.1) (pow_nonneg (Nat.cast_nonneg k) _))) hag_ne.symm
  obtain ⟨C, hC⟩ := hbound
  have heg_le : eg ≤ ef := by
    by_contra hlt; push Not at hlt
    have h0 := (tendsto_div_pow_zero_of_lt hft hlt).const_mul (C : ℝ); rw [mul_zero] at h0
    have hle : ∀ᶠ k in atTop,
        (g k : ℝ) / (k : ℝ) ^ eg ≤ (C : ℝ) * ((f k : ℝ) / (k : ℝ) ^ eg) := by
      filter_upwards [hC] with k hgk; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hgk) (pow_nonneg (Nat.cast_nonneg k) _)
    linarith [le_of_tendsto_of_tendsto hgt h0 hle]
  rcases eq_or_lt_of_le heg_le with rfl | heg_lt
  · refine ⟨ag / af, (hgt.div hft haf_pos.ne').congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [Pi.div_apply]; field_simp [hk_pos.ne']
  · refine ⟨0, ?_⟩
    have h0 := (tendsto_div_pow_zero_of_lt hgt heg_lt).div hft haf_pos.ne'; rw [zero_div] at h0
    refine h0.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [Pi.div_apply]; field_simp [hk_pos.ne']

/-- If `f : ℕ → ℤ` is nonnegative, eventually polynomial, and tends to `+∞`, then both
`(f k : ℝ) / (∑ j < k, f j : ℝ)` and `(k : ℝ) / (∑ j < k, f j : ℝ)` converge to `0`. -/
theorem tendsto_self_div_sum_of_isEventuallyPoly {d : ℕ} {f : ℕ → ℤ}
    (hf : IsEventuallyPoly d f) (hnn : ∀ k : ℕ, 0 ≤ f k) (htop : Tendsto f atTop atTop) :
    Tendsto (fun k : ℕ ↦ (f k : ℝ) / ((∑ j ∈ Finset.range k, f j : ℤ) : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) / ((∑ j ∈ Finset.range k, f j : ℤ) : ℝ)) atTop (nhds 0) := by
  let S : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range k, f j
  have hS_poly : IsEventuallyPoly (d + 1) S := isEventuallyPoly_sum_range hf
  have hS_top : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop] at htop ⊢; intro B; obtain ⟨N, hN⟩ := htop B
    exact ⟨N + 1, fun k hk ↦ (hN N le_rfl).trans (Finset.single_le_sum (fun j _ ↦ hnn j)
      (Finset.mem_range.mpr (by omega)))⟩
  rcases isEventuallyPoly_dichotomy hf with hf0 | ⟨ef, _, af, haf_ne, hft⟩
  · exfalso; obtain ⟨_, h1, h2⟩ := (hf0.and (htop.eventually (eventually_ge_atTop 1))).exists; omega
  have hef_pos : 1 ≤ ef := by
    by_contra h0; have he0 : ef = 0 := by omega
    have hlim : Tendsto (fun k : ℕ ↦ (f k : ℝ)) atTop (nhds af) := by simpa [he0] using hft
    have htop_r : Tendsto (fun k : ℕ ↦ (f k : ℝ)) atTop atTop :=
      (tendsto_intCast_atTop_atTop : Tendsto (Int.cast : ℤ → ℝ) atTop atTop).comp htop
    obtain ⟨_, hk1, hk2⟩ := ((hlim.eventually (Iio_mem_nhds (lt_add_one af))).and
      (htop_r.eventually (eventually_ge_atTop (af + 1)))).exists
    linarith
  rcases isEventuallyPoly_dichotomy hS_poly with hS0 | ⟨eS, _, aS, haS_ne, hSt⟩
  · exfalso
    obtain ⟨_, h1, h2⟩ := (hS0.and (hS_top.eventually (eventually_ge_atTop 1))).exists; omega
  have haS_pos : 0 < aS := lt_of_le_of_ne (ge_of_tendsto hSt (Eventually.of_forall fun k ↦
    div_nonneg (by exact_mod_cast Finset.sum_nonneg fun j _ ↦ hnn j)
      (pow_nonneg (Nat.cast_nonneg k) _))) haS_ne.symm
  have hS_shift : Tendsto (fun k : ℕ ↦ (S (k + 1) : ℝ) / (k : ℝ) ^ eS) atTop (nhds aS) := by
    have hratio : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ eS) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 1) := by
        refine h1.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        push_cast; field_simp [hk_pos.ne']
      simpa only [one_pow] using h2.pow eS
    have hmul := (hSt.comp (tendsto_add_atTop_nat 1)).mul hratio; rw [mul_one] at hmul
    refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    dsimp only [Function.comp_def]; rw [div_pow]; field_simp [hk_pos.ne', hk1_pos.ne']
  have hf_eS : Tendsto (fun k : ℕ ↦ (f k : ℝ) / (k : ℝ) ^ eS) atTop (nhds 0) := by
    have hdiff := hS_shift.sub hSt; rw [sub_self] at hdiff
    refine hdiff.congr fun k ↦ ?_
    have hSk : (S (k + 1) : ℝ) - (S k : ℝ) = (f k : ℝ) := by
      exact_mod_cast (show S (k + 1) - S k = f k by
        dsimp only [S]; rw [Finset.sum_range_succ, add_sub_cancel_left])
    rw [← sub_div, hSk]
  have hef_lt : ef < eS := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact haf_ne (tendsto_nhds_unique hft hf_eS)
    · exact haf_ne (tendsto_nhds_unique hft (tendsto_div_pow_zero_of_lt hf_eS hlt))
  refine ⟨?_, ?_⟩
  · have hlim := (tendsto_div_pow_zero_of_lt hft hef_lt).div hSt haS_pos.ne'; rw [zero_div] at hlim
    refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [Pi.div_apply, S]; field_simp [hk_pos.ne']
  · have hlim := (tendsto_one_div_pow_nhds_zero (by omega : 0 < eS - 1)).div hSt haS_pos.ne'
    rw [zero_div] at hlim
    refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hpow : (k : ℝ) ^ eS = (k : ℝ) * (k : ℝ) ^ (eS - 1) := by
      rw [show (k : ℝ) ^ eS = (k : ℝ) ^ (1 + (eS - 1)) by congr 1; omega, pow_add, pow_one]
    dsimp only [Pi.div_apply, S]; rw [hpow]; field_simp [hk_pos.ne']

end EventuallyPoly

end Papers.arxiv_2405_18696
