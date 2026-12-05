module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_09584.OscillatoryIntegrals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Monotone Oscillatory Cancellation Bounds

Alternating-series cancellation bounds for integrals of monotone or antitone functions against
`Real.sin (k * x)`, `Real.cos (k * x)`, and `oscKernel k x`, supporting
`Papers/arxiv-2403.09584/OscillatoryZeroBounds.lean` and the 2D/3D Fourier slice estimates of
Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».abs_intervalIntegral_mul_sin_le_of_monotone`:
  $|\int_a^b g(x) \sin(kx)\,dx| \le 2 \pi M / |k|$ for monotone/antitone $g$ with $|g| \le M$.
* `Papers.«arxiv-2403.09584».abs_intervalIntegral_mul_cos_le_of_monotone`:
  $|\int_a^b g(x) \cos(kx)\,dx| \le 2 \pi M / |k|$ for monotone/antitone $g$ with $|g| \le M$.
* `Papers.«arxiv-2403.09584».norm_intervalIntegral_oscKernel_le_of_monotone`:
  $\|\int_a^b g(x) e^{-ikx}\,dx\| \le 4 \pi M / |k|$ for monotone/antitone $g$ with $|g| \le M$.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2403_09584

private lemma abs_sum_alternating_monotone {m : ℕ} {a : ℕ → ℝ} {B : ℝ}
    (h0 : ∀ i ≤ m, 0 ≤ a i)
    (hmono : ∀ i, i + 1 < m → a i ≤ a (i + 1))
    (hbnd : ∀ i ≤ m, a i ≤ B) :
    |∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i| ≤ B := by
  have hprefix : ∀ k ≤ m, 1 ≤ k →
      0 ≤ (-1 : ℝ) ^ (k - 1) * ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * a i ∧
      (-1 : ℝ) ^ (k - 1) * ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * a i ≤ a (k - 1) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hkm _
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp [h0 0 (by omega)]
      · obtain ⟨ih_lo, ih_hi⟩ := ih (by omega) hkpos
        have hstep : (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i =
            a k - (-1 : ℝ) ^ (k - 1) * ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * a i := by
          rw [Finset.sum_range_succ, mul_add]
          have h1 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * a k) = a k := by
            rw [← mul_assoc, ← pow_add, ← two_mul]; simp
          have h2 : (-1 : ℝ) ^ k * ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * a i =
              -((-1 : ℝ) ^ (k - 1) * ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * a i) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            simp [pow_succ]
          rw [h1, h2]; ring
        simp only [Nat.add_sub_cancel]
        rw [hstep]
        have hmonk : a (k - 1) ≤ a k := by
          have h1 : (k - 1) + 1 = k := by omega
          simpa [h1] using hmono (k - 1) (by omega)
        exact ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
  · simp [abs_of_nonneg (h0 0 le_rfl), hbnd 0 le_rfl]
  · obtain ⟨hlo, hhi⟩ := hprefix m le_rfl hmpos
    have hstep : (-1 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i =
        a m - (-1 : ℝ) ^ (m - 1) * ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a i := by
      rw [Finset.sum_range_succ, mul_add]
      have h1 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a m) = a m := by
        rw [← mul_assoc, ← pow_add, ← two_mul]; simp
      have h2 : (-1 : ℝ) ^ m * ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a i =
          -((-1 : ℝ) ^ (m - 1) * ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a i) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp [pow_succ]
      rw [h1, h2]; ring
    have ham0 : 0 ≤ a m := h0 m le_rfl
    have hamB : a m ≤ B := hbnd m le_rfl
    have ham1B : a (m - 1) ≤ B := hbnd (m - 1) (by omega)
    have habs : |(-1 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i| ≤ B := by
      rw [hstep, abs_le]; exact ⟨by linarith, by linarith⟩
    simpa [abs_mul] using habs

private lemma abs_sum_alternating_antitone {m : ℕ} {a : ℕ → ℝ} {B : ℝ}
    (h0 : ∀ i ≤ m, 0 ≤ a i)
    (hant : ∀ i, 1 ≤ i → i + 1 ≤ m → a (i + 1) ≤ a i)
    (hbnd : ∀ i ≤ m, a i ≤ B) :
    |∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i| ≤ B := by
  let b : ℕ → ℝ := fun i ↦ a (m - i)
  have hbmono : ∀ i, i + 1 < m → b i ≤ b (i + 1) := by
    intro i hi; dsimp [b]
    have h3 : (m - (i + 1)) + 1 = m - i := by omega
    simpa [h3] using hant (m - (i + 1)) (by omega) (by omega)
  have hbase := abs_sum_alternating_monotone
    (fun i hi ↦ h0 (m - i) (by omega)) hbmono (fun i hi ↦ hbnd (m - i) (by omega))
  have hrefl : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * b i =
      (-1 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * a i := by
    rw [← Finset.sum_range_reflect (fun i ↦ (-1 : ℝ) ^ i * b i) (m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : m + 1 - 1 - i = m - i := by omega
    have hsub2 : m - (m - i) = i := by omega
    rw [hsub]; dsimp [b]; rw [hsub2, ← mul_assoc]
    congr 1
    have hm : m = (m - i) + i := by omega
    conv_rhs => rw [hm, pow_add, mul_assoc, ← pow_add, ← two_mul]
    simp
  rw [hrefl, abs_mul] at hbase
  simpa using hbase

private lemma sin_mul_grid_add {k : ℝ} (hk : k ≠ 0) (m : ℤ) (t : ℝ) :
    Real.sin (k * ((m : ℝ) * (Real.pi / |k|) + t)) =
      (-1 : ℝ) ^ m * (if 0 < k then 1 else -1) * Real.sin (|k| * t) := by
  by_cases hpos : 0 < k
  · have habs : |k| = k := abs_of_pos hpos
    have harg : k * ((m : ℝ) * (Real.pi / |k|) + t) = k * t + (m : ℝ) * Real.pi := by
      rw [habs]; field_simp [hk]; ring
    rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, harg, habs, mul_one,
      Real.sin_add_int_mul_pi, mul_comm]
  · have hneg : k < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hk
    have habs : |k| = -k := abs_of_neg hneg
    have harg : k * ((m : ℝ) * (Real.pi / |k|) + t) =
        -(|k| * t) + ((-m : ℤ) : ℝ) * Real.pi := by
      rw [habs, Int.cast_neg]; field_simp [hk]; ring
    rw [ite_eq_right_iff.mpr fun h ↦ (hpos h).elim, harg, Real.sin_add_int_mul_pi, Real.sin_neg,
      zpow_neg]
    have hinv : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by
      rcases Int.even_or_odd m with he | ho
      · rw [he.neg_one_zpow, inv_one]
      · rw [ho.neg_one_zpow, inv_neg, inv_one]
    rw [hinv]; ring

private lemma intervalIntegrable_of_monotone_on_Icc {h : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hmono : MonotoneOn h (Icc u v) ∨ AntitoneOn h (Icc u v)) :
    IntervalIntegrable h volume u v := by
  have hu : MonotoneOn h (uIcc u v) ∨ AntitoneOn h (uIcc u v) := by rwa [uIcc_of_le huv]
  rcases hu with hm | ha
  · exact hm.intervalIntegrable
  · exact ha.intervalIntegrable

private lemma abs_intervalIntegral_mul_sin_le_of_nonneg_monotone {h : ℝ → ℝ} {u v k M : ℝ}
    (hk : k ≠ 0) (huv : u ≤ v) (hM : 0 ≤ M)
    (hnonneg : ∀ x ∈ Icc u v, 0 ≤ h x)
    (hbnd : ∀ x ∈ Icc u v, h x ≤ M)
    (hmono : MonotoneOn h (Icc u v) ∨ AntitoneOn h (Icc u v)) :
    |∫ x in u..v, h x * Real.sin (k * x)| ≤ Real.pi * M / |k| := by
  have habs_pos : 0 < |k| := abs_pos.mpr hk
  set T : ℝ := Real.pi / |k|
  have hT_pos : 0 < T := div_pos Real.pi_pos habs_pos
  let z : ℤ → ℝ := fun m ↦ (m : ℝ) * T
  let m₀ : ℤ := Int.floor (u / T)
  let m₁ : ℤ := Int.floor (v / T)
  have hm₀_le : z m₀ ≤ u := (le_div_iff₀ hT_pos).mp (Int.floor_le (u / T))
  have hu_lt : u < z (m₀ + 1) := by
    simpa [z, Int.cast_add, Int.cast_one] using
      (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (u / T))
  have hm₁_le : z m₁ ≤ v := (le_div_iff₀ hT_pos).mp (Int.floor_le (v / T))
  have hv_lt : v < z (m₁ + 1) := by
    simpa [z, Int.cast_add, Int.cast_one] using
      (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (v / T))
  have hm₀₁ : m₀ ≤ m₁ := Int.floor_mono (div_le_div_of_nonneg_right huv hT_pos.le)
  let N : ℕ := (m₁ - m₀).toNat
  have hN : m₀ + (N : ℤ) = m₁ := by
    simp [N, Int.toNat_of_nonneg (sub_nonneg.mpr hm₀₁)]
  let p : ℕ → ℝ := fun i ↦ max u (min v (z (m₀ + (i : ℤ))))
  have hp0 : p 0 = u := by
    dsimp [p]; simp [min_eq_right (hm₀_le.trans huv), max_eq_left hm₀_le]
  have hpN1 : p (N + 1) = v := by
    have h1 : m₀ + ((N + 1 : ℕ) : ℤ) = m₁ + 1 := by push_cast; omega
    simp only [p, h1, min_eq_left hv_lt.le, max_eq_right huv]
  have hp_mono : ∀ i ≤ N, p i ≤ p (i + 1) := fun i _ ↦
    max_le_max_left u (min_le_min_left v
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hT_pos.le))
  have hp_mem : ∀ i ≤ N + 1, p i ∈ Icc u v := fun i _ ↦
    ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hp_mid : ∀ i, 1 ≤ i → i ≤ N → p i = z (m₀ + (i : ℤ)) := by
    intro i hi1 hiN; dsimp [p]
    have hu_le : u ≤ z (m₀ + (i : ℤ)) := hu_lt.le.trans
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hT_pos.le)
    have hle_v : z (m₀ + (i : ℤ)) ≤ v :=
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hT_pos.le).trans hm₁_le
    rw [min_eq_right hle_v, max_eq_right hu_le]
  let α : ℕ → ℝ := fun i ↦ p i - z (m₀ + (i : ℤ))
  let β : ℕ → ℝ := fun i ↦ p (i + 1) - z (m₀ + (i : ℤ))
  have hα_nonneg : ∀ i ≤ N, 0 ≤ α i := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · dsimp [α]; rw [hp0]; simp [hm₀_le]
    · dsimp [α]; rw [hp_mid i hipos hi]; linarith
  have hαβ : ∀ i ≤ N, α i ≤ β i := fun i hi ↦ sub_le_sub_right (hp_mono i hi) _
  have hβ_le_T : ∀ i ≤ N, β i ≤ T := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · dsimp [β]; rw [hp_mid (i + 1) (by omega) (by omega)]; dsimp [z]; push_cast; linarith
    · dsimp [β]; rw [hpN1]
      have hzN : z (m₀ + (N : ℤ)) + T = z (m₁ + 1) := by rw [hN]; dsimp [z]; push_cast; ring
      linarith
  have hα_mid : ∀ i, 1 ≤ i → i ≤ N → α i = 0 := fun i hi1 hiN ↦ by
    dsimp [α]; rw [hp_mid i hi1 hiN, sub_self]
  have hβ_mid : ∀ i, i < N → β i = T := fun i hlt ↦ by
    dsimp [β]; rw [hp_mid (i + 1) (by omega) (by omega)]; dsimp [z]; push_cast; ring
  have hsin_nonneg : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ Real.sin (|k| * t) := by
    intro t ht0 htT
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg habs_pos.le ht0) ?_
    calc
      |k| * t ≤ |k| * T := mul_le_mul_of_nonneg_left htT habs_pos.le
      _ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt habs_pos)
  have hmem_shift : ∀ i ≤ N, ∀ t ∈ Icc (α i) (β i), z (m₀ + (i : ℤ)) + t ∈ Icc u v := by
    intro i hi t ht
    have hp1 := hp_mem i (by omega)
    have hp2 := hp_mem (i + 1) (by omega)
    have h1 : p i ≤ z (m₀ + (i : ℤ)) + t := by dsimp [α] at ht; linarith [ht.1]
    have h2 : z (m₀ + (i : ℤ)) + t ≤ p (i + 1) := by dsimp [β] at ht; linarith [ht.2]
    exact ⟨hp1.1.trans h1, h2.trans hp2.2⟩
  have hsin_cont : Continuous (fun t : ℝ ↦ Real.sin (|k| * t)) := by fun_prop
  have hint_shift : ∀ i ≤ N,
      IntervalIntegrable (fun t ↦ h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t))
        volume (α i) (β i) := by
    intro i hi
    have hsub : Icc (p i) (p (i + 1)) ⊆ Icc u v :=
      Icc_subset_Icc (hp_mem i (by omega)).1 (hp_mem (i + 1) (by omega)).2
    have hmono_sub : MonotoneOn h (Icc (p i) (p (i + 1))) ∨
        AntitoneOn h (Icc (p i) (p (i + 1))) :=
      hmono.imp (fun hm ↦ hm.mono hsub) (fun ha' ↦ ha'.mono hsub)
    exact ((intervalIntegrable_of_monotone_on_Icc (hp_mono i hi) hmono_sub).comp_add_left
      (z (m₀ + (i : ℤ)))).mul_continuousOn hsin_cont.continuousOn
  let s : ℝ := if 0 < k then 1 else -1
  let a : ℕ → ℝ := fun i ↦
    ∫ t in α i..β i, h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t)
  have hint_piece : ∀ i ≤ N,
      ∫ x in p i..p (i + 1), h x * Real.sin (k * x) =
        (-1 : ℝ) ^ (m₀ + (i : ℤ)) * s * a i := by
    intro i _
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t ↦ h t * Real.sin (k * t)) (z (m₀ + (i : ℤ))) (a := α i) (b := β i)
    have hpa : z (m₀ + (i : ℤ)) + α i = p i := by dsimp [α]; ring
    have hpb : z (m₀ + (i : ℤ)) + β i = p (i + 1) := by dsimp [β]; ring
    rw [hpa, hpb] at hshift
    rw [← hshift]
    have hcongr : ∀ t ∈ uIcc (α i) (β i),
        h (z (m₀ + (i : ℤ)) + t) * Real.sin (k * (z (m₀ + (i : ℤ)) + t)) =
        ((-1 : ℝ) ^ (m₀ + (i : ℤ)) * s) *
          (h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t)) := by
      intro t _
      rw [sin_mul_grid_add hk (m₀ + (i : ℤ)) t]
      dsimp [s]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have ha0 : ∀ i ≤ N, 0 ≤ a i := fun i hi ↦
    intervalIntegral.integral_nonneg (hαβ i hi) fun t ht ↦
      mul_nonneg (hnonneg _ (hmem_shift i hi t ht))
        (hsin_nonneg t ((hα_nonneg i hi).trans ht.1) (ht.2.trans (hβ_le_T i hi)))
  have habnd : ∀ i ≤ N, a i ≤ M * T := by
    intro i hi
    have hle : a i ≤ ∫ _ in α i..β i, M := by
      refine intervalIntegral.integral_mono_on (hαβ i hi) (hint_shift i hi)
        intervalIntegrable_const fun t ht ↦ ?_
      calc
        h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t) ≤
            h (z (m₀ + (i : ℤ)) + t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hnonneg _ (hmem_shift i hi t ht))
        _ ≤ M := by rw [mul_one]; exact hbnd _ (hmem_shift i hi t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hα_nonneg i hi, hβ_le_T i hi]) hM)
  have hsum_eq : ∫ x in u..v, h x * Real.sin (k * x) =
      (-1 : ℝ) ^ m₀ * s * ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * a i := by
    have hadj : ∑ i ∈ Finset.range (N + 1), ∫ x in p i..p (i + 1), h x * Real.sin (k * x) =
        ∫ x in u..v, h x * Real.sin (k * x) := by
      rw [← hp0, ← hpN1]
      refine intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦ ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.mp hi
      have hsub : Icc (p i) (p (i + 1)) ⊆ Icc u v :=
        Icc_subset_Icc (hp_mem i (by omega)).1 (hp_mem (i + 1) (by omega)).2
      have hmono_sub : MonotoneOn h (Icc (p i) (p (i + 1))) ∨
          AntitoneOn h (Icc (p i) (p (i + 1))) :=
        hmono.imp (fun hm ↦ hm.mono hsub) (fun ha' ↦ ha'.mono hsub)
      exact (intervalIntegrable_of_monotone_on_Icc (hp_mono i hiN) hmono_sub).mul_continuousOn
        (Continuous.continuousOn (by fun_prop))
    rw [← hadj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hint_piece i hiN, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]; ring
  have hMT_eq : M * T = Real.pi * M / |k| := by dsimp [T]; ring
  have hsum_bnd : |∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * a i| ≤ M * T := by
    rcases hmono with hmon | hant_fn
    · refine abs_sum_alternating_monotone ha0 ?_ habnd
      intro i hi
      have hβi : β i = T := hβ_mid i (by omega)
      have hαi1 : α (i + 1) = 0 := hα_mid (i + 1) (by omega) (by omega)
      have hβi1 : β (i + 1) = T := hβ_mid (i + 1) (by omega)
      dsimp [a]; rw [hβi, hαi1, hβi1]
      have hint_i1 := hint_shift (i + 1) (by omega)
      rw [hαi1, hβi1] at hint_i1
      have hle_αi_T : α i ≤ T := (hαβ i (by omega)).trans hβi.le
      have hsub_0_α : uIcc 0 (α i) ⊆ uIcc 0 T := by
        rw [uIcc_of_le (hα_nonneg i (by omega)), uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc_right hle_αi_T
      have hsub_α_T : uIcc (α i) T ⊆ uIcc 0 T := by
        rw [uIcc_of_le hle_αi_T, uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc_left (hα_nonneg i (by omega))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_i1.mono_set hsub_0_α) (hint_i1.mono_set hsub_α_T)
      have hfirst_nonneg : 0 ≤ ∫ t in (0 : ℝ)..α i,
          h (z (m₀ + ((i + 1 : ℕ) : ℤ)) + t) * Real.sin (|k| * t) := by
        refine intervalIntegral.integral_nonneg (hα_nonneg i (by omega)) fun t ht ↦ ?_
        have hxmem := hmem_shift (i + 1) (by omega) t
          ⟨by rw [hαi1]; exact ht.1, by rw [hβi1]; exact ht.2.trans hle_αi_T⟩
        exact mul_nonneg (hnonneg _ hxmem) (hsin_nonneg t ht.1 (ht.2.trans hle_αi_T))
      have hsecond_le :
          ∫ t in α i..T, h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t) ≤
          ∫ t in α i..T, h (z (m₀ + ((i + 1 : ℕ) : ℤ)) + t) * Real.sin (|k| * t) := by
        have hint_i := hint_shift i (by omega)
        rw [hβi] at hint_i
        refine intervalIntegral.integral_mono_on hle_αi_T hint_i
          (hint_i1.mono_set hsub_α_T) fun t ht ↦ ?_
        have hx1 := hmem_shift i (by omega) t ⟨ht.1, by rw [hβi]; exact ht.2⟩
        have hx2 := hmem_shift (i + 1) (by omega) t
          ⟨by rw [hαi1]; exact (hα_nonneg i (by omega)).trans ht.1, by rw [hβi1]; exact ht.2⟩
        have hle_x : z (m₀ + (i : ℤ)) + t ≤ z (m₀ + ((i + 1 : ℕ) : ℤ)) + t := by
          dsimp [z]; push_cast; linarith
        exact mul_le_mul_of_nonneg_right (hmon hx1 hx2 hle_x)
          (hsin_nonneg t ((hα_nonneg i (by omega)).trans ht.1) ht.2)
      have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
      simp only [hcast] at hsplit hfirst_nonneg hsecond_le
      linarith
    · refine abs_sum_alternating_antitone ha0 ?_ habnd
      intro i hi1 hiN
      have hαi : α i = 0 := hα_mid i hi1 (by omega)
      have hβi : β i = T := hβ_mid i (by omega)
      have hαi1 : α (i + 1) = 0 := hα_mid (i + 1) (by omega) hiN
      dsimp [a]; rw [hαi, hβi, hαi1]
      have hβi1_0 : 0 ≤ β (i + 1) := by rw [← hαi1]; exact hαβ (i + 1) hiN
      have hβi1_T : β (i + 1) ≤ T := hβ_le_T (i + 1) hiN
      have hint_i := hint_shift i (by omega)
      rw [hαi, hβi] at hint_i
      have hint_i1_part := hint_shift (i + 1) hiN
      rw [hαi1] at hint_i1_part
      have hsub_0_β : uIcc 0 (β (i + 1)) ⊆ uIcc 0 T := by
        rw [uIcc_of_le hβi1_0, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc_right hβi1_T
      have hsub_β_T : uIcc (β (i + 1)) T ⊆ uIcc 0 T := by
        rw [uIcc_of_le hβi1_T, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc_left hβi1_0
      have hle1 :
          ∫ t in (0 : ℝ)..β (i + 1), h (z (m₀ + ((i + 1 : ℕ) : ℤ)) + t) * Real.sin (|k| * t) ≤
          ∫ t in (0 : ℝ)..β (i + 1), h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t) := by
        refine intervalIntegral.integral_mono_on hβi1_0
          hint_i1_part (hint_i.mono_set hsub_0_β) fun t ht ↦ ?_
        have hx1 := hmem_shift i (by omega) t
          ⟨by rw [hαi]; exact ht.1, by rw [hβi]; exact ht.2.trans hβi1_T⟩
        have hx2 := hmem_shift (i + 1) hiN t ⟨by rw [hαi1]; exact ht.1, ht.2⟩
        have hle_x : z (m₀ + (i : ℤ)) + t ≤ z (m₀ + ((i + 1 : ℕ) : ℤ)) + t := by
          dsimp [z]; push_cast; linarith
        exact mul_le_mul_of_nonneg_right (hant_fn hx1 hx2 hle_x)
          (hsin_nonneg t ht.1 (ht.2.trans hβi1_T))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_i.mono_set hsub_0_β) (hint_i.mono_set hsub_β_T)
      have hrem_nonneg : 0 ≤ ∫ t in β (i + 1)..T,
          h (z (m₀ + (i : ℤ)) + t) * Real.sin (|k| * t) := by
        refine intervalIntegral.integral_nonneg hβi1_T fun t ht ↦ ?_
        have hxmem := hmem_shift i (by omega) t
          ⟨by rw [hαi]; exact hβi1_0.trans ht.1, by rw [hβi]; exact ht.2⟩
        exact mul_nonneg (hnonneg _ hxmem) (hsin_nonneg t (hβi1_0.trans ht.1) ht.2)
      have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
      simp only [hcast] at hle1
      linarith
  rw [hsum_eq, abs_mul, abs_mul]
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hm0_abs : |(-1 : ℝ) ^ m₀| = 1 := by
    rcases Int.even_or_odd m₀ with he | ho
    · rw [he.neg_one_zpow, abs_one]
    · rw [ho.neg_one_zpow, abs_neg, abs_one]
  rw [hm0_abs, hs_abs, one_mul, one_mul, ← hMT_eq]
  exact hsum_bnd

private lemma abs_intervalIntegral_mul_sin_le_of_monotone_aux {g : ℝ → ℝ} {a b k M : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hmon : MonotoneOn g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, g x * Real.sin (k * x)| ≤ 2 * Real.pi * M / |k| := by
  let gPos : ℝ → ℝ := fun x ↦ max (g x) 0
  let gNeg : ℝ → ℝ := fun x ↦ max (-g x) 0
  have hpos_mon : MonotoneOn gPos (Icc a b) :=
    fun x hx y hy hxy ↦ max_le_max (hmon hx hy hxy) le_rfl
  have hneg_ant : AntitoneOn gNeg (Icc a b) :=
    fun x hx y hy hxy ↦ max_le_max (neg_le_neg (hmon hx hy hxy)) le_rfl
  have hpos_bnd : ∀ x ∈ Icc a b, gPos x ≤ M :=
    fun x hx ↦ max_le ((le_abs_self (g x)).trans (hbnd x hx)) hM
  have hneg_bnd : ∀ x ∈ Icc a b, gNeg x ≤ M :=
    fun x hx ↦ max_le ((neg_le_abs (g x)).trans (hbnd x hx)) hM
  have hsin_cont : ContinuousOn (fun x : ℝ ↦ Real.sin (k * x)) (uIcc a b) :=
    (Continuous.continuousOn (by fun_prop))
  have hpos_int : IntervalIntegrable (fun x ↦ gPos x * Real.sin (k * x)) volume a b :=
    (intervalIntegrable_of_monotone_on_Icc hab (Or.inl hpos_mon)).mul_continuousOn hsin_cont
  have hneg_int : IntervalIntegrable (fun x ↦ gNeg x * Real.sin (k * x)) volume a b :=
    (intervalIntegrable_of_monotone_on_Icc hab (Or.inr hneg_ant)).mul_continuousOn hsin_cont
  have hcongr : ∀ x ∈ uIcc a b,
      g x * Real.sin (k * x) = gPos x * Real.sin (k * x) - gNeg x * Real.sin (k * x) := by
    intro x _
    have hdecomp : g x = gPos x - gNeg x := by
      dsimp [gPos, gNeg]
      rcases le_total 0 (g x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    rw [hdecomp, sub_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hpos_int hneg_int]
  have hpos_bnd_int := abs_intervalIntegral_mul_sin_le_of_nonneg_monotone hk hab hM
    (fun x _ ↦ le_max_right _ _) hpos_bnd (Or.inl hpos_mon)
  have hneg_bnd_int := abs_intervalIntegral_mul_sin_le_of_nonneg_monotone hk hab hM
    (fun x _ ↦ le_max_right _ _) hneg_bnd (Or.inr hneg_ant)
  calc
    |(∫ x in a..b, gPos x * Real.sin (k * x)) - ∫ x in a..b, gNeg x * Real.sin (k * x)| ≤
        |∫ x in a..b, gPos x * Real.sin (k * x)| +
        |∫ x in a..b, gNeg x * Real.sin (k * x)| := abs_sub _ _
    _ ≤ Real.pi * M / |k| + Real.pi * M / |k| := add_le_add hpos_bnd_int hneg_bnd_int
    _ = 2 * Real.pi * M / |k| := by ring

/-- Sine oscillatory cancellation bound $\le 2 \pi M / |k|$ for a monotone or antitone function
bounded by $M$ on $[a, b]$. -/
theorem abs_intervalIntegral_mul_sin_le_of_monotone {g : ℝ → ℝ} {a b k M : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hmono : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, g x * Real.sin (k * x)| ≤ 2 * Real.pi * M / |k| := by
  rcases hmono with hmon | hant
  · exact abs_intervalIntegral_mul_sin_le_of_monotone_aux hk hab hM hmon hbnd
  · have hneg := abs_intervalIntegral_mul_sin_le_of_monotone_aux hk hab hM hant.neg
      (fun x hx ↦ by simpa using hbnd x hx)
    have heq : |∫ x in a..b, (-g x) * Real.sin (k * x)| =
        |∫ x in a..b, g x * Real.sin (k * x)| := by
      have : (fun x ↦ (-g x) * Real.sin (k * x)) = fun x ↦ -(g x * Real.sin (k * x)) := by
        ext x; ring
      rw [this, intervalIntegral.integral_neg, abs_neg]
    rwa [heq] at hneg

/-- Cosine oscillatory cancellation bound $\le 2 \pi M / |k|$ for a monotone or antitone function
bounded by $M$ on $[a, b]$. -/
theorem abs_intervalIntegral_mul_cos_le_of_monotone {g : ℝ → ℝ} {a b k M : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hmono : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, g x * Real.cos (k * x)| ≤ 2 * Real.pi * M / |k| := by
  let c : ℝ := Real.pi / (2 * k)
  have hshift := intervalIntegral.integral_comp_add_right
    (fun y ↦ g (y - c) * Real.sin (k * y)) c (a := a) (b := b)
  have hcongr : ∀ x ∈ uIcc a b,
      g (x + c - c) * Real.sin (k * (x + c)) = g x * Real.cos (k * x) := by
    intro x _
    rw [add_sub_cancel_right]
    congr 1
    have harg : k * (x + c) = k * x + Real.pi / 2 := by
      dsimp [c]
      field_simp [hk]
    rw [harg, Real.sin_add_pi_div_two]
  rw [intervalIntegral.integral_congr hcongr] at hshift
  rw [hshift]
  refine abs_intervalIntegral_mul_sin_le_of_monotone hk (by linarith) hM ?_ ?_
  · rcases hmono with hmon | hant
    · refine Or.inl fun x hx y hy hxy ↦ hmon ?_ ?_ (by linarith)
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · refine Or.inr fun x hx y hy hxy ↦ hant ?_ ?_ (by linarith)
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro x hx
    exact hbnd (x - c) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Complex oscillatory cancellation bound $\le 4 \pi M / |k|$ for a monotone or antitone function
bounded by $M$ on $[a, b]$. -/
theorem norm_intervalIntegral_oscKernel_le_of_monotone {g : ℝ → ℝ} {a b k M : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b) (hM : 0 ≤ M)
    (hmono : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g x| ≤ M) :
    ‖∫ x in a..b, (g x : ℂ) * oscKernel k x‖ ≤ 4 * Real.pi * M / |k| := by
  have hint_g : IntervalIntegrable g volume a b :=
    intervalIntegrable_of_monotone_on_Icc hab hmono
  have hint_cos : IntervalIntegrable (fun x ↦ g x * Real.cos (k * x)) volume a b :=
    hint_g.mul_continuousOn (by fun_prop)
  have hint_sin : IntervalIntegrable (fun x ↦ g x * Real.sin (k * x)) volume a b :=
    hint_g.mul_continuousOn (by fun_prop)
  have hint_cosC : IntervalIntegrable (fun x ↦ ((g x * Real.cos (k * x) : ℝ) : ℂ)) volume a b :=
    ⟨hint_cos.1.ofReal, hint_cos.2.ofReal⟩
  have hint_sinC : IntervalIntegrable (fun x ↦ ((g x * Real.sin (k * x) : ℝ) : ℂ)) volume a b :=
    ⟨hint_sin.1.ofReal, hint_sin.2.ofReal⟩
  have hdecomp : ∫ x in a..b, (g x : ℂ) * oscKernel k x =
      ((∫ x in a..b, g x * Real.cos (k * x) : ℝ) : ℂ) -
      Complex.I * ((∫ x in a..b, g x * Real.sin (k * x) : ℝ) : ℂ) := by
    have hpt : ∀ x : ℝ, (g x : ℂ) * oscKernel k x =
        ((g x * Real.cos (k * x) : ℝ) : ℂ) -
        Complex.I * ((g x * Real.sin (k * x) : ℝ) : ℂ) := by
      intro x
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, oscKernel_re, oscKernel_im,
          Complex.sub_re, Complex.I_re, Complex.I_im]
        ring
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, oscKernel_re, oscKernel_im,
          Complex.sub_im, Complex.I_re, Complex.I_im]
        ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hint_cosC (hint_sinC.const_mul Complex.I),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  set B : ℝ := 2 * Real.pi * M / |k|
  have hB : 0 ≤ B := by positivity
  have hcos := abs_intervalIntegral_mul_cos_le_of_monotone hk hab hM hmono hbnd
  have hsin := abs_intervalIntegral_mul_sin_le_of_monotone hk hab hM hmono hbnd
  rw [hdecomp]
  set u : ℝ := ∫ x in a..b, g x * Real.cos (k * x)
  set v : ℝ := ∫ x in a..b, g x * Real.sin (k * x)
  have hsq : ‖(u : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 ≤ (2 * B) ^ 2 := by
    have hnormsq : ‖(u : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, sq]
    rw [hnormsq]
    have hu2 : u ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
    have hv2 : v ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
    nlinarith
  have h2B : 0 ≤ 2 * B := by positivity
  have hle2B : ‖(u : ℂ) - Complex.I * (v : ℂ)‖ ≤ 2 * B := by
    nlinarith [norm_nonneg ((u : ℂ) - Complex.I * (v : ℂ))]
  calc
    ‖(u : ℂ) - Complex.I * (v : ℂ)‖ ≤ 2 * B := hle2B
    _ = 4 * Real.pi * M / |k| := by dsimp [B]; ring

end Papers.arxiv_2403_09584
