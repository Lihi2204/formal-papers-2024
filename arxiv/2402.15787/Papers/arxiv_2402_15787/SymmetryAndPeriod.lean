module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15787.GridParabola

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Symmetry, Shear Periodicity, Average-Speed Invariance, and Parabola Grid Periods

Shear symmetry and horizontal periodicity of the grid parabola `P_t` and reference parabola `Π_t`,
order and translation/reflection invariance of lower and upper average grid-peeling speeds,
bounded-offset speed comparison, the horizontal lattice period formula for rational parabolas,
and linear-coefficient periodicity of parabolic peeling speeds.

## Main declarations

* `Papers.arxiv_2402_15787.slopeOneMidpoint`, `Papers.arxiv_2402_15787.slopeOneMidpoint_eq`,
  `Papers.arxiv_2402_15787.slopeOneMidpoint_slope`,
  `Papers.arxiv_2402_15787.even_horizPeriod_iff`, `Papers.arxiv_2402_15787.prop_parity`:
  midpoint `Q = (H_t, H_t / 2)` of slope `1`, slope `1 / 2` of `OQ`, and `Even H_t ↔ Even t`.
* `Papers.arxiv_2402_15787.periodShear`,
  `Papers.arxiv_2402_15787.periodShear_image_centeredGrid`,
  `Papers.arxiv_2402_15787.gridParabola_add_horizPeriod`,
  `Papers.arxiv_2402_15787.refParabola_add_horizPeriod`,
  `Papers.arxiv_2402_15787.gridParabola_sub_refParabola_periodic`:
  shear `(x, y) ↦ (x + H_t, y + x + H_t / 2)` preserving `centeredGrid t`, `P_t`, and `Π_t + γ`.
* `Papers.arxiv_2402_15787.zero_le_lowerAvgSpeed`,
  `Papers.arxiv_2402_15787.lowerAvgSpeed_le_upperAvgSpeed`,
  `Papers.arxiv_2402_15787.peelCurve_comp_add_int`, `Papers.arxiv_2402_15787.peelCurve_add_int`,
  `Papers.arxiv_2402_15787.lowerAvgSpeed_le_of_sub_le`,
  `Papers.arxiv_2402_15787.upperAvgSpeed_le_of_sub_le`,
  `Papers.arxiv_2402_15787.prop_invariant_translations`:
  average-speed order, lattice equivariance, sandwich comparison, and translation invariance.
* `Papers.arxiv_2402_15787.IsParabolaGridPeriod`,
  `Papers.arxiv_2402_15787.parabolaHorizPeriod`,
  `Papers.arxiv_2402_15787.isLeast_isParabolaGridPeriod`,
  `Papers.arxiv_2402_15787.lowerAvgSpeed_quad_add_two_mul`,
  `Papers.arxiv_2402_15787.upperAvgSpeed_quad_add_two_mul`:
  horizontal grid period of `y = a x² + b x + c` (`a, b ∈ ℚ`) and `b ↦ b + 2 a` invariance.

## Source correspondence

* `arXiv:2402.15787v1`, Section 2, Section 3
  (average-speed order and ), and Appendix D.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set Filter

/-! ### 1. Midpoint `Q` of Slope `1`, Slope `1 / 2`, and Parity of `H_t` -/

/-- Midpoint `Q` of the segment of slope `1` on the centered grid parabola `P_t`. -/
noncomputable def slopeOneMidpoint (t : ℕ) : ℝ × ℝ :=
  (((chainLeftVertex t 1).1 + (chainRightVertex t 1).1) / 2,
   ((chainLeftVertex t 1).2 + (chainRightVertex t 1).2) / 2)

/-- Unfolded coordinate formula for `slopeOneMidpoint`. -/
theorem slopeOneMidpoint_def (t : ℕ) :
    slopeOneMidpoint t =
      (((chainLeftVertex t 1).1 + (chainRightVertex t 1).1) / 2,
       ((chainLeftVertex t 1).2 + (chainRightVertex t 1).2) / 2) := by rfl

/-- First coordinate of `slopeOneMidpoint`. -/
@[simp] theorem slopeOneMidpoint_fst (t : ℕ) :
    (slopeOneMidpoint t).1 = ((chainLeftVertex t 1).1 + (chainRightVertex t 1).1) / 2 := by rfl

/-- Second coordinate of `slopeOneMidpoint`. -/
@[simp] theorem slopeOneMidpoint_snd (t : ℕ) :
    (slopeOneMidpoint t).2 = ((chainLeftVertex t 1).2 + (chainRightVertex t 1).2) / 2 := by rfl

private theorem rat_add_intCast_den_num (r : ℚ) (k : ℤ) :
    (r + (k : ℚ)).den = r.den ∧ (r + (k : ℚ)).num = r.num + k * (r.den : ℤ) := by
  let q : ℚ := r + (k : ℚ)
  have hr0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hq0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hqeq : (q.num : ℚ) / (q.den : ℚ) = ((r.num + k * (r.den : ℤ) : ℤ) : ℚ) / (r.den : ℚ) := by
    rw [q.num_div_den]; change r + (k : ℚ) = _; conv_lhs => rw [← r.num_div_den]
    push_cast; field_simp
  have hmulZ : q.num * (r.den : ℤ) = (r.num + k * (r.den : ℤ)) * (q.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hq0 hr0).mp hqeq
  have hmulN : q.num.natAbs * r.den = (r.num + k * (r.den : ℤ)).natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
  have hc : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using r.reduced)
  have hc' : IsCoprime (r.num + k * (r.den : ℤ)) (r.den : ℤ) := by
    rw [mul_comm k]; exact hc.add_mul_left_left k
  have hcop : Nat.Coprime (r.num + k * (r.den : ℤ)).natAbs r.den := by
    simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hc'
  have hden : q.den = r.den := Nat.dvd_antisymm
    (q.reduced.symm.dvd_of_dvd_mul_left ⟨(r.num + k * (r.den : ℤ)).natAbs, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)
  exact ⟨hden, mul_right_cancel₀ (by exact_mod_cast r.pos.ne') (hden ▸ hmulZ)⟩

private theorem rat_one_sub_den_num (r : ℚ) :
    (1 - r).den = r.den ∧ (1 - r).num = (r.den : ℤ) - r.num := by
  have h := rat_add_intCast_den_num (-r) 1
  rw [show (-r : ℚ) + ((1 : ℤ) : ℚ) = 1 - r by push_cast; ring] at h
  simpa [sub_eq_add_neg, add_comm] using h

private theorem rat_add_one_den_num (r : ℚ) :
    (r + 1).den = r.den ∧ (r + 1).num = r.num + (r.den : ℤ) := by
  simpa using rat_add_intCast_den_num r 1

private theorem slopeVector_one (t : ℕ) : slopeVector t 1 = ((t : ℤ), (t : ℤ)) :=
  Prod.ext (by simp) (by simp)

private theorem card_Icc_filter_coprime {b : ℕ} (hb : 1 ≤ b) :
    ((Finset.Icc 1 b).filter fun a ↦ Nat.Coprime a b).card = Nat.totient b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp
  · rw [Nat.totient_eq_card_coprime]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hab⟩, hcop⟩ ↦ ⟨lt_of_le_of_ne hab ?_, hcop.symm⟩, fun ⟨halt, hcop⟩ ↦ ?_⟩
    · rintro rfl; have := (Nat.coprime_self a).mp hcop; omega
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · have := (Nat.coprime_zero_right b).mp hcop; omega
      · exact ⟨⟨hapos, halt.le⟩, hcop.symm⟩

private theorem sum_slopeIocFinset_zero_one_fst (t : ℕ) :
    ∑ r ∈ slopeIocFinset t 0 1, (slopeVector t r).1 = (horizPeriod t : ℤ) := by
  have hmaps : ∀ r ∈ slopeIocFinset t 0 1, r.den ∈ Finset.Icc 1 t := fun r hr ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, mem_slopeSet.mp (mem_slopeIocFinset.mp hr).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, horizPeriod_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hb1, hbt⟩ := Finset.mem_Icc.mp hb
  have hbij : ((slopeIocFinset t 0 1).filter fun r ↦ r.den = b) =
      ((Finset.Icc 1 b).filter fun a ↦ Nat.Coprime a b).image fun a : ℕ ↦ (a : ℚ) / (b : ℚ) := by
    ext r; simp only [Finset.mem_filter, mem_slopeIocFinset, mem_slopeSet, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hr0, hr1⟩, rfl⟩
      have hbQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
      have hpos : 0 < r.num := Rat.num_pos.mpr hr0
      have hleQ : (r.num : ℚ) ≤ (r.den : ℚ) := (div_le_one hbQ).mp (r.num_div_den.symm ▸ hr1)
      have hle : r.num ≤ (r.den : ℤ) := by exact_mod_cast hleQ
      refine ⟨r.num.natAbs, ⟨⟨by omega, by omega⟩, r.reduced⟩, ?_⟩
      have hnatQ : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
        rw [← Int.natAbs_of_nonneg hpos.le]; simp
      rw [hnatQ, r.num_div_den]
    · rintro ⟨a, ⟨⟨ha1, hab⟩, hcop⟩, rfl⟩
      let q : ℚ := (a : ℚ) / (b : ℚ)
      have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
      have hmulZ : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by
        exact_mod_cast (div_eq_div_iff (by exact_mod_cast q.pos.ne') hbQ.ne').mp q.num_div_den
      have hmulN : q.num.natAbs * b = a * q.den := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
      have hden : q.den = b := Nat.dvd_antisymm
        (q.reduced.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩)
        (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)
      exact ⟨⟨hden.le.trans hbt, div_pos (by exact_mod_cast ha1) hbQ,
        (div_le_one hbQ).mpr (by exact_mod_cast hab)⟩, hden⟩
  have hinj : Set.InjOn (fun a : ℕ ↦ (a : ℚ) / (b : ℚ))
      ((Finset.Icc 1 b).filter fun a ↦ Nat.Coprime a b) := fun _ _ _ _ h ↦
    Nat.cast_injective ((div_left_inj₀ (by exact_mod_cast (by omega : b ≠ 0))).mp h)
  have hterm : ∑ r ∈ (slopeIocFinset t 0 1).filter (fun r ↦ r.den = b), (slopeVector t r).1 =
      ∑ _ ∈ (slopeIocFinset t 0 1).filter (fun r ↦ r.den = b), (((t / b : ℕ) : ℤ) * (b : ℤ)) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [slopeVector_fst, (Finset.mem_filter.mp hr).2]
  rw [hterm, Finset.sum_const, hbij, Finset.card_image_of_injOn hinj, card_Icc_filter_coprime hb1]
  simp [mul_assoc]

private theorem two_mul_sum_slopeIocFinset_zero_one_snd {t : ℕ} (ht : 1 ≤ t) :
    2 * ∑ r ∈ slopeIocFinset t 0 1, (slopeVector t r).2 = (horizPeriod t : ℤ) + (t : ℤ) := by
  have h1mem : (1 : ℚ) ∈ slopeIocFinset t 0 1 :=
    mem_slopeIocFinset.mpr ⟨by simpa using natCast_mem_slopeSet ht 1, zero_lt_one, le_rfl⟩
  let S' : Finset ℚ := (slopeIocFinset t 0 1).erase 1
  have hinv : ∀ r ∈ S', 1 - r ∈ S' := fun r hr ↦ by
    obtain ⟨hr1, hrS, hr0, hrle⟩ := (Finset.mem_erase.mp hr).imp_right mem_slopeIocFinset.mp
    have hrlt : r < 1 := lt_of_le_of_ne hrle hr1
    refine Finset.mem_erase.mpr ⟨by linarith, mem_slopeIocFinset.mpr ⟨?_, by linarith, by linarith⟩⟩
    rw [mem_slopeSet, (rat_one_sub_den_num r).1]; exact mem_slopeSet.mp hrS
  have hbij : ∑ r ∈ S', (slopeVector t r).2 = ∑ r ∈ S', (slopeVector t (1 - r)).2 :=
    Finset.sum_nbij (1 - ·) hinv (fun _ _ _ _ h ↦ by linarith)
      (fun r hr ↦ ⟨1 - r, hinv r hr, by ring⟩) (fun r _ ↦ by rw [sub_sub_cancel])
  have hS'2 : 2 * ∑ r ∈ S', (slopeVector t r).2 = ∑ r ∈ S', (slopeVector t r).1 := by
    have : ∑ r ∈ S', (slopeVector t r).2 =
        ∑ r ∈ S', (slopeVector t r).1 - ∑ r ∈ S', (slopeVector t r).2 := by
      conv_lhs => rw [hbij]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      obtain ⟨hden, hnum⟩ := rat_one_sub_den_num r
      simp only [slopeVector_snd, slopeVector_fst, hden, hnum]; ring
    linarith
  have hfst := Finset.add_sum_erase (slopeIocFinset t 0 1) (fun r ↦ (slopeVector t r).1) h1mem
  have hsnd := Finset.add_sum_erase (slopeIocFinset t 0 1) (fun r ↦ (slopeVector t r).2) h1mem
  rw [slopeVector_one, sum_slopeIocFinset_zero_one_fst] at hfst
  rw [slopeVector_one] at hsnd
  change (t : ℤ) + ∑ r ∈ S', (slopeVector t r).1 = (horizPeriod t : ℤ) at hfst
  change (t : ℤ) + ∑ r ∈ S', (slopeVector t r).2 =
    ∑ r ∈ slopeIocFinset t 0 1, (slopeVector t r).2 at hsnd
  linarith

/-- For `1 ≤ t`, the midpoint `Q` of the segment of slope `1` equals `(H_t, H_t / 2)`. -/
theorem slopeOneMidpoint_eq {t : ℕ} (ht : 1 ≤ t) :
    slopeOneMidpoint t = ((horizPeriod t : ℝ), (horizPeriod t : ℝ) / 2) := by
  have hfstZ : (∑ r ∈ slopeIocFinset t 0 1, ((slopeVector t r).1 : ℝ)) = (horizPeriod t : ℝ) := by
    exact_mod_cast sum_slopeIocFinset_zero_one_fst t
  have hsndZ : 2 * (∑ r ∈ slopeIocFinset t 0 1, ((slopeVector t r).2 : ℝ)) =
      (horizPeriod t : ℝ) + (t : ℝ) := by
    exact_mod_cast two_mul_sum_slopeIocFinset_zero_one_snd ht
  rw [slopeOneMidpoint_def, chainLeftVertex_def, chainRightVertex_def, slopeVector_one]
  simp only [zero_le_one, ↓reduceIte, Int.cast_natCast, hfstZ]
  exact Prod.ext (by dsimp; ring) (by dsimp; linarith)

/-- For `1 ≤ t`, the segment from the origin `O` to `slopeOneMidpoint t` has slope `1 / 2`. -/
theorem slopeOneMidpoint_slope {t : ℕ} (ht : 1 ≤ t) :
    (slopeOneMidpoint t).2 / (slopeOneMidpoint t).1 = 1 / 2 := by
  have hne : (horizPeriod t : ℝ) ≠ 0 := by exact_mod_cast (horizPeriod_pos ht).ne'
  rw [slopeOneMidpoint_eq ht]; dsimp only; field_simp

/-- The horizontal period `horizPeriod t` is even if and only if `t` is even. -/
theorem even_horizPeriod_iff (t : ℕ) : Even (horizPeriod t) ↔ Even t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [horizPeriod_def, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)]
    simp only [Nat.totient_one, one_mul, Nat.div_one, mul_one]
    have hdvd : 2 ∣ ∑ x ∈ (Finset.Icc 1 t).erase 1, x.totient * (t / x) * x := by
      refine Finset.dvd_sum fun x hx ↦ ?_
      obtain ⟨hx1, hxIcc⟩ := Finset.mem_erase.mp hx
      rw [Finset.mem_Icc] at hxIcc
      rcases eq_or_lt_of_le (by omega : 2 ≤ x) with rfl | hxgt2
      · exact dvd_mul_left 2 _
      · exact ((even_iff_two_dvd.mp (Nat.totient_even hxgt2)).mul_right _).mul_right _
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.even_add]; simp

private theorem odd_horizPeriod_iff (t : ℕ) : Odd (horizPeriod t) ↔ Odd t := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_horizPeriod_iff]

/-- Combined slope-`1 / 2` and parity characterization for `slopeOneMidpoint t` and `H_t`. -/
theorem prop_parity {t : ℕ} (ht : 1 ≤ t) :
    (slopeOneMidpoint t).2 / (slopeOneMidpoint t).1 = 1 / 2 ∧
      (Even (horizPeriod t) ↔ Even t) :=
  ⟨slopeOneMidpoint_slope ht, even_horizPeriod_iff t⟩

/-! ### 2. Affine Shear Periodicity of the Grid, `P_t`, and `Π_t` -/

/-- Affine shear `(x, y) ↦ (x + H_t, y + x + H_t / 2)` shifting horizontally by `horizPeriod t`. -/
noncomputable def periodShear (t : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (horizPeriod t : ℝ), p.2 + p.1 + (horizPeriod t : ℝ) / 2)

/-- Unfolded coordinate formula for `periodShear`. -/
theorem periodShear_def (t : ℕ) (p : ℝ × ℝ) :
    periodShear t p = (p.1 + (horizPeriod t : ℝ), p.2 + p.1 + (horizPeriod t : ℝ) / 2) := by rfl

/-- First coordinate of `periodShear`. -/
@[simp] theorem periodShear_fst (t : ℕ) (p : ℝ × ℝ) :
    (periodShear t p).1 = p.1 + (horizPeriod t : ℝ) := by rfl

/-- Second coordinate of `periodShear`. -/
@[simp] theorem periodShear_snd (t : ℕ) (p : ℝ × ℝ) :
    (periodShear t p).2 = p.2 + p.1 + (horizPeriod t : ℝ) / 2 := by rfl

/-- The affine shear `periodShear t` maps the centered grid `centeredGrid t` onto itself. -/
theorem periodShear_image_centeredGrid (t : ℕ) :
    periodShear t '' centeredGrid t = centeredGrid t := by
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨k, hk⟩ := (even_horizPeriod_iff t).mpr ht
    have hH : (horizPeriod t : ℝ) = 2 * ((k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
    ext q; simp only [mem_image, mem_centeredGrid, gridShift_of_even ht, add_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(p.1 + 2 * (k : ℤ), p.2 + p.1 + (k : ℤ)),
        Prod.ext (by simp only [periodShear_fst, hH]; push_cast; ring)
          (by simp only [periodShear_snd, hH]; push_cast; ring)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(((p.1 - 2 * (k : ℤ) : ℤ) : ℝ), ((p.2 - p.1 + (k : ℤ) : ℤ) : ℝ)),
        ⟨(p.1 - 2 * (k : ℤ), p.2 - p.1 + (k : ℤ)), rfl⟩,
        Prod.ext (by simp only [periodShear_fst, hH]; push_cast; ring)
          (by simp only [periodShear_snd, hH]; push_cast; ring)⟩
  · obtain ⟨k, hk⟩ := (odd_horizPeriod_iff t).mpr ht
    have hH : (horizPeriod t : ℝ) = 2 * ((k : ℤ) : ℝ) + 1 := by rw [hk]; push_cast; ring
    ext q; simp only [mem_image, mem_centeredGrid, gridShift_of_odd ht]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(p.1 + 2 * (k : ℤ) + 1, p.2 + p.1 + (k : ℤ) + 1),
        Prod.ext (by simp only [periodShear_fst, hH]; push_cast; ring)
          (by simp only [periodShear_snd, hH]; push_cast; ring)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(((p.1 - 2 * (k : ℤ) - 1 : ℤ) : ℝ) + 1 / 2, ((p.2 - p.1 + (k : ℤ) : ℤ) : ℝ)),
        ⟨(p.1 - 2 * (k : ℤ) - 1, p.2 - p.1 + (k : ℤ)), rfl⟩,
        Prod.ext (by simp only [periodShear_fst, hH]; push_cast; ring)
          (by simp only [periodShear_snd, hH]; push_cast; ring)⟩

private theorem add_one_mem_slopeSet_iff {t : ℕ} {s : ℚ} :
    s + 1 ∈ slopeSet t ↔ s ∈ slopeSet t := by
  rw [mem_slopeSet, mem_slopeSet, (rat_add_one_den_num s).1]

private theorem slopeVector_add_one (t : ℕ) (s : ℚ) :
    slopeVector t (s + 1) =
      ((slopeVector t s).1, (slopeVector t s).2 + (slopeVector t s).1) := by
  obtain ⟨hden, hnum⟩ := rat_add_one_den_num s
  exact Prod.ext (by simp [hden]) (by simp [hden, hnum, mul_add])

private theorem slopeIocFinset_add_one (t : ℕ) (s₁ s₂ : ℚ) :
    slopeIocFinset t (s₁ + 1) (s₂ + 1) =
      (slopeIocFinset t s₁ s₂).map ⟨(· + 1), add_left_injective 1⟩ := by
  ext u; simp only [mem_slopeIocFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨huS, h1, h2⟩ ↦ ⟨u - 1, ⟨add_one_mem_slopeSet_iff.mp (by simpa using huS),
      by linarith, by linarith⟩, sub_add_cancel u 1⟩, ?_⟩
  rintro ⟨r, ⟨hrS, h1, h2⟩, rfl⟩
  exact ⟨add_one_mem_slopeSet_iff.mpr hrS, by linarith, by linarith⟩

private theorem chainRightVertex_add_one {t : ℕ} (ht : 1 ≤ t) (s : ℚ) :
    chainRightVertex t (s + 1) = periodShear t (chainRightVertex t s) := by
  have h1 : chainRightVertex t 1 = periodShear t (chainRightVertex t 0) := by
    have hmid := slopeOneMidpoint_eq ht
    have hm1 := congrArg Prod.fst hmid; have hm2 := congrArg Prod.snd hmid
    simp only [slopeOneMidpoint_fst, slopeOneMidpoint_snd, chainLeftVertex_fst,
      chainLeftVertex_snd, slopeVector_one, Int.cast_natCast] at hm1 hm2
    rw [chainRightVertex_zero, periodShear_def]
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
  rcases le_total 0 s with hs | hs
  · have hstep0 := chainRightVertex_add_slopeIocFinset t hs
    have hstep1 := chainRightVertex_add_slopeIocFinset t (by linarith : (1 : ℚ) ≤ s + 1)
    have hmap := slopeIocFinset_add_one t 0 s; rw [zero_add] at hmap
    rw [hstep1, hmap, Finset.sum_map, Finset.sum_map, h1, periodShear_def, periodShear_def, hstep0]
    simp only [Function.Embedding.coeFn_mk, slopeVector_add_one, Int.cast_add,
      Finset.sum_add_distrib]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  · have hstep0 := chainRightVertex_add_slopeIocFinset t hs
    have hstep1 := chainRightVertex_add_slopeIocFinset t (by linarith : s + 1 ≤ 1)
    have hmap := slopeIocFinset_add_one t s 0; rw [zero_add] at hmap
    rw [hmap, Finset.sum_map, Finset.sum_map] at hstep1
    simp only [Function.Embedding.coeFn_mk, slopeVector_add_one, Int.cast_add,
      Finset.sum_add_distrib] at hstep1
    rw [h1, periodShear_def] at hstep1
    have h0fst := congrArg Prod.fst hstep0; have h0snd := congrArg Prod.snd hstep0
    have h1fst := congrArg Prod.fst hstep1; have h1snd := congrArg Prod.snd hstep1
    dsimp only at h0fst h0snd h1fst h1snd
    rw [periodShear_def]
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

private theorem chainLeftVertex_add_one {t : ℕ} (ht : 1 ≤ t) (s : ℚ) :
    chainLeftVertex t (s + 1) = periodShear t (chainLeftVertex t s) := by
  rw [chainLeftVertex_def, chainRightVertex_add_one ht s, slopeVector_add_one, periodShear_def,
    periodShear_def, chainLeftVertex_def]
  exact Prod.ext (by dsimp; ring) (by dsimp; push_cast; ring)

private theorem chainSupportLine_add_one {t : ℕ} (ht : 1 ≤ t) (s : ℚ) (x : ℝ) :
    chainSupportLine t (s + 1) (x + (horizPeriod t : ℝ)) =
      chainSupportLine t s x + x + (horizPeriod t : ℝ) / 2 := by
  rw [chainSupportLine_apply, chainLeftVertex_add_one ht s, periodShear_def,
    chainSupportLine_apply]
  dsimp only; push_cast; ring

private theorem csSup_image_add_const {A : Set ℝ} (hA : A.Nonempty) (hbdd : BddAbove A) (c : ℝ) :
    sSup ((· + c) '' A) = sSup A + c := by
  have hbdd' : BddAbove ((· + c) '' A) :=
    ⟨sSup A + c, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (le_csSup hbdd ha) c⟩
  refine le_antisymm (csSup_le (hA.image _) ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (le_csSup hbdd ha) c
  · linarith [csSup_le hA fun a ha ↦ le_sub_iff_add_le.mpr (le_csSup hbdd' ⟨a, ha, rfl⟩)]

/-- Shear-periodicity identity for the centered grid parabola `P_t`. -/
theorem gridParabola_add_horizPeriod {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    gridParabola t (x + (horizPeriod t : ℝ)) =
      gridParabola t x + x + (horizPeriod t : ℝ) / 2 := by
  rw [gridParabola_of_pos ht, gridParabola_of_pos ht]
  let c : ℝ := x + (horizPeriod t : ℝ) / 2
  let A : Set ℝ := (fun s : ℚ ↦ chainSupportLine t s x) '' slopeSet t
  have himg : (fun u : ℚ ↦ chainSupportLine t u (x + (horizPeriod t : ℝ))) '' slopeSet t =
      (· + c) '' A := by
    ext y; simp only [mem_image, A]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨chainSupportLine t (u - 1) x, ⟨u - 1,
        add_one_mem_slopeSet_iff.mp (by simpa using hu), rfl⟩, ?_⟩
      have h := chainSupportLine_add_one ht (u - 1) x; rw [sub_add_cancel] at h
      dsimp [c]; linarith
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s + 1, add_one_mem_slopeSet_iff.mpr hs,
        by dsimp [c]; linarith [chainSupportLine_add_one ht s x]⟩
  have hA : A.Nonempty := ⟨chainSupportLine t 0 x, 0, zero_mem_slopeSet ht, rfl⟩
  rw [himg, csSup_image_add_const hA (bddAbove_image_chainSupportLine ht x)]
  dsimp [A, c]; ring

/-- Shear-periodicity identity for any vertical translate `Π_t + γ` of the reference parabola. -/
theorem refParabola_add_horizPeriod {t : ℕ} (ht : 1 ≤ t) (γ x : ℝ) :
    refParabola t (x + (horizPeriod t : ℝ)) + γ =
      (refParabola t x + γ) + x + (horizPeriod t : ℝ) / 2 := by
  have hne : (horizPeriod t : ℝ) ≠ 0 := by exact_mod_cast (horizPeriod_pos ht).ne'
  rw [refParabola_apply, refParabola_apply]; field_simp; ring

/-- The affine shear `periodShear t` preserves the graph of `gridParabola t`. -/
theorem periodShear_image_graph_gridParabola {t : ℕ} (ht : 1 ≤ t) :
    periodShear t '' { p : ℝ × ℝ | p.2 = gridParabola t p.1 } =
      { p : ℝ × ℝ | p.2 = gridParabola t p.1 } := by
  ext q; simp only [mem_image, mem_ofPred_eq]; refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨p, hp, rfl⟩; simp only [periodShear_fst, periodShear_snd, hp]
    exact (gridParabola_add_horizPeriod ht p.1).symm
  · let x₀ : ℝ := q.1 - (horizPeriod t : ℝ)
    have hx₀ : x₀ + (horizPeriod t : ℝ) = q.1 := sub_add_cancel _ _
    have hstep := gridParabola_add_horizPeriod ht x₀
    rw [hx₀, ← hq] at hstep
    exact ⟨(x₀, gridParabola t x₀), rfl, Prod.ext hx₀ (by simp only [periodShear_snd]; linarith)⟩

/-- The affine shear `periodShear t` preserves the graph of any vertical translate `Π_t + γ`. -/
theorem periodShear_image_graph_refParabola_add {t : ℕ} (ht : 1 ≤ t) (γ : ℝ) :
    periodShear t '' { p : ℝ × ℝ | p.2 = refParabola t p.1 + γ } =
      { p : ℝ × ℝ | p.2 = refParabola t p.1 + γ } := by
  ext q; simp only [mem_image, mem_ofPred_eq]; refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨p, hp, rfl⟩; simp only [periodShear_fst, periodShear_snd, hp]
    exact (refParabola_add_horizPeriod ht γ p.1).symm
  · let x₀ : ℝ := q.1 - (horizPeriod t : ℝ)
    have hx₀ : x₀ + (horizPeriod t : ℝ) = q.1 := sub_add_cancel _ _
    have hstep := refParabola_add_horizPeriod ht γ x₀
    rw [hx₀, ← hq] at hstep
    exact ⟨(x₀, refParabola t x₀ + γ), rfl,
      Prod.ext hx₀ (by simp only [periodShear_snd]; linarith)⟩

/-- Combined shear invariance of `centeredGrid t`, `P_t`, and vertical translates of `Π_t`. -/
theorem lem_period_Pt {t : ℕ} (ht : 1 ≤ t) :
    periodShear t '' centeredGrid t = centeredGrid t ∧
      periodShear t '' { p : ℝ × ℝ | p.2 = gridParabola t p.1 } =
        { p : ℝ × ℝ | p.2 = gridParabola t p.1 } ∧
      ∀ γ : ℝ, periodShear t '' { p : ℝ × ℝ | p.2 = refParabola t p.1 + γ } =
        { p : ℝ × ℝ | p.2 = refParabola t p.1 + γ } :=
  ⟨periodShear_image_centeredGrid t, periodShear_image_graph_gridParabola ht,
    periodShear_image_graph_refParabola_add ht⟩

/-- The vertical difference `gridParabola t x - refParabola t x` is periodic with period `H_t`. -/
theorem gridParabola_sub_refParabola_periodic {t : ℕ} (ht : 1 ≤ t) (k : ℤ) (x : ℝ) :
    gridParabola t (x + (k : ℝ) * (horizPeriod t : ℝ)) -
        refParabola t (x + (k : ℝ) * (horizPeriod t : ℝ)) =
      gridParabola t x - refParabola t x := by
  have hstep : ∀ u : ℝ, gridParabola t (u + (horizPeriod t : ℝ)) -
      refParabola t (u + (horizPeriod t : ℝ)) = gridParabola t u - refParabola t u := fun u ↦ by
    linarith [gridParabola_add_horizPeriod ht u, refParabola_add_horizPeriod ht 0 u]
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (horizPeriod t : ℝ) =
        (x + ((n : ℤ) : ℝ) * (horizPeriod t : ℝ)) + (horizPeriod t : ℝ) := by push_cast; ring
    rw [heq, hstep, ih]
  | pred n ih =>
    have heq : x + ((-(n : ℤ) : ℤ) : ℝ) * (horizPeriod t : ℝ) =
        (x + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * (horizPeriod t : ℝ)) + (horizPeriod t : ℝ) := by
      push_cast; ring
    rw [← ih x, heq, hstep]

/-! ### 3. Average-Speed Order, `peelCurve` Equivariance, Sandwich Comparison & Invariance -/

/-- For convex `g`, the lower average vertical speed is nonnegative: `0 ≤ lowerAvgSpeed g`. -/
theorem zero_le_lowerAvgSpeed {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    (0 : EReal) ≤ lowerAvgSpeed g := by
  rw [lowerAvgSpeed_def]
  refine le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun m ↦ ?_)
  exact EReal.div_nonneg (le_sSup (mem_lowerShiftSet.mpr
    ⟨0, EReal.coe_zero.symm, fun x ↦ by simpa using le_peelCurve hg m x⟩)) (Nat.cast_nonneg' m)

/-- The lower average vertical speed never exceeds the upper average vertical speed. -/
theorem lowerAvgSpeed_le_upperAvgSpeed (g : ℝ → ℝ) :
    lowerAvgSpeed g ≤ upperAvgSpeed g := by
  rw [lowerAvgSpeed_def, upperAvgSpeed_def]
  refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m ↦ ?_)).trans
    Filter.liminf_le_limsup
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m)
    (sSup_le fun z₁ hz₁ ↦ le_sInf fun z₂ hz₂ ↦ ?_)
  obtain ⟨γ₁, rfl, h₁⟩ := mem_lowerShiftSet.mp hz₁
  obtain ⟨γ₂, rfl, h₂⟩ := mem_upperShiftSet.mp hz₂
  exact EReal.coe_le_coe_iff.mpr (by linarith [h₁ 0, h₂ 0])

/-- The upper average vertical speed is bounded above by `⊤`. -/
theorem upperAvgSpeed_le_top (g : ℝ → ℝ) : upperAvgSpeed g ≤ ⊤ := le_top

private theorem peelHull_image_equiv (m : ℕ) {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)}
    (he : ∀ p : ℤ × ℤ, intCastPoint (e p) = eℝ (intCastPoint p)) {g g' : ℝ → ℝ}
    (hepi : gridEpigraph g' = e '' gridEpigraph g) :
    peelHull m g' = eℝ '' peelHull m g := by
  have hcoe : (eℝ.toAffineMap : (ℝ × ℝ) → (ℝ × ℝ)) = eℝ := rfl
  have himg : intCastPoint '' peelIter m (gridEpigraph g') =
      eℝ '' (intCastPoint '' peelIter m (gridEpigraph g)) := by
    rw [hepi, peelIter_image_equiv he, ← image_comp, ← image_comp]
    exact image_congr fun p _ ↦ he p
  rw [peelHull_def, peelHull_def, himg, ← hcoe, ← eℝ.toAffineMap.image_convexHull]

/-- Horizontal integer translation equivariance of `peelCurve`. -/
theorem peelCurve_comp_add_int (m : ℕ) (g : ℝ → ℝ) (k : ℤ) (x : ℝ) :
    peelCurve m (fun u ↦ g (u + (k : ℝ))) x = peelCurve m g (x + (k : ℝ)) := by
  let eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (intCastPoint (-k, 0))
  have hhull := peelHull_image_equiv m (e := Equiv.addRight (-k, 0)) (eℝ := eℝ)
    (fun p ↦ by simp [eℝ, intCastPoint_add, add_comm])
    (g := g) (g' := fun u ↦ g (u + (k : ℝ))) (by
      ext p; simp only [mem_gridEpigraph, mem_image]
      refine ⟨fun hp ↦ ⟨(p.1 + k, p.2), by simpa [Int.cast_add] using hp, ?_⟩, ?_⟩
      · change (p.1 + k + -k, p.2 + 0) = p; exact Prod.ext (by ring) (by simp)
      · rintro ⟨q, hq, rfl⟩
        change g (((q.1 + -k : ℤ) : ℝ) + (k : ℝ)) ≤ ((q.2 + 0 : ℤ) : ℝ)
        simpa [Int.cast_add, add_assoc] using hq)
  rw [peelCurve_apply, peelCurve_apply]
  congr 1; ext y; simp only [mem_ofPred, hhull, mem_image]
  constructor
  · rintro ⟨⟨u₁, u₂⟩, hu, hxy⟩
    simp only [eℝ, AffineEquiv.constVAdd_apply, vadd_eq_add, intCastPoint_def, Int.cast_neg,
      Int.cast_zero, Prod.mk_add_mk, zero_add, Prod.mk.injEq] at hxy
    rwa [show u₁ = x + (k : ℝ) by linarith [hxy.1], hxy.2] at hu
  · intro hy
    refine ⟨(x + (k : ℝ), y), hy, ?_⟩
    simp only [eℝ, AffineEquiv.constVAdd_apply, vadd_eq_add, intCastPoint_def, Int.cast_neg,
      Int.cast_zero, Prod.mk_add_mk, zero_add]
    exact Prod.ext (by ring) rfl

private theorem csInf_image_add_const {A : Set ℝ} (hA : A.Nonempty) (hbdd : BddBelow A) (c : ℝ) :
    sInf ((· + c) '' A) = sInf A + c := by
  have hbdd' : BddBelow ((· + c) '' A) :=
    ⟨sInf A + c, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (csInf_le hbdd ha) c⟩
  refine le_antisymm ?_ (le_csInf (hA.image _) ?_)
  · linarith [le_csInf hA fun a ha ↦ sub_le_iff_le_add.mpr (csInf_le hbdd' ⟨a, ha, rfl⟩)]
  · rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (csInf_le hbdd ha) c

/-- Affine integer shear `(x, y) ↦ (x, y + z x + w)` equivariance of `peelCurve` for convex `g`. -/
theorem peelCurve_add_int_linear (m : ℕ) {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (z w : ℤ) (x : ℝ) :
    peelCurve m (fun u ↦ g u + (z : ℝ) * u + (w : ℝ)) x =
      peelCurve m g x + (z : ℝ) * x + (w : ℝ) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p ↦ (p.1, p.2 + z * p.1 + w)
      invFun := fun p ↦ (p.1, p.2 - z * p.1 - w)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring) }
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2 + (z : ℝ) * q.1)
      invFun := fun q ↦ (q.1, q.2 - (z : ℝ) * q.1)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring)
      map_smul' := fun c ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring) }
  let eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
    L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (0, (w : ℝ)))
  have hepi : gridEpigraph (fun u ↦ g u + (z : ℝ) * u + (w : ℝ)) = e '' gridEpigraph g := by
    ext p; simp only [mem_gridEpigraph, mem_image]; constructor
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [e, Equiv.coe_fn_symm_mk, Int.cast_sub, Int.cast_mul]; linarith
    · rintro ⟨q, hq, rfl⟩
      simp only [e, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul]; linarith
  have hhull := peelHull_image_equiv m (e := e) (eℝ := eℝ)
    (fun ⟨_, _⟩ ↦ Prod.ext (by simp [e, eℝ, L]) (by simp [e, eℝ, L]; ring)) hepi
  let c : ℝ := (z : ℝ) * x + (w : ℝ)
  have hfib : { y : ℝ | (x, y) ∈ peelHull m (fun u ↦ g u + (z : ℝ) * u + (w : ℝ)) } =
      (· + c) '' { y₀ : ℝ | (x, y₀) ∈ peelHull m g } := by
    ext y; simp only [mem_ofPred, hhull, mem_image]; constructor
    · rintro ⟨⟨u₁, u₂⟩, hu, hxy⟩
      change (0 + u₁, (w : ℝ) + (u₂ + (z : ℝ) * u₁)) = (x, y) at hxy
      rw [Prod.mk.injEq] at hxy
      have hu₁ : u₁ = x := by linarith [hxy.1]
      subst hu₁; exact ⟨u₂, hu, by dsimp [c]; linarith [hxy.2]⟩
    · rintro ⟨y₀, hy₀, rfl⟩
      refine ⟨(x, y₀), hy₀, ?_⟩
      change (0 + x, (w : ℝ) + (y₀ + (z : ℝ) * x)) = (x, y₀ + c)
      exact Prod.ext (zero_add x) (by dsimp [c]; ring)
  rw [peelCurve_apply, peelCurve_apply, hfib,
    csInf_image_add_const (nonempty_fiber_peelHull m g x) (bddBelow_fiber_peelHull hg m x)]
  dsimp [c]; ring

/-- Vertical integer translation equivariance of `peelCurve` for convex `g`. -/
theorem peelCurve_add_int (m : ℕ) {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (k : ℤ) (x : ℝ) :
    peelCurve m (fun u ↦ g u + (k : ℝ)) x = peelCurve m g x + (k : ℝ) := by
  simpa using peelCurve_add_int_linear m hg 0 k x

/-- Horizontal reflection equivariance of `peelCurve`. -/
theorem peelCurve_comp_neg (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    peelCurve m (fun u ↦ g (-u)) x = peelCurve m g (-x) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p ↦ (-p.1, p.2), invFun := fun p ↦ (-p.1, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (-q.1, q.2), invFun := fun q ↦ (-q.1, q.2)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl
      map_smul' := fun c ⟨_, _⟩ ↦ Prod.ext (by simp) rfl
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hepi : gridEpigraph (fun u ↦ g (-u)) = e '' gridEpigraph g := by
    ext p; simp only [mem_gridEpigraph, mem_image, e, Equiv.coe_fn_mk]
    exact ⟨fun hp ↦ ⟨(-p.1, p.2), by simpa using hp, by simp⟩,
      by rintro ⟨q, hq, rfl⟩; simpa using hq⟩
  have hhull := peelHull_image_equiv m (e := e) (eℝ := L.toAffineEquiv)
    (fun ⟨_, _⟩ ↦ Prod.ext (by simp [e, L]) (by simp [e, L])) hepi
  rw [peelCurve_apply, peelCurve_apply]
  congr 1; ext y; simp only [mem_ofPred, hhull, mem_image]
  constructor
  · rintro ⟨⟨u₁, u₂⟩, hu, hxy⟩
    change (-u₁, u₂) = (x, y) at hxy
    rw [Prod.mk.injEq] at hxy
    rwa [show u₁ = -x by linarith [hxy.1], hxy.2] at hu
  · intro hy
    exact ⟨(-x, y), hy, Prod.ext (neg_neg x) rfl⟩

/-- One-sided offset monotonicity of `peelCurve`: if `g - C ≤ h` with `g` convex, then
`peelCurve m g - ⌈C⌉ ≤ peelCurve m h` for every step `m`. -/
theorem peelCurve_sub_le_of_sub_le {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {C : ℝ}
    (hgh : ∀ x, g x - C ≤ h x) (m : ℕ) (x : ℝ) :
    peelCurve m g x - (⌈C⌉ : ℝ) ≤ peelCurve m h x := by
  let k : ℤ := ⌈C⌉
  have hgk : ConvexOn ℝ univ (fun u ↦ g u + ((-k : ℤ) : ℝ)) := hg.add_const ((-k : ℤ) : ℝ)
  have hdom : ∀ u : ℝ, g u + ((-k : ℤ) : ℝ) ≤ h u := fun u ↦ by
    have hk : C ≤ (k : ℝ) := Int.le_ceil C
    push_cast; linarith [hgh u]
  have hmono := peelCurve_mono hgk hdom m x
  rw [peelCurve_add_int m hg (-k) x] at hmono
  simpa [k, sub_eq_add_neg] using hmono

private theorem liminf_div_le_of_le_add {u₁ u₂ : ℕ → EReal} {K : ℝ}
    (h : ∀ m : ℕ, u₁ m ≤ (K : EReal) + u₂ m) :
    Filter.liminf (fun m : ℕ ↦ u₁ m / (m : EReal)) Filter.atTop ≤
      Filter.liminf (fun m : ℕ ↦ u₂ m / (m : EReal)) Filter.atTop := by
  let v : ℕ → EReal := fun m ↦ (K : EReal) / (m : EReal)
  let w : ℕ → EReal := fun m ↦ u₂ m / (m : EReal)
  have hv0 : Filter.limsup v Filter.atTop = 0 :=
    (EReal.tendsto_const_div_atTop_nhds_zero_nat (EReal.coe_ne_bot K)
      (EReal.coe_ne_top K)).limsup_eq
  have hdiv : ∀ m : ℕ, u₁ m / (m : EReal) ≤ v m + w m := fun m ↦ by
    rw [← EReal.add_div_of_nonneg_right (Nat.cast_nonneg' m)]
    exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) (h m)
  calc
    Filter.liminf (fun m : ℕ ↦ u₁ m / (m : EReal)) Filter.atTop
      ≤ Filter.liminf (v + w) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hdiv)
    _ ≤ Filter.limsup v Filter.atTop + Filter.liminf w Filter.atTop :=
        EReal.liminf_add_le (Or.inl (by simp [hv0])) (Or.inl (by simp [hv0]))
    _ = Filter.liminf w Filter.atTop := by rw [hv0, zero_add]

private theorem limsup_div_le_of_le_add {u₁ u₂ : ℕ → EReal} {K : ℝ}
    (h : ∀ m : ℕ, u₁ m ≤ (K : EReal) + u₂ m) :
    Filter.limsup (fun m : ℕ ↦ u₁ m / (m : EReal)) Filter.atTop ≤
      Filter.limsup (fun m : ℕ ↦ u₂ m / (m : EReal)) Filter.atTop := by
  let v : ℕ → EReal := fun m ↦ (K : EReal) / (m : EReal)
  let w : ℕ → EReal := fun m ↦ u₂ m / (m : EReal)
  have hv0 : Filter.limsup v Filter.atTop = 0 :=
    (EReal.tendsto_const_div_atTop_nhds_zero_nat (EReal.coe_ne_bot K)
      (EReal.coe_ne_top K)).limsup_eq
  have hdiv : ∀ m : ℕ, u₁ m / (m : EReal) ≤ v m + w m := fun m ↦ by
    rw [← EReal.add_div_of_nonneg_right (Nat.cast_nonneg' m)]
    exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) (h m)
  calc
    Filter.limsup (fun m : ℕ ↦ u₁ m / (m : EReal)) Filter.atTop
      ≤ Filter.limsup (v + w) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hdiv)
    _ ≤ Filter.limsup v Filter.atTop + Filter.limsup w Filter.atTop :=
        EReal.limsup_add_le (Or.inl (by simp [hv0])) (Or.inl (by simp [hv0]))
    _ = Filter.limsup w Filter.atTop := by rw [hv0, zero_add]

/-- Sandwich comparison of lower average speeds under two-sided bounded vertical offset. -/
theorem lowerAvgSpeed_le_of_sub_le {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {C₁ C₂ : ℝ}
    (hgh : ∀ x, g x - C₁ ≤ h x) (hhg : ∀ x, h x - C₂ ≤ g x) :
    lowerAvgSpeed g ≤ lowerAvgSpeed h := by
  let K : ℝ := (⌈C₁⌉ : ℝ) + C₂
  rw [lowerAvgSpeed_def, lowerAvgSpeed_def]
  refine liminf_div_le_of_le_add (K := K) fun m ↦ sSup_le fun z hz ↦ ?_
  obtain ⟨γ, rfl, hγ⟩ := mem_lowerShiftSet.mp hz
  have hmem : ((γ - K : ℝ) : EReal) ∈ lowerShiftSet m h := mem_lowerShiftSet.mpr ⟨γ - K, rfl,
    fun x ↦ by linarith [hhg x, hγ x, peelCurve_sub_le_of_sub_le hg hgh m x]⟩
  have hle := add_le_add_right (le_sSup hmem) (K : EReal)
  rwa [← EReal.coe_add, add_sub_cancel] at hle

/-- Sandwich comparison of upper average speeds under two-sided bounded vertical offset. -/
theorem upperAvgSpeed_le_of_sub_le {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {C₁ C₂ : ℝ}
    (hgh : ∀ x, g x - C₁ ≤ h x) (hhg : ∀ x, h x - C₂ ≤ g x) :
    upperAvgSpeed g ≤ upperAvgSpeed h := by
  let K : ℝ := (⌈C₁⌉ : ℝ) + C₂
  rw [upperAvgSpeed_def, upperAvgSpeed_def]
  refine limsup_div_le_of_le_add (K := K) fun m ↦ ?_
  rw [EReal.add_sInf_coe]
  refine le_iInf₂ fun z hz ↦ ?_
  obtain ⟨γ, rfl, hγ⟩ := mem_upperShiftSet.mp hz
  rw [← EReal.coe_add]
  exact sInf_le (mem_upperShiftSet.mpr ⟨K + γ, rfl,
    fun x ↦ by linarith [hhg x, hγ x, peelCurve_sub_le_of_sub_le hg hgh m x]⟩)

/-- Two convex curves at bounded vertical distance have equal lower average speeds. -/
theorem lowerAvgSpeed_eq_of_bdd_diff {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hh : ConvexOn ℝ univ h) {C₁ C₂ : ℝ} (hgh : ∀ x, g x - C₁ ≤ h x)
    (hhg : ∀ x, h x - C₂ ≤ g x) : lowerAvgSpeed g = lowerAvgSpeed h :=
  le_antisymm (lowerAvgSpeed_le_of_sub_le hg hgh hhg) (lowerAvgSpeed_le_of_sub_le hh hhg hgh)

/-- Two convex curves at bounded vertical distance have equal upper average speeds. -/
theorem upperAvgSpeed_eq_of_bdd_diff {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hh : ConvexOn ℝ univ h) {C₁ C₂ : ℝ} (hgh : ∀ x, g x - C₁ ≤ h x)
    (hhg : ∀ x, h x - C₂ ≤ g x) : upperAvgSpeed g = upperAvgSpeed h :=
  le_antisymm (upperAvgSpeed_le_of_sub_le hg hgh hhg) (upperAvgSpeed_le_of_sub_le hh hhg hgh)

/-- Lower average vertical speed is invariant under horizontal translation by any integer `k`. -/
theorem lowerAvgSpeed_comp_add_int (g : ℝ → ℝ) (k : ℤ) :
    lowerAvgSpeed (fun x ↦ g (x + (k : ℝ))) = lowerAvgSpeed g := by
  rw [lowerAvgSpeed_def, lowerAvgSpeed_def]; congr 1; ext m; congr 2; ext z
  simp only [mem_lowerShiftSet, peelCurve_comp_add_int]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ by simpa using h (x - (k : ℝ)), fun h x ↦ h (x + (k : ℝ))⟩

/-- Upper average vertical speed is invariant under horizontal translation by any integer `k`. -/
theorem upperAvgSpeed_comp_add_int (g : ℝ → ℝ) (k : ℤ) :
    upperAvgSpeed (fun x ↦ g (x + (k : ℝ))) = upperAvgSpeed g := by
  rw [upperAvgSpeed_def, upperAvgSpeed_def]; congr 1; ext m; congr 2; ext z
  simp only [mem_upperShiftSet, peelCurve_comp_add_int]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ by simpa using h (x - (k : ℝ)), fun h x ↦ h (x + (k : ℝ))⟩

/-- Lower average vertical speed of a convex curve is invariant under any vertical shift `γ`. -/
theorem lowerAvgSpeed_add_const {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (γ : ℝ) :
    lowerAvgSpeed (fun x ↦ g x + γ) = lowerAvgSpeed g :=
  lowerAvgSpeed_eq_of_bdd_diff (hg.add_const γ) hg (C₁ := γ) (C₂ := -γ)
    (fun _ ↦ by linarith) (fun _ ↦ by linarith)

/-- Upper average vertical speed of a convex curve is invariant under any vertical shift `γ`. -/
theorem upperAvgSpeed_add_const {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (γ : ℝ) :
    upperAvgSpeed (fun x ↦ g x + γ) = upperAvgSpeed g :=
  upperAvgSpeed_eq_of_bdd_diff (hg.add_const γ) hg (C₁ := γ) (C₂ := -γ)
    (fun _ ↦ by linarith) (fun _ ↦ by linarith)

/-- Lower average vertical speed is invariant under horizontal reflection `x ↦ -x`. -/
theorem lowerAvgSpeed_comp_neg (g : ℝ → ℝ) :
    lowerAvgSpeed (fun x ↦ g (-x)) = lowerAvgSpeed g := by
  rw [lowerAvgSpeed_def, lowerAvgSpeed_def]; congr 1; ext m; congr 2; ext z
  simp only [mem_lowerShiftSet, peelCurve_comp_neg]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ by simpa using h (-x), fun h x ↦ h (-x)⟩

/-- Upper average vertical speed is invariant under horizontal reflection `x ↦ -x`. -/
theorem upperAvgSpeed_comp_neg (g : ℝ → ℝ) :
    upperAvgSpeed (fun x ↦ g (-x)) = upperAvgSpeed g := by
  rw [upperAvgSpeed_def, upperAvgSpeed_def]; congr 1; ext m; congr 2; ext z
  simp only [mem_upperShiftSet, peelCurve_comp_neg]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ by simpa using h (-x), fun h x ↦ h (-x)⟩

/-- Combined horizontal integer-translation and vertical real-translation invariance of lower and
upper average vertical speeds for convex `g`. -/
theorem prop_invariant_translations {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (k : ℤ) (γ : ℝ) :
    (lowerAvgSpeed (fun x ↦ g (x + (k : ℝ))) = lowerAvgSpeed g ∧
      upperAvgSpeed (fun x ↦ g (x + (k : ℝ))) = upperAvgSpeed g) ∧
    (lowerAvgSpeed (fun x ↦ g x + γ) = lowerAvgSpeed g ∧
      upperAvgSpeed (fun x ↦ g x + γ) = upperAvgSpeed g) :=
  ⟨⟨lowerAvgSpeed_comp_add_int g k, upperAvgSpeed_comp_add_int g k⟩,
   ⟨lowerAvgSpeed_add_const hg γ, upperAvgSpeed_add_const hg γ⟩⟩

/-! ### 4. Horizontal Grid Period of Rational-Coefficient Parabolas -/

/-- Periodicity predicate stating that `1 ≤ H` and some lattice shear
`(x, y) ↦ (x + H, z x + y + w)` (`z, w : ℤ`) preserves `y = a x² + b x + c`. -/
def IsParabolaGridPeriod (a b : ℚ) (c : ℝ) (H : ℕ) : Prop :=
  1 ≤ H ∧ ∃ z w : ℤ, ∀ x y : ℝ,
    y = (a : ℝ) * x ^ 2 + (b : ℝ) * x + c ↔
      (z : ℝ) * x + y + (w : ℝ) =
        (a : ℝ) * (x + (H : ℝ)) ^ 2 + (b : ℝ) * (x + (H : ℝ)) + c

/-- Unfolded definition of `IsParabolaGridPeriod`. -/
theorem isParabolaGridPeriod_def (a b : ℚ) (c : ℝ) (H : ℕ) :
    IsParabolaGridPeriod a b c H =
      (1 ≤ H ∧ ∃ z w : ℤ, ∀ x y : ℝ,
        y = (a : ℝ) * x ^ 2 + (b : ℝ) * x + c ↔
          (z : ℝ) * x + y + (w : ℝ) =
            (a : ℝ) * (x + (H : ℝ)) ^ 2 + (b : ℝ) * (x + (H : ℝ)) + c) := by rfl

/-- Characterization of `IsParabolaGridPeriod` via its existential lattice-shear condition. -/
@[simp] theorem isParabolaGridPeriod_iff {a b : ℚ} {c : ℝ} {H : ℕ} :
    IsParabolaGridPeriod a b c H ↔
      1 ≤ H ∧ ∃ z w : ℤ, ∀ x y : ℝ,
        y = (a : ℝ) * x ^ 2 + (b : ℝ) * x + c ↔
          (z : ℝ) * x + y + (w : ℝ) =
            (a : ℝ) * (x + (H : ℝ)) ^ 2 + (b : ℝ) * (x + (H : ℝ)) + c := by rfl

/-- Every integer shear `(x, y) ↦ (x + H, z x + y + w)` maps `ℤ × ℤ` onto `ℤ × ℤ`. -/
theorem parabolaGridShear_image_univ (H : ℕ) (z w : ℤ) :
    (fun p : ℤ × ℤ ↦ (p.1 + (H : ℤ), z * p.1 + p.2 + w)) '' univ = univ := by
  ext q; simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨(q.1 - (H : ℤ), q.2 - z * (q.1 - (H : ℤ)) - w), Prod.ext (by dsimp; ring) (by dsimp; ring)⟩

/-- Explicit horizontal grid period `H` of the parabola `y = a x² + b x + c` (`a, b ∈ ℚ`). -/
def parabolaHorizPeriod (a b : ℚ) : ℕ :=
  if a.den % 4 = 0 then Nat.lcm (a.den / 2) b.den
  else if a.den % 4 = 2 ∧ b.den % 4 = 2 then Nat.lcm (a.den / 2) (b.den / 2)
  else Nat.lcm a.den b.den

/-- Unfolded formula for `parabolaHorizPeriod`. -/
theorem parabolaHorizPeriod_def (a b : ℚ) :
    parabolaHorizPeriod a b =
      if a.den % 4 = 0 then Nat.lcm (a.den / 2) b.den
      else if a.den % 4 = 2 ∧ b.den % 4 = 2 then Nat.lcm (a.den / 2) (b.den / 2)
      else Nat.lcm a.den b.den := by rfl

/-- Case (i): when `a.den ≡ 0 (mod 4)`, `parabolaHorizPeriod a b = lcm(a.den / 2, b.den)`. -/
theorem parabolaHorizPeriod_of_mod_four_eq_zero {a : ℚ} (ha : a.den % 4 = 0) (b : ℚ) :
    parabolaHorizPeriod a b = Nat.lcm (a.den / 2) b.den := by
  simp [parabolaHorizPeriod_def, ha]

/-- Case (ii): when `a.den ≡ 2 (mod 4)` and `b.den ≡ 2 (mod 4)`,
`parabolaHorizPeriod a b = lcm(a.den / 2, b.den / 2)`. -/
theorem parabolaHorizPeriod_of_mod_four_eq_two {a b : ℚ} (ha : a.den % 4 = 2)
    (hb : b.den % 4 = 2) :
    parabolaHorizPeriod a b = Nat.lcm (a.den / 2) (b.den / 2) := by
  rw [parabolaHorizPeriod_def]; simp [ha, hb]

/-- Case (iii): in all remaining cases, `parabolaHorizPeriod a b = lcm(a.den, b.den)`. -/
theorem parabolaHorizPeriod_of_otherwise {a b : ℚ} (ha0 : a.den % 4 ≠ 0)
    (h2 : ¬ (a.den % 4 = 2 ∧ b.den % 4 = 2)) :
    parabolaHorizPeriod a b = Nat.lcm a.den b.den := by
  rw [parabolaHorizPeriod_def]; simp [ha0, h2]

/-- Either `parabolaHorizPeriod a b` equals `lcm(a.den, b.den)` or that `lcm` is even and
`parabolaHorizPeriod a b = lcm(a.den, b.den) / 2`. -/
theorem parabolaHorizPeriod_eq_lcm_or_div_two (a b : ℚ) :
    parabolaHorizPeriod a b = Nat.lcm a.den b.den ∨
      (Even (Nat.lcm a.den b.den) ∧ parabolaHorizPeriod a b = Nat.lcm a.den b.den / 2) := by
  have hlcm_step : ∀ {L' L : ℕ}, 0 < L' → L' ∣ L → L ∣ 2 * L' →
      L' = L ∨ (Even L ∧ L' = L / 2) := by
    rintro L' L hL' ⟨m, rfl⟩ h2
    have hm2 : m ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hL' (by simpa [mul_comm] using h2)
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [mul_zero, zero_dvd_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2; omega
    · rcases (by have := Nat.le_of_dvd (by decide) hm2; omega : m = 1 ∨ m = 2) with rfl | rfl
      · exact Or.inl (mul_one L').symm
      · exact Or.inr ⟨⟨L', by ring⟩, by omega⟩
  rw [parabolaHorizPeriod_def]
  split_ifs with h4 h22
  · refine hlcm_step (Nat.lcm_pos (by have := a.pos; omega) b.pos) ?_ ?_
    · exact Nat.lcm_dvd (dvd_trans ⟨2, by have := a.pos; omega⟩ (Nat.dvd_lcm_left _ _))
        (Nat.dvd_lcm_right _ _)
    · refine Nat.lcm_dvd ?_ (dvd_trans (Nat.dvd_lcm_right _ _) ⟨2, by ring⟩)
      conv_lhs => rw [show a.den = 2 * (a.den / 2) by have := a.pos; omega]
      exact mul_dvd_mul_left 2 (Nat.dvd_lcm_left _ _)
  · obtain ⟨ha2, hb2⟩ := h22
    refine hlcm_step (Nat.lcm_pos (by omega) (by omega)) ?_ ?_
    · exact Nat.lcm_dvd (dvd_trans ⟨2, by omega⟩ (Nat.dvd_lcm_left _ _))
        (dvd_trans ⟨2, by omega⟩ (Nat.dvd_lcm_right _ _))
    · refine Nat.lcm_dvd ?_ ?_
      · conv_lhs => rw [show a.den = 2 * (a.den / 2) by omega]
        exact mul_dvd_mul_left 2 (Nat.dvd_lcm_left _ _)
      · conv_lhs => rw [show b.den = 2 * (b.den / 2) by omega]
        exact mul_dvd_mul_left 2 (Nat.dvd_lcm_right _ _)
  · exact Or.inl rfl

private theorem isParabolaGridPeriod_iff_rat {a b : ℚ} {c : ℝ} {H : ℕ} :
    IsParabolaGridPeriod a b c H ↔
      1 ≤ H ∧ ∃ z w : ℤ,
        (z : ℚ) = 2 * a * (H : ℚ) ∧ (w : ℚ) = a * (H : ℚ) ^ 2 + b * (H : ℚ) := by
  rw [isParabolaGridPeriod_iff]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ exists_congr fun w ↦ ⟨fun h ↦ ?_, ?_⟩
  · have h0 := (h 0 c).mp (by ring)
    have hwR : (w : ℝ) = (a : ℝ) * (H : ℝ) ^ 2 + (b : ℝ) * (H : ℝ) := by linarith
    have hwQ : (w : ℚ) = a * (H : ℚ) ^ 2 + b * (H : ℚ) :=
      Rat.cast_injective (by exact_mod_cast hwR)
    have h1 := (h 1 ((a : ℝ) + (b : ℝ) + c)).mp (by ring)
    have hzR : (z : ℝ) = 2 * (a : ℝ) * (H : ℝ) := by linarith
    exact ⟨Rat.cast_injective (by exact_mod_cast hzR), hwQ⟩
  · rintro ⟨hzQ, hwQ⟩ x y
    have hzR : (z : ℝ) = 2 * (a : ℝ) * (H : ℝ) := by exact_mod_cast hzQ
    have hwR : (w : ℝ) = (a : ℝ) * (H : ℝ) ^ 2 + (b : ℝ) * (H : ℝ) := by exact_mod_cast hwQ
    rw [hzR, hwR]
    exact ⟨fun hy ↦ by rw [hy]; ring, fun hy ↦ by linarith [show
      (a : ℝ) * (x + (H : ℝ)) ^ 2 + (b : ℝ) * (x + (H : ℝ)) =
        (a : ℝ) * x ^ 2 + (b : ℝ) * x + 2 * (a : ℝ) * (H : ℝ) * x +
          (a : ℝ) * (H : ℝ) ^ 2 + (b : ℝ) * (H : ℝ) by ring]⟩

private theorem exists_int_eq_div_iff {n : ℤ} {d : ℕ} (hd : 0 < d) :
    (∃ m : ℤ, (m : ℚ) = (n : ℚ) / (d : ℚ)) ↔ (d : ℤ) ∣ n := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; push_cast; field_simp⟩⟩
  have hmul : (m : ℚ) * (d : ℚ) = (n : ℚ) := (eq_div_iff hdQ).mp hm
  exact_mod_cast (mul_comm (m : ℚ) (d : ℚ) ▸ hmul).symm

private theorem exists_zw_iff_dvd (a b : ℚ) (H : ℕ) :
    (∃ z w : ℤ, (z : ℚ) = 2 * a * (H : ℚ) ∧ (w : ℚ) = a * (H : ℚ) ^ 2 + b * (H : ℚ)) ↔
      a.den ∣ 2 * H ∧
        (2 * (b.den : ℤ)) ∣
          (a.num * (((2 * H) / a.den : ℕ) : ℤ)) * (H : ℤ) * (b.den : ℤ) +
            2 * b.num * (H : ℤ) := by
  set q₀ : ℕ := (2 * H) / a.den
  have haQ : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have hbQ : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.pos.ne'
  have ha_div : a = (a.num : ℚ) / (a.den : ℚ) := a.num_div_den.symm
  have hb_div : b = (b.num : ℚ) / (b.den : ℚ) := b.num_div_den.symm
  have hz_eq : ∀ z : ℤ, (z : ℚ) = 2 * a * (H : ℚ) ↔ z * (a.den : ℤ) = 2 * a.num * (H : ℤ) := by
    intro z
    have hrew : 2 * a * (H : ℚ) = ((2 * a.num * (H : ℤ) : ℤ) : ℚ) / (a.den : ℚ) := by
      conv_lhs => rw [ha_div]
      push_cast; ring
    rw [hrew, eq_div_iff haQ]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hw_eq : ∀ z : ℤ, (z : ℚ) = 2 * a * (H : ℚ) →
      a * (H : ℚ) ^ 2 + b * (H : ℚ) =
        ((z * (H : ℤ) * (b.den : ℤ) + 2 * b.num * (H : ℤ) : ℤ) : ℚ) /
          (((2 * b.den : ℕ) : ℚ)) := fun z hz ↦ by
    have haH : a * (H : ℚ) ^ 2 = (z : ℚ) * (H : ℚ) / 2 := by rw [hz]; ring
    rw [haH]; conv_lhs => rw [hb_div]
    push_cast; field_simp
  constructor
  · rintro ⟨z, w, hz, hw⟩
    have hzZ := (hz_eq z).mp hz
    have hdvd2H : a.den ∣ 2 * H := by
      have hdvdZ : ((a.den : ℕ) : ℤ) ∣ 2 * a.num * (H : ℤ) := ⟨z, by linarith⟩
      have hdvdN : a.den ∣ a.num.natAbs * (2 * H) := by
        simpa [Int.natAbs_mul, mul_left_comm, mul_assoc] using Int.natCast_dvd.mp hdvdZ
      exact a.reduced.symm.dvd_of_dvd_mul_left hdvdN
    have hqZ : (a.den : ℤ) * (q₀ : ℤ) = 2 * (H : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd2H
    have hzeq : z = a.num * (q₀ : ℤ) := mul_right_cancel₀ (b := (a.den : ℤ))
      (by exact_mod_cast a.pos.ne') (by rw [hzZ]; linear_combination a.num * hqZ.symm)
    rw [hw_eq z hz, hzeq] at hw
    exact ⟨hdvd2H, by simpa [Nat.cast_mul] using
      (exists_int_eq_div_iff (Nat.mul_pos zero_lt_two b.pos)).mp ⟨w, hw⟩⟩
  · rintro ⟨hdvd2H, hdvd_w⟩
    have hqZ : (a.den : ℤ) * (q₀ : ℤ) = 2 * (H : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd2H
    have hz : ((a.num * (q₀ : ℤ) : ℤ) : ℚ) = 2 * a * (H : ℚ) :=
      (hz_eq _).mpr (by linear_combination a.num * hqZ)
    obtain ⟨w, hw⟩ := (exists_int_eq_div_iff (Nat.mul_pos zero_lt_two b.pos)).mpr
      (by simpa [Nat.cast_mul] using hdvd_w)
    exact ⟨a.num * (q₀ : ℤ), w, hz, by rwa [hw_eq _ hz]⟩

private theorem w_dvd_iff_b_den_dvd_of_even (b : ℚ) (H : ℕ) {z : ℤ}
    (hev : (2 : ℤ) ∣ z * (H : ℤ)) :
    (2 * (b.den : ℤ)) ∣ z * (H : ℤ) * (b.den : ℤ) + 2 * b.num * (H : ℤ) ↔ b.den ∣ H := by
  obtain ⟨m, hm⟩ := hev
  rw [show z * (H : ℤ) * (b.den : ℤ) + 2 * b.num * (H : ℤ) =
      (2 * (b.den : ℤ)) * m + 2 * (b.num * (H : ℤ)) by rw [hm]; ring,
    dvd_add_right (dvd_mul_right _ m), mul_dvd_mul_iff_left (by norm_num), Int.natCast_dvd]
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨fun h ↦ b.reduced.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩

private theorem odd_num_of_even_den {r : ℚ} (h : 2 ∣ r.den) : Odd r.num := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  rintro ⟨k, hk⟩
  have h2n : 2 ∣ r.num.natAbs := ⟨k.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
  have : 2 ∣ 1 := r.reduced ▸ Nat.dvd_gcd h2n h
  omega

private theorem odd_natCast_int {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨m, rfl⟩ := hn; exact ⟨m, by push_cast; ring⟩

private theorem isParabolaGridPeriod_iff_dvd {a b : ℚ} {c : ℝ} {H : ℕ} :
    IsParabolaGridPeriod a b c H ↔ 1 ≤ H ∧ parabolaHorizPeriod a b ∣ H := by
  rw [isParabolaGridPeriod_iff_rat, exists_zw_iff_dvd, parabolaHorizPeriod_def]
  set q₀ : ℕ := (2 * H) / a.den
  let z : ℤ := a.num * (q₀ : ℤ)
  refine and_congr_right fun _ ↦ ?_
  by_cases ha4 : a.den % 4 = 0
  · simp only [ha4, ↓reduceIte, Nat.lcm_dvd_iff]
    have ha_iff : a.den ∣ 2 * H ↔ a.den / 2 ∣ H := by
      conv_lhs => rw [show a.den = 2 * (a.den / 2) by have := a.pos; omega]
      exact mul_dvd_mul_iff_left (by decide)
    rw [ha_iff]; refine and_congr_right fun hH ↦ ?_
    have hevH : (2 : ℤ) ∣ (H : ℤ) := by exact_mod_cast dvd_trans (by omega : 2 ∣ a.den / 2) hH
    exact w_dvd_iff_b_den_dvd_of_even b H (hevH.mul_left z)
  · simp only [ha4, ↓reduceIte]
    by_cases ha2 : a.den % 4 = 2
    · have had : a.den = 2 * (a.den / 2) := by omega
      have ha_iff : a.den ∣ 2 * H ↔ a.den / 2 ∣ H := by
        conv_lhs => rw [had]
        exact mul_dvd_mul_iff_left (by decide)
      have ha_odd : Odd a.num := odd_num_of_even_den ⟨a.den / 2, had⟩
      have hzH_odd_of : a.den / 2 ∣ H → Odd H → Odd (z * (H : ℤ)) := by
        rintro ⟨q, hq⟩ hHodd
        have h2H : 2 * H = a.den * q := by
          calc
            2 * H = (2 * (a.den / 2)) * q := by rw [hq]; ring
            _ = a.den * q := by rw [← had]
        have hqeq : q₀ = q := by change (2 * H) / a.den = q; rw [h2H, Nat.mul_div_right _ a.pos]
        have hq_odd : Odd q := by
          rcases Nat.even_or_odd q with ⟨m, rfl⟩ | hqo
          · exact False.elim ((Nat.not_even_iff_odd.mpr hHodd) ⟨(a.den / 2) * m, by rw [hq]; ring⟩)
          · exact hqo
        exact (ha_odd.mul (hqeq ▸ odd_natCast_int hq_odd)).mul (odd_natCast_int hHodd)
      by_cases hb2 : b.den % 4 = 2
      · simp only [ha2, hb2, and_self, ↓reduceIte, Nat.lcm_dvd_iff]
        rw [ha_iff]; refine and_congr_right fun huH ↦ ?_
        have hbd : b.den = 2 * (b.den / 2) := by omega
        rcases Nat.even_or_odd H with ⟨k, rfl⟩ | hHodd
        · have hevH : (2 : ℤ) ∣ (((k + k : ℕ) : ℤ)) := ⟨(k : ℤ), by push_cast; ring⟩
          rw [w_dvd_iff_b_den_dvd_of_even b (k + k) (hevH.mul_left z)]
          have hcop2v : Nat.Coprime 2 (b.den / 2) :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          exact ⟨fun hbH ↦ dvd_trans ⟨2, by omega⟩ hbH,
            fun hvH ↦ hbd ▸ hcop2v.mul_dvd_of_dvd_of_dvd ⟨k, by omega⟩ hvH⟩
        · have hzH_odd := hzH_odd_of huH hHodd
          have hb_odd : Odd b.num := odd_num_of_even_den ⟨b.den / 2, hbd⟩
          have hHZ : Odd (H : ℤ) := odd_natCast_int hHodd
          have hvZ : Odd ((b.den / 2 : ℕ) : ℤ) := odd_natCast_int (Nat.odd_iff.mpr (by omega))
          have hbdZ : (b.den : ℤ) = 2 * ((b.den / 2 : ℕ) : ℤ) := by exact_mod_cast hbd
          rw [hbdZ, show z * (H : ℤ) * (2 * ((b.den / 2 : ℕ) : ℤ)) + 2 * b.num * (H : ℤ) =
            2 * (z * (H : ℤ) * ((b.den / 2 : ℕ) : ℤ) + b.num * (H : ℤ)) by ring,
            mul_dvd_mul_iff_left (by norm_num)]
          have hcop2 : IsCoprime (2 : ℤ) (((b.den / 2 : ℕ) : ℤ)) := by
            exact_mod_cast Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have h2_auto : (2 : ℤ) ∣ z * (H : ℤ) * ((b.den / 2 : ℕ) : ℤ) + b.num * (H : ℤ) :=
            even_iff_two_dvd.mp ((hzH_odd.mul hvZ).add_odd (hb_odd.mul hHZ))
          have hv_iff : (((b.den / 2 : ℕ) : ℤ)) ∣ b.num * (H : ℤ) ↔ b.den / 2 ∣ H := by
            rw [Int.natCast_dvd]; simp only [Int.natAbs_mul, Int.natAbs_natCast]
            have hcop_vb : Nat.Coprime (b.den / 2) b.num.natAbs :=
              b.reduced.symm.coprime_dvd_left ⟨2, by omega⟩
            exact ⟨fun h ↦ hcop_vb.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩
          exact ⟨fun hd ↦ hv_iff.mp ((dvd_add_right (dvd_mul_left _ _)).mp
              (dvd_trans (dvd_mul_left _ 2) hd)),
            fun hvH ↦ hcop2.mul_dvd h2_auto
              (dvd_add (dvd_mul_left _ _) (hv_iff.mpr hvH))⟩
      · simp only [ha2, hb2, and_false, ↓reduceIte, Nat.lcm_dvd_iff]
        have hcop2u : Nat.Coprime 2 (a.den / 2) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        constructor
        · rintro ⟨hdvd2H, hd⟩
          have huH : a.den / 2 ∣ H := ha_iff.mp hdvd2H
          have hevH : 2 ∣ H := by
            rcases Nat.even_or_odd H with ⟨k, rfl⟩ | hHodd
            · exact ⟨k, by omega⟩
            · exfalso
              have hzH_odd := hzH_odd_of huH hHodd
              have hHZ : Odd (H : ℤ) := odd_natCast_int hHodd
              by_cases hb_even : 2 ∣ b.den
              · have h4Z : (4 : ℤ) ∣ (b.den : ℤ) := by exact_mod_cast (by omega : 4 ∣ b.den)
                have h4rhs : (4 : ℤ) ∣ 2 * (b.num * (H : ℤ)) := by
                  simpa [mul_assoc] using (dvd_add_right (h4Z.mul_left (z * (H : ℤ)))).mp
                    (dvd_trans (dvd_trans h4Z (dvd_mul_left _ 2)) hd)
                have h2bH : (2 : ℤ) ∣ b.num * (H : ℤ) :=
                  (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp
                    (by simpa [show (4 : ℤ) = 2 * 2 by norm_num] using h4rhs)
                exact Int.not_even_iff_odd.mpr ((odd_num_of_even_den hb_even).mul hHZ)
                  (even_iff_two_dvd.mpr h2bH)
              · have hbd_odd : Odd (b.den : ℤ) := odd_natCast_int (Nat.odd_iff.mpr (by omega))
                have hsum_odd : Odd (z * (H : ℤ) * (b.den : ℤ) + 2 * b.num * (H : ℤ)) :=
                  (hzH_odd.mul hbd_odd).add_even ⟨b.num * (H : ℤ), by ring⟩
                exact Int.not_even_iff_odd.mpr hsum_odd
                  (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 _) hd))
          have haH : a.den ∣ H := had ▸ hcop2u.mul_dvd_of_dvd_of_dvd hevH huH
          have hevHZ : (2 : ℤ) ∣ (H : ℤ) := by exact_mod_cast hevH
          exact ⟨haH, (w_dvd_iff_b_den_dvd_of_even b H (hevHZ.mul_left z)).mp hd⟩
        · rintro ⟨haH, hbH⟩
          have hevHZ : (2 : ℤ) ∣ (H : ℤ) := by
            exact_mod_cast dvd_trans ⟨a.den / 2, had⟩ haH
          exact ⟨dvd_trans haH (dvd_mul_left H 2),
            (w_dvd_iff_b_den_dvd_of_even b H (hevHZ.mul_left z)).mpr hbH⟩
    · simp only [ha2, false_and, ↓reduceIte, Nat.lcm_dvd_iff]
      have hcop : Nat.Coprime a.den 2 :=
        Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      have ha_iff : a.den ∣ 2 * H ↔ a.den ∣ H :=
        ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 2⟩
      rw [ha_iff]; refine and_congr_right fun ⟨q, hq⟩ ↦ ?_
      have hqeq : q₀ = 2 * q := by
        change (2 * H) / a.den = 2 * q
        rw [show 2 * H = a.den * (2 * q) by rw [hq]; ring, Nat.mul_div_right _ a.pos]
      have hev : (2 : ℤ) ∣ z * (H : ℤ) :=
        ⟨a.num * (q : ℤ) * (H : ℤ),
          by change a.num * (q₀ : ℤ) * (H : ℤ) = _; rw [hqeq]; push_cast; ring⟩
      exact w_dvd_iff_b_den_dvd_of_even b H hev

private theorem parabolaHorizPeriod_pos (a b : ℚ) : 0 < parabolaHorizPeriod a b := by
  rw [parabolaHorizPeriod_def]
  split_ifs with ha4 h22
  · exact Nat.lcm_pos (by have := a.pos; omega) b.pos
  · exact Nat.lcm_pos (by omega) (by omega)
  · exact Nat.lcm_pos a.pos b.pos

/-- `parabolaHorizPeriod a b` is the least positive integer horizontal grid period of
`y = a x² + b x + c`. -/
theorem isLeast_isParabolaGridPeriod (a b : ℚ) (c : ℝ) :
    IsLeast { H : ℕ | IsParabolaGridPeriod a b c H } (parabolaHorizPeriod a b) :=
  ⟨isParabolaGridPeriod_iff_dvd.mpr ⟨parabolaHorizPeriod_pos a b, dvd_rfl⟩, fun _ hH ↦
    Nat.le_of_dvd (isParabolaGridPeriod_iff_dvd.mp hH).1 (isParabolaGridPeriod_iff_dvd.mp hH).2⟩

/-! ### 5. Linear-Coefficient Periodicity `b ↦ b + 2 a` and Reflection `b ↦ -b` -/

private theorem convexOn_quad {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hv' : v = 1 - u := by linarith
  subst hv'
  have hdiff : u * (a * x ^ 2 + b * x + c) + (1 - u) * (a * y ^ 2 + b * y + c) -
      (a * (u * x + (1 - u) * y) ^ 2 + b * (u * x + (1 - u) * y) + c) =
      a * u * (1 - u) * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ a * u * (1 - u) * (x - y) ^ 2 := by positivity
  linarith

/-- Shifting `b` by `2 a` leaves `lowerAvgSpeed` of `x ↦ a x² + b x` unchanged (`0 ≤ a`). -/
theorem lowerAvgSpeed_quad_add_two_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    lowerAvgSpeed (fun x ↦ a * x ^ 2 + (b + 2 * a) * x) =
      lowerAvgSpeed (fun x ↦ a * x ^ 2 + b * x) := by
  let g₁ : ℝ → ℝ := fun x ↦ a * (x + ((1 : ℤ) : ℝ)) ^ 2 + b * (x + ((1 : ℤ) : ℝ))
  have hg₁ : ConvexOn ℝ univ g₁ := by
    have heq : g₁ = fun x ↦ a * x ^ 2 + (b + 2 * a) * x + (a + b) := by
      ext x; dsimp [g₁]; push_cast; ring
    rw [heq]; exact convexOn_quad ha (b + 2 * a) (a + b)
  rw [show (fun x ↦ a * x ^ 2 + (b + 2 * a) * x) = fun x ↦ g₁ x + (-(a + b)) by
      ext x; dsimp [g₁]; push_cast; ring,
    lowerAvgSpeed_add_const hg₁]
  exact lowerAvgSpeed_comp_add_int (fun x ↦ a * x ^ 2 + b * x) 1

/-- Shifting `b` by `2 a` leaves `upperAvgSpeed` of `x ↦ a x² + b x` unchanged (`0 ≤ a`). -/
theorem upperAvgSpeed_quad_add_two_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    upperAvgSpeed (fun x ↦ a * x ^ 2 + (b + 2 * a) * x) =
      upperAvgSpeed (fun x ↦ a * x ^ 2 + b * x) := by
  let g₁ : ℝ → ℝ := fun x ↦ a * (x + ((1 : ℤ) : ℝ)) ^ 2 + b * (x + ((1 : ℤ) : ℝ))
  have hg₁ : ConvexOn ℝ univ g₁ := by
    have heq : g₁ = fun x ↦ a * x ^ 2 + (b + 2 * a) * x + (a + b) := by
      ext x; dsimp [g₁]; push_cast; ring
    rw [heq]; exact convexOn_quad ha (b + 2 * a) (a + b)
  rw [show (fun x ↦ a * x ^ 2 + (b + 2 * a) * x) = fun x ↦ g₁ x + (-(a + b)) by
      ext x; dsimp [g₁]; push_cast; ring,
    upperAvgSpeed_add_const hg₁]
  exact upperAvgSpeed_comp_add_int (fun x ↦ a * x ^ 2 + b * x) 1

/-- Shifting `b` by `2 a` preserves `HasAverageSpeed` for `x ↦ a x² + b x` (`0 ≤ a`). -/
theorem hasAverageSpeed_quad_add_two_mul_iff {a : ℝ} (ha : 0 ≤ a) (b v : ℝ) :
    HasAverageSpeed (fun x ↦ a * x ^ 2 + (b + 2 * a) * x) v ↔
      HasAverageSpeed (fun x ↦ a * x ^ 2 + b * x) v := by
  rw [hasAverageSpeed_iff, hasAverageSpeed_iff, lowerAvgSpeed_quad_add_two_mul ha,
    upperAvgSpeed_quad_add_two_mul ha]

/-- Negating `b` leaves `lowerAvgSpeed` of `x ↦ a x² + b x` unchanged. -/
theorem lowerAvgSpeed_quad_neg_linear (a b : ℝ) :
    lowerAvgSpeed (fun x ↦ a * x ^ 2 + (-b) * x) =
      lowerAvgSpeed (fun x ↦ a * x ^ 2 + b * x) := by
  rw [show (fun x ↦ a * x ^ 2 + (-b) * x) = fun x ↦ a * (-x) ^ 2 + b * (-x) by ext x; ring]
  exact lowerAvgSpeed_comp_neg (fun u ↦ a * u ^ 2 + b * u)

/-- Negating `b` leaves `upperAvgSpeed` of `x ↦ a x² + b x` unchanged. -/
theorem upperAvgSpeed_quad_neg_linear (a b : ℝ) :
    upperAvgSpeed (fun x ↦ a * x ^ 2 + (-b) * x) =
      upperAvgSpeed (fun x ↦ a * x ^ 2 + b * x) := by
  rw [show (fun x ↦ a * x ^ 2 + (-b) * x) = fun x ↦ a * (-x) ^ 2 + b * (-x) by ext x; ring]
  exact upperAvgSpeed_comp_neg (fun u ↦ a * u ^ 2 + b * u)

/-- Negating `b` preserves `HasAverageSpeed` for `x ↦ a x² + b x`. -/
theorem hasAverageSpeed_quad_neg_linear_iff (a b v : ℝ) :
    HasAverageSpeed (fun x ↦ a * x ^ 2 + (-b) * x) v ↔
      HasAverageSpeed (fun x ↦ a * x ^ 2 + b * x) v := by
  rw [hasAverageSpeed_iff, hasAverageSpeed_iff, lowerAvgSpeed_quad_neg_linear,
    upperAvgSpeed_quad_neg_linear]

end Papers.arxiv_2402_15787
