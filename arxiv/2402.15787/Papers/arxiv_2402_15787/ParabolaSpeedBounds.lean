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

public import Papers.arxiv_2402_15787.GridParabolaPeriod

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2402_15787.PeriodAsymptotics
import Papers.arxiv_2402_15787.SymmetryAndPeriod

/-!
# Global Reference Deviation, Parabolic Sandwiches, and Average Speed Bounds

Global vertical deviation between the grid parabola `P_t` and reference parabola `Π_t`
(Proposition 2), equality of average peeling speeds for `P_t` and `Π_t` (Lemma 2), strict
monotonicity of `horizPeriod`, finite-step parabolic upper and lower sandwich inequalities via
shifted grid parabolas, and the four-case average speed characterization (Theorem 3).

## Main declarations

* `Papers.arxiv_2402_15787.abs_gridParabola_sub_refParabola_le`,
  `Papers.arxiv_2402_15787.abs_gridParabolaInt_sub_refParabolaInt_le`,
  `Papers.arxiv_2402_15787.prop_offsetReference`:
  Proposition 2 establishing the global `O(t² log t)` vertical deviation between `P_t` and `Π_t`.
* `Papers.arxiv_2402_15787.hasAverageSpeed_refParabolaInt`,
  `Papers.arxiv_2402_15787.lem_speed_grid_eq_ref`:
  Lemma 2 proving that `gridParabolaInt t` and `refParabolaInt t` advance at the same average
  vertical speed `1 / (2 * (t / 2) + 1)`.
* `Papers.arxiv_2402_15787.horizPeriod_one`,
  `Papers.arxiv_2402_15787.horizPeriod_strictMono`,
  `Papers.arxiv_2402_15787.le_horizPeriod`:
  base value and strict monotonicity of the horizontal period `H_t`.
* `Papers.arxiv_2402_15787.peelCurve_parabola_le_add`,
  `Papers.arxiv_2402_15787.peelCurve_parabola_lower_sandwich`,
  `Papers.arxiv_2402_15787.peelCurve_parabola_upper_sandwich`,
  `Papers.arxiv_2402_15787.thm_averageSpeed`:
  finite-`m` parabolic sandwich inequalities and Theorem 3 (`average-speed`).

## Source correspondence

* `arXiv:2402.15787v1`, Section 3 (, ,
  and Theorem 3 ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set Filter

/-! ### 1. Convexity Helpers and Monotonicity of `horizPeriod` -/

/-- Every parabola `x ↦ a x² / 2 + b x + c` with `0 ≤ a` is convex on `ℝ`. -/
theorem convexOn_parabola {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    ConvexOn ℝ univ (parabola a b c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, parabola_apply]
  have hv' : v = 1 - u := by linarith
  subst hv'
  have hdiff : u * (a * x ^ 2 / 2 + b * x + c) + (1 - u) * (a * y ^ 2 / 2 + b * y + c) -
      (a * (u * x + (1 - u) * y) ^ 2 / 2 + b * (u * x + (1 - u) * y) + c) =
      a * u * (1 - u) * (x - y) ^ 2 / 2 := by ring
  have hnonneg : 0 ≤ a * u * (1 - u) * (x - y) ^ 2 / 2 := by positivity
  linarith

/-- For every `t : ℕ`, the reference parabola `refParabola t` is convex on `ℝ`. -/
theorem convexOn_refParabola (t : ℕ) : ConvexOn ℝ univ (refParabola t) := by
  have heq : refParabola t = parabola (1 / (horizPeriod t : ℝ)) 0 0 := by
    ext x; rw [refParabola_apply, parabola_apply]; ring
  rw [heq]
  exact convexOn_parabola (by positivity) 0 0

/-- For every `t : ℕ`, the integer-aligned reference parabola `refParabolaInt t` is convex on
`ℝ`. -/
theorem convexOn_refParabolaInt (t : ℕ) : ConvexOn ℝ univ (refParabolaInt t) := by
  have heq : refParabolaInt t =
      parabola (1 / (horizPeriod t : ℝ)) (gridShift t / (horizPeriod t : ℝ))
        (gridShift t ^ 2 / (2 * (horizPeriod t : ℝ))) := by
    ext x; rw [refParabolaInt_apply, refParabola_apply, parabola_apply]; ring
  rw [heq]
  exact convexOn_parabola (by positivity) _ _

/-- Base value `horizPeriod 1 = 1`. -/
@[simp] theorem horizPeriod_one : horizPeriod 1 = 1 := by
  norm_num [horizPeriod_def]

/-- The horizontal period `horizPeriod` is strictly increasing on `ℕ`. -/
theorem horizPeriod_strictMono : StrictMono horizPeriod := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [horizPeriod_def, horizPeriod_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]
  have hle : ∑ x ∈ Finset.Icc 1 t, Nat.totient x * (t / x) * x ≤
      ∑ x ∈ Finset.Icc 1 t, Nat.totient x * ((t + 1) / x) * x :=
    Finset.sum_le_sum fun x _ ↦
      Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.le_succ t)))
  have hlast : 0 < Nat.totient (t + 1) * ((t + 1) / (t + 1)) * (t + 1) := by
    have hphi : 0 < Nat.totient (t + 1) := Nat.totient_pos.mpr (Nat.succ_pos t)
    rw [Nat.div_self (Nat.succ_pos t), mul_one]
    exact Nat.mul_pos hphi (Nat.succ_pos t)
  omega

/-- For every `t : ℕ`, `t ≤ horizPeriod t`. -/
theorem le_horizPeriod (t : ℕ) : t ≤ horizPeriod t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [horizPeriod_def]
    have hmem : 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
    have hterm := Finset.single_le_sum (f := fun x ↦ Nat.totient x * (t / x) * x)
      (fun _ _ ↦ Nat.zero_le _) hmem
    simpa using hterm

/-! ### 2. Global Vertical Deviation (Proposition 2) and Same Average Speed (Lemma 2) -/

private theorem slopeIocFinset_one_zero_one : slopeIocFinset 1 0 1 = {1} := by
  ext r
  rw [mem_slopeIocFinset, mem_slopeSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hden, hr0, hr1⟩
    have hden1 : r.den = 1 := le_antisymm hden r.pos
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
    have hnum_le : r.num ≤ 1 := by
      have := r.num_div_den ▸ hr1
      rw [hden1, Nat.cast_one, div_one] at this
      exact_mod_cast this
    have hnum1 : r.num = 1 := by omega
    rw [← r.num_div_den, hnum1, hden1]
    norm_num
  · rintro rfl
    exact ⟨by simp, zero_lt_one, le_rfl⟩

private theorem gridParabola_one_eq_zero_on {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    gridParabola 1 x = 0 := by
  have hxL : stripLeft 1 0 ≤ x := by
    rw [stripLeft_def, chainLeftVertex_zero]; linarith
  have hxR : x ≤ stripRight 1 0 := by
    rw [stripRight_def, chainRightVertex_zero]; norm_num; exact hx1
  rw [gridParabola_eq_on_strip (by decide : 1 ≤ 1) (zero_mem_slopeSet (by decide)) hxL hxR,
    chainSupportLine_apply, chainLeftVertex_zero]
  simp

private theorem gridParabola_one_eq_linear_on {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    gridParabola 1 x = x - 1 / 2 := by
  have hR : chainRightVertex 1 1 = ((3 / 2 : ℝ), (1 : ℝ)) := by
    rw [chainRightVertex_def]
    simp only [zero_le_one, ↓reduceIte, slopeIocFinset_one_zero_one,
      Finset.sum_singleton, Finset.sum_singleton]
    ext <;> [ (simp [slopeVector_fst]; ring); simp [slopeVector_snd] ]
  have hL : chainLeftVertex 1 1 = ((1 / 2 : ℝ), (0 : ℝ)) := by
    rw [chainLeftVertex_def, hR]
    ext <;> [ (simp [slopeVector_fst]; ring); simp [slopeVector_snd] ]
  have hxL : stripLeft 1 1 ≤ x := by
    rw [stripLeft_def, hL]; exact hx0
  have hxR : x ≤ stripRight 1 1 := by
    rw [stripRight_def, hR]; linarith
  rw [gridParabola_eq_on_strip (by decide : 1 ≤ 1) (natCast_mem_slopeSet (by decide) 1) hxL hxR,
    chainSupportLine_apply]
  simp only [Nat.cast_one, hL]
  norm_num

/-- At `t = 1`, `gridParabola 1` and `refParabola 1` differ vertically by at most `1 / 8`
everywhere on `ℝ`. -/
theorem prop_offsetReference_one (x : ℝ) :
    |gridParabola 1 x - refParabola 1 x| ≤ 1 / 8 := by
  let k : ℤ := ⌊x⌋
  let x₀ : ℝ := x - (k : ℝ)
  have hx₀0 : 0 ≤ x₀ := sub_nonneg.mpr (Int.floor_le x)
  have hx₀1 : x₀ ≤ 1 := by
    have := Int.lt_floor_add_one x
    dsimp [x₀]; linarith
  have hper := gridParabola_sub_refParabola_periodic (by decide : 1 ≤ 1) k x₀
  have hx_eq : x₀ + (k : ℝ) * (horizPeriod 1 : ℝ) = x := by
    rw [horizPeriod_one]; dsimp [x₀]; ring
  rw [hx_eq] at hper
  rw [hper, refParabola_apply, horizPeriod_one]
  simp only [Nat.cast_one, mul_one]
  by_cases hx_half : x₀ ≤ 1 / 2
  · rw [gridParabola_one_eq_zero_on hx₀0 hx_half, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith
  · push Not at hx_half
    rw [gridParabola_one_eq_linear_on hx_half.le hx₀1,
      show (x₀ - 1 / 2) - x₀ ^ 2 / 2 = -((1 - x₀) ^ 2 / 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith

/-- Global explicit vertical error bound between `gridParabola t` and `refParabola t` for all
`1 ≤ t` and all `x : ℝ`. -/
theorem abs_gridParabola_sub_refParabola_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    |gridParabola t x - refParabola t x| ≤
      if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  split_ifs with h1
  · subst h1; exact prop_offsetReference_one x
  · have ht2 : 2 ≤ t := by omega
    let H : ℝ := (horizPeriod t : ℝ)
    have hHpos : 0 < H := by dsimp [H]; exact_mod_cast horizPeriod_pos ht
    let k : ℤ := ⌊x / H⌋
    let x₀ : ℝ := x - (k : ℝ) * H
    have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) H := by
      have hk1 : (k : ℝ) ≤ x / H := Int.floor_le (x / H)
      have hk2 : x / H < (k : ℝ) + 1 := Int.lt_floor_add_one (x / H)
      rw [le_div_iff₀ hHpos] at hk1
      rw [div_lt_iff₀ hHpos] at hk2
      exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hper := gridParabola_sub_refParabola_periodic ht k x₀
    have hrew : x₀ + (k : ℝ) * (horizPeriod t : ℝ) = x := by
      change x₀ + (k : ℝ) * H = x; dsimp [x₀]; ring
    rw [hrew] at hper
    rw [hper]
    exact abs_gridParabola_sub_refParabola_le_on_Icc ht2 hx₀_mem

/-- Global explicit vertical error bound between `gridParabolaInt t` and `refParabolaInt t` for
all `1 ≤ t` and all `x : ℝ`. -/
theorem abs_gridParabolaInt_sub_refParabolaInt_le {t : ℕ} (ht : 1 ≤ t) (x : ℝ) :
    |gridParabolaInt t x - refParabolaInt t x| ≤
      if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ)) := by
  rw [gridParabolaInt_apply, refParabolaInt_apply]
  exact abs_gridParabola_sub_refParabola_le ht (x + gridShift t)

/-- **Proposition 2 (`offset-reference`)**: for `1 ≤ t`, the global vertical distance between the
grid parabola `P_t` and the reference parabola `Π_t` is bounded by `O(t² log t)` (uniformly on `ℝ`,
with `40 * (t² log t + 1)` covering `t = 1` as well as `t ≥ 2`). -/
theorem prop_offsetReference :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ,
      |gridParabola t x - refParabola t x| ≤ C * ((t : ℝ) ^ 2 * Real.log (t : ℝ) + 1) := by
  refine ⟨40, by norm_num, fun t ht x ↦ ?_⟩
  have h := abs_gridParabola_sub_refParabola_le ht x
  split_ifs at h with h1
  · subst h1; norm_num at h ⊢; linarith
  · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
    have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
    nlinarith

/-- **Lemma 2 (part 1)**: for every `1 ≤ t`, the integer-aligned reference parabola
`refParabolaInt t` has exact average vertical speed `1 / (2 * (t / 2) + 1)`. -/
theorem hasAverageSpeed_refParabolaInt {t : ℕ} (ht : 1 ≤ t) :
    HasAverageSpeed (refParabolaInt t) (1 / ((2 * (t / 2) + 1 : ℕ) : ℝ)) := by
  let E : ℝ := if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
  have hbd1 : ∀ x : ℝ, gridParabolaInt t x - E ≤ refParabolaInt t x := fun x ↦ by
    have h := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht x)).2
    by_cases h1 : t = 1 <;> simp only [E, h1, ↓reduceIte] at h ⊢ <;> linarith
  have hbd2 : ∀ x : ℝ, refParabolaInt t x - E ≤ gridParabolaInt t x := fun x ↦ by
    have h := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht x)).1
    by_cases h1 : t = 1 <;> simp only [E, h1, ↓reduceIte] at h ⊢ <;> linarith
  have hlo := lowerAvgSpeed_eq_of_bdd_diff (convexOn_gridParabolaInt t)
    (convexOn_refParabolaInt t) hbd1 hbd2
  have hhi := upperAvgSpeed_eq_of_bdd_diff (convexOn_gridParabolaInt t)
    (convexOn_refParabolaInt t) hbd1 hbd2
  have hspd := hasAverageSpeed_iff.mp (hasAverageSpeed_gridParabolaInt ht)
  exact hasAverageSpeed_iff.mpr ⟨hlo.symm.trans hspd.1, hhi.symm.trans hspd.2⟩

/-- **Lemma 2 (`lem-speed-grid-eq-ref`)**: `gridParabolaInt t` and `refParabolaInt t` (which
represent `P_t` and `Π_t` aligned on `centeredGrid t`) share equal lower and upper average speeds,
both equal to `1 / (2 * (t / 2) + 1)`. -/
theorem lem_speed_grid_eq_ref {t : ℕ} (ht : 1 ≤ t) :
    lowerAvgSpeed (gridParabolaInt t) = lowerAvgSpeed (refParabolaInt t) ∧
      upperAvgSpeed (gridParabolaInt t) = upperAvgSpeed (refParabolaInt t) ∧
      HasAverageSpeed (refParabolaInt t) (1 / ((2 * (t / 2) + 1 : ℕ) : ℝ)) := by
  have hP := hasAverageSpeed_iff.mp (hasAverageSpeed_gridParabolaInt ht)
  have hR := hasAverageSpeed_refParabolaInt ht
  have hR' := hasAverageSpeed_iff.mp hR
  exact ⟨hP.1.trans hR'.1.symm, hP.2.trans hR'.2.symm, hR⟩

/-! ### 3. Periodic Evolution of `gridParabolaInt` and `EReal` Sandwich Limit Helpers -/

private theorem peelIter_mul_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    peelIter (k * (2 * (t / 2) + 1)) (gridEpigraph (gridParabolaInt t)) =
      (fun p : ℤ × ℤ ↦ p + (0, (k : ℤ))) '' gridEpigraph (gridParabolaInt t) := by
  induction k with
  | zero =>
    rw [zero_mul, peelIter_zero]
    ext p
    exact ⟨fun hp ↦ ⟨p, hp, add_zero p⟩, fun ⟨q, hq, hqp⟩ ↦ by simpa [← hqp] using hq⟩
  | succ k ih =>
    rw [Nat.succ_mul, peelIter_period_gridParabolaInt ht (k * (2 * (t / 2) + 1)), ih,
      ← image_comp]
    refine image_congr fun p _ ↦ ?_
    ext <;> [simp; (simp; push_cast; ring)]

private theorem peelCurve_pos_mul_period_gridParabolaInt {t : ℕ} (ht : 1 ≤ t)
    {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    peelCurve (k * (2 * (t / 2) + 1)) (gridParabolaInt t) x =
      gridParabolaInt t x + (k : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let T : ℕ := 2 * (t / 2) + 1
  change peelCurve ((j + 1) * T) (gridParabolaInt t) x = gridParabolaInt t x + ((j + 1 : ℕ) : ℝ)
  rw [Nat.add_mul, one_mul]
  have hepi : (fun p : ℤ × ℤ ↦ p + (0, (j : ℤ))) '' gridEpigraph (gridParabolaInt t) =
      gridEpigraph (fun u ↦ gridParabolaInt t u + (j : ℝ)) := by
    ext p
    simp only [mem_image, mem_gridEpigraph]
    refine ⟨?_, fun hp ↦ ⟨(p.1, p.2 - (j : ℤ)), by push_cast; linarith,
      Prod.ext (add_zero _) (by simp)⟩⟩
    rintro ⟨q, hq, rfl⟩
    simp only [Prod.fst_add, add_zero, Prod.snd_add, Int.cast_add, Int.cast_natCast]
    linarith
  have hhull : peelHull (j * T + T) (gridParabolaInt t) =
      peelHull T (fun u ↦ gridParabolaInt t u + (j : ℝ)) := by
    rw [peelHull_def, peelHull_def, add_comm (j * T) T, peelIter_add,
      peelIter_mul_period_gridParabolaInt ht j, hepi]
  rw [peelCurve_apply, hhull, ← peelCurve_apply]
  have hadd := peelCurve_add_int T (convexOn_gridParabolaInt t) (j : ℤ) x
  simp only [Int.cast_natCast] at hadd
  rw [hadd, peelCurve_period_gridParabolaInt ht x]
  push_cast
  ring

private theorem peelIter_anti {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (U : Set (ℤ × ℤ)) :
    peelIter m₂ U ⊆ peelIter m₁ U := by
  rw [← Nat.sub_add_cancel hm, peelIter_add]
  exact peelIter_subset (m₂ - m₁) (peelIter m₁ U)

private theorem peelCurve_mono_steps {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (x : ℝ) : peelCurve m₁ g x ≤ peelCurve m₂ g x := by
  rw [peelCurve_apply, peelCurve_apply]
  have hhull : peelHull m₂ g ⊆ peelHull m₁ g := by
    rw [peelHull_def, peelHull_def]
    exact convexHull_mono (image_mono (peelIter_anti hm (gridEpigraph g)))
  exact csInf_le_csInf (bddBelow_fiber_peelHull hg m₁ x) (nonempty_fiber_peelHull m₂ g x)
    fun _ hy ↦ hhull hy

private theorem peelCurve_gridParabolaInt_bounds' {t : ℕ} (ht : 1 ≤ t) (m : ℕ) (x : ℝ) :
    let T := 2 * (t / 2) + 1
    gridParabolaInt t x + ((m / T : ℕ) : ℝ) ≤ peelCurve m (gridParabolaInt t) x ∧
      peelCurve m (gridParabolaInt t) x ≤ gridParabolaInt t x + ((m / T : ℕ) : ℝ) + 1 := by
  let T : ℕ := 2 * (t / 2) + 1
  have hTpos : 0 < T := by omega
  have hlo_step : gridParabolaInt t x + ((m / T : ℕ) : ℝ) ≤ peelCurve m (gridParabolaInt t) x := by
    rcases Nat.eq_zero_or_pos (m / T) with h0 | hk
    · rw [h0, Nat.cast_zero, add_zero]
      exact le_peelCurve (convexOn_gridParabolaInt t) m x
    · have hle := peelCurve_mono_steps (convexOn_gridParabolaInt t) (Nat.div_mul_le_self m T) x
      rwa [peelCurve_pos_mul_period_gridParabolaInt ht hk x] at hle
  have hhi_le : m ≤ (m / T + 1) * T := by
    rw [Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add hTpos).le
  have hhi_step := peelCurve_mono_steps (convexOn_gridParabolaInt t) hhi_le x
  rw [peelCurve_pos_mul_period_gridParabolaInt ht (Nat.succ_pos (m / T)) x,
    Nat.cast_succ, ← add_assoc] at hhi_step
  exact ⟨hlo_step, hhi_step⟩

private theorem lowerAvgSpeed_ge_of_forall_sandwich {g : ℝ → ℝ} {T : ℕ} (hT : 0 < T) {C : ℝ}
    (hbd : ∀ m : ℕ, ∀ x : ℝ, g x + (((m / T : ℕ) : ℝ) - C) ≤ peelCurve m g x) :
    (1 / (T : ℝ) : EReal) ≤ lowerAvgSpeed g := by
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [lowerAvgSpeed_def]
  have hdiv : ∀ m : ℕ, ((((m / T : ℕ) : ℝ) - C : ℝ) : EReal) / (m : EReal) ≤
      sSup (lowerShiftSet m g) / (m : EReal) := fun m ↦
    EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m)
      (le_sSup (mem_lowerShiftSet.mpr ⟨((m / T : ℕ) : ℝ) - C, rfl, hbd m⟩))
  have htend : Filter.Tendsto (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) - C : ℝ) : EReal) / (m : EReal))
      Filter.atTop (nhds (1 / (T : ℝ) : EReal)) := by
    have hreal : Filter.Tendsto (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) - C) / (m : ℝ))
        Filter.atTop (nhds (1 / (T : ℝ))) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (|C| + 1) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (|C| + 1)
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) h0
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdiv_le : ((m / T : ℕ) : ℝ) * (T : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m T
      have hdiv_lt : (m : ℝ) < (((m / T : ℕ) : ℝ) + 1) * (T : ℝ) := by
        exact_mod_cast (by
          have := Nat.lt_div_mul_add hT (a := m)
          simpa [Nat.add_mul] using this : m < (m / T + 1) * T)
      have hC : -|C| ≤ C ∧ C ≤ |C| := ⟨neg_abs_le C, le_abs_self C⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hnum : (m : ℝ) - (T : ℝ) * (((m / T : ℕ) : ℝ) - C) ≤ (|C| + 1) * (T : ℝ) := by
          nlinarith [hC.2, hTR]
        have : 1 / (T : ℝ) - (((m / T : ℕ) : ℝ) - C) / (m : ℝ) ≤ (|C| + 1) / (m : ℝ) := by
          rw [div_sub_div _ _ hTR.ne' hmpos.ne', div_le_div_iff₀ (mul_pos hTR hmpos) hmpos]
          nlinarith [hnum, hmpos]
        linarith
      · have hnum : (((m / T : ℕ) : ℝ) - C) * (T : ℝ) - (m : ℝ) ≤ (|C| + 1) * (T : ℝ) := by
          nlinarith [hC.1, hTR]
        have : (((m / T : ℕ) : ℝ) - C) / (m : ℝ) - 1 / (T : ℝ) ≤ (|C| + 1) / (m : ℝ) := by
          rw [div_sub_div _ _ hmpos.ne' hTR.ne', div_le_div_iff₀ (mul_pos hmpos hTR) hmpos]
          nlinarith [hnum, hmpos]
        linarith
    have heq : (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) - C : ℝ) : EReal) / (m : EReal)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (((((m / T : ℕ) : ℝ) - C) / (m : ℝ) : ℝ) : EReal)) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩
      dsimp only; rw [← EReal.coe_natCast, ← EReal.coe_div]
    exact (EReal.tendsto_coe.mpr hreal).congr' heq.symm
  have hlim : Filter.liminf (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) - C : ℝ) : EReal) / (m : EReal))
      Filter.atTop = (1 / (T : ℝ) : EReal) := htend.liminf_eq
  exact hlim ▸ Filter.liminf_le_liminf (Filter.Eventually.of_forall hdiv)

private theorem upperAvgSpeed_le_of_forall_sandwich {g : ℝ → ℝ} {T : ℕ} (hT : 0 < T) {C : ℝ}
    (hbd : ∀ m : ℕ, ∀ x : ℝ, peelCurve m g x ≤ g x + (((m / T : ℕ) : ℝ) + C)) :
    upperAvgSpeed g ≤ (1 / (T : ℝ) : EReal) := by
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [upperAvgSpeed_def]
  have hdiv : ∀ m : ℕ, sInf (upperShiftSet m g) / (m : EReal) ≤
      ((((m / T : ℕ) : ℝ) + C : ℝ) : EReal) / (m : EReal) := fun m ↦
    EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m)
      (sInf_le (mem_upperShiftSet.mpr ⟨((m / T : ℕ) : ℝ) + C, rfl, hbd m⟩))
  have htend : Filter.Tendsto (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + C : ℝ) : EReal) / (m : EReal))
      Filter.atTop (nhds (1 / (T : ℝ) : EReal)) := by
    have hreal : Filter.Tendsto (fun m : ℕ ↦ (((m / T : ℕ) : ℝ) + C) / (m : ℝ))
        Filter.atTop (nhds (1 / (T : ℝ))) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (|C| + 1) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (|C| + 1)
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) h0
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdiv_le : ((m / T : ℕ) : ℝ) * (T : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m T
      have hdiv_lt : (m : ℝ) < (((m / T : ℕ) : ℝ) + 1) * (T : ℝ) := by
        exact_mod_cast (by
          have := Nat.lt_div_mul_add hT (a := m)
          simpa [Nat.add_mul] using this : m < (m / T + 1) * T)
      have hC : -|C| ≤ C ∧ C ≤ |C| := ⟨neg_abs_le C, le_abs_self C⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hnum : (m : ℝ) - (T : ℝ) * (((m / T : ℕ) : ℝ) + C) ≤ (|C| + 1) * (T : ℝ) := by
          nlinarith [hC.1, hTR]
        have : 1 / (T : ℝ) - (((m / T : ℕ) : ℝ) + C) / (m : ℝ) ≤ (|C| + 1) / (m : ℝ) := by
          rw [div_sub_div _ _ hTR.ne' hmpos.ne', div_le_div_iff₀ (mul_pos hTR hmpos) hmpos]
          nlinarith [hnum, hmpos]
        linarith
      · have hnum : (((m / T : ℕ) : ℝ) + C) * (T : ℝ) - (m : ℝ) ≤ (|C| + 1) * (T : ℝ) := by
          nlinarith [hC.2, hTR]
        have : (((m / T : ℕ) : ℝ) + C) / (m : ℝ) - 1 / (T : ℝ) ≤ (|C| + 1) / (m : ℝ) := by
          rw [div_sub_div _ _ hmpos.ne' hTR.ne', div_le_div_iff₀ (mul_pos hmpos hTR) hmpos]
          nlinarith [hnum, hmpos]
        linarith
    have heq : (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + C : ℝ) : EReal) / (m : EReal)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (((((m / T : ℕ) : ℝ) + C) / (m : ℝ) : ℝ) : EReal)) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩
      dsimp only; rw [← EReal.coe_natCast, ← EReal.coe_div]
    exact (EReal.tendsto_coe.mpr hreal).congr' heq.symm
  have hlim : Filter.limsup (fun m : ℕ ↦ ((((m / T : ℕ) : ℝ) + C : ℝ) : EReal) / (m : EReal))
      Filter.atTop = (1 / (T : ℝ) : EReal) := htend.limsup_eq
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hdiv)).trans hlim.le

/-! ### 4. Universal Upper Bound and Finite-`m` Parabolic Sandwich Inequalities -/

/-- Universal finite-step vertical upper bound for peeling any upward-opening parabola
`parabola a b c` (`0 ≤ a`). -/
theorem peelCurve_parabola_le_add {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (m : ℕ) (x : ℝ) :
    peelCurve m (parabola a b c) x ≤ parabola a b c x + (m : ℝ) + (a / 8 + 1) := by
  let g : ℝ → ℝ := parabola a b c
  have hg : ConvexOn ℝ univ g := convexOn_parabola ha b c
  let k : ℤ := ⌊x⌋
  let θ : ℝ := x - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le x)
  have hθ1 : θ ≤ 1 := by
    have := Int.lt_floor_add_one x
    dsimp [θ]; linarith
  let y₀ : ℤ := ⌈g (k : ℝ)⌉
  let y₁ : ℤ := ⌈g ((k + 1 : ℤ) : ℝ)⌉
  have hp0 : (k, y₀ + (m : ℤ)) ∈ peelIter m (gridEpigraph g) :=
    IsUpwardClosed.add_nat_mem_peelIter (isUpwardClosed_gridEpigraph g)
      (p := (k, y₀)) (mem_gridEpigraph.mpr (Int.le_ceil _)) m
  have hp1 : (k + 1, y₁ + (m : ℤ)) ∈ peelIter m (gridEpigraph g) :=
    IsUpwardClosed.add_nat_mem_peelIter (isUpwardClosed_gridEpigraph g)
      (p := (k + 1, y₁)) (mem_gridEpigraph.mpr (Int.le_ceil _)) m
  have hq0 : intCastPoint (k, y₀ + (m : ℤ)) ∈ peelHull m g := by
    rw [peelHull_def]; exact subset_convexHull ℝ _ ⟨_, hp0, rfl⟩
  have hq1 : intCastPoint (k + 1, y₁ + (m : ℤ)) ∈ peelHull m g := by
    rw [peelHull_def]; exact subset_convexHull ℝ _ ⟨_, hp1, rfl⟩
  have hconv := (convex_peelHull m g) hq0 hq1 (a := 1 - θ) (b := θ) (by linarith) hθ0 (by ring)
  let ymix : ℝ := (1 - θ) * (y₀ : ℝ) + θ * (y₁ : ℝ) + (m : ℝ)
  have hpt : (1 - θ) • intCastPoint (k, y₀ + (m : ℤ)) +
      θ • intCastPoint (k + 1, y₁ + (m : ℤ)) = (x, ymix) := by
    ext <;> [ (simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, intCastPoint_fst,
        Int.cast_add, Int.cast_one]; dsimp [θ]; ring);
      (simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, intCastPoint_snd,
        Int.cast_add, Int.cast_natCast]; dsimp [ymix]; ring) ]
  rw [hpt] at hconv
  have hle : peelCurve m g x ≤ ymix := by
    rw [peelCurve_apply]
    exact csInf_le (bddBelow_fiber_peelHull hg m x) hconv
  have hy₀ : (y₀ : ℝ) ≤ g (k : ℝ) + 1 := (Int.ceil_lt_add_one _).le
  have hy₁ : (y₁ : ℝ) ≤ g ((k + 1 : ℤ) : ℝ) + 1 := (Int.ceil_lt_add_one _).le
  have hquad : (1 - θ) * g (k : ℝ) + θ * g ((k + 1 : ℤ) : ℝ) =
      g x + a * θ * (1 - θ) / 2 := by
    dsimp [g]
    rw [parabola_apply, parabola_apply, parabola_apply,
      show x = (k : ℝ) + θ by dsimp [θ]; ring]
    push_cast
    ring
  have hθbound : a * θ * (1 - θ) / 2 ≤ a / 8 := by
    have hsq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    nlinarith
  have hy_mix : ymix ≤ (1 - θ) * (g (k : ℝ) + 1) + θ * (g ((k + 1 : ℤ) : ℝ) + 1) + (m : ℝ) := by
    dsimp [ymix]
    gcongr
  calc peelCurve m (parabola a b c) x
      ≤ ymix := hle
    _ ≤ (1 - θ) * (g (k : ℝ) + 1) + θ * (g ((k + 1 : ℤ) : ℝ) + 1) + (m : ℝ) := hy_mix
    _ = g x + a * θ * (1 - θ) / 2 + 1 + (m : ℝ) := by rw [← hquad]; ring
    _ ≤ parabola a b c x + (m : ℝ) + (a / 8 + 1) := by linarith

/-- Every parabola `parabola a b c` (`0 ≤ a`) has upper average vertical speed at most `1`. -/
theorem upperAvgSpeed_parabola_le_one {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    upperAvgSpeed (parabola a b c) ≤ 1 := by
  have hle := upperAvgSpeed_le_of_forall_sandwich (g := parabola a b c) (T := 1) Nat.zero_lt_one
    (C := a / 8 + 1) fun m x ↦ by
      simpa [Nat.div_one, add_assoc] using peelCurve_parabola_le_add ha b c m x
  simpa using hle

private lemma sq_quad_complete_lower {δ B : ℝ} (hδ : 0 < δ) (d : ℝ) :
    -(B ^ 2 / (2 * δ)) ≤ δ / 2 * d ^ 2 + B * d := by
  have hnonneg : 0 ≤ (δ * d + B) ^ 2 / (2 * δ) := by positivity
  have hid : δ / 2 * d ^ 2 + B * d + B ^ 2 / (2 * δ) = (δ * d + B) ^ 2 / (2 * δ) := by
    field_simp; ring
  linarith

/-- Finite-step lower parabolic sandwich: whenever `1 ≤ t` and `1 / H_t < a`, `m` steps of grid
peeling on `parabola a b c` advance vertically by at least
`⌊m / T_t⌋ - (2 E_t + a_t² / (2(a - a_t)) + 1)`, uniformly in `m` and `x : ℝ`. -/
theorem peelCurve_parabola_lower_sandwich {t : ℕ} (ht : 1 ≤ t) {a : ℝ}
    (ha : 1 / (horizPeriod t : ℝ) < a) (b c : ℝ) (m : ℕ) (x : ℝ) :
    let a_t := 1 / (horizPeriod t : ℝ)
    let E := if t = 1 then (1 / 8 : ℝ) else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
    let T := 2 * (t / 2) + 1
    parabola a b c x + ((m / T : ℕ) : ℝ) - (2 * E + a_t ^ 2 / (2 * (a - a_t)) + 1) ≤
      peelCurve m (parabola a b c) x := by
  dsimp only
  let a_t : ℝ := 1 / (horizPeriod t : ℝ)
  let s_t : ℝ := gridShift t
  let E : ℝ := if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
  let T : ℕ := 2 * (t / 2) + 1
  have ha_t_pos : 0 < a_t := by
    dsimp [a_t]; exact one_div_pos.mpr (by exact_mod_cast horizPeriod_pos ht)
  let δ : ℝ := a - a_t
  have hδ : 0 < δ := sub_pos.mpr ha
  let r : ℝ := (δ * x + b - a_t * s_t) / a_t
  let k : ℤ := ⌊-r⌋
  have hkr : |(k : ℝ) + r| ≤ 1 := by
    have hk1 : (k : ℝ) ≤ -r := Int.floor_le (-r)
    have hk2 : -r < (k : ℝ) + 1 := Int.lt_floor_add_one (-r)
    rw [abs_le]; constructor <;> linarith
  let h_k : ℝ → ℝ := fun u ↦ refParabolaInt t (u - (k : ℝ))
  let g₁ : ℝ → ℝ := fun u ↦ gridParabolaInt t (u - (k : ℝ))
  have hB : |δ * x + (b - a_t * (s_t - (k : ℝ)))| ≤ a_t := by
    have heq : δ * x + (b - a_t * (s_t - (k : ℝ))) = a_t * ((k : ℝ) + r) := by
      dsimp [r]; field_simp; ring
    rw [heq, abs_mul, abs_of_pos ha_t_pos]
    nlinarith
  have hquad_gap : ∀ u : ℝ,
      h_k u - h_k x ≤ parabola a b c u - parabola a b c x + a_t ^ 2 / (2 * δ) := by
    intro u
    have hid : (parabola a b c u - h_k u) - (parabola a b c x - h_k x) =
        δ / 2 * (u - x) ^ 2 + (δ * x + (b - a_t * (s_t - (k : ℝ)))) * (u - x) := by
      dsimp [h_k, δ, a_t, s_t]
      rw [parabola_apply, parabola_apply, refParabolaInt_apply, refParabolaInt_apply,
        refParabola_apply, refParabola_apply]
      ring
    have hsq := sq_quad_complete_lower hδ (u - x)
      (B := δ * x + (b - a_t * (s_t - (k : ℝ))))
    have hBsq : (δ * x + (b - a_t * (s_t - (k : ℝ)))) ^ 2 ≤ a_t ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (δ * x + (b - a_t * (s_t - (k : ℝ))))]) hB
    have hdiv : (δ * x + (b - a_t * (s_t - (k : ℝ)))) ^ 2 / (2 * δ) ≤ a_t ^ 2 / (2 * δ) :=
      div_le_div_of_nonneg_right hBsq (by positivity)
    linarith
  let C_shift : ℝ := parabola a b c x - h_k x - E - a_t ^ 2 / (2 * δ)
  let v : ℤ := ⌊C_shift⌋
  have hv1 : (v : ℝ) ≤ C_shift := Int.floor_le C_shift
  have hv2 : C_shift - 1 < (v : ℝ) := by linarith [Int.lt_floor_add_one C_shift]
  let f₀ : ℝ → ℝ := fun u ↦ gridParabolaInt t (u + ((-k : ℤ) : ℝ))
  have hf₀_conv : ConvexOn ℝ univ f₀ := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    have hc := (convexOn_gridParabolaInt t).2 (mem_univ (u₁ + ((-k : ℤ) : ℝ)))
      (mem_univ (u₂ + ((-k : ℤ) : ℝ))) hc₁ hc₂ hsum
    have hlin : c₁ * (u₁ + ((-k : ℤ) : ℝ)) + c₂ * (u₂ + ((-k : ℤ) : ℝ)) =
        c₁ * u₁ + c₂ * u₂ + ((-k : ℤ) : ℝ) := by
      calc c₁ * (u₁ + ((-k : ℤ) : ℝ)) + c₂ * (u₂ + ((-k : ℤ) : ℝ))
          = c₁ * u₁ + c₂ * u₂ + (c₁ + c₂) * ((-k : ℤ) : ℝ) := by ring
        _ = c₁ * u₁ + c₂ * u₂ + 1 * ((-k : ℤ) : ℝ) := by rw [hsum]
        _ = c₁ * u₁ + c₂ * u₂ + ((-k : ℤ) : ℝ) := by ring
    simp only [f₀, smul_eq_mul] at hc ⊢
    rwa [hlin] at hc
  let f : ℝ → ℝ := fun u ↦ f₀ u + (v : ℝ)
  have hf_conv : ConvexOn ℝ univ f := hf₀_conv.add_const (v : ℝ)
  have hfg : ∀ u : ℝ, f u ≤ parabola a b c u := fun u ↦ by
    have hu_err := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht (u - (k : ℝ)))).2
    have hfu : f u = g₁ u + (v : ℝ) := by simp [f, f₀, g₁, sub_eq_add_neg]
    have hhk := hquad_gap u
    change gridParabolaInt t (u - (k : ℝ)) - refParabolaInt t (u - (k : ℝ)) ≤ E at hu_err
    dsimp [g₁, h_k, C_shift] at hfu hu_err hhk hv1 ⊢
    linarith
  have hmono := peelCurve_mono hf_conv hfg m x
  have hpeel_f : peelCurve m f x = peelCurve m (gridParabolaInt t) (x - (k : ℝ)) + (v : ℝ) := by
    dsimp [f, f₀]
    rw [peelCurve_add_int m hf₀_conv v x,
      peelCurve_comp_add_int m (gridParabolaInt t) (-k) x]
    simp [sub_eq_add_neg]
  have hgrid := (peelCurve_gridParabolaInt_bounds' ht m (x - (k : ℝ))).1
  have hx_err := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht (x - (k : ℝ)))).1
  change -E ≤ gridParabolaInt t (x - (k : ℝ)) - refParabolaInt t (x - (k : ℝ)) at hx_err
  dsimp [T, h_k, C_shift] at hgrid hv2 ⊢
  linarith

/-- Finite-step upper parabolic sandwich: whenever `1 ≤ t` and `0 ≤ a < 1 / H_t`, `m` steps of
grid peeling on `parabola a b c` advance vertically by at most
`⌊m / T_t⌋ + 1 + (2 E_t + a_t² / (2(a_t - a)) + 1)`, uniformly in `m` and `x : ℝ`. -/
theorem peelCurve_parabola_upper_sandwich {t : ℕ} (ht : 1 ≤ t) {a : ℝ} (ha0 : 0 ≤ a)
    (hlt : a < 1 / (horizPeriod t : ℝ)) (b c : ℝ) (m : ℕ) (x : ℝ) :
    let a_t := 1 / (horizPeriod t : ℝ)
    let E := if t = 1 then (1 / 8 : ℝ) else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
    let T := 2 * (t / 2) + 1
    peelCurve m (parabola a b c) x ≤
      parabola a b c x + (((m / T : ℕ) : ℝ) + 1) + (2 * E + a_t ^ 2 / (2 * (a_t - a)) + 1) := by
  dsimp only
  let a_t : ℝ := 1 / (horizPeriod t : ℝ)
  let s_t : ℝ := gridShift t
  let E : ℝ := if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
  let T : ℕ := 2 * (t / 2) + 1
  have ha_t_pos : 0 < a_t := by
    dsimp [a_t]; exact one_div_pos.mpr (by exact_mod_cast horizPeriod_pos ht)
  let δ : ℝ := a_t - a
  have hδ : 0 < δ := sub_pos.mpr hlt
  let r : ℝ := (δ * x + a_t * s_t - b) / a_t
  let k : ℤ := ⌊r⌋
  have hkr : |r - (k : ℝ)| ≤ 1 := by
    have hk1 : (k : ℝ) ≤ r := Int.floor_le r
    have hk2 : r < (k : ℝ) + 1 := Int.lt_floor_add_one r
    rw [abs_le]; constructor <;> linarith
  let h_k : ℝ → ℝ := fun u ↦ refParabolaInt t (u - (k : ℝ))
  let g₁ : ℝ → ℝ := fun u ↦ gridParabolaInt t (u - (k : ℝ))
  have hB : |δ * x + (a_t * (s_t - (k : ℝ)) - b)| ≤ a_t := by
    have heq : δ * x + (a_t * (s_t - (k : ℝ)) - b) = a_t * (r - (k : ℝ)) := by
      dsimp [r]; field_simp; ring
    rw [heq, abs_mul, abs_of_pos ha_t_pos]
    nlinarith
  have hquad_gap : ∀ u : ℝ,
      parabola a b c u - parabola a b c x ≤ h_k u - h_k x + a_t ^ 2 / (2 * δ) := by
    intro u
    have hid : (h_k u - parabola a b c u) - (h_k x - parabola a b c x) =
        δ / 2 * (u - x) ^ 2 + (δ * x + (a_t * (s_t - (k : ℝ)) - b)) * (u - x) := by
      dsimp [h_k, δ, a_t, s_t]
      rw [parabola_apply, parabola_apply, refParabolaInt_apply, refParabolaInt_apply,
        refParabola_apply, refParabola_apply]
      ring
    have hsq := sq_quad_complete_lower hδ (u - x)
      (B := δ * x + (a_t * (s_t - (k : ℝ)) - b))
    have hBsq : (δ * x + (a_t * (s_t - (k : ℝ)) - b)) ^ 2 ≤ a_t ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (δ * x + (a_t * (s_t - (k : ℝ)) - b))]) hB
    have hdiv : (δ * x + (a_t * (s_t - (k : ℝ)) - b)) ^ 2 / (2 * δ) ≤ a_t ^ 2 / (2 * δ) :=
      div_le_div_of_nonneg_right hBsq (by positivity)
    linarith
  let C_hi : ℝ := parabola a b c x - h_k x + E + a_t ^ 2 / (2 * δ)
  let v : ℤ := ⌈C_hi⌉
  have hv1 : C_hi ≤ (v : ℝ) := Int.le_ceil C_hi
  have hv2 : (v : ℝ) < C_hi + 1 := Int.ceil_lt_add_one C_hi
  let f₀ : ℝ → ℝ := fun u ↦ gridParabolaInt t (u + ((-k : ℤ) : ℝ))
  have hf₀_conv : ConvexOn ℝ univ f₀ := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    have hc := (convexOn_gridParabolaInt t).2 (mem_univ (u₁ + ((-k : ℤ) : ℝ)))
      (mem_univ (u₂ + ((-k : ℤ) : ℝ))) hc₁ hc₂ hsum
    have hlin : c₁ * (u₁ + ((-k : ℤ) : ℝ)) + c₂ * (u₂ + ((-k : ℤ) : ℝ)) =
        c₁ * u₁ + c₂ * u₂ + ((-k : ℤ) : ℝ) := by
      calc c₁ * (u₁ + ((-k : ℤ) : ℝ)) + c₂ * (u₂ + ((-k : ℤ) : ℝ))
          = c₁ * u₁ + c₂ * u₂ + (c₁ + c₂) * ((-k : ℤ) : ℝ) := by ring
        _ = c₁ * u₁ + c₂ * u₂ + 1 * ((-k : ℤ) : ℝ) := by rw [hsum]
        _ = c₁ * u₁ + c₂ * u₂ + ((-k : ℤ) : ℝ) := by ring
    simp only [f₀, smul_eq_mul] at hc ⊢
    rwa [hlin] at hc
  let f : ℝ → ℝ := fun u ↦ f₀ u + (v : ℝ)
  have hgf : ∀ u : ℝ, parabola a b c u ≤ f u := fun u ↦ by
    have hu_err := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht (u - (k : ℝ)))).1
    have hfu : f u = g₁ u + (v : ℝ) := by simp [f, f₀, g₁, sub_eq_add_neg]
    have hhk := hquad_gap u
    change -E ≤ gridParabolaInt t (u - (k : ℝ)) - refParabolaInt t (u - (k : ℝ)) at hu_err
    dsimp [g₁, h_k, C_hi] at hfu hu_err hhk hv1 ⊢
    linarith
  have hmono := peelCurve_mono (convexOn_parabola ha0 b c) hgf m x
  have hpeel_f : peelCurve m f x = peelCurve m (gridParabolaInt t) (x - (k : ℝ)) + (v : ℝ) := by
    dsimp [f, f₀]
    rw [peelCurve_add_int m hf₀_conv v x,
      peelCurve_comp_add_int m (gridParabolaInt t) (-k) x]
    simp [sub_eq_add_neg]
  have hgrid := (peelCurve_gridParabolaInt_bounds' ht m (x - (k : ℝ))).2
  have hx_err := (abs_le.mp (abs_gridParabolaInt_sub_refParabolaInt_le ht (x - (k : ℝ)))).2
  change gridParabolaInt t (x - (k : ℝ)) - refParabolaInt t (x - (k : ℝ)) ≤ E at hx_err
  dsimp [T, h_k, C_hi] at hgrid hv2 ⊢
  linarith

/-! ### 5. Average Vertical Speeds of General Parabolas (Theorem 3) -/

/-- Lower average-speed bound from `1 / H_t < a`: `1 / (2 * (t / 2) + 1) ≤ v_-(parabola a b c)`. -/
theorem lowerAvgSpeed_parabola_ge_of_gt {t : ℕ} (ht : 1 ≤ t) {a : ℝ}
    (ha : 1 / (horizPeriod t : ℝ) < a) (b c : ℝ) :
    (1 / ((2 * (t / 2) + 1 : ℕ) : ℝ) : EReal) ≤ lowerAvgSpeed (parabola a b c) := by
  let a_t : ℝ := 1 / (horizPeriod t : ℝ)
  let E : ℝ := if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
  refine lowerAvgSpeed_ge_of_forall_sandwich (g := parabola a b c)
    (T := 2 * (t / 2) + 1) (by omega) (C := 2 * E + a_t ^ 2 / (2 * (a - a_t)) + 1) fun m x ↦ ?_
  linarith [peelCurve_parabola_lower_sandwich ht ha b c m x]

/-- Upper average-speed bound from `0 ≤ a < 1 / H_t`:
`v_+(parabola a b c) ≤ 1 / (2 * (t / 2) + 1)`. -/
theorem upperAvgSpeed_parabola_le_of_lt {t : ℕ} (ht : 1 ≤ t) {a : ℝ} (ha0 : 0 ≤ a)
    (hlt : a < 1 / (horizPeriod t : ℝ)) (b c : ℝ) :
    upperAvgSpeed (parabola a b c) ≤ (1 / ((2 * (t / 2) + 1 : ℕ) : ℝ) : EReal) := by
  let a_t : ℝ := 1 / (horizPeriod t : ℝ)
  let E : ℝ := if t = 1 then 1 / 8 else 40 * ((t : ℝ) ^ 2 * Real.log (t : ℝ))
  refine upperAvgSpeed_le_of_forall_sandwich (g := parabola a b c)
    (T := 2 * (t / 2) + 1) (by omega) (C := 1 + (2 * E + a_t ^ 2 / (2 * (a_t - a)) + 1))
    fun m x ↦ ?_
  linarith [peelCurve_parabola_upper_sandwich ht ha0 hlt b c m x]

/-- For `1 < a`, `parabola a b c` has exact average vertical speed `1`. -/
theorem hasAverageSpeed_parabola_of_gt_one {a : ℝ} (ha : 1 < a) (b c : ℝ) :
    HasAverageSpeed (parabola a b c) 1 := by
  have ha' : 1 / (horizPeriod 1 : ℝ) < a := by simpa using ha
  have hlo := lowerAvgSpeed_parabola_ge_of_gt (by decide : 1 ≤ 1) ha' b c
  have hhi := upperAvgSpeed_parabola_le_one (zero_le_one.trans ha.le) b c
  have hmid := lowerAvgSpeed_le_upperAvgSpeed (parabola a b c)
  have hlo' : (1 : EReal) ≤ lowerAvgSpeed (parabola a b c) := by norm_num at hlo; exact hlo
  exact hasAverageSpeed_iff.mpr
    ⟨le_antisymm (hmid.trans hhi) hlo', le_antisymm hhi (hlo'.trans hmid)⟩

/-- **Theorem 3 (`average-speed`)**: sharp upper and lower bounds (and exact values in the odd
interior case and for `a > 1`) for the average vertical grid-peeling speed of
`y = a x² / 2 + b x + c`:
1. If `1 / H_t < a < 1 / H_{t-1}` with odd `t ≥ 3`, or `a > 1 / H_1 = 1`, then `v = 1 / t`.
2. If `1 / H_t < a < 1 / H_{t-1}` with even `t ≥ 2`, then `1 / (t + 1) ≤ v_- ≤ v_+ ≤ 1 / (t - 1)`.
3. If `a = 1 / H_t` with odd `t ≥ 1`, then `1 / (t + 2) ≤ v_- ≤ v_+ ≤ 1 / t`.
4. If `a = 1 / H_t` with even `t ≥ 2`, then `1 / (t + 1) ≤ v_- ≤ v_+ ≤ 1 / (t - 1)`. -/
theorem thm_averageSpeed (a b c : ℝ) :
    (∀ {t : ℕ}, 1 ≤ t → Odd t →
      (if t = 1 then 1 / (horizPeriod 1 : ℝ) < a
       else 1 / (horizPeriod t : ℝ) < a ∧ a < 1 / (horizPeriod (t - 1) : ℝ)) →
      HasAverageSpeed (parabola a b c) (1 / (t : ℝ))) ∧
    (∀ {t : ℕ}, 2 ≤ t → Even t →
      1 / (horizPeriod t : ℝ) < a → a < 1 / (horizPeriod (t - 1) : ℝ) →
      (1 / ((t + 1 : ℕ) : ℝ) : EReal) ≤ lowerAvgSpeed (parabola a b c) ∧
        lowerAvgSpeed (parabola a b c) ≤ upperAvgSpeed (parabola a b c) ∧
        upperAvgSpeed (parabola a b c) ≤ (1 / ((t - 1 : ℕ) : ℝ) : EReal)) ∧
    (∀ {t : ℕ}, 1 ≤ t → Odd t → a = 1 / (horizPeriod t : ℝ) →
      (1 / ((t + 2 : ℕ) : ℝ) : EReal) ≤ lowerAvgSpeed (parabola a b c) ∧
        lowerAvgSpeed (parabola a b c) ≤ upperAvgSpeed (parabola a b c) ∧
        upperAvgSpeed (parabola a b c) ≤ (1 / (t : ℝ) : EReal)) ∧
    (∀ {t : ℕ}, 2 ≤ t → Even t → a = 1 / (horizPeriod t : ℝ) →
      (1 / ((t + 1 : ℕ) : ℝ) : EReal) ≤ lowerAvgSpeed (parabola a b c) ∧
        lowerAvgSpeed (parabola a b c) ≤ upperAvgSpeed (parabola a b c) ∧
        upperAvgSpeed (parabola a b c) ≤ (1 / ((t - 1 : ℕ) : ℝ) : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht hodd ha
    by_cases h1 : t = 1
    · subst h1
      simp only [↓reduceIte, horizPeriod_one, Nat.cast_one, div_one] at ha ⊢
      exact hasAverageSpeed_parabola_of_gt_one ha b c
    · simp only [h1, ↓reduceIte] at ha
      have ha0 : 0 ≤ a := by
        have hpos : (0 : ℝ) ≤ 1 / (horizPeriod t : ℝ) := by positivity
        linarith [ha.1]
      have hT : 2 * (t / 2) + 1 = t := by obtain ⟨k, rfl⟩ := hodd; omega
      have hTp : 2 * ((t - 1) / 2) + 1 = t := by obtain ⟨k, rfl⟩ := hodd; omega
      have ht1 : 1 ≤ t - 1 := by omega
      have hlo := lowerAvgSpeed_parabola_ge_of_gt ht ha.1 b c
      have hhi := upperAvgSpeed_parabola_le_of_lt ht1 ha0 ha.2 b c
      rw [hT] at hlo
      rw [hTp] at hhi
      have hmid := lowerAvgSpeed_le_upperAvgSpeed (parabola a b c)
      exact hasAverageSpeed_iff.mpr
        ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩
  · intro t ht hev ha_lo ha_hi
    have ht1 : 1 ≤ t := by omega
    have ha0 : 0 ≤ a := by
      have hpos : (0 : ℝ) ≤ 1 / (horizPeriod t : ℝ) := by positivity
      linarith
    have hT : 2 * (t / 2) + 1 = t + 1 := by obtain ⟨k, rfl⟩ := hev; omega
    have hTp : 2 * ((t - 1) / 2) + 1 = t - 1 := by obtain ⟨k, rfl⟩ := hev; omega
    have hlo := lowerAvgSpeed_parabola_ge_of_gt ht1 ha_lo b c
    have hhi := upperAvgSpeed_parabola_le_of_lt (by omega : 1 ≤ t - 1) ha0 ha_hi b c
    rw [hT] at hlo
    rw [hTp] at hhi
    exact ⟨hlo, lowerAvgSpeed_le_upperAvgSpeed _, hhi⟩
  · intro t ht hodd ha_eq
    subst ha_eq
    have ha0 : 0 ≤ 1 / (horizPeriod t : ℝ) := by positivity
    have hH_succ : (horizPeriod t : ℝ) < (horizPeriod (t + 1) : ℝ) := by
      exact_mod_cast horizPeriod_strictMono (Nat.lt_succ_self t)
    have ha_gt : 1 / (horizPeriod (t + 1) : ℝ) < 1 / (horizPeriod t : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast horizPeriod_pos ht) hH_succ
    have hlo := lowerAvgSpeed_parabola_ge_of_gt (by omega : 1 ≤ t + 1) ha_gt b c
    have hT_succ : 2 * ((t + 1) / 2) + 1 = t + 2 := by obtain ⟨k, rfl⟩ := hodd; omega
    rw [hT_succ] at hlo
    refine ⟨hlo, lowerAvgSpeed_le_upperAvgSpeed _, ?_⟩
    by_cases h1 : t = 1
    · subst h1
      simpa using upperAvgSpeed_parabola_le_one ha0 b c
    · have ht1 : 1 ≤ t - 1 := by omega
      have hH_pred : (horizPeriod (t - 1) : ℝ) < (horizPeriod t : ℝ) := by
        exact_mod_cast horizPeriod_strictMono (by omega : t - 1 < t)
      have ha_lt : 1 / (horizPeriod t : ℝ) < 1 / (horizPeriod (t - 1) : ℝ) :=
        one_div_lt_one_div_of_lt (by exact_mod_cast horizPeriod_pos ht1) hH_pred
      have hhi := upperAvgSpeed_parabola_le_of_lt ht1 ha0 ha_lt b c
      have hTp : 2 * ((t - 1) / 2) + 1 = t := by obtain ⟨k, rfl⟩ := hodd; omega
      rwa [hTp] at hhi
  · intro t ht hev ha_eq
    subst ha_eq
    have ht1 : 1 ≤ t := by omega
    have ha0 : 0 ≤ 1 / (horizPeriod t : ℝ) := by positivity
    have hH_succ : (horizPeriod t : ℝ) < (horizPeriod (t + 1) : ℝ) := by
      exact_mod_cast horizPeriod_strictMono (Nat.lt_succ_self t)
    have ha_gt : 1 / (horizPeriod (t + 1) : ℝ) < 1 / (horizPeriod t : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast horizPeriod_pos ht1) hH_succ
    have hlo := lowerAvgSpeed_parabola_ge_of_gt (by omega : 1 ≤ t + 1) ha_gt b c
    have hT_succ : 2 * ((t + 1) / 2) + 1 = t + 1 := by obtain ⟨k, rfl⟩ := hev; omega
    rw [hT_succ] at hlo
    have hH_pred : (horizPeriod (t - 1) : ℝ) < (horizPeriod t : ℝ) := by
      exact_mod_cast horizPeriod_strictMono (by omega : t - 1 < t)
    have ha_lt : 1 / (horizPeriod t : ℝ) < 1 / (horizPeriod (t - 1) : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast horizPeriod_pos (by omega : 1 ≤ t - 1)) hH_pred
    have hhi := upperAvgSpeed_parabola_le_of_lt (by omega : 1 ≤ t - 1) ha0 ha_lt b c
    have hTp : 2 * ((t - 1) / 2) + 1 = t - 1 := by obtain ⟨k, rfl⟩ := hev; omega
    rw [hTp] at hhi
    exact ⟨hlo, lowerAvgSpeed_le_upperAvgSpeed _, hhi⟩

end Papers.arxiv_2402_15787
