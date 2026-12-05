module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_10678.ArbitraryUpperBounds
public import Papers.arxiv_2403_10678.CoveringLowerBounds
public import Papers.arxiv_2403_10678.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube occupancy upper bounds and self-similar propagation

This module connects the Section 2 arbitrary-collection upper bound (`Proposition \ref{18}`), the
Section 1 tube family $\mathcal{T}_N$, and the Section 3 self-similar examples from
*On the $N$-set occupancy problem* (Demeter–Zhang), using standard Lean axioms:

* `tubeFamily_exists_sq_cover`: explicit covering of every segment tube `T ∈ tubeFamily N` by a
  member of a canonical collection `𝒞` of at most `234 * N ^ 2` sets, each of size at most `4 * N`.
* `tubeOccupancyConstant_le_log_div_log_log`: the Section 2 upper bound
  `C(\mathcal{T}_N) \le C \log N / \log \log N`.
* `tubeOccupancyConstant_pow_two_pow_le_rpow_eventually`: Section 3 self-similar $N^\varepsilon$
  bound at scales `N = 2 ^ (2 ^ n)`.
* `pack_corner_square_tube_inter_le`: the second explicit $O(\sqrt{N})$ example from Section 3,
  packing all `M ^ 2` fine grid squares inside a single coarse `1 / M`-square.
* `parabola_curve_tube_inter_le` and `tubeOccupancyConstant_le_nine_mul_sqrt`: the third
  explicit $O(\sqrt{N})$ example from Section 3, placing $N$ squares along the strictly convex
  parabola $y = x^2$.
-/

public section

namespace Papers.arxiv_2403_10678

/-! ### Rounded-tube $O(N^2)$ covering of `tubeFamily N` -/

private noncomputable def roundedTube (N : ℕ) (p : Bool × ℤ × ℤ) : Finset (Fin (N ^ 2)) :=
  let α₀ : ℝ := (p.2.1 : ℝ) / (4 * (N : ℝ))
  let β₀ : ℝ := (p.2.2 : ℝ) / (4 * (N : ℝ))
  @Finset.filter _ (fun q : Fin (N ^ 2) ↦
    let g := gridEquiv N q
    let u : ℝ := if p.1 then (g.2 : ℝ) + 1 / 2 else (g.1 : ℝ) + 1 / 2
    let v : ℝ := if p.1 then (g.1 : ℝ) + 1 / 2 else (g.2 : ℝ) + 1 / 2
    |v - (α₀ * u + (N : ℝ) * β₀)| ≤ 3 / 2) (Classical.decPred _) Finset.univ

private lemma card_roundedTube_le {N : ℕ} (hN : 1 ≤ N) (p : Bool × ℤ × ℤ) :
    (roundedTube N p).card ≤ 4 * N := by
  classical
  let α₀ : ℝ := (p.2.1 : ℝ) / (4 * (N : ℝ))
  let β₀ : ℝ := (p.2.2 : ℝ) / (4 * (N : ℝ))
  let center : ℕ → ℝ := fun k ↦ α₀ * ((k : ℝ) + 1 / 2) + (N : ℝ) * β₀ - 1 / 2
  let fiber : ℕ → Finset (Fin (N ^ 2)) := fun k ↦
    (Finset.Icc (Int.ceil (center k - 3 / 2)) (Int.floor (center k + 3 / 2))).attach.image
      fun z ↦ (gridEquiv N).symm
        (if p.1 then (⟨min z.1.toNat (N - 1), by omega⟩, ⟨min k (N - 1), by omega⟩)
         else (⟨min k (N - 1), by omega⟩, ⟨min z.1.toNat (N - 1), by omega⟩))
  have hsub : roundedTube N p ⊆ (Finset.range N).biUnion fiber := by
    intro q hq
    rw [roundedTube, Finset.mem_filter] at hq
    let g := gridEquiv N q
    let k : ℕ := if p.1 then g.2.1 else g.1.1
    let zval : ℕ := if p.1 then g.1.1 else g.2.1
    have hk_lt : k < N := by
      rcases hbool : p.1 with _ | _ <;>
        simp only [k, hbool, Bool.false_eq_true, ↓reduceIte] <;>
        [exact g.1.isLt; exact g.2.isLt]
    have hz_lt : zval < N := by
      rcases hbool : p.1 with _ | _ <;>
        simp only [zval, hbool, Bool.false_eq_true, ↓reduceIte] <;>
        [exact g.2.isLt; exact g.1.isLt]
    have hq_cond : |(zval : ℝ) - center k| ≤ 3 / 2 := by
      have h2 := hq.2
      dsimp only at h2
      rcases hbool : p.1 with _ | _
      · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        have hid : ((g.2.1 : ℝ) - center g.1.1) =
            ((g.2 : ℝ) + 1 / 2) - (α₀ * ((g.1 : ℝ) + 1 / 2) + (N : ℝ) * β₀) := by
          dsimp only [center, α₀, β₀]; ring
        simpa [k, zval, hbool, hid] using h2
      · simp only [hbool, ↓reduceIte] at h2 ⊢
        have hid : ((g.1.1 : ℝ) - center g.2.1) =
            ((g.1 : ℝ) + 1 / 2) - (α₀ * ((g.2 : ℝ) + 1 / 2) + (N : ℝ) * β₀) := by
          dsimp only [center, α₀, β₀]; ring
        simpa [k, zval, hbool, hid] using h2
    have hz_mem : (zval : ℤ) ∈ Finset.Icc (Int.ceil (center k - 3 / 2))
        (Int.floor (center k + 3 / 2)) := by
      have habs := abs_le.mp hq_cond
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by push_cast; linarith),
        Int.le_floor.mpr (by push_cast; linarith)⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      Finset.mem_image.mpr ⟨⟨(zval : ℤ), hz_mem⟩, Finset.mem_attach _ _, ?_⟩⟩
    have hz_min : min (zval : ℤ).toNat (N - 1) = zval := by
      rw [Int.toNat_natCast]
      exact min_eq_left (by omega)
    have hk_min : min k (N - 1) = k := min_eq_left (by omega)
    apply (gridEquiv N).injective
    rw [Equiv.apply_symm_apply]
    rcases hbool : p.1 with _ | _ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hz_min, hk_min] <;>
      ext <;> simp [k, zval, g, hbool]
  have hfib_card : ∀ k ∈ Finset.range N, (fiber k).card ≤ 4 := by
    intro k _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach, Int.card_Icc]
    have ha : center k - 3 / 2 ≤ (Int.ceil (center k - 3 / 2) : ℝ) := Int.le_ceil _
    have hb : (Int.floor (center k + 3 / 2) : ℝ) ≤ center k + 3 / 2 := Int.floor_le _
    have hreal : ((Int.floor (center k + 3 / 2) + 1 -
        Int.ceil (center k - 3 / 2) : ℤ) : ℝ) ≤ 4 := by
      push_cast; linarith
    have hint : Int.floor (center k + 3 / 2) + 1 - Int.ceil (center k - 3 / 2) ≤ 4 := by
      exact_mod_cast hreal
    omega
  calc (roundedTube N p).card
      ≤ ((Finset.range N).biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range N, (fiber k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range N, 4 := Finset.sum_le_sum hfib_card
    _ = 4 * N := by simp [Finset.sum_const]; ring

private lemma tubeOfSegment_subset_roundedTube {N : ℕ} (hN : 1 ≤ N)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    ∃ p ∈ ((Finset.univ : Finset Bool) ×ˢ
        Finset.Icc (-4 * (N : ℤ)) (4 * N) ×ˢ Finset.Icc (-4 * (N : ℤ)) (8 * N)),
      tubeOfSegment N a b ⊆ roundedTube N p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hne : (tubeOfSegment N a b).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨x₀, hx₀sq, hx₀seg⟩ := mem_tubeOfSegment.mp hq₀
    rw [gridSquareIdx_apply] at hx₀sq
    have hx₀_unit := mem_unit_of_mem_gridSquare hx₀sq
    rw [segment_eq_image] at hx₀seg
    obtain ⟨t₀, _, ht₀⟩ := hx₀seg
    have hx₀0 : (1 - t₀) * a 0 + t₀ * b 0 = x₀ 0 := by
      have := congrFun (congrArg WithLp.ofLp ht₀) 0
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hx₀1 : (1 - t₀) * a 1 + t₀ * b 1 = x₀ 1 := by
      have := congrFun (congrArg WithLp.ofLp ht₀) 1
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    let bflag : Bool := decide (|b 0 - a 0| < |b 1 - a 1|)
    let α : ℝ :=
      if bflag then (b 0 - a 0) / (b 1 - a 1)
      else if b 0 = a 0 then 0 else (b 1 - a 1) / (b 0 - a 0)
    let β : ℝ := if bflag then x₀ 0 - α * x₀ 1 else x₀ 1 - α * x₀ 0
    have hα_abs : |α| ≤ 1 := by
      dsimp only [α]
      by_cases h1 : |b 0 - a 0| < |b 1 - a 1|
      · have hbflag : bflag = true := decide_eq_true h1
        simp only [hbflag, ↓reduceIte]
        have hpos : 0 < |b 1 - a 1| := (abs_nonneg _).trans_lt h1
        rw [abs_div, div_le_one hpos]
        exact h1.le
      · have hbflag : bflag = false := decide_eq_false h1
        simp only [hbflag, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : b 0 = a 0
        · simp only [h2, ↓reduceIte, abs_zero]
          norm_num
        · simp only [h2, ↓reduceIte]
          have hge : |b 1 - a 1| ≤ |b 0 - a 0| := le_of_not_gt h1
          have hpos : 0 < |b 0 - a 0| := abs_pos.mpr (sub_ne_zero.mpr h2)
          rw [abs_div, div_le_one hpos]
          exact hge
    have hβ_bounds : -1 ≤ β ∧ β ≤ 2 := by
      have hx₀0_abs : |x₀ 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀_unit.1], hx₀_unit.2.1⟩
      have hx₀1_abs : |x₀ 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀_unit.2.2.1], hx₀_unit.2.2.2⟩
      have hαx1 : |α * x₀ 1| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul hα_abs hx₀1_abs (abs_nonneg _) zero_le_one
      have hαx0 : |α * x₀ 0| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul hα_abs hx₀0_abs (abs_nonneg _) zero_le_one
      dsimp only [β]
      split_ifs <;> [have := abs_le.mp hαx1; have := abs_le.mp hαx0] <;>
        constructor <;> linarith [hx₀_unit.1, hx₀_unit.2.1, hx₀_unit.2.2.1, hx₀_unit.2.2.2]
    let u : ℤ := Int.floor (4 * (N : ℝ) * α)
    let v : ℤ := Int.floor (4 * (N : ℝ) * β)
    have hu_mem : u ∈ Finset.Icc (-4 * (N : ℤ)) (4 * N) := by
      have hα1 := abs_le.mp hα_abs
      have hu1 : ((-4 * (N : ℤ) : ℤ) : ℝ) ≤ 4 * (N : ℝ) * α := by
        push_cast
        have := mul_le_mul_of_nonneg_left hα1.1 (by positivity : 0 ≤ 4 * (N : ℝ))
        linarith
      have hu2 : 4 * (N : ℝ) * α ≤ ((4 * (N : ℤ) : ℤ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hα1.2 (by positivity : 0 ≤ 4 * (N : ℝ))
        linarith
      have hu_le : (u : ℝ) ≤ ((4 * (N : ℤ) : ℤ) : ℝ) :=
        (Int.floor_le (4 * (N : ℝ) * α)).trans hu2
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hu1, by exact_mod_cast hu_le⟩
    have hv_mem : v ∈ Finset.Icc (-4 * (N : ℤ)) (8 * N) := by
      have hv1 : ((-4 * (N : ℤ) : ℤ) : ℝ) ≤ 4 * (N : ℝ) * β := by
        push_cast
        have := mul_le_mul_of_nonneg_left hβ_bounds.1 (by positivity : 0 ≤ 4 * (N : ℝ))
        linarith
      have hv2 : 4 * (N : ℝ) * β ≤ ((8 * (N : ℤ) : ℤ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hβ_bounds.2 (by positivity : 0 ≤ 4 * (N : ℝ))
        linarith
      have hv_le : (v : ℝ) ≤ ((8 * (N : ℤ) : ℤ) : ℝ) :=
        (Int.floor_le (4 * (N : ℝ) * β)).trans hv2
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hv1, by exact_mod_cast hv_le⟩
    refine ⟨(bflag, u, v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩⟩, fun q hq ↦ ?_⟩
    obtain ⟨x, hxsq, hxseg⟩ := mem_tubeOfSegment.mp hq
    rw [gridSquareIdx_apply] at hxsq
    have hx_unit := mem_unit_of_mem_gridSquare hxsq
    rw [mem_gridSquare] at hxsq
    rw [segment_eq_image] at hxseg
    obtain ⟨t, _, ht⟩ := hxseg
    have hx0 : (1 - t) * a 0 + t * b 0 = x 0 := by
      have := congrFun (congrArg WithLp.ofLp ht) 0
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hx1 : (1 - t) * a 1 + t * b 1 = x 1 := by
      have := congrFun (congrArg WithLp.ofLp ht) 1
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hline : if bflag then x 0 = α * x 1 + β else x 1 = α * x 0 + β := by
      have hdx : x 0 - x₀ 0 = (t - t₀) * (b 0 - a 0) := by rw [← hx0, ← hx₀0]; ring
      have hdy : x 1 - x₀ 1 = (t - t₀) * (b 1 - a 1) := by rw [← hx1, ← hx₀1]; ring
      by_cases h1 : |b 0 - a 0| < |b 1 - a 1|
      · have hbflag : bflag = true := decide_eq_true h1
        have hne1 : b 1 - a 1 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h1)
        simp only [hbflag, ↓reduceIte, α, β]
        have hid : x 0 - x₀ 0 = (b 0 - a 0) / (b 1 - a 1) * (x 1 - x₀ 1) := by
          rw [hdx, hdy]; field_simp [hne1]
        linarith
      · have hbflag : bflag = false := decide_eq_false h1
        simp only [hbflag, Bool.false_eq_true, ↓reduceIte, α, β]
        by_cases h2 : b 0 = a 0
        · simp only [h2, ↓reduceIte]
          have hzero1 : b 1 - a 1 = 0 := by
            have hle : |b 1 - a 1| ≤ |b 0 - a 0| := le_of_not_gt h1
            rw [h2, sub_self, abs_zero] at hle
            exact abs_nonpos_iff.mp hle
          rw [hzero1, mul_zero] at hdy
          linarith
        · simp only [h2, ↓reduceIte]
          have hne0 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr h2
          have hid : x 1 - x₀ 1 = (b 1 - a 1) / (b 0 - a 0) * (x 0 - x₀ 0) := by
            rw [hdx, hdy]; field_simp [hne0]
          linarith
    let α₀ : ℝ := (u : ℝ) / (4 * (N : ℝ))
    let β₀ : ℝ := (v : ℝ) / (4 * (N : ℝ))
    have hα₀_abs : |α₀| ≤ 1 := by
      have hu_b := Finset.mem_Icc.mp hu_mem
      have h1 : (-4 * (N : ℝ)) ≤ u := by exact_mod_cast hu_b.1
      have h2 : (u : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hu_b.2
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * N), div_le_one (by positivity)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hα_err : |α - α₀| ≤ 1 / (4 * (N : ℝ)) := by
      have h1 := Int.floor_le (4 * (N : ℝ) * α)
      have h2 := Int.lt_floor_add_one (4 * (N : ℝ) * α)
      have hid : α - α₀ = (4 * (N : ℝ) * α - (u : ℝ)) / (4 * (N : ℝ)) := by
        dsimp only [α₀]; field_simp
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * N)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have hβ_err : |β - β₀| ≤ 1 / (4 * (N : ℝ)) := by
      have h1 := Int.floor_le (4 * (N : ℝ) * β)
      have h2 := Int.lt_floor_add_one (4 * (N : ℝ) * β)
      have hid : β - β₀ = (4 * (N : ℝ) * β - (v : ℝ)) / (4 * (N : ℝ)) := by
        dsimp only [β₀]; field_simp
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * N)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have hg0_err : |((gridEquiv N q).1 : ℝ) + 1 / 2 - N * x 0| ≤ 1 / 2 := by
      have hl := mul_le_mul_of_nonneg_left hxsq.1 hNpos.le
      have hu := mul_le_mul_of_nonneg_left hxsq.2.1 hNpos.le
      have hid1 : (N : ℝ) * (((gridEquiv N q).1 : ℝ) / N) = ((gridEquiv N q).1 : ℝ) := by
        field_simp
      have hid2 : (N : ℝ) * ((((gridEquiv N q).1 : ℝ) + 1) / N) = ((gridEquiv N q).1 : ℝ) + 1 := by
        field_simp
      rw [hid1] at hl; rw [hid2] at hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hg1_err : |((gridEquiv N q).2 : ℝ) + 1 / 2 - N * x 1| ≤ 1 / 2 := by
      have hl := mul_le_mul_of_nonneg_left hxsq.2.2.1 hNpos.le
      have hu := mul_le_mul_of_nonneg_left hxsq.2.2.2 hNpos.le
      have hid1 : (N : ℝ) * (((gridEquiv N q).2 : ℝ) / N) = ((gridEquiv N q).2 : ℝ) := by
        field_simp
      have hid2 : (N : ℝ) * ((((gridEquiv N q).2 : ℝ) + 1) / N) = ((gridEquiv N q).2 : ℝ) + 1 := by
        field_simp
      rw [hid1] at hl; rw [hid2] at hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [roundedTube, Finset.mem_filter]
    refine ⟨Finset.mem_univ q, ?_⟩
    rcases hbool : bflag with _ | _
    · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at hline ⊢
      have hid : ((gridEquiv N q).2 : ℝ) + 1 / 2 - (α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2) +
          (N : ℝ) * β₀) =
          (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1) -
          α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0) +
          (N : ℝ) * ((α - α₀) * x 0) + (N : ℝ) * (β - β₀) := by
        rw [hline]; ring
      have hmul1 : |α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0)| ≤ 1 / 2 := by
        rw [abs_mul]
        have := mul_le_mul hα₀_abs hg0_err (abs_nonneg _) zero_le_one
        linarith
      have hmul2 : |(N : ℝ) * ((α - α₀) * x 0)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hNpos, abs_mul, abs_of_nonneg hx_unit.1]
        have h1 : |α - α₀| * x 0 ≤ 1 / (4 * (N : ℝ)) * 1 :=
          mul_le_mul hα_err hx_unit.2.1 hx_unit.1 (by positivity)
        have h2 : (N : ℝ) * (1 / (4 * (N : ℝ)) * 1) = 1 / 4 := by field_simp
        have hmul := mul_le_mul_of_nonneg_left h1 hNpos.le
        linarith
      have hmul3 : |(N : ℝ) * (β - β₀)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hNpos]
        have h1 := mul_le_mul_of_nonneg_left hβ_err hNpos.le
        have h2 : (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 / 4 := by field_simp
        linarith
      have htri : |((gridEquiv N q).2 : ℝ) + 1 / 2 - (α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2) +
          (N : ℝ) * β₀)| ≤
          |((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1| +
          |α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0)| +
          |(N : ℝ) * ((α - α₀) * x 0)| + |(N : ℝ) * (β - β₀)| := by
        rw [hid]
        have t1 := abs_add_le (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1 -
          α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0) + (N : ℝ) * ((α - α₀) * x 0))
          ((N : ℝ) * (β - β₀))
        have t2 := abs_add_le (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1 -
          α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0)) ((N : ℝ) * ((α - α₀) * x 0))
        have t3 := abs_sub_le (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1) 0
          (α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0))
        rw [sub_zero, zero_sub, abs_neg] at t3
        linarith
      change |((gridEquiv N q).2 : ℝ) + 1 / 2 -
        (α₀ * (((gridEquiv N q).1 : ℝ) + 1 / 2) + (N : ℝ) * β₀)| ≤ 3 / 2
      linarith
    · simp only [hbool, ↓reduceIte] at hline ⊢
      have hid : ((gridEquiv N q).1 : ℝ) + 1 / 2 - (α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2) +
          (N : ℝ) * β₀) =
          (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0) -
          α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1) +
          (N : ℝ) * ((α - α₀) * x 1) + (N : ℝ) * (β - β₀) := by
        rw [hline]; ring
      have hmul1 : |α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1)| ≤ 1 / 2 := by
        rw [abs_mul]
        have := mul_le_mul hα₀_abs hg1_err (abs_nonneg _) zero_le_one
        linarith
      have hmul2 : |(N : ℝ) * ((α - α₀) * x 1)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hNpos, abs_mul, abs_of_nonneg hx_unit.2.2.1]
        have h1 : |α - α₀| * x 1 ≤ 1 / (4 * (N : ℝ)) * 1 :=
          mul_le_mul hα_err hx_unit.2.2.2 hx_unit.2.2.1 (by positivity)
        have h2 : (N : ℝ) * (1 / (4 * (N : ℝ)) * 1) = 1 / 4 := by field_simp
        have hmul := mul_le_mul_of_nonneg_left h1 hNpos.le
        linarith
      have hmul3 : |(N : ℝ) * (β - β₀)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hNpos]
        have h1 := mul_le_mul_of_nonneg_left hβ_err hNpos.le
        have h2 : (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 / 4 := by field_simp
        linarith
      have htri : |((gridEquiv N q).1 : ℝ) + 1 / 2 - (α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2) +
          (N : ℝ) * β₀)| ≤
          |((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0| +
          |α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1)| +
          |(N : ℝ) * ((α - α₀) * x 1)| + |(N : ℝ) * (β - β₀)| := by
        rw [hid]
        have t1 := abs_add_le (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0 -
          α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1) + (N : ℝ) * ((α - α₀) * x 1))
          ((N : ℝ) * (β - β₀))
        have t2 := abs_add_le (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0 -
          α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1)) ((N : ℝ) * ((α - α₀) * x 1))
        have t3 := abs_sub_le (((gridEquiv N q).1 : ℝ) + 1 / 2 - (N : ℝ) * x 0) 0
          (α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2 - (N : ℝ) * x 1))
        rw [sub_zero, zero_sub, abs_neg] at t3
        linarith
      change |((gridEquiv N q).1 : ℝ) + 1 / 2 -
        (α₀ * (((gridEquiv N q).2 : ℝ) + 1 / 2) + (N : ℝ) * β₀)| ≤ 3 / 2
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    have h0 : (0 : ℤ) ∈ Finset.Icc (-4 * (N : ℤ)) (4 * N) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : (0 : ℤ) ∈ Finset.Icc (-4 * (N : ℤ)) (8 * N) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨(false, 0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨h0, h1⟩⟩, Finset.empty_subset _⟩

/-- Every segment tube `T ∈ tubeFamily N` is contained in one of at most `234 * N ^ 2` rounded
tubes, each containing at most `4 * N` grid squares. -/
theorem tubeFamily_exists_sq_cover {N : ℕ} (hN : 1 ≤ N) :
    ∃ 𝒞 : Finset (Finset (Fin (N ^ 2))),
      𝒞.card ≤ 234 * N ^ 2 ∧
      (∀ S ∈ 𝒞, S.card ≤ 4 * N) ∧
      (∀ T ∈ tubeFamily N, ∃ S ∈ 𝒞, T ⊆ S) := by
  let P : Finset (Bool × ℤ × ℤ) :=
    (Finset.univ : Finset Bool) ×ˢ
      Finset.Icc (-4 * (N : ℤ)) (4 * N) ×ˢ Finset.Icc (-4 * (N : ℤ)) (8 * N)
  let 𝒞 := P.image (roundedTube N)
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · have hP1 : (Finset.Icc (-4 * (N : ℤ)) (4 * N)).card ≤ 9 * N := by
      rw [Int.card_Icc]; omega
    have hP2 : (Finset.Icc (-4 * (N : ℤ)) (8 * N)).card ≤ 13 * N := by
      rw [Int.card_Icc]; omega
    have hPcard : P.card ≤ 234 * N ^ 2 := by
      dsimp only [P]
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      nlinarith
    exact Finset.card_image_le.trans hPcard
  · intro S hS
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
    exact card_roundedTube_le hN p
  · intro T hT
    obtain ⟨a, b, rfl⟩ := mem_tubeFamily.mp hT
    obtain ⟨p, hp, hsub⟩ := tubeOfSegment_subset_roundedTube hN a b
    exact ⟨roundedTube N p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hsub⟩

/-! ### Section 2 tube occupancy bound `O(log N / log log N)` -/

private lemma split_finset_into_nSets {N : ℕ} (k : ℕ) :
    ∀ S : Finset (Fin (N ^ 2)), S.card ≤ k * N →
      ∃ ℱ : Finset (Finset (Fin (N ^ 2))),
        ℱ.card ≤ k ∧ (∀ A ∈ ℱ, A.card = N) ∧ S ⊆ ℱ.biUnion id := by
  classical
  induction k with
  | zero =>
    intro S hS
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hS))
    refine ⟨∅, by simp, by simp, by simp [h0]⟩
  | succ k ih =>
    intro S hS
    have hN_sq : N ≤ (Finset.univ : Finset (Fin (N ^ 2))).card := by
      rw [Finset.card_univ, Fintype.card_fin, sq]
      exact Nat.le_mul_self N
    by_cases hSN : S.card ≤ N
    · have hdiff : N - S.card ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        omega
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hdiff
      have hdisj : Disjoint S P := disjoint_sdiff_self_right.mono_right hPsub
      let A := S ∪ P
      have hAcard : A.card = N := by
        rw [Finset.card_union_of_disjoint hdisj, hPcard]; omega
      refine ⟨{A}, by simp, fun X hX ↦ by simp only [Finset.mem_singleton] at hX; rw [hX, hAcard],
        fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, Finset.mem_singleton_self A,
          Finset.mem_union_left P hx⟩⟩
    · have hNlt : N ≤ S.card := by omega
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hNlt
      have hrest : (S \ A).card ≤ k * N := by
        rw [Finset.card_sdiff_of_subset hAS, hAcard]
        rw [Nat.succ_mul] at hS
        omega
      obtain ⟨ℱ, hℱcard, hℱn, hℱcov⟩ := ih (S \ A) hrest
      refine ⟨insert A ℱ, (Finset.card_insert_le A ℱ).trans (Nat.succ_le_succ hℱcard), ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXℱ
        · exact hAcard
        · exact hℱn X hXℱ
      · intro x hx
        by_cases hxA : x ∈ A
        · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_insert_self A ℱ, hxA⟩
        · obtain ⟨X, hXℱ, hxX⟩ := Finset.mem_biUnion.mp (hℱcov (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
          exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_insert_of_mem hXℱ, hxX⟩

/-- Tube occupancy upper bound from `Proposition \ref{18}` and the `O(N^2)` rounded-tube cover:
for large `N`, `tubeOccupancyConstant N ≤ C * Real.log N / Real.log (Real.log N)`. -/
theorem tubeOccupancyConstant_le_log_div_log_log :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (tubeOccupancyConstant N : ℝ) ≤ C * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨N₁, hN₁, hprop⟩ := occupancyConstant_le_log_div_log_log (3 / 2) 3
    (by norm_num) (by norm_num)
  refine ⟨12, by norm_num, max N₁ (936 ^ 2), le_trans hN₁ (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := (le_max_left N₁ _).trans hN
  have hN_936 : 936 ^ 2 ≤ N := (le_max_right N₁ _).trans hN
  have hN3 : 3 ≤ N := hN₁.trans hN_N₁
  have hN1 : 1 ≤ N := by omega
  obtain ⟨𝒞, h𝒞card, h𝒞len, h𝒞cov⟩ := tubeFamily_exists_sq_cover hN1
  have hex : ∀ S : Finset (Fin (N ^ 2)), ∃ ℱ : Finset (Finset (Fin (N ^ 2))),
      ℱ.card ≤ 4 ∧ (∀ A ∈ ℱ, A.card = N) ∧ (S ∈ 𝒞 → S ⊆ ℱ.biUnion id) := by
    intro S
    by_cases hS : S ∈ 𝒞
    · obtain ⟨ℱ, h1, h2, h3⟩ := split_finset_into_nSets 4 S (h𝒞len S hS)
      exact ⟨ℱ, h1, h2, fun _ ↦ h3⟩
    · exact ⟨∅, by simp, by simp, fun h ↦ absurd h hS⟩
  choose ℱ hℱcard hℱn hℱcov using hex
  let ℬ : Finset (Finset (Fin (N ^ 2))) := 𝒞.biUnion ℱ
  have hℬn : ∀ B ∈ ℬ, B.card = N := by
    intro B hB
    obtain ⟨S, _, hBS⟩ := Finset.mem_biUnion.mp hB
    exact hℱn S B hBS
  have hℬcard_nat : ℬ.card ≤ 936 * N ^ 2 := by
    have h1 : ℬ.card ≤ ∑ S ∈ 𝒞, (ℱ S).card := Finset.card_biUnion_le
    calc ℬ.card ≤ ∑ S ∈ 𝒞, (ℱ S).card := h1
      _ ≤ ∑ _S ∈ 𝒞, 4 := Finset.sum_le_sum fun S _ ↦ hℱcard S
      _ = 𝒞.card * 4 := by simp
      _ ≤ (234 * N ^ 2) * 4 := Nat.mul_le_mul_right 4 h𝒞card
      _ = 936 * N ^ 2 := by ring
  have hℬcard_rpow : (ℬ.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) + 3 / 2) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have h936_le : (936 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (936 : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_936
      have hsqrt : Real.sqrt ((936 : ℝ) ^ 2) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at hsqrt
      exact hsqrt
    have hpow2 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ ((1 : ℝ) + 3 / 2) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
      congr 1; norm_num
    calc (ℬ.card : ℝ) ≤ 936 * ((N : ℝ) ^ (2 : ℕ)) := by exact_mod_cast hℬcard_nat
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right h936_le (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) + 3 / 2) := hpow2
  have hℬ_occ := hprop N hN_N₁ ℬ hℬn hℬcard_rpow
  have htube_le : tubeOccupancyConstant N ≤ 4 * occupancyConstant N ℬ := by
    obtain ⟨S', hS'mem, hS'bound⟩ := exists_nSet_card_inter_le_occupancyConstant N ℬ
    have hS'card : S'.card = N := (Finset.mem_powersetCard.mp hS'mem).2
    refine tubeOccupancyConstant_le_of_forall hS'card fun a b ↦ ?_
    obtain ⟨S, hS𝒞, hTS⟩ := h𝒞cov (tubeOfSegment N a b) (tubeOfSegment_mem_tubeFamily N a b)
    have hT_sub : tubeOfSegment N a b ∩ S' ⊆ (ℱ S).biUnion (fun B ↦ B ∩ S') := by
      intro x hx
      rw [Finset.mem_inter] at hx
      obtain ⟨B, hBℱ, hxB⟩ := Finset.mem_biUnion.mp (hℱcov S hS𝒞 (hTS hx.1))
      exact Finset.mem_biUnion.mpr ⟨B, hBℱ, Finset.mem_inter.mpr ⟨hxB, hx.2⟩⟩
    calc (tubeOfSegment N a b ∩ S').card
        ≤ ((ℱ S).biUnion (fun B ↦ B ∩ S')).card := Finset.card_le_card hT_sub
      _ ≤ ∑ B ∈ ℱ S, (B ∩ S').card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ ℱ S, occupancyConstant N ℬ := Finset.sum_le_sum fun B hB ↦
          hS'bound B (Finset.mem_biUnion.mpr ⟨S, hS𝒞, hB⟩)
      _ = (ℱ S).card * occupancyConstant N ℬ := by simp
      _ ≤ 4 * occupancyConstant N ℬ := Nat.mul_le_mul_right _ (hℱcard S)
  have hcast : (tubeOccupancyConstant N : ℝ) ≤ 4 * (occupancyConstant N ℬ : ℝ) := by
    exact_mod_cast htube_le
  calc (tubeOccupancyConstant N : ℝ)
      ≤ 4 * (occupancyConstant N ℬ : ℝ) := hcast
    _ ≤ 4 * (3 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hℬ_occ (by norm_num)
    _ = 12 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring

/-! ### Section 3 self-similar $N^\varepsilon$ bound and single-square packing example -/

/-- Section 3 asymptotic self-similar bound: for every `ε > 0`, there exists `m : ℕ` such that
for all `n ≥ m`, `tubeOccupancyConstant (2 ^ (2 ^ n)) ≤ (2 ^ (2 ^ n)) ^ ε`. -/
theorem tubeOccupancyConstant_pow_two_pow_le_rpow_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (tubeOccupancyConstant (2 ^ (2 ^ n)) : ℝ) ≤ ((2 ^ (2 ^ n) : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := tubeOccupancyConstant_le_log_div_log_log
  have h2pow_top : Filter.Tendsto (fun m : ℕ ↦ ((2 ^ (2 ^ m) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    have hpow2 : Filter.Tendsto (fun m : ℕ ↦ (2 ^ m : ℕ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun m ↦ (Nat.lt_two_pow_self (n := m)).le)
        Filter.tendsto_id
    have hpow2' : Filter.Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact hpow2'.comp hpow2
  have hLL_top : Filter.Tendsto (fun m : ℕ ↦ Real.log (Real.log ((2 ^ (2 ^ m) : ℕ) : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h2pow_top)
  have hev_N₀ : ∀ᶠ m : ℕ in Filter.atTop, (N₀ : ℝ) ≤ ((2 ^ (2 ^ m) : ℕ) : ℝ) :=
    h2pow_top.eventually (Filter.eventually_ge_atTop (N₀ : ℝ))
  have hev_LL : ∀ᶠ m : ℕ in Filter.atTop,
      max 1 (C / ε) ≤ Real.log (Real.log ((2 ^ (2 ^ m) : ℕ) : ℝ)) :=
    hLL_top.eventually (Filter.eventually_ge_atTop (max 1 (C / ε)))
  obtain ⟨m, hmN₀, hmLL⟩ := (hev_N₀.and hev_LL).exists
  refine ⟨m, fun n hmn ↦ ?_⟩
  let N : ℕ := 2 ^ (2 ^ m)
  have hN_ge : N₀ ≤ N := by exact_mod_cast hmN₀
  have hLL_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hmLL
  have hLL_geC : C / ε ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hmLL
  have hLL_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le zero_lt_one hLL_ge1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := Real.log_le_rpow_div hNpos.le hε
  have hN_eq : ((N : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ (ε * (2 ^ m : ℕ)) := by
    dsimp only [N]
    rw [show ((2 ^ (2 ^ m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ m : ℕ) by push_cast; rfl]
    rw [← Real.rpow_natCast (2 : ℝ) (2 ^ m), ← Real.rpow_mul (by norm_num), mul_comm]
  have hm_bound : (tubeOccupancyConstant (2 ^ (2 ^ m)) : ℝ) ≤ (2 : ℝ) ^ (ε * (2 ^ m : ℕ)) := by
    calc (tubeOccupancyConstant (2 ^ (2 ^ m)) : ℝ)
        ≤ C * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := hbound N hN_ge
      _ ≤ C * ((N : ℝ) ^ ε / ε) / (C / ε) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hLL_geC
          exact mul_le_mul_of_nonneg_left hlog_le hC.le
      _ = (N : ℝ) ^ ε := by field_simp [hC.ne', hε.ne']
      _ = (2 : ℝ) ^ (ε * (2 ^ m : ℕ)) := hN_eq
  exact tubeOccupancyConstant_pow_two_pow_le_rpow hmn hm_bound

/-- Explicit `O(√N)` example (packing inside a single `1 / M`-square): selecting all `M ^ 2` fine
squares inside the corner `[0, 1 / M]^2` yields an `M ^ 2`-element set `S'` meeting every tube
in at most `4 * M` squares. -/
theorem pack_corner_square_tube_inter_le {M : ℕ} (hM : 1 ≤ M) :
    ∃ S' : Finset (Fin ((M ^ 2) ^ 2)), S'.card = M ^ 2 ∧
      ∀ a b : EuclideanSpace ℝ (Fin 2), (tubeOfSegment (M ^ 2) a b ∩ S').card ≤ 4 * M := by
  classical
  let f : Fin M × Fin M ↪ Fin ((M ^ 2) ^ 2) :=
    ⟨fun p ↦ (gridEquiv (M ^ 2)).symm (⟨p.1.1, by nlinarith [p.1.isLt]⟩,
        ⟨p.2.1, by nlinarith [p.2.isLt]⟩),
     fun p₁ p₂ h ↦ by
      have hpair := (gridEquiv (M ^ 2)).symm.injective h
      have h1 := congrArg Fin.val (Prod.ext_iff.mp hpair).1
      have h2 := congrArg Fin.val (Prod.ext_iff.mp hpair).2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  let S' : Finset (Fin ((M ^ 2) ^ 2)) := (Finset.univ : Finset (Fin M × Fin M)).map f
  refine ⟨S', by simp [S', Finset.card_map, sq], fun a b ↦ ?_⟩
  let g : Fin (M ^ 2) ↪ Fin ((M ^ 2) ^ 2) :=
    ⟨fun idx ↦ f (gridEquiv M idx), fun i₁ i₂ h ↦ (gridEquiv M).injective (f.injective h)⟩
  let ma : EuclideanSpace ℝ (Fin 2) := (M : ℝ) • a
  let mb : EuclideanSpace ℝ (Fin 2) := (M : ℝ) • b
  have hsub : tubeOfSegment (M ^ 2) a b ∩ S' ⊆ (tubeOfSegment M ma mb).map g := by
    intro q hq
    rw [Finset.mem_inter] at hq
    obtain ⟨hq_tube, hqS'⟩ := hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hqS'
    obtain ⟨x, hxsq, hxseg⟩ := mem_tubeOfSegment.mp hq_tube
    rw [gridSquareIdx_apply] at hxsq
    have hgrid : gridEquiv (M ^ 2) (f p) =
        (⟨p.1.1, by nlinarith [p.1.isLt]⟩, ⟨p.2.1, by nlinarith [p.2.isLt]⟩) := by
      dsimp only [f]; exact Equiv.apply_symm_apply _ _
    rw [hgrid, mem_gridSquare] at hxsq
    let y : EuclideanSpace ℝ (Fin 2) := (M : ℝ) • x
    have hy_sq : y ∈ gridSquareIdx M ((gridEquiv M).symm p) := by
      rw [gridSquareIdx_symm, mem_gridSquare]
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hM2 : ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) * (M : ℝ) := by push_cast; ring
      rw [hM2] at hxsq
      have hy0 : y 0 = (M : ℝ) * x 0 := rfl
      have hy1 : y 1 = (M : ℝ) * x 1 := rfl
      rw [hy0, hy1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hxsq.1 hMpos.le
        have hid : (M : ℝ) * ((p.1 : ℝ) / ((M : ℝ) * M)) = (p.1 : ℝ) / M := by field_simp
        linarith
      · have := mul_le_mul_of_nonneg_left hxsq.2.1 hMpos.le
        have hid : (M : ℝ) * (((p.1 : ℝ) + 1) / ((M : ℝ) * M)) = ((p.1 : ℝ) + 1) / M := by
          field_simp
        linarith
      · have := mul_le_mul_of_nonneg_left hxsq.2.2.1 hMpos.le
        have hid : (M : ℝ) * ((p.2 : ℝ) / ((M : ℝ) * M)) = (p.2 : ℝ) / M := by field_simp
        linarith
      · have := mul_le_mul_of_nonneg_left hxsq.2.2.2 hMpos.le
        have hid : (M : ℝ) * (((p.2 : ℝ) + 1) / ((M : ℝ) * M)) = ((p.2 : ℝ) + 1) / M := by
          field_simp
        linarith
    have hy_seg : y ∈ segment ℝ ma mb := by
      rw [segment_eq_image] at hxseg ⊢
      obtain ⟨t, ht, rfl⟩ := hxseg
      refine ⟨t, ht, ?_⟩
      dsimp only [y, ma, mb]
      ext k
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine Finset.mem_map.mpr ⟨(gridEquiv M).symm p,
      mem_tubeOfSegment.mpr ⟨y, hy_sq, hy_seg⟩, ?_⟩
    change f ((gridEquiv M) ((gridEquiv M).symm p)) = f p
    rw [Equiv.apply_symm_apply]
  calc (tubeOfSegment (M ^ 2) a b ∩ S').card
      ≤ ((tubeOfSegment M ma mb).map g).card := Finset.card_le_card hsub
    _ = (tubeOfSegment M ma mb).card := Finset.card_map _
    _ ≤ 4 * M := card_tubeOfSegment_le M hM ma mb

/-! ### Section 3 positive-curvature parabola example (`O(√N)`) -/

private def parabolaIndex (N : ℕ) (i : Fin N) : Fin (N ^ 2) :=
  (gridEquiv N).symm (i, ⟨i.1 ^ 2 / N, Nat.div_lt_of_lt_mul (by
    have h1 : i.1 * i.1 < N * N := Nat.mul_self_lt_mul_self i.isLt
    simpa [sq] using h1)⟩)

private lemma parabolaIndex_injective (N : ℕ) : Function.Injective (parabolaIndex N) := by
  intro i₁ i₂ h
  have hpair := (gridEquiv N).symm.injective h
  exact (Prod.ext_iff.mp hpair).1

private lemma abs_sub_sq_le_of_mem_parabolaSquare {N : ℕ} (hN : 1 ≤ N) (i : Fin N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gridSquareIdx N (parabolaIndex N i)) :
    |x 1 - (x 0) ^ 2| ≤ 3 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [parabolaIndex, gridSquareIdx_symm] at hx
  have hx_unit := mem_unit_of_mem_gridSquare hx
  rw [mem_gridSquare] at hx
  set j : ℕ := i.1 ^ 2 / N
  have hj_le : j * N ≤ i.1 ^ 2 := Nat.div_mul_le_self _ _
  have h_lt_j1 : i.1 ^ 2 < (j + 1) * N := by
    have := Nat.lt_mul_div_succ (i.1 ^ 2) hN
    simpa [j, mul_comm] using this
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hj_low : ((i : ℝ) / N) ^ 2 - 1 / (N : ℝ) ≤ (j : ℝ) / N := by
    have hlt_r : ((i : ℝ) ^ 2) ≤ ((j : ℝ) + 1) * (N : ℝ) := by exact_mod_cast h_lt_j1.le
    rw [div_pow, sub_le_iff_le_add]
    have hdiv := div_le_div_of_nonneg_right hlt_r hNsq_pos.le
    have hid : ((j : ℝ) + 1) * (N : ℝ) / (N : ℝ) ^ 2 = (j : ℝ) / N + 1 / (N : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  have hj_hi : (j : ℝ) / N ≤ ((i : ℝ) / N) ^ 2 := by
    have hle_r : (j : ℝ) * (N : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast hj_le
    rw [div_pow]
    have hdiv := div_le_div_of_nonneg_right hle_r hNsq_pos.le
    have hid : (j : ℝ) * (N : ℝ) / (N : ℝ) ^ 2 = (j : ℝ) / N := by field_simp [hNpos.ne']
    linarith
  have hx1_err : |x 1 - ((i : ℝ) / N) ^ 2| ≤ 1 / (N : ℝ) := by
    rw [abs_sub_le_iff]
    have hsum : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := by ring
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  have hi0_unit : 0 ≤ (i : ℝ) / N ∧ (i : ℝ) / N ≤ 1 := by
    have hi_le : (i : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr hi_le⟩
  have hdx0 : |x 0 - (i : ℝ) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_sub_le_iff]
    have hsum : ((i : ℝ) + 1) / N = (i : ℝ) / N + 1 / N := by ring
    constructor <;> linarith [hx.1, hx.2.1]
  have hx0_sum : |x 0 + (i : ℝ) / N| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [hx_unit.1, hi0_unit.1])]
    linarith [hx_unit.2.1, hi0_unit.2]
  have hx0_sq_err : |(x 0) ^ 2 - ((i : ℝ) / N) ^ 2| ≤ 2 / (N : ℝ) := by
    have hid : (x 0) ^ 2 - ((i : ℝ) / N) ^ 2 =
        (x 0 - (i : ℝ) / N) * (x 0 + (i : ℝ) / N) := by ring
    rw [hid, abs_mul]
    calc |x 0 - (i : ℝ) / N| * |x 0 + (i : ℝ) / N|
        ≤ (1 / (N : ℝ)) * 2 := mul_le_mul hdx0 hx0_sum (abs_nonneg _) (by positivity)
      _ = 2 / (N : ℝ) := by ring
  calc |x 1 - (x 0) ^ 2|
      = |(x 1 - ((i : ℝ) / N) ^ 2) - ((x 0) ^ 2 - ((i : ℝ) / N) ^ 2)| := by ring_nf
    _ ≤ |x 1 - ((i : ℝ) / N) ^ 2| + |(x 0) ^ 2 - ((i : ℝ) / N) ^ 2| := abs_sub _ _
    _ ≤ 1 / (N : ℝ) + 2 / (N : ℝ) := add_le_add hx1_err hx0_sq_err
    _ = 3 / (N : ℝ) := by ring

private lemma abs_sub_le_sqrt_of_sq_nonneg {u v D r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : |u ^ 2 - D| ≤ r) (h2 : |v ^ 2 - D| ≤ r) : |u - v| ≤ Real.sqrt (2 * r) := by
  have hsq_diff : |u ^ 2 - v ^ 2| ≤ 2 * r := by
    calc |u ^ 2 - v ^ 2| = |(u ^ 2 - D) - (v ^ 2 - D)| := by ring_nf
      _ ≤ |u ^ 2 - D| + |v ^ 2 - D| := abs_sub _ _
      _ ≤ r + r := add_le_add h1 h2
      _ = 2 * r := by ring
  have hsq : |u - v| ^ 2 ≤ 2 * r := by
    rcases le_total u v with huv | hvu
    · have h0 : 0 ≤ v - u := sub_nonneg.mpr huv
      have hsum : v - u ≤ v + u := by linarith
      calc |u - v| ^ 2 = (v - u) ^ 2 := by rw [abs_sub_comm, sq_abs]
        _ = (v - u) * (v - u) := sq _
        _ ≤ (v - u) * (v + u) := mul_le_mul_of_nonneg_left hsum h0
        _ = v ^ 2 - u ^ 2 := by ring
        _ ≤ |u ^ 2 - v ^ 2| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ 2 * r := hsq_diff
    · have h0 : 0 ≤ u - v := sub_nonneg.mpr hvu
      have hsum : u - v ≤ u + v := by linarith
      calc |u - v| ^ 2 = (u - v) ^ 2 := by rw [sq_abs]
        _ = (u - v) * (u - v) := sq _
        _ ≤ (u - v) * (u + v) := mul_le_mul_of_nonneg_left hsum h0
        _ = u ^ 2 - v ^ 2 := by ring
        _ ≤ |u ^ 2 - v ^ 2| := le_abs_self _
        _ ≤ 2 * r := hsq_diff
  exact Real.le_sqrt_of_sq_le hsq

private lemma card_fin_le_sqrt_of_witness {N : ℕ} (hN : 1 ≤ N) (S : Finset (Fin N))
    (P : Fin N → EuclideanSpace ℝ (Fin 2) → Prop)
    (hwit : ∀ i ∈ S, ∃ x, x ∈ gridSquareIdx N (parabolaIndex N i) ∧ P i x)
    (hdiff : ∀ i₁ ∈ S, ∀ x₁, x₁ ∈ gridSquareIdx N (parabolaIndex N i₁) → P i₁ x₁ →
      ∀ i₂ ∈ S, ∀ x₂, x₂ ∈ gridSquareIdx N (parabolaIndex N i₂) → P i₂ x₂ →
      |x₂ 0 - x₁ 0| ≤ Real.sqrt (6 / (N : ℝ))) :
    (S.card : ℝ) ≤ Real.sqrt (6 * (N : ℝ)) + 2 := by
  by_cases hne : S.Nonempty
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let i₁ := S.min' hne
    let i₂ := S.max' hne
    have hi₁_mem : i₁ ∈ S := Finset.min'_mem S hne
    have hi₂_mem : i₂ ∈ S := Finset.max'_mem S hne
    have hi_le : i₁.1 ≤ i₂.1 := Finset.min'_le S i₂ hi₂_mem
    obtain ⟨x₁, hx₁_sq, hx₁_P⟩ := hwit i₁ hi₁_mem
    obtain ⟨x₂, hx₂_sq, hx₂_P⟩ := hwit i₂ hi₂_mem
    have hclose := hdiff i₁ hi₁_mem x₁ hx₁_sq hx₁_P i₂ hi₂_mem x₂ hx₂_sq hx₂_P
    rw [parabolaIndex, gridSquareIdx_symm, mem_gridSquare] at hx₁_sq hx₂_sq
    have hspan_div : ((i₂.1 : ℝ) - (i₁.1 : ℝ) - 1) / N ≤ Real.sqrt (6 / (N : ℝ)) := by
      calc ((i₂.1 : ℝ) - (i₁.1 : ℝ) - 1) / N
          = (i₂.1 : ℝ) / N - ((i₁.1 : ℝ) + 1) / N := by ring
        _ ≤ x₂ 0 - x₁ 0 := sub_le_sub hx₂_sq.1 hx₁_sq.2.1
        _ ≤ |x₂ 0 - x₁ 0| := le_abs_self _
        _ ≤ Real.sqrt (6 / (N : ℝ)) := hclose
    have hmul_sqrt : (N : ℝ) * Real.sqrt (6 / (N : ℝ)) = Real.sqrt (6 * (N : ℝ)) := by
      calc (N : ℝ) * Real.sqrt (6 / (N : ℝ))
          = Real.sqrt ((N : ℝ) ^ 2) * Real.sqrt (6 / (N : ℝ)) := by
              rw [Real.sqrt_sq hNpos.le]
        _ = Real.sqrt ((N : ℝ) ^ 2 * (6 / (N : ℝ))) := by
            rw [Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (6 * (N : ℝ)) := by congr 1; field_simp [hNpos.ne']
    have hspan : (i₂.1 : ℝ) - (i₁.1 : ℝ) ≤ Real.sqrt (6 * (N : ℝ)) + 1 := by
      have hmul := (div_le_iff₀ hNpos).mp hspan_div
      linarith
    have hsub : S.image Fin.val ⊆ Finset.Icc i₁.1 i₂.1 := by
      intro k hk
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S i hiS, Finset.le_max' S i hiS⟩
    have hcard_le : S.card ≤ i₂.1 + 1 - i₁.1 := by
      have hinj : Function.Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn
            (fun a _ b _ h ↦ hinj h)).symm
        _ ≤ (Finset.Icc i₁.1 i₂.1).card := Finset.card_le_card hsub
        _ = i₂.1 + 1 - i₁.1 := Nat.card_Icc i₁.1 i₂.1
    have hcast_le : (S.card : ℝ) ≤ (i₂.1 : ℝ) - (i₁.1 : ℝ) + 1 := by
      have hnat : S.card + i₁.1 ≤ i₂.1 + 1 := by omega
      have hreal : (S.card : ℝ) + (i₁.1 : ℝ) ≤ (i₂.1 : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Explicit `O(√N)` example (positive-curvature curve, Section 3): selecting the `N` grid
squares `(i, ⌊i^2 / N⌋)` along the strictly convex parabola `y = x^2` yields an `N`-element set
`S'` meeting every segment tube in at most `9 * √N` squares for every `N ≥ 1`. -/
theorem parabola_curve_tube_inter_le {N : ℕ} (hN : 1 ≤ N) :
    ∃ S' : Finset (Fin (N ^ 2)), S'.card = N ∧
      ∀ a b : EuclideanSpace ℝ (Fin 2),
        ((tubeOfSegment N a b ∩ S').card : ℝ) ≤ 9 * Real.sqrt (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S' : Finset (Fin (N ^ 2)) := Finset.univ.image (parabolaIndex N)
  have hS'_card : S'.card = N := by
    rw [Finset.card_image_of_injective _ (parabolaIndex_injective N), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨S', hS'_card, fun a b ↦ ?_⟩
  let K : Finset (Fin N) := Finset.univ.filter fun i ↦ parabolaIndex N i ∈ tubeOfSegment N a b
  have hcard_eq : (tubeOfSegment N a b ∩ S').card = K.card := by
    have himg : tubeOfSegment N a b ∩ S' = K.image (parabolaIndex N) := by
      ext q
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, S', K]
      constructor
      · rintro ⟨hq, ⟨i, rfl⟩⟩
        exact ⟨i, hq, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, ⟨i, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ (parabolaIndex_injective N)]
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hK_le : (K.card : ℝ) ≤ 9 * Real.sqrt (N : ℝ) := by
    by_cases hvert : b 0 = a 0
    · by_cases hKne : K.Nonempty
      · let i₁ := K.min' hKne
        let i₂ := K.max' hKne
        obtain ⟨x₁, hx₁_sq, hx₁_seg⟩ :=
          mem_tubeOfSegment.mp (Finset.mem_filter.mp (Finset.min'_mem K hKne)).2
        obtain ⟨x₂, hx₂_sq, hx₂_seg⟩ :=
          mem_tubeOfSegment.mp (Finset.mem_filter.mp (Finset.max'_mem K hKne)).2
        rw [segment_eq_image] at hx₁_seg hx₂_seg
        obtain ⟨t₁, _, ht₁⟩ := hx₁_seg
        obtain ⟨t₂, _, ht₂⟩ := hx₂_seg
        have hx₁0 : x₁ 0 = a 0 := by
          have h0 := congrFun (congrArg WithLp.ofLp ht₁) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
          rw [← h0, hvert]; ring
        have hx₂0 : x₂ 0 = a 0 := by
          have h0 := congrFun (congrArg WithLp.ofLp ht₂) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
          rw [← h0, hvert]; ring
        rw [parabolaIndex, gridSquareIdx_symm, mem_gridSquare] at hx₁_sq hx₂_sq
        have h1 : (N : ℝ) * a 0 - 1 ≤ (i₁.1 : ℝ) := by
          have hmul := (le_div_iff₀ hNpos).mp (hx₁0 ▸ hx₁_sq.2.1)
          dsimp only at hmul; linarith
        have h2 : (i₂.1 : ℝ) ≤ (N : ℝ) * a 0 := by
          have hmul := (div_le_iff₀ hNpos).mp (hx₂0 ▸ hx₂_sq.1)
          dsimp only at hmul; linarith
        have hi_diff : i₂.1 ≤ i₁.1 + 1 := by
          have hreal : (i₂.1 : ℝ) ≤ (i₁.1 : ℝ) + 1 := by linarith
          exact_mod_cast hreal
        have hsub : K.image Fin.val ⊆ Finset.Icc i₁.1 i₂.1 := by
          intro k hk
          obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le K i hiK, Finset.le_max' K i hiK⟩
        have hcard_le : K.card ≤ 2 := by
          calc K.card = (K.image Fin.val).card := (Finset.card_image_of_injOn
                (fun a _ b _ h ↦ Fin.val_injective h)).symm
            _ ≤ (Finset.Icc i₁.1 i₂.1).card := Finset.card_le_card hsub
            _ = i₂.1 + 1 - i₁.1 := Nat.card_Icc i₁.1 i₂.1
            _ ≤ 2 := by omega
        have hcard_r : (K.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.card_empty, Nat.cast_zero]
        positivity
    · let m : ℝ := (b 1 - a 1) / (b 0 - a 0)
      let c : ℝ := a 1 - m * a 0
      let D : ℝ := m ^ 2 / 4 + c
      have hseg_eq : ∀ x ∈ segment ℝ a b, x 1 = m * x 0 + c := by
        intro x hx
        rw [segment_eq_image] at hx
        obtain ⟨t, _, rfl⟩ := hx
        have hx0 : ((1 - t) • a + t • b) 0 = (1 - t) * a 0 + t * b 0 := rfl
        have hx1 : ((1 - t) • a + t • b) 1 = (1 - t) * a 1 + t * b 1 := rfl
        rw [hx0, hx1]
        have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hvert
        dsimp only [m, c]
        field_simp [hne]
        ring
      have hpar_eq : ∀ i x, x ∈ gridSquareIdx N (parabolaIndex N i) ∩ segment ℝ a b →
          |(x 0 - m / 2) ^ 2 - D| ≤ 3 / (N : ℝ) := by
        intro i x ⟨hx_sq, hx_seg⟩
        have hid : (x 0 - m / 2) ^ 2 - D = -(x 1 - (x 0) ^ 2) := by
          rw [hseg_eq x hx_seg]
          dsimp only [D]
          ring
        rw [hid, abs_neg]
        exact abs_sub_sq_le_of_mem_parabolaSquare hN i hx_sq
      let Kpos : Finset (Fin N) := K.filter fun i ↦
        ∃ x ∈ gridSquareIdx N (parabolaIndex N i) ∩ segment ℝ a b, m / 2 ≤ x 0
      let Kneg : Finset (Fin N) := K.filter fun i ↦
        ∃ x ∈ gridSquareIdx N (parabolaIndex N i) ∩ segment ℝ a b, x 0 ≤ m / 2
      have hK_sub : K ⊆ Kpos ∪ Kneg := by
        intro i hiK
        obtain ⟨x, hx_sq, hx_seg⟩ := mem_tubeOfSegment.mp (Finset.mem_filter.mp hiK).2
        rcases le_total (m / 2) (x 0) with hx_ge | hx_le
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hiK, x, ⟨hx_sq, hx_seg⟩, hx_ge⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hiK, x, ⟨hx_sq, hx_seg⟩, hx_le⟩)
      have hKpos_le : (Kpos.card : ℝ) ≤ Real.sqrt (6 * (N : ℝ)) + 2 := by
        refine card_fin_le_sqrt_of_witness hN Kpos
          (fun _ x ↦ x ∈ segment ℝ a b ∧ m / 2 ≤ x 0)
          (fun i hi ↦ ?_) (fun i₁ _ x₁ hx₁_sq hx₁_P i₂ _ x₂ hx₂_sq hx₂_P ↦ ?_)
        · obtain ⟨x, hx, hm⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨x, hx.1, hx.2, hm⟩
        · have h1 := hpar_eq i₁ x₁ ⟨hx₁_sq, hx₁_P.1⟩
          have h2 := hpar_eq i₂ x₂ ⟨hx₂_sq, hx₂_P.1⟩
          have hclose := abs_sub_le_sqrt_of_sq_nonneg
            (u := x₂ 0 - m / 2) (v := x₁ 0 - m / 2) (D := D) (r := 3 / (N : ℝ))
            (sub_nonneg.mpr hx₂_P.2) (sub_nonneg.mpr hx₁_P.2) h2 h1
          have hid : (x₂ 0 - m / 2) - (x₁ 0 - m / 2) = x₂ 0 - x₁ 0 := by ring
          have hr : 2 * (3 / (N : ℝ)) = 6 / (N : ℝ) := by ring
          rwa [hid, hr] at hclose
      have hKneg_le : (Kneg.card : ℝ) ≤ Real.sqrt (6 * (N : ℝ)) + 2 := by
        refine card_fin_le_sqrt_of_witness hN Kneg
          (fun _ x ↦ x ∈ segment ℝ a b ∧ x 0 ≤ m / 2)
          (fun i hi ↦ ?_) (fun i₁ _ x₁ hx₁_sq hx₁_P i₂ _ x₂ hx₂_sq hx₂_P ↦ ?_)
        · obtain ⟨x, hx, hm⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨x, hx.1, hx.2, hm⟩
        · have h1 := hpar_eq i₁ x₁ ⟨hx₁_sq, hx₁_P.1⟩
          have h2 := hpar_eq i₂ x₂ ⟨hx₂_sq, hx₂_P.1⟩
          have h1' : |(m / 2 - x₁ 0) ^ 2 - D| ≤ 3 / (N : ℝ) := by
            have hid : (m / 2 - x₁ 0) ^ 2 = (x₁ 0 - m / 2) ^ 2 := by ring
            rwa [hid]
          have h2' : |(m / 2 - x₂ 0) ^ 2 - D| ≤ 3 / (N : ℝ) := by
            have hid : (m / 2 - x₂ 0) ^ 2 = (x₂ 0 - m / 2) ^ 2 := by ring
            rwa [hid]
          have hclose := abs_sub_le_sqrt_of_sq_nonneg
            (u := m / 2 - x₁ 0) (v := m / 2 - x₂ 0) (D := D) (r := 3 / (N : ℝ))
            (sub_nonneg.mpr hx₁_P.2) (sub_nonneg.mpr hx₂_P.2) h1' h2'
          have hid : (m / 2 - x₁ 0) - (m / 2 - x₂ 0) = x₂ 0 - x₁ 0 := by ring
          have hr : 2 * (3 / (N : ℝ)) = 6 / (N : ℝ) := by ring
          rwa [hid, hr] at hclose
      have hK_nat : K.card ≤ Kpos.card + Kneg.card :=
        (Finset.card_le_card hK_sub).trans (Finset.card_union_le Kpos Kneg)
      have hK_r : (K.card : ℝ) ≤ (Kpos.card : ℝ) + (Kneg.card : ℝ) := by exact_mod_cast hK_nat
      have hsqrt6 : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsqrt6N : Real.sqrt (6 * (N : ℝ)) ≤ (5 / 2) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right hsqrt6 (Real.sqrt_nonneg _)
      linarith
  exact hcard_eq.symm ▸ hK_le

/-- General Section 3 `O(√N)` tube occupancy bound valid for all `N ≥ 1` via the parabola
construction `parabola_curve_tube_inter_le`. -/
theorem tubeOccupancyConstant_le_nine_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (tubeOccupancyConstant N : ℝ) ≤ 9 * Real.sqrt (N : ℝ) := by
  obtain ⟨S', hS'_card, hbound⟩ := parabola_curve_tube_inter_le hN
  have hnat : tubeOccupancyConstant N ≤ Nat.floor (9 * Real.sqrt (N : ℝ)) := by
    refine tubeOccupancyConstant_le_of_forall hS'_card fun a b ↦ ?_
    exact Nat.le_floor (hbound a b)
  have hcast : (tubeOccupancyConstant N : ℝ) ≤ (Nat.floor (9 * Real.sqrt (N : ℝ)) : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans (Nat.floor_le (by positivity))

end Papers.arxiv_2403_10678

