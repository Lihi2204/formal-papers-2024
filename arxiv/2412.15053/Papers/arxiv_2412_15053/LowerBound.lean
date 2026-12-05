module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.CombinatorialBounds

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.Subdivision

/-!
# Tight combinatorial lower bounds for contiguous boundary guarding (Section 2)

This module constructs the explicit simple-polygon lower-bound families proving tightness of
Theorem 1 (`main.tex:192-196, 221-222`):

* For `n = 4` and `n = 5`, `optGuardNumber poly = 1 = ⌊(n - 2) / 2⌋` for every simple `n`-gon
  (witnessed explicitly by `lowerBoundFourPoly` and `lowerBoundFivePoly`).
* For every `k ≥ 1`, `lowerBoundEvenPoly k` is a simple `(4 * k + 2)`-gon composed of two closely
  spaced concave parabolic chains (`a = 2 * k + 1` edges each, vertical gap at most `1 / 4`), with
  `optGuardNumber (lowerBoundEvenPoly k) = 2 * k = ⌊((4 * k + 2) - 2) / 2⌋`.
* Subdividing edge `0` at its midpoint yields `lowerBoundOddPoly k`, a simple `(4 * k + 3)`-gon
  with `optGuardNumber (lowerBoundOddPoly k) = 2 * k = ⌊((4 * k + 3) - 2) / 2⌋`.

Together with `contiguous_guard_upper_bound` and `eight_gon_two_guards`, this completely resolves
Theorem 1 and documents the exact sharpness scope (infinitely many even and odd `n`, with `n = 8`
needing at most `2 < 3` guards).

## Main definitions

* `Papers.arxiv_2412_15053.lowerBoundEvenPoly`: the `(4 * k + 2)`-gon lower-bound family.
* `Papers.arxiv_2412_15053.lowerBoundOddPoly`: the `(4 * k + 3)`-gon subdivided family.
* `Papers.arxiv_2412_15053.lowerBoundFourPoly`,
  `Papers.arxiv_2412_15053.lowerBoundFivePoly`:
  explicit simple `4`-gon and `5`-gon witnesses.

## Main results

* `Papers.arxiv_2412_15053.lowerBoundEvenPoly_optGuardNumber`:
  `optGuardNumber (lowerBoundEvenPoly k) = 2 * k` for `k ≥ 1`.
* `Papers.arxiv_2412_15053.lowerBoundOddPoly_optGuardNumber`:
  `optGuardNumber (lowerBoundOddPoly k) = 2 * k` for `k ≥ 1`.
* `Papers.arxiv_2412_15053.contiguous_guard_tight_bounds`: combined Theorem 1 upper bound and
  tightness for `n ∈ {4, 5}` and all `n = 4 * k + 2`, `4 * k + 3` (`k ≥ 1`).
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Piecewise-linear parabolic envelope for the `P_{1/4}` lower-bound strip -/

/-- The `r`-th chord line `y = -(2r + 1)x + r(r + 1)` on `[r, r + 1]`. -/
private def lowerChainLine (r : ℕ) (x : ℝ) : ℝ :=
  -(2 * (r : ℝ) + 1) * x + (r : ℝ) * ((r : ℝ) + 1)

/-- The concave lower envelope `f_L(x) = min_{0 ≤ r < a} lowerChainLine r x`. -/
private noncomputable def lowerChainY (a : ℕ) (ha : 1 ≤ a) (x : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin a)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ha⟩⟩)
    (fun r => lowerChainLine r.val x)

/-- The upper envelope `f_U(x) = f_L(x) + (1 / 4) * min(1, x, a - x)` on `[0, a]`. -/
private noncomputable def upperChainY (a : ℕ) (ha : 1 ≤ a) (x : ℝ) : ℝ :=
  lowerChainY a ha x + (1 / 4 : ℝ) * min 1 (min x ((a : ℝ) - x))

/-- The closed parabolic strip `R_a = {(x, y) | 0 ≤ x ≤ a, f_L(x) ≤ y ≤ f_U(x)}`. -/
private def stripRegion (a : ℕ) (ha : 1 ≤ a) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ (a : ℝ) ∧
    lowerChainY a ha z.re ≤ z.im ∧ z.im ≤ upperChainY a ha z.re}

private theorem lowerChainY_le_line {a : ℕ} (ha : 1 ≤ a) (r : Fin a) (x : ℝ) :
    lowerChainY a ha x ≤ lowerChainLine r.val x :=
  Finset.inf'_le (f := fun s : Fin a => lowerChainLine s.val x) (Finset.mem_univ r)

private theorem lowerChainLine_le_of_mem_Icc (r s : ℕ) {x : ℝ}
    (hx : x ∈ Icc (r : ℝ) ((r : ℝ) + 1)) :
    lowerChainLine r x ≤ lowerChainLine s x := by
  dsimp only [lowerChainLine]
  set d : ℤ := (r : ℤ) - (s : ℤ)
  have hd_cast : (d : ℝ) = (r : ℝ) - (s : ℝ) := by push_cast [d]; ring
  have h1 : (0 : ℤ) ≤ d * (d - 1) := by
    by_cases h : d ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h2 : (0 : ℤ) ≤ d * (d + 1) := by
    by_cases h : d ≤ -1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h1r : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h2
  set t := x - (r : ℝ)
  have ht0 : 0 ≤ t := by linarith [hx.1]
  have ht1 : 0 ≤ 1 - t := by linarith [hx.2]
  have hdiff : (-(2 * (s : ℝ) + 1) * x + (s : ℝ) * ((s : ℝ) + 1)) -
      (-(2 * (r : ℝ) + 1) * x + (r : ℝ) * ((r : ℝ) + 1)) =
      (1 - t) * ((d : ℝ) * ((d : ℝ) - 1)) + t * ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [hd_cast]; dsimp only [t]; ring
  nlinarith [mul_nonneg ht1 h1r, mul_nonneg ht0 h2r]

private theorem lowerChainY_eq_line {a : ℕ} (ha : 1 ≤ a) (r : Fin a) {x : ℝ}
    (hx : x ∈ Icc (r.val : ℝ) ((r.val : ℝ) + 1)) :
    lowerChainY a ha x = lowerChainLine r.val x :=
  le_antisymm (lowerChainY_le_line ha r x)
    (Finset.le_inf' _ _ fun s _ => lowerChainLine_le_of_mem_Icc r.val s.val hx)

private theorem lowerChainY_le_zero {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx0 : 0 ≤ x) :
    lowerChainY a ha x ≤ 0 := by
  have h := lowerChainY_le_line ha ⟨0, ha⟩ x
  dsimp only [lowerChainLine] at h
  simp only [Nat.cast_zero] at h
  linarith

private theorem neg_sq_le_lowerChainY {a : ℕ} (ha : 1 ≤ a) {x : ℝ}
    (_hx0 : 0 ≤ x) (hxa : x ≤ (a : ℝ)) :
    -((a : ℝ) ^ 2) ≤ lowerChainY a ha x := by
  refine Finset.le_inf' _ _ fun r _ => ?_
  dsimp only [lowerChainLine]
  have hr : (r.val : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast r.isLt
  have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
  -- Check at `x = a`: `-(2r + 1)a + r(r + 1) + a² = (a - r)(a - r - 1) ≥ 0`.
  have h_end : -((a : ℝ) ^ 2) ≤
      -(2 * (r.val : ℝ) + 1) * (a : ℝ) + (r.val : ℝ) * ((r.val : ℝ) + 1) := by
    have : -(2 * (r.val : ℝ) + 1) * (a : ℝ) + (r.val : ℝ) * ((r.val : ℝ) + 1) +
        (a : ℝ) ^ 2 = ((a : ℝ) - (r.val : ℝ)) * ((a : ℝ) - (r.val : ℝ) - 1) := by ring
    nlinarith
  nlinarith

private theorem upperChainY_le_add_quarter {a : ℕ} (ha : 1 ≤ a) (x : ℝ) :
    upperChainY a ha x ≤ lowerChainY a ha x + 1 / 4 := by
  dsimp only [upperChainY]
  have : min 1 (min x ((a : ℝ) - x)) ≤ 1 := min_le_left _ _
  linarith

private theorem upperChainY_le_quarter {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx0 : 0 ≤ x) :
    upperChainY a ha x ≤ 1 / 4 := by
  linarith [upperChainY_le_add_quarter ha x, lowerChainY_le_zero ha hx0]

private theorem lowerChainY_le_upperChainY {a : ℕ} (ha : 1 ≤ a) {x : ℝ}
    (hx0 : 0 ≤ x) (hxa : x ≤ (a : ℝ)) :
    lowerChainY a ha x ≤ upperChainY a ha x := by
  dsimp only [upperChainY]
  have hmin : 0 ≤ min 1 (min x ((a : ℝ) - x)) := by
    refine le_min zero_le_one (le_min hx0 (by linarith))
  linarith

private theorem upperChainY_eq_lowerChainY_iff {a : ℕ} (ha : 1 ≤ a) {x : ℝ}
    (hx0 : 0 ≤ x) (hxa : x ≤ (a : ℝ)) :
    upperChainY a ha x = lowerChainY a ha x ↔ x = 0 ∨ x = (a : ℝ) := by
  dsimp only [upperChainY]
  constructor
  · intro h
    have h0 : min 1 (min x ((a : ℝ) - x)) = 0 := by linarith
    rcases min_eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · linarith
    · rcases min_eq_iff.mp h2 with ⟨hx, _⟩ | ⟨hax, _⟩
      · exact Or.inl hx
      · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · have : min (0 : ℝ) ((a : ℝ) - 0) = 0 := min_eq_left (by positivity)
      rw [this, min_eq_right zero_le_one]; ring
    · have : min (a : ℝ) ((a : ℝ) - (a : ℝ)) = 0 := by
        rw [sub_self]; exact min_eq_right (Nat.cast_nonneg a)
      rw [this, min_eq_right zero_le_one]; ring

/-! ### Construction of `lowerBoundEvenPoly k` (`n = 4 * k + 2`) -/

/-- Vertex `i` of the `(4 * k + 2)`-gon `lowerBoundEvenPoly k` (`a = 2 * k + 1`):
- for `0 ≤ i ≤ a`, lower chain vertex `(i, -i²)`;
- for `a < i < 2 * a`, upper chain vertex `(2a - i, -(2a - i)² + 1/4)`. -/
noncomputable def lowerBoundEvenPoly (k : ℕ) : Polygon ℂ (4 * k + 2) where
  vertices i :=
    let a := 2 * k + 1
    if i.val ≤ a then
      ⟨(i.val : ℝ), -((i.val : ℝ) ^ 2)⟩
    else
      let m := 2 * a - i.val
      ⟨(m : ℝ), -((m : ℝ) ^ 2) + 1 / 4⟩

theorem lowerBoundEvenPoly_apply_lower (k : ℕ) {i : Fin (4 * k + 2)}
    (hi : i.val ≤ 2 * k + 1) :
    lowerBoundEvenPoly k i = ⟨(i.val : ℝ), -((i.val : ℝ) ^ 2)⟩ := by
  change (if i.val ≤ 2 * k + 1 then _ else _) = _
  simp [hi]

theorem lowerBoundEvenPoly_apply_upper (k : ℕ) {i : Fin (4 * k + 2)}
    (hi : 2 * k + 1 < i.val) :
    lowerBoundEvenPoly k i =
      ⟨((4 * k + 2 - i.val : ℕ) : ℝ),
        -(((4 * k + 2 - i.val : ℕ) : ℝ) ^ 2) + 1 / 4⟩ := by
  change (if i.val ≤ 2 * k + 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hi)]
  have hm : 2 * (2 * k + 1) - i.val = 4 * k + 2 - i.val := by omega
  simp only [hm]

private theorem finRotate_val_of_lt {n : ℕ} [NeZero n] {i : Fin n} (hi : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  have h1 : finRotate n i = shiftFin i 1 := (shiftFin_one i).symm
  rw [h1]; simp only [shiftFin_eq]; exact Nat.mod_eq_of_lt hi

private theorem finRotate_val_last {n : ℕ} [NeZero n] {i : Fin n} (hi : i.val + 1 = n) :
    (finRotate n i).val = 0 := by
  have h1 : finRotate n i = shiftFin i 1 := (shiftFin_one i).symm
  rw [h1]; simp only [shiftFin_eq]; rw [hi, Nat.mod_self]

/-- Every point on a lower edge `e < a` lies in `x ∈ [e, e + 1]` on `y = lowerChainY x`. -/
private theorem lowerBoundEvenPoly_lower_edge {k : ℕ} (hk : 1 ≤ k) {e : Fin (4 * k + 2)}
    (he : e.val < 2 * k + 1) {z : ℂ} (hz : z ∈ (lowerBoundEvenPoly k).edgeSet ℝ e) :
    z.re ∈ Icc (e.val : ℝ) ((e.val : ℝ) + 1) ∧
    z.im = lowerChainY (2 * k + 1) (by omega) z.re := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have hrot : (finRotate (4 * k + 2) e).val = e.val + 1 := finRotate_val_of_lt (by omega)
  have hv0 := lowerBoundEvenPoly_apply_lower k (i := e) (by omega)
  have hv1 := lowerBoundEvenPoly_apply_lower k (i := finRotate (4 * k + 2) e) (by omega)
  rw [hrot] at hv1
  have hpath : (lowerBoundEvenPoly k).edgePath ℝ e s =
      (1 - s) • lowerBoundEvenPoly k e + s • lowerBoundEvenPoly k (finRotate (4 * k + 2) e) :=
    AffineMap.lineMap_apply_module _ _ _
  rw [hpath, hv0, hv1]
  have hre : ((1 - s) • (⟨(e.val : ℝ), -((e.val : ℝ) ^ 2)⟩ : ℂ) +
      s • (⟨((e.val + 1 : ℕ) : ℝ), -(((e.val + 1 : ℕ) : ℝ) ^ 2)⟩ : ℂ)).re =
      (e.val : ℝ) + s := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have him : ((1 - s) • (⟨(e.val : ℝ), -((e.val : ℝ) ^ 2)⟩ : ℂ) +
      s • (⟨((e.val + 1 : ℕ) : ℝ), -(((e.val + 1 : ℕ) : ℝ) ^ 2)⟩ : ℂ)).im =
      lowerChainLine e.val ((e.val : ℝ) + s) := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      lowerChainLine]
    ring
  have hIcc : (e.val : ℝ) + s ∈ Icc (e.val : ℝ) ((e.val : ℝ) + 1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hre, him, lowerChainY_eq_line (by omega) ⟨e.val, he⟩ hIcc]
  exact ⟨hIcc, rfl⟩

/-- Every point on an upper edge `e ≥ a` lies in `x ∈ [r, r + 1]` (`r = 4k + 1 - e`) on
`y = upperChainY x`. -/
private theorem lowerBoundEvenPoly_upper_edge {k : ℕ} (hk : 1 ≤ k) {e : Fin (4 * k + 2)}
    (he : 2 * k + 1 ≤ e.val) {z : ℂ} (hz : z ∈ (lowerBoundEvenPoly k).edgeSet ℝ e) :
    let r := 4 * k + 1 - e.val
    z.re ∈ Icc (r : ℝ) ((r : ℝ) + 1) ∧
    z.im = upperChainY (2 * k + 1) (by omega) z.re := by
  intro r
  rw [Polygon.edgeSet_eq_image_edgePath] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have hpath : (lowerBoundEvenPoly k).edgePath ℝ e s =
      (1 - s) • lowerBoundEvenPoly k e + s • lowerBoundEvenPoly k (finRotate (4 * k + 2) e) :=
    AffineMap.lineMap_apply_module _ _ _
  rw [hpath]
  have hr_lt : r < 2 * k + 1 := by omega
  by_cases he_first : e.val = 2 * k + 1
  · have hr_val : r = 2 * k := by omega
    have hrot : (finRotate (4 * k + 2) e).val = 2 * k + 2 := by
      rw [finRotate_val_of_lt (i := e) (by omega), he_first]
    have hv0 := lowerBoundEvenPoly_apply_lower k (i := e) (by omega)
    have hv1 := lowerBoundEvenPoly_apply_upper k (i := finRotate (4 * k + 2) e) (by omega)
    rw [he_first] at hv0; rw [hrot] at hv1
    have h42 : 4 * k + 2 - (2 * k + 2) = 2 * k := by omega
    rw [h42] at hv1
    rw [hv0, hv1]
    set v0 : ℂ := ⟨((2 * k + 1 : ℕ) : ℝ), -(((2 * k + 1 : ℕ) : ℝ) ^ 2)⟩
    set v1 : ℂ := ⟨((2 * k : ℕ) : ℝ), -(((2 * k : ℕ) : ℝ) ^ 2) + 1 / 4⟩
    have hre : ((1 - s) • v0 + s • v1).re = (r : ℝ) + (1 - s) := by
      rw [hr_val]
      simp only [v0, v1, Complex.add_re, Complex.smul_re, smul_eq_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hIcc : (r : ℝ) + (1 - s) ∈ Icc (r : ℝ) ((r : ℝ) + 1) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have him : ((1 - s) • v0 + s • v1).im =
        lowerChainLine r ((r : ℝ) + (1 - s)) + (1 / 4 : ℝ) * s := by
      rw [hr_val]
      simp only [v0, v1, Complex.add_im, Complex.smul_im, smul_eq_mul, lowerChainLine,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hre, him]
    refine ⟨hIcc, ?_⟩
    rw [upperChainY, lowerChainY_eq_line (by omega) ⟨r, hr_lt⟩ hIcc]
    have hax : ((2 * k + 1 : ℕ) : ℝ) - ((r : ℝ) + (1 - s)) = s := by
      rw [hr_val]; push_cast; ring
    have hx_ge : s ≤ (r : ℝ) + (1 - s) := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      linarith [hs.1, hs.2]
    rw [hax, min_eq_right hx_ge, min_eq_right hs.2]
  · by_cases he_last : e.val = 4 * k + 1
    · have hr_val : r = 0 := by omega
      have hrot : (finRotate (4 * k + 2) e).val = 0 := finRotate_val_last (by omega)
      have hv0 := lowerBoundEvenPoly_apply_upper k (i := e) (by omega)
      have hv1 := lowerBoundEvenPoly_apply_lower k (i := finRotate (4 * k + 2) e) (by omega)
      rw [he_last] at hv0; rw [hrot] at hv1
      have h41 : 4 * k + 2 - (4 * k + 1) = 1 := by omega
      rw [h41] at hv0
      rw [hv0, hv1]
      set v0 : ℂ := ⟨((1 : ℕ) : ℝ), -(((1 : ℕ) : ℝ) ^ 2) + 1 / 4⟩
      set v1 : ℂ := ⟨((0 : ℕ) : ℝ), -(((0 : ℕ) : ℝ) ^ 2)⟩
      have hre : ((1 - s) • v0 + s • v1).re = (r : ℝ) + (1 - s) := by
        rw [hr_val]
        simp only [v0, v1, Complex.add_re, Complex.smul_re, smul_eq_mul, Nat.cast_one,
          Nat.cast_zero]
        ring
      have hIcc : (r : ℝ) + (1 - s) ∈ Icc (r : ℝ) ((r : ℝ) + 1) :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have him : ((1 - s) • v0 + s • v1).im =
          lowerChainLine r ((r : ℝ) + (1 - s)) + (1 / 4 : ℝ) * (1 - s) := by
        rw [hr_val]
        simp only [v0, v1, Complex.add_im, Complex.smul_im, smul_eq_mul, lowerChainLine,
          Nat.cast_one, Nat.cast_zero]
        ring
      rw [hre, him]
      refine ⟨hIcc, ?_⟩
      rw [upperChainY, lowerChainY_eq_line (by omega) ⟨r, hr_lt⟩ hIcc]
      have hle_a : (r : ℝ) + (1 - s) ≤ ((2 * k + 1 : ℕ) : ℝ) - ((r : ℝ) + (1 - s)) := by
        rw [hr_val, Nat.cast_zero]
        have hk3 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 ≤ 2 * k + 1 by omega)
        linarith [hs.1, hs.2]
      have hle_1 : (r : ℝ) + (1 - s) ≤ 1 := by rw [hr_val, Nat.cast_zero]; linarith [hs.1]
      rw [min_eq_left hle_a, min_eq_right hle_1]
      have hr0r : (r : ℝ) = 0 := by rw [hr_val, Nat.cast_zero]
      dsimp only; rw [hr0r, zero_add]
    · have hr1 : 1 ≤ r := by omega
      have hr_hi : r + 1 ≤ 2 * k := by omega
      have hrot : (finRotate (4 * k + 2) e).val = e.val + 1 := finRotate_val_of_lt (by omega)
      have hv0 := lowerBoundEvenPoly_apply_upper k (i := e) (by omega)
      have hv1 := lowerBoundEvenPoly_apply_upper k (i := finRotate (4 * k + 2) e) (by omega)
      rw [hrot] at hv1
      have hm0 : 4 * k + 2 - e.val = r + 1 := by omega
      have hm1 : 4 * k + 2 - (e.val + 1) = r := by omega
      rw [hm0] at hv0; rw [hm1] at hv1
      rw [hv0, hv1]
      set v0 : ℂ := ⟨((r + 1 : ℕ) : ℝ), -(((r + 1 : ℕ) : ℝ) ^ 2) + 1 / 4⟩
      set v1 : ℂ := ⟨(r : ℝ), -((r : ℝ) ^ 2) + 1 / 4⟩
      have hre : ((1 - s) • v0 + s • v1).re = (r : ℝ) + (1 - s) := by
        simp only [v0, v1, Complex.add_re, Complex.smul_re, smul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring
      have hIcc : (r : ℝ) + (1 - s) ∈ Icc (r : ℝ) ((r : ℝ) + 1) :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have him : ((1 - s) • v0 + s • v1).im =
          lowerChainLine r ((r : ℝ) + (1 - s)) + 1 / 4 := by
        simp only [v0, v1, Complex.add_im, Complex.smul_im, smul_eq_mul, lowerChainLine,
          Nat.cast_add, Nat.cast_one]
        ring
      rw [hre, him]
      refine ⟨hIcc, ?_⟩
      rw [upperChainY, lowerChainY_eq_line (by omega) ⟨r, hr_lt⟩ hIcc]
      have hx1 : 1 ≤ (r : ℝ) + (1 - s) := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith [hs.2]
      have hax1 : 1 ≤ ((2 * k + 1 : ℕ) : ℝ) - ((r : ℝ) + (1 - s)) := by
        have : (r : ℝ) + 1 ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hr_hi
        have : ((2 * k + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith [hs.1]
      rw [min_eq_left (le_min hx1 hax1)]; ring

/-- `lowerBoundEvenPoly k` is a simple `(4 * k + 2)`-gon for every `k ≥ 1`. -/
theorem lowerBoundEvenPoly_isSimple (k : ℕ) (hk : 1 ≤ k) :
    (lowerBoundEvenPoly k).IsSimple ℝ := by
  refine ⟨fun e => ?_, fun e₁ e₂ z hne hz₁ hz₂ => ?_⟩
  · -- Nondegenerate edges: consecutive vertices have distinct `re` (differ by `±1`).
    intro heq
    have hre := congrArg Complex.re heq
    by_cases h1 : e.val < 2 * k + 1
    · have hrot := finRotate_val_of_lt (i := e) (by omega)
      rw [lowerBoundEvenPoly_apply_lower k (by omega),
        lowerBoundEvenPoly_apply_lower k (by omega), hrot] at hre
      simp only [Nat.cast_add, Nat.cast_one] at hre
      linarith
    · by_cases h2 : e.val = 2 * k + 1
      · have hrot := finRotate_val_of_lt (i := e) (by omega)
        rw [lowerBoundEvenPoly_apply_lower k (by omega),
          lowerBoundEvenPoly_apply_upper k (by omega), hrot, h2] at hre
        have : 4 * k + 2 - (2 * k + 1 + 1) = 2 * k := by omega
        rw [this] at hre; push_cast at hre; linarith
      · by_cases h3 : e.val = 4 * k + 1
        · have hrot := finRotate_val_last (i := e) (by omega)
          rw [lowerBoundEvenPoly_apply_upper k (by omega),
            lowerBoundEvenPoly_apply_lower k (by omega), h3, hrot] at hre
          have : 4 * k + 2 - (4 * k + 1) = 1 := by omega
          rw [this] at hre; push_cast at hre; linarith
        · have hrot := finRotate_val_of_lt (i := e) (by omega)
          rw [lowerBoundEvenPoly_apply_upper k (by omega),
            lowerBoundEvenPoly_apply_upper k (by omega), hrot] at hre
          have hsub : (4 * k + 2 - e.val : ℕ) = (4 * k + 2 - (e.val + 1)) + 1 := by omega
          rw [hsub] at hre; push_cast at hre; linarith
  · -- Edge intersections: compare lower vs upper envelopes and integer x-intervals.
    have hlu : ∀ {a b : Fin (4 * k + 2)}, a.val < 2 * k + 1 → 2 * k + 1 ≤ b.val →
        z ∈ (lowerBoundEvenPoly k).edgeSet ℝ a →
        z ∈ (lowerBoundEvenPoly k).edgeSet ℝ b →
        (b = finRotate (4 * k + 2) a ∧ z = lowerBoundEvenPoly k b) ∨
        (a = finRotate (4 * k + 2) b ∧ z = lowerBoundEvenPoly k a) := by
      intro a b ha hb hza hzb
      obtain ⟨hxa, hya⟩ := lowerBoundEvenPoly_lower_edge hk ha hza
      obtain ⟨hxb, hyb⟩ := lowerBoundEvenPoly_upper_edge hk hb hzb
      have hx0 : 0 ≤ z.re := le_trans (Nat.cast_nonneg _) hxa.1
      have hxa' : z.re ≤ ((2 * k + 1 : ℕ) : ℝ) :=
        le_trans hxa.2 (by exact_mod_cast (show a.val + 1 ≤ 2 * k + 1 by omega))
      rcases (upperChainY_eq_lowerChainY_iff (by omega) hx0 hxa').mp (hyb.symm.trans hya) with
          hz0 | hza'
      · have ha0 : a.val = 0 := by
          have : (a.val : ℝ) ≤ 0 := by linarith [hxa.1]
          exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
        have hbl : b.val = 4 * k + 1 := by
          have : ((4 * k + 1 - b.val : ℕ) : ℝ) ≤ 0 := by linarith [hxb.1]
          have : 4 * k + 1 - b.val = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast this)
          omega
        right
        refine ⟨Fin.ext (by rw [finRotate_val_last (by omega), ha0]), Complex.ext ?_ ?_⟩
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), ha0, Nat.cast_zero]; exact hz0
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), hya, hz0, ha0]
          have h0 := lowerChainY_eq_line (a := 2 * k + 1) (by omega) ⟨0, by omega⟩
            (x := 0) ⟨by norm_num, by norm_num⟩
          rw [h0]; simp [lowerChainLine]
      · have hal : a.val = 2 * k := by
          have : ((2 * k + 1 : ℕ) : ℝ) ≤ (a.val : ℝ) + 1 := by linarith [hxa.2]
          have : 2 * k + 1 ≤ a.val + 1 := by exact_mod_cast this
          omega
        have hbf : b.val = 2 * k + 1 := by
          have : ((2 * k + 1 : ℕ) : ℝ) ≤ ((4 * k + 1 - b.val : ℕ) : ℝ) + 1 := by
            linarith [hxb.2]
          have : 2 * k + 1 ≤ (4 * k + 1 - b.val) + 1 := by exact_mod_cast this
          omega
        left
        refine ⟨Fin.ext (by rw [finRotate_val_of_lt (by omega), hal, hbf]), Complex.ext ?_ ?_⟩
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), hbf]; exact hza'
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), hya, hza', hbf]
          have hIcc : ((2 * k + 1 : ℕ) : ℝ) ∈
              Icc ((2 * k : ℕ) : ℝ) (((2 * k : ℕ) : ℝ) + 1) := by
            push_cast; exact ⟨by linarith, le_rfl⟩
          rw [lowerChainY_eq_line (by omega) ⟨2 * k, by omega⟩ hIcc]
          dsimp only [lowerChainLine]; push_cast; ring
    have hval_ne : e₁.val ≠ e₂.val := fun h => hne (Fin.ext h)
    by_cases h1 : e₁.val < 2 * k + 1 <;> by_cases h2 : e₂.val < 2 * k + 1
    · -- Both lower edges.
      obtain ⟨hx₁, hy₁⟩ := lowerBoundEvenPoly_lower_edge hk h1 hz₁
      obtain ⟨hx₂, hy₂⟩ := lowerBoundEvenPoly_lower_edge hk h2 hz₂
      have h12 : e₁.val + 1 = e₂.val ∨ e₂.val + 1 = e₁.val := by
        have hc1 : (e₁.val : ℝ) ≤ (e₂.val : ℝ) + 1 := le_trans hx₁.1 hx₂.2
        have hc2 : (e₂.val : ℝ) ≤ (e₁.val : ℝ) + 1 := le_trans hx₂.1 hx₁.2
        have hn1 : e₁.val ≤ e₂.val + 1 := by exact_mod_cast hc1
        have hn2 : e₂.val ≤ e₁.val + 1 := by exact_mod_cast hc2
        omega
      rcases h12 with h | h
      · left
        have hrot : e₂ = finRotate (4 * k + 2) e₁ :=
          Fin.ext (by rw [finRotate_val_of_lt (by omega)]; exact h.symm)
        have hzre : z.re = (e₂.val : ℝ) := by
          have : ((e₁.val : ℝ) + 1) = (e₂.val : ℝ) := by exact_mod_cast h
          linarith [hx₁.2, hx₂.1]
        refine ⟨hrot, Complex.ext ?_ ?_⟩
        · rw [lowerBoundEvenPoly_apply_lower k (by omega)]; exact hzre
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), hy₁, hzre]
          have hIcc : (e₂.val : ℝ) ∈ Icc (e₁.val : ℝ) ((e₁.val : ℝ) + 1) := by
            rw [← hzre]; exact hx₁
          rw [lowerChainY_eq_line (by omega) ⟨e₁.val, h1⟩ hIcc]
          have : (e₂.val : ℝ) = (e₁.val : ℝ) + 1 := by exact_mod_cast h.symm
          dsimp only [lowerChainLine]; rw [this]; ring
      · right
        have hrot : e₁ = finRotate (4 * k + 2) e₂ :=
          Fin.ext (by rw [finRotate_val_of_lt (by omega)]; exact h.symm)
        have hzre : z.re = (e₁.val : ℝ) := by
          have : ((e₂.val : ℝ) + 1) = (e₁.val : ℝ) := by exact_mod_cast h
          linarith [hx₂.2, hx₁.1]
        refine ⟨hrot, Complex.ext ?_ ?_⟩
        · rw [lowerBoundEvenPoly_apply_lower k (by omega)]; exact hzre
        · rw [lowerBoundEvenPoly_apply_lower k (by omega), hy₂, hzre]
          have hIcc : (e₁.val : ℝ) ∈ Icc (e₂.val : ℝ) ((e₂.val : ℝ) + 1) := by
            rw [← hzre]; exact hx₂
          rw [lowerChainY_eq_line (by omega) ⟨e₂.val, h2⟩ hIcc]
          have : (e₁.val : ℝ) = (e₂.val : ℝ) + 1 := by exact_mod_cast h.symm
          dsimp only [lowerChainLine]; rw [this]; ring
    · exact hlu h1 (not_lt.mp h2) hz₁ hz₂
    · exact (hlu h2 (not_lt.mp h1) hz₂ hz₁).symm
    · -- Both upper edges.
      have huu : ∀ {a b : Fin (4 * k + 2)}, 2 * k + 1 ≤ a.val → 2 * k + 1 ≤ b.val →
          z ∈ (lowerBoundEvenPoly k).edgeSet ℝ a →
          z ∈ (lowerBoundEvenPoly k).edgeSet ℝ b →
          4 * k + 1 - a.val + 1 = 4 * k + 1 - b.val →
          a = finRotate (4 * k + 2) b ∧ z = lowerBoundEvenPoly k a := by
        intro a b ha hb hza hzb hstep
        obtain ⟨hxa, _⟩ := lowerBoundEvenPoly_upper_edge hk ha hza
        obtain ⟨hxb, hyb⟩ := lowerBoundEvenPoly_upper_edge hk hb hzb
        set ra := 4 * k + 1 - a.val
        set rb := 4 * k + 1 - b.val
        have hrot : a = finRotate (4 * k + 2) b :=
          Fin.ext (by rw [finRotate_val_of_lt (by omega)]; omega)
        have hzre : z.re = (rb : ℝ) := by
          have : (ra : ℝ) + 1 = (rb : ℝ) := by exact_mod_cast hstep
          linarith [hxa.2, hxb.1]
        have hm : 4 * k + 2 - a.val = rb := by omega
        refine ⟨hrot, Complex.ext ?_ ?_⟩
        · rw [lowerBoundEvenPoly_apply_upper k (by omega), hm]; exact hzre
        · rw [lowerBoundEvenPoly_apply_upper k (by omega), hm, hyb, hzre, upperChainY]
          have hIcc : (rb : ℝ) ∈ Icc (ra : ℝ) ((ra : ℝ) + 1) := by rw [← hzre]; exact hxa
          rw [lowerChainY_eq_line (by omega) ⟨ra, by omega⟩ hIcc]
          have h1 : (1 : ℝ) ≤ (rb : ℝ) := by exact_mod_cast (show 1 ≤ rb by omega)
          have h2' : 1 ≤ ((2 * k + 1 : ℕ) : ℝ) - (rb : ℝ) := by
            have : (rb : ℝ) + 1 ≤ ((2 * k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show rb + 1 ≤ 2 * k + 1 by omega)
            linarith
          rw [min_eq_left (le_min h1 h2')]
          have : (rb : ℝ) = (ra : ℝ) + 1 := by exact_mod_cast hstep.symm
          dsimp only [lowerChainLine]; rw [this]; ring
      obtain ⟨hx₁, _⟩ := lowerBoundEvenPoly_upper_edge hk (not_lt.mp h1) hz₁
      obtain ⟨hx₂, _⟩ := lowerBoundEvenPoly_upper_edge hk (not_lt.mp h2) hz₂
      have hn1 : 4 * k + 1 - e₁.val ≤ (4 * k + 1 - e₂.val) + 1 := by
        exact_mod_cast le_trans hx₁.1 hx₂.2
      have hn2 : 4 * k + 1 - e₂.val ≤ (4 * k + 1 - e₁.val) + 1 := by
        exact_mod_cast le_trans hx₂.1 hx₁.2
      have h12 : 4 * k + 1 - e₁.val + 1 = 4 * k + 1 - e₂.val ∨
          4 * k + 1 - e₂.val + 1 = 4 * k + 1 - e₁.val := by omega
      rcases h12 with h | h
      · exact Or.inr (huu (not_lt.mp h1) (not_lt.mp h2) hz₁ hz₂ h)
      · exact Or.inl (huu (not_lt.mp h2) (not_lt.mp h1) hz₂ hz₁ h)

/-! ### Containment of `polyRegion (lowerBoundEvenPoly k)` inside `stripRegion` -/

private theorem joinedIn_of_segment_subset {S : Set ℂ} {u v : ℂ}
    (hsub : segment ℝ u v ⊆ S) : JoinedIn S u v :=
  ((convex_segment u v).isPathConnected ⟨u, left_mem_segment ℝ u v⟩).joinedIn u
    (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v) |>.mono hsub

private theorem isPreconnected_compl_stripRegion {a : ℕ} (ha : 1 ≤ a) :
    IsPreconnected (stripRegion a ha)ᶜ := by
  have hz0 : (-1 : ℂ) ∈ (stripRegion a ha)ᶜ := fun hmem => by
    have h1 := hmem.1; simp only [Complex.neg_re, Complex.one_re] at h1; linarith
  have hleft : ∀ w : ℂ, w.re < 0 → w ∈ (stripRegion a ha)ᶜ :=
    fun w hw hmem => by linarith [hmem.1]
  have hright : ∀ w : ℂ, (a : ℝ) < w.re → w ∈ (stripRegion a ha)ᶜ :=
    fun w hw hmem => by linarith [hmem.2.1]
  have habove : ∀ w : ℂ, (1 / 2 : ℝ) < w.im → w ∈ (stripRegion a ha)ᶜ :=
    fun w hw hmem => by
      have hq := upperChainY_le_quarter ha hmem.1
      linarith [hmem.2.2.2]
  have hbelow : ∀ w : ℂ, w.im < -((a : ℝ) ^ 2) - 1 / 2 → w ∈ (stripRegion a ha)ᶜ :=
    fun w hw hmem => by
      have hl := neg_sq_le_lowerChainY ha hmem.1 hmem.2.1
      linarith [hmem.2.2.1]
  have hjoin_base : ∀ z ∈ (stripRegion a ha)ᶜ,
      JoinedIn (stripRegion a ha)ᶜ z (-1 : ℂ) := by
    intro z hz
    have htop_to_base : JoinedIn (stripRegion a ha)ᶜ (⟨-1, 1⟩ : ℂ) (-1 : ℂ) := by
      refine joinedIn_of_segment_subset fun w hw => hleft w ?_
      rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re, Complex.one_re]
      linarith
    have hbot_to_base :
        JoinedIn (stripRegion a ha)ᶜ (⟨-1, -((a : ℝ) ^ 2) - 1⟩ : ℂ) (-1 : ℂ) := by
      refine joinedIn_of_segment_subset fun w hw => hleft w ?_
      rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re, Complex.one_re]
      linarith
    by_cases hre0 : z.re < 0
    · refine joinedIn_of_segment_subset fun w hw => hleft w ?_
      rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re, Complex.one_re]
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have h1 : (1 - t) * z.re ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hre0.le
        have h2 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith
    · by_cases hrea : (a : ℝ) < z.re
      · have h1 : JoinedIn (stripRegion a ha)ᶜ z ⟨z.re, 1⟩ := by
          refine joinedIn_of_segment_subset fun w hw => hright w ?_
          rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
          simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; linarith
        have h2 : JoinedIn (stripRegion a ha)ᶜ ⟨z.re, 1⟩ ⟨-1, 1⟩ := by
          refine joinedIn_of_segment_subset fun w hw => habove w ?_
          rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
          simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; linarith
        exact (h1.trans h2).trans htop_to_base
      · have h0 : 0 ≤ z.re := not_lt.mp hre0
        have ha' : z.re ≤ (a : ℝ) := not_lt.mp hrea
        simp only [Set.mem_compl_iff, stripRegion, Set.mem_ofPred_eq, not_and_or, not_le] at hz
        rcases hz with h | h | h | h
        · linarith
        · linarith
        · set yBot := min z.im (-((a : ℝ) ^ 2) - 1)
          have h1 : JoinedIn (stripRegion a ha)ᶜ z ⟨z.re, yBot⟩ := by
            refine joinedIn_of_segment_subset fun w hw hmem => ?_
            rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
            have hre_eq : ((1 - t) • z + t • (⟨z.re, yBot⟩ : ℂ)).re = z.re := by
              simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
            have him_le : ((1 - t) • z + t • (⟨z.re, yBot⟩ : ℂ)).im ≤ z.im := by
              simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
              nlinarith [min_le_left z.im (-((a : ℝ) ^ 2) - 1), ht.1]
            have hlow := hmem.2.2.1; rw [hre_eq] at hlow; linarith
          have h2 :
              JoinedIn (stripRegion a ha)ᶜ ⟨z.re, yBot⟩ ⟨-1, -((a : ℝ) ^ 2) - 1⟩ := by
            refine joinedIn_of_segment_subset fun w hw => hbelow w ?_
            rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
            simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
            nlinarith [min_le_right z.im (-((a : ℝ) ^ 2) - 1), ht.1, ht.2]
          exact (h1.trans h2).trans hbot_to_base
        · set yTop := max z.im 1
          have h1 : JoinedIn (stripRegion a ha)ᶜ z ⟨z.re, yTop⟩ := by
            refine joinedIn_of_segment_subset fun w hw hmem => ?_
            rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
            have hre_eq : ((1 - t) • z + t • (⟨z.re, yTop⟩ : ℂ)).re = z.re := by
              simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
            have him_ge : z.im ≤ ((1 - t) • z + t • (⟨z.re, yTop⟩ : ℂ)).im := by
              simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
              nlinarith [le_max_left z.im (1 : ℝ), ht.1]
            have hhi := hmem.2.2.2; rw [hre_eq] at hhi; linarith
          have h2 : JoinedIn (stripRegion a ha)ᶜ ⟨z.re, yTop⟩ ⟨-1, 1⟩ := by
            refine joinedIn_of_segment_subset fun w hw => habove w ?_
            rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
            simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
            nlinarith [le_max_right z.im (1 : ℝ), ht.1, ht.2]
          exact (h1.trans h2).trans htop_to_base
  have hpc : IsPathConnected (stripRegion a ha)ᶜ :=
    ⟨-1, hz0, fun z hz => (hjoin_base z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private theorem not_isBounded_compl_stripRegion {a : ℕ} (ha : 1 ≤ a) :
    ¬ Bornology.IsBounded (stripRegion a ha)ᶜ := by
  intro hb
  obtain ⟨C, hC⟩ := hb.subset_closedBall (0 : ℂ)
  set r : ℝ := max C 0 + 1
  have hmem : (-(r : ℂ)) ∈ (stripRegion a ha)ᶜ := fun hmem => by
    have h1 := hmem.1; simp only [Complex.neg_re, Complex.ofReal_re] at h1
    linarith [le_max_right C 0]
  have hle : dist (-(r : ℂ)) 0 ≤ C := Metric.mem_closedBall.mp (hC hmem)
  rw [dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by
    linarith [le_max_right C 0])] at hle
  linarith [le_max_left C 0]

private theorem polyRegion_lowerBoundEvenPoly_subset_strip {k : ℕ} (hk : 1 ≤ k) :
    polyRegion (lowerBoundEvenPoly k) ⊆ stripRegion (2 * k + 1) (by omega) := by
  have hbdy : (lowerBoundEvenPoly k).boundary ℝ ⊆ stripRegion (2 * k + 1) (by omega) := by
    intro z hz
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hz
    by_cases h : e.val < 2 * k + 1
    · obtain ⟨hx, hy⟩ := lowerBoundEvenPoly_lower_edge hk h he
      have hx0 : 0 ≤ z.re := le_trans (Nat.cast_nonneg _) hx.1
      have hxa : z.re ≤ ((2 * k + 1 : ℕ) : ℝ) :=
        le_trans hx.2 (by exact_mod_cast (show e.val + 1 ≤ 2 * k + 1 by omega))
      exact ⟨hx0, hxa, hy.ge, hy.le.trans (lowerChainY_le_upperChainY (by omega) hx0 hxa)⟩
    · obtain ⟨hx, hy⟩ := lowerBoundEvenPoly_upper_edge hk (not_lt.mp h) he
      have hx0 : 0 ≤ z.re := le_trans (Nat.cast_nonneg _) hx.1
      have hxa : z.re ≤ ((2 * k + 1 : ℕ) : ℝ) :=
        le_trans hx.2 (by exact_mod_cast (show 4 * k + 1 - e.val + 1 ≤ 2 * k + 1 by omega))
      exact ⟨hx0, hxa, (lowerChainY_le_upperChainY (by omega) hx0 hxa).trans hy.ge, hy.le⟩
  rw [polyRegion_eq,
    ← TauCeti.filledHull_eq_self (isPreconnected_compl_stripRegion (a := 2 * k + 1) (by omega))
      (not_isBounded_compl_stripRegion (a := 2 * k + 1) (by omega))]
  exact TauCeti.filledHull_mono hbdy

/-! ### Visibility obstruction and lower-bound counting on `lowerBoundEvenPoly k` -/

/-- Unified visibility obstruction in `stripRegion a`: no point `g` in `stripRegion a` can see two
points `p₁, p₂ ∈ stripRegion a` at `x = i + 1/2` and `x = j + 1/2` (`i + 2 ≤ j < a`). -/
private theorem not_sees_midpoints_gap_ge_two {a : ℕ} (ha : 3 ≤ a) {g p₁ p₂ : ℂ}
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < a)
    (hp1_re : p₁.re = (i : ℝ) + 1 / 2) (hp2_re : p₂.re = (j : ℝ) + 1 / 2)
    (hp1_mem : p₁ ∈ stripRegion a (by omega)) (hp2_mem : p₂ ∈ stripRegion a (by omega))
    (hg_mem : g ∈ stripRegion a (by omega))
    (hseg1 : segment ℝ p₁ g ⊆ stripRegion a (by omega))
    (hseg2 : segment ℝ p₂ g ⊆ stripRegion a (by omega)) : False := by
  have hy1 : p₁.im ≤ lowerChainLine i p₁.re + 1 / 4 := by
    have h1 := hp1_mem.2.2.2
    have h2 := upperChainY_le_add_quarter (a := a) (by omega) p₁.re
    have h3 : lowerChainY a (by omega) p₁.re = lowerChainLine i p₁.re :=
      lowerChainY_eq_line (by omega) ⟨i, by omega⟩
        (by rw [hp1_re]; exact ⟨by linarith, by linarith⟩)
    linarith
  have hy2 : p₂.im ≤ lowerChainLine j p₂.re + 1 / 4 := by
    have h1 := hp2_mem.2.2.2
    have h2 := upperChainY_le_add_quarter (a := a) (by omega) p₂.re
    have h3 : lowerChainY a (by omega) p₂.re = lowerChainLine j p₂.re :=
      lowerChainY_eq_line (by omega) ⟨j, hj⟩
        (by rw [hp2_re]; exact ⟨by linarith, by linarith⟩)
    linarith
  have hyg : g.im ≤ lowerChainY a (by omega) g.re + 1 / 4 :=
    le_trans hg_mem.2.2.2 (upperChainY_le_add_quarter (by omega) g.re)
  by_cases hsplit : (i : ℝ) + 3 / 2 ≤ g.re
  · set d : ℝ := g.re - ((i : ℝ) + 1 / 2)
    have hd : 1 ≤ d := by dsimp only [d]; linarith
    set t : ℝ := (1 / 2 : ℝ) / d
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set z : ℂ := (1 - t) • p₁ + t • g
    have hz_mem : z ∈ stripRegion a (by omega) :=
      hseg1 (segment_eq_image ℝ p₁ g ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    have hz_re : z.re = (i : ℝ) + 1 := by
      dsimp only [z]
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp1_re]
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      have : (1 - t) * ((i : ℝ) + 1 / 2) + t * g.re = (i : ℝ) + 1 / 2 + t * d := by
        dsimp only [d]; ring
      linarith
    have hlow_z : lowerChainLine i ((i : ℝ) + 1) ≤ z.im := by
      have h := hz_mem.2.2.1
      rw [hz_re, lowerChainY_eq_line (by omega) ⟨i, by omega⟩ ⟨by linarith, le_rfl⟩] at h
      exact h
    have hfg : lowerChainY a (by omega) g.re ≤ lowerChainLine (i + 1) g.re :=
      lowerChainY_le_line (by omega) ⟨i + 1, by omega⟩ g.re
    have hgap :
        lowerChainLine i g.re - lowerChainLine (i + 1) g.re = 2 * (g.re - ((i : ℝ) + 1)) := by
      dsimp only [lowerChainLine]; push_cast; ring
    have haff : lowerChainLine i ((i : ℝ) + 1) =
        (1 - t) * lowerChainLine i p₁.re + t * lowerChainLine i g.re := by
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      dsimp only [lowerChainLine]; rw [hp1_re]
      have : (1 - t) * ((i : ℝ) + 1 / 2) + t * g.re = (i : ℝ) + 1 := by
        have : (1 - t) * ((i : ℝ) + 1 / 2) + t * g.re = (i : ℝ) + 1 / 2 + t * d := by
          dsimp only [d]; ring
        linarith
      nlinarith
    have hzim : z.im = (1 - t) * p₁.im + t * g.im := by
      dsimp only [z]; simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    have htd_half : 1 / 2 ≤ t * (2 * (g.re - ((i : ℝ) + 1))) := by
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      have hle : d ≤ 2 * (g.re - ((i : ℝ) + 1)) := by dsimp only [d]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hle ht0]
    nlinarith
  · have hg_le : g.re ≤ (j : ℝ) - 1 / 2 := by
      have : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    set d : ℝ := ((j : ℝ) + 1 / 2) - g.re
    have hd : 1 ≤ d := by dsimp only [d]; linarith
    set t : ℝ := (1 / 2 : ℝ) / d
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set z : ℂ := (1 - t) • p₂ + t • g
    have hz_mem : z ∈ stripRegion a (by omega) :=
      hseg2 (segment_eq_image ℝ p₂ g ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    have hz_re : z.re = (j : ℝ) := by
      dsimp only [z]
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp2_re]
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      have : (1 - t) * ((j : ℝ) + 1 / 2) + t * g.re = (j : ℝ) + 1 / 2 - t * d := by
        dsimp only [d]; ring
      linarith
    have hlow_z : lowerChainLine j (j : ℝ) ≤ z.im := by
      have h := hz_mem.2.2.1
      rw [hz_re, lowerChainY_eq_line (by omega) ⟨j, hj⟩ ⟨le_rfl, by linarith⟩] at h
      exact h
    have hfg : lowerChainY a (by omega) g.re ≤ lowerChainLine (j - 1) g.re :=
      lowerChainY_le_line (by omega) ⟨j - 1, by omega⟩ g.re
    have hgap : lowerChainLine j g.re - lowerChainLine (j - 1) g.re = 2 * ((j : ℝ) - g.re) := by
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      dsimp only [lowerChainLine]; rw [hj1]; ring
    have haff : lowerChainLine j (j : ℝ) =
        (1 - t) * lowerChainLine j p₂.re + t * lowerChainLine j g.re := by
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      dsimp only [lowerChainLine]; rw [hp2_re]
      have : (1 - t) * ((j : ℝ) + 1 / 2) + t * g.re = (j : ℝ) := by
        have : (1 - t) * ((j : ℝ) + 1 / 2) + t * g.re = (j : ℝ) + 1 / 2 - t * d := by
          dsimp only [d]; ring
        linarith
      nlinarith
    have hzim : z.im = (1 - t) * p₂.im + t * g.im := by
      dsimp only [z]; simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    have htd_half : 1 / 2 ≤ t * (2 * ((j : ℝ) - g.re)) := by
      have htd : t * d = 1 / 2 := div_mul_cancel₀ _ (by linarith)
      have hle : d ≤ 2 * ((j : ℝ) - g.re) := by dsimp only [d]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hle ht0]
    nlinarith

private theorem boundaryParam_eq_add_zmul_of_isSimple {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {s t : ℝ} (h : poly.boundaryParam s = poly.boundaryParam t) :
    ∃ m : ℤ, t = s + (m : ℝ) * (n : ℝ) := by
  have heq : (s : AddCircle (n : ℝ)) = (t : AddCircle (n : ℝ)) :=
    (hs.boundaryParam_eq_boundaryParam_iff).mp h
  rw [QuotientAddGroup.eq] at heq
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp heq
  refine ⟨m, ?_⟩
  simp only [zsmul_eq_mul] at hm
  linarith

/-- **Theorem 1 even lower bound (`main.tex:221`)**: For every `k ≥ 1`, `lowerBoundEvenPoly k`
(`n = 4 * k + 2` vertices) requires at least `2 * k = ⌊(n - 2) / 2⌋` contiguous boundary guards,
hence `optGuardNumber (lowerBoundEvenPoly k) = 2 * k`. -/
theorem lowerBoundEvenPoly_optGuardNumber (k : ℕ) (hk : 1 ≤ k) :
    optGuardNumber (lowerBoundEvenPoly k) = 2 * k := by
  have hs := lowerBoundEvenPoly_isSimple k hk
  have hup : optGuardNumber (lowerBoundEvenPoly k) ≤ 2 * k := by
    have h := (contiguous_guard_upper_bound hs (by omega)).2
    have hdiv : (4 * k + 2 - 2) / 2 = 2 * k := by omega
    rwa [hdiv] at h
  refine le_antisymm hup ?_
  rw [optGuardNumber_eq]
  have hne : {m : ℕ | Nonempty (ContiguousGuarding (lowerBoundEvenPoly k) m)}.Nonempty :=
    ⟨(4 * k + 2 - 2) / 2, ⟨(contiguous_guard_upper_bound hs (by omega)).1.choose⟩⟩
  refine le_csInf hne ?_
  rintro M ⟨Γ⟩
  classical
  set P := lowerBoundEvenPoly k
  set a := 2 * k + 1
  have ha_def : a = 2 * k + 1 := rfl
  let mL : Fin a → ℂ := fun i => P.boundaryParam ((i.val : ℝ) + 1 / 2)
  let mU : Fin a → ℂ := fun i => P.boundaryParam (((4 * k + 1 - i.val : ℕ) : ℝ) + 1 / 2)
  have hmL_re : ∀ i : Fin a, (mL i).re = (i.val : ℝ) + 1 / 2 := fun i => by
    have hi : i.val < 2 * k + 1 := i.isLt
    dsimp only [mL]
    have hmem : (i.val : ℝ) + 1 / 2 ∈ Icc ((i.val : ℝ)) ((i.val : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    rw [boundaryParam_eq_of_mem_Icc P ⟨i.val, by omega⟩ hmem]
    have hrot := finRotate_val_of_lt (i := (⟨i.val, by omega⟩ : Fin (4 * k + 2)))
      (by dsimp only; omega)
    have hnext : nextVertex (⟨i.val, by omega⟩ : Fin (4 * k + 2)) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext hrot
    rw [hnext, lowerBoundEvenPoly_apply_lower k (by dsimp only; omega),
      lowerBoundEvenPoly_apply_lower k (by dsimp only; omega)]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.sub_re, Nat.cast_add,
      Nat.cast_one]
    ring
  have hmU_re : ∀ i : Fin a, (mU i).re = (i.val : ℝ) + 1 / 2 := fun i => by
    have hi : i.val < 2 * k + 1 := i.isLt
    dsimp only [mU]
    set e : Fin (4 * k + 2) := ⟨4 * k + 1 - i.val, by omega⟩
    have he_val : e.val = 4 * k + 1 - i.val := rfl
    have hmem : (e.val : ℝ) + 1 / 2 ∈ Icc (e.val : ℝ) ((e.val : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    rw [boundaryParam_eq_of_mem_Icc P e hmem]
    by_cases hi0 : i.val = 0
    · have he_last : e.val = 4 * k + 1 := by omega
      have hrot : (nextVertex e).val = 0 := finRotate_val_last (by omega)
      rw [lowerBoundEvenPoly_apply_upper k (by omega),
        lowerBoundEvenPoly_apply_lower k (by omega), he_last, hrot, hi0]
      have : 4 * k + 2 - (4 * k + 1) = 1 := by omega
      rw [this]
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.sub_re, Nat.cast_one,
        Nat.cast_zero]
      ring
    · by_cases hi_top : i.val = 2 * k
      · have he_first : e.val = 2 * k + 1 := by omega
        have hrot : (nextVertex e).val = 2 * k + 2 := by
          change (finRotate (4 * k + 2) e).val = 2 * k + 2
          rw [finRotate_val_of_lt (i := e) (by omega), he_first]
        rw [lowerBoundEvenPoly_apply_lower k (by omega),
          lowerBoundEvenPoly_apply_upper k (by omega), he_first, hrot, hi_top]
        have : 4 * k + 2 - (2 * k + 2) = 2 * k := by omega
        rw [this]
        simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.sub_re, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
      · have hrot : (nextVertex e).val = e.val + 1 := finRotate_val_of_lt (i := e) (by omega)
        rw [lowerBoundEvenPoly_apply_upper k (by omega),
          lowerBoundEvenPoly_apply_upper k (by omega), hrot]
        have hm0 : 4 * k + 2 - e.val = i.val + 1 := by omega
        have hm1 : 4 * k + 2 - (e.val + 1) = i.val := by omega
        rw [hm0, hm1]
        simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.sub_re, Nat.cast_add,
          Nat.cast_one]
        ring
  have hsubR := polyRegion_lowerBoundEvenPoly_subset_strip hk
  -- Key geometric property: no guard covers two lower (or two upper) midpoints at distance `≥ 2`.
  have hno_gap : ∀ (g : ContiguousGuard P) (x y : ℂ) (i j : Fin a),
      i.val + 2 ≤ j.val → x.re = (i.val : ℝ) + 1 / 2 → y.re = (j.val : ℝ) + 1 / 2 →
      x ∈ g.arc → y ∈ g.arc → False := by
    intro g x y i j hij hxre hyre hxg hyg
    have hs1 := g.sees_of_mem_arc hxg
    have hs2 := g.sees_of_mem_arc hyg
    exact not_sees_midpoints_gap_ge_two (a := a) (by omega) hij j.isLt hxre hyre
      (hsubR hs1.right_mem) (hsubR hs2.right_mem) (hsubR g.pos_mem)
      (by rw [segment_symm]; exact hs1.segment_subset.trans hsubR)
      (by rw [segment_symm]; exact hs2.segment_subset.trans hsubR)
  -- Helper: any single guard covers at most `2` midpoints on a given chain.
  have hcard_le_two : ∀ (g : ContiguousGuard P) (f : Fin a → ℂ)
      (hre : ∀ i, (f i).re = (i.val : ℝ) + 1 / 2),
      (Finset.univ.filter fun i : Fin a => f i ∈ g.arc).card ≤ 2 := by
    intro g f hre
    set S := Finset.univ.filter fun i : Fin a => f i ∈ g.arc
    by_cases hne : S.Nonempty
    · obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image Fin.val hne
      have hsub : S ⊆ {i₀, ⟨min (i₀.val + 1) (a - 1), by omega⟩} := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton]
        have hj_ge : i₀.val ≤ j.val := hmin j hj
        have hj_lt : j.val < i₀.val + 2 := by
          by_contra hge; push Not at hge
          exact hno_gap g (f i₀) (f j) i₀ j hge (hre i₀) (hre j)
            (Finset.mem_filter.mp hi₀S).2 (Finset.mem_filter.mp hj).2
        by_cases heq : j.val = i₀.val
        · exact Or.inl (Fin.ext heq)
        · right; apply Fin.ext; dsimp only; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  -- Key crossing lemma: any guard covering both some `mL i` and some `mU j` covers either
  -- `{mL 0, mU 0}` (left tip) or `{mL (a - 1), mU (a - 1)}` (right tip).
  have hcross : ∀ (g : ContiguousGuard P) (i j : Fin a), mL i ∈ g.arc → mU j ∈ g.arc →
      (mL ⟨0, by omega⟩ ∈ g.arc ∧ mU ⟨0, by omega⟩ ∈ g.arc) ∨
      (mL ⟨a - 1, by omega⟩ ∈ g.arc ∧ mU ⟨a - 1, by omega⟩ ∈ g.arc) := by
    intro g i j hL hU
    simp only [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hL hU ⊢
    obtain ⟨t₁, ht₁, heq₁⟩ := hL
    obtain ⟨t₂, ht₂, heq₂⟩ := hU
    obtain ⟨k₁, hk₁⟩ := boundaryParam_eq_add_zmul_of_isSimple hs heq₁.symm
    obtain ⟨k₂, hk₂⟩ := boundaryParam_eq_add_zmul_of_isSimple hs heq₂.symm
    have hspan : g.endParam - g.startParam ≤ ((4 * k + 2 : ℕ) : ℝ) := g.span_le
    set r₁ : ℝ := (i.val : ℝ) + 1 / 2
    set r₂ : ℝ := ((4 * k + 1 - j.val : ℕ) : ℝ) + 1 / 2
    have hr₁_b : 0 < r₁ ∧ r₁ < ((2 * k + 1 : ℕ) : ℝ) := by
      have : (i.val : ℝ) + 1 ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
      dsimp only [r₁]; exact ⟨by positivity, by linarith⟩
    have hr₂_b : ((2 * k + 1 : ℕ) : ℝ) < r₂ ∧ r₂ < ((4 * k + 2 : ℕ) : ℝ) := by
      have hj : j.val < 2 * k + 1 := j.isLt
      have h1r : ((2 * k + 1 : ℕ) : ℝ) ≤ ((4 * k + 1 - j.val : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * k + 1 ≤ 4 * k + 1 - j.val by omega)
      have h2r : ((4 * k + 1 - j.val : ℕ) : ℝ) + 1 ≤ ((4 * k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * k + 1 - j.val + 1 ≤ 4 * k + 2 by omega)
      dsimp only [r₂]; exact ⟨by linarith, by linarith⟩
    have hN : ((4 * k + 2 : ℕ) : ℝ) = 2 * ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hNpos : (0 : ℝ) < ((4 * k + 2 : ℕ) : ℝ) := by positivity
    rcases le_total t₁ t₂ with h12 | h21
    · have hdiff_le : t₂ - t₁ ≤ ((4 * k + 2 : ℕ) : ℝ) := by linarith [ht₁.1, ht₂.2]
      have hk_eq : k₂ = k₁ := by
        have hmul : ((k₂ - k₁ : ℤ) : ℝ) * ((4 * k + 2 : ℕ) : ℝ) =
            (t₂ - t₁) - (r₂ - r₁) := by
          rw [Int.cast_sub]; linarith [hk₁, hk₂]
        have hlt1 : (k₂ - k₁ : ℤ) < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hge
          nlinarith
        have hgt_neg1 : -1 < (k₂ - k₁ : ℤ) := by
          by_contra hle; push Not at hle
          have : ((k₂ - k₁ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
          nlinarith
        omega
      subst k₂
      right
      have hper : ∀ u : ℝ, P.boundaryParam (u + (k₁ : ℝ) * ((4 * k + 2 : ℕ) : ℝ)) =
          P.boundaryParam u := fun u => by
        simpa [zsmul_eq_mul] using P.periodic_boundaryParam.int_mul k₁ u
      have ha1 : (((a - 1 : ℕ) : ℝ) + 1 / 2) = ((4 * k + 1 - (a - 1) : ℕ) : ℝ) - 1 / 2 := by
        have h1 : a - 1 = 2 * k := by omega
        have h2 : 4 * k + 1 - 2 * k = 2 * k + 1 := by omega
        rw [h1, h2]; push_cast; ring
      have hr1_le : r₁ ≤ ((a - 1 : ℕ) : ℝ) + 1 / 2 := by
        have hi : i.val ≤ a - 1 := by omega
        have : (i.val : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hi
        dsimp only [r₁]; linarith
      have hr2_ge : ((4 * k + 1 - (a - 1) : ℕ) : ℝ) + 1 / 2 ≤ r₂ := by
        have hj : 4 * k + 1 - (a - 1) ≤ 4 * k + 1 - j.val := by omega
        have : ((4 * k + 1 - (a - 1) : ℕ) : ℝ) ≤ ((4 * k + 1 - j.val : ℕ) : ℝ) := by
          exact_mod_cast hj
        dsimp only [r₂]; linarith
      refine ⟨⟨(((a - 1 : ℕ) : ℝ) + 1 / 2) + (k₁ : ℝ) * ((4 * k + 2 : ℕ) : ℝ),
        ⟨by linarith [ht₁.1, hk₁], by linarith [ht₂.2, hk₂, ha1]⟩, hper _⟩,
        ⟨(((4 * k + 1 - (a - 1) : ℕ) : ℝ) + 1 / 2) + (k₁ : ℝ) * ((4 * k + 2 : ℕ) : ℝ),
        ⟨by linarith [ht₁.1, hk₁, ha1], by linarith [ht₂.2, hk₂]⟩, hper _⟩⟩
    · have hdiff_le : t₁ - t₂ ≤ ((4 * k + 2 : ℕ) : ℝ) := by linarith [ht₂.1, ht₁.2]
      have hk_eq : k₁ = k₂ + 1 := by
        have hmul : ((k₁ - k₂ : ℤ) : ℝ) * ((4 * k + 2 : ℕ) : ℝ) =
            (t₁ - t₂) + (r₂ - r₁) := by
          rw [Int.cast_sub]; linarith [hk₁, hk₂]
        have hlt2 : (k₁ - k₂ : ℤ) < 2 := by
          by_contra hge; push Not at hge
          have : (2 : ℝ) ≤ ((k₁ - k₂ : ℤ) : ℝ) := by exact_mod_cast hge
          nlinarith
        have hgt0 : 0 < (k₁ - k₂ : ℤ) := by
          by_contra hle; push Not at hle
          have : ((k₁ - k₂ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
          nlinarith
        omega
      subst k₁
      left
      have hper : ∀ (m : ℤ) (u : ℝ),
          P.boundaryParam (u + (m : ℝ) * ((4 * k + 2 : ℕ) : ℝ)) = P.boundaryParam u :=
        fun m u => by simpa [zsmul_eq_mul] using P.periodic_boundaryParam.int_mul m u
      have hr2_le : r₂ ≤ ((4 * k + 1 - 0 : ℕ) : ℝ) + 1 / 2 := by
        have : ((4 * k + 1 - j.val : ℕ) : ℝ) ≤ ((4 * k + 1 - 0 : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * k + 1 - j.val ≤ 4 * k + 1 - 0 by omega)
        dsimp only [r₂]; linarith
      have hr1_ge : ((0 : ℕ) : ℝ) + 1 / 2 ≤ r₁ := by
        have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        dsimp only [r₁]; simp only [Nat.cast_zero]; linarith
      have hbridge :
          ((4 * k + 1 - 0 : ℕ) : ℝ) + 1 / 2 + (k₂ : ℝ) * ((4 * k + 2 : ℕ) : ℝ) ≤
          ((0 : ℕ) : ℝ) + 1 / 2 + ((k₂ + 1 : ℤ) : ℝ) * ((4 * k + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      refine ⟨⟨((0 : ℕ) : ℝ) + 1 / 2 + ((k₂ + 1 : ℤ) : ℝ) * ((4 * k + 2 : ℕ) : ℝ),
        ⟨by linarith [ht₂.1, hk₂], by linarith [ht₁.2, hk₁]⟩, hper (k₂ + 1) _⟩,
        ⟨(((4 * k + 1 - 0 : ℕ) : ℝ) + 1 / 2) + (k₂ : ℝ) * ((4 * k + 2 : ℕ) : ℝ),
        ⟨by linarith [ht₂.1, hk₂], by linarith [ht₁.2, hk₁]⟩, hper k₂ _⟩⟩
  -- Partition guards in `Fin M` into `A₀` (left tip), `A₁` (right tip), `BL` (pure lower),
  -- `BU` (pure upper).
  set A₀ : Finset (Fin M) := Finset.univ.filter fun idx =>
    mL ⟨0, by omega⟩ ∈ (Γ.guards idx).arc ∧ mU ⟨0, by omega⟩ ∈ (Γ.guards idx).arc
  set A₁ : Finset (Fin M) := Finset.univ.filter fun idx =>
    mL ⟨a - 1, by omega⟩ ∈ (Γ.guards idx).arc ∧
      mU ⟨a - 1, by omega⟩ ∈ (Γ.guards idx).arc
  set SL : Finset (Fin M) := Finset.univ.filter fun idx =>
    ∃ i : Fin a, mL i ∈ (Γ.guards idx).arc
  set SU : Finset (Fin M) := Finset.univ.filter fun idx =>
    ∃ j : Fin a, mU j ∈ (Γ.guards idx).arc
  set BL : Finset (Fin M) := SL \ (A₀ ∪ A₁)
  set BU : Finset (Fin M) := SU \ (A₀ ∪ A₁)
  have hdisj_A01 : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun idx h0 h1 =>
    hno_gap (Γ.guards idx) (mL ⟨0, by omega⟩) (mL ⟨a - 1, by omega⟩)
      ⟨0, by omega⟩ ⟨a - 1, by omega⟩ (by dsimp only [Fin.val_mk]; omega)
      (hmL_re _) (hmL_re _)
      (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2.1
  have hdisj_BLU : Disjoint BL BU := Finset.disjoint_left.mpr fun idx hL hU => by
    obtain ⟨hSL, hnot⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hSU, _⟩ := Finset.mem_sdiff.mp hU
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hSL).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hSU).2
    rcases hcross (Γ.guards idx) i j hi hj with h0 | h1
    · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hcard_sum : A₀.card + A₁.card + BL.card + BU.card ≤ M := by
    have hsub : (A₀ ∪ A₁) ∪ (BL ∪ BU) ⊆ Finset.univ := Finset.subset_univ _
    have hd1 : Disjoint (A₀ ∪ A₁) (BL ∪ BU) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdisj_A01,
      Finset.card_union_of_disjoint hdisj_BLU, Finset.card_univ, Fintype.card_fin] at hle
    omega
  -- Helper counting bound for either chain `f ∈ {mL, mU}`.
  have hchain_bound : ∀ (f : Fin a → ℂ) (B : Finset (Fin M)),
      (∀ i, (f i).re = (i.val : ℝ) + 1 / 2) →
      (∀ i, f i ∈ P.boundary ℝ) →
      (∀ idx ∈ A₀, f ⟨0, by omega⟩ ∈ (Γ.guards idx).arc) →
      (∀ idx ∈ A₁, f ⟨a - 1, by omega⟩ ∈ (Γ.guards idx).arc) →
      (∀ idx : Fin M, (∃ i : Fin a, f i ∈ (Γ.guards idx).arc) →
        idx ∈ A₀ ∨ idx ∈ A₁ ∨ idx ∈ B) →
      a ≤ 2 * min A₀.card 1 + 2 * min A₁.card 1 + 2 * B.card := by
    intro f B hre hbdy hA0 hA1 hcover_cls
    let E0 : Finset (Fin a) := if A₀.Nonempty then {⟨0, by omega⟩, ⟨1, by omega⟩} else ∅
    let E1 : Finset (Fin a) :=
      if A₁.Nonempty then {⟨a - 2, by omega⟩, ⟨a - 1, by omega⟩} else ∅
    let EB : Finset (Fin a) := B.biUnion fun idx => Finset.univ.filter fun i : Fin a =>
      f i ∈ (Γ.guards idx).arc
    have huniv_sub : (Finset.univ : Finset (Fin a)) ⊆ E0 ∪ E1 ∪ EB := by
      intro i _
      obtain ⟨idx, hidx⟩ := Γ.covers_boundary (f i) (hbdy i)
      rcases hcover_cls idx ⟨i, hidx⟩ with h0 | h1 | hB
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        dsimp only [E0]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨idx, h0⟩ h, Finset.mem_insert,
          Finset.mem_singleton]
        have hi_lt : i.val < 2 := by
          by_contra hge; push Not at hge
          exact hno_gap (Γ.guards idx) (f ⟨0, by omega⟩) (f i) ⟨0, by omega⟩ i
            (by dsimp only [Fin.val_mk]; omega) (hre _) (hre i) (hA0 idx h0) hidx
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        dsimp only [E1]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨idx, h1⟩ h, Finset.mem_insert,
          Finset.mem_singleton]
        have hi_ge : a - 2 ≤ i.val := by
          by_contra hlt; push Not at hlt
          exact hno_gap (Γ.guards idx) (f i) (f ⟨a - 1, by omega⟩) i ⟨a - 1, by omega⟩
            (by dsimp only [Fin.val_mk]; omega) (hre i) (hre _) hidx (hA1 idx h1)
        rcases (show i.val = a - 2 ∨ i.val = a - 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr
          ⟨idx, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hidx⟩⟩
    have hE0_le : E0.card ≤ 2 * min A₀.card 1 := by
      dsimp only [E0]; split_ifs with hne
      · have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hne
        have : min A₀.card 1 = 1 := min_eq_right hpos
        rw [this]; exact Finset.card_le_two
      · simp
    have hE1_le : E1.card ≤ 2 * min A₁.card 1 := by
      dsimp only [E1]; split_ifs with hne
      · have hpos : 1 ≤ A₁.card := Finset.card_pos.mpr hne
        have : min A₁.card 1 = 1 := min_eq_right hpos
        rw [this]; exact Finset.card_le_two
      · simp
    have hEB_le : EB.card ≤ 2 * B.card := by
      calc EB.card ≤ ∑ idx ∈ B, (Finset.univ.filter fun i : Fin a =>
            f i ∈ (Γ.guards idx).arc).card := Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ B, 2 := Finset.sum_le_sum fun idx _ => hcard_le_two (Γ.guards idx) f hre
        _ = 2 * B.card := by simp [mul_comm]
    have htot := Finset.card_le_card huniv_sub
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have h1 := Finset.card_union_le (E0 ∪ E1) EB
    have h2 := Finset.card_union_le E0 E1
    omega
  have hL_ineq := hchain_bound mL BL hmL_re (fun i => P.boundaryParam_mem_boundary _)
    (fun idx h => (Finset.mem_filter.mp h).2.1) (fun idx h => (Finset.mem_filter.mp h).2.1)
    (fun idx hex => by
      by_cases h0 : idx ∈ A₀
      · exact Or.inl h0
      · by_cases h1 : idx ∈ A₁
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, by simp [h0, h1]⟩)))
  have hU_ineq := hchain_bound mU BU hmU_re (fun i => P.boundaryParam_mem_boundary _)
    (fun idx h => (Finset.mem_filter.mp h).2.2) (fun idx h => (Finset.mem_filter.mp h).2.2)
    (fun idx hex => by
      by_cases h0 : idx ∈ A₀
      · exact Or.inl h0
      · by_cases h1 : idx ∈ A₁
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, by simp [h0, h1]⟩)))
  omega

/-! ### Edge subdivision preserves `optGuardNumber`, yielding `lowerBoundOddPoly k` -/

/-- Periodic piecewise-linear inverse time change mapping `[0, n + 1)` onto `[0, n)` for
subdividing edge `0` at parameter `1 / 2`. -/
private noncomputable def subdivInv (n : ℕ) (u : ℝ) : ℝ :=
  let k : ℤ := ⌊u / ((n + 1 : ℕ) : ℝ)⌋
  let r : ℝ := u - (k : ℝ) * ((n + 1 : ℕ) : ℝ)
  (k : ℝ) * (n : ℝ) + if r < 2 then r / 2 else r - 1

private theorem subdivInv_add_period {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    subdivInv n (u + ((n + 1 : ℕ) : ℝ)) = subdivInv n u + (n : ℝ) := by
  dsimp only [subdivInv]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hdiv :
      (u + ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) = u / ((n + 1 : ℕ) : ℝ) + 1 := by
    field_simp [hpos.ne']
  rw [hdiv, Int.floor_add_one]
  push_cast
  have hr : u + ((n : ℝ) + 1) - (↑⌊u / ((n : ℝ) + 1)⌋ + 1) * ((n : ℝ) + 1) =
      u - ↑⌊u / ((n : ℝ) + 1)⌋ * ((n : ℝ) + 1) := by ring
  rw [hr]; ring

private theorem subdivInv_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (subdivInv n) := by
  intro a b hab
  dsimp only [subdivInv]
  have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set ka : ℤ := ⌊a / ((n + 1 : ℕ) : ℝ)⌋
  set kb : ℤ := ⌊b / ((n + 1 : ℕ) : ℝ)⌋
  have hkle : ka ≤ kb := Int.floor_mono (div_le_div_of_nonneg_right hab.le hpos1.le)
  set ra := a - (ka : ℝ) * ((n + 1 : ℕ) : ℝ)
  set rb := b - (kb : ℝ) * ((n + 1 : ℕ) : ℝ)
  have hra0 : 0 ≤ ra := by
    have := (le_div_iff₀ hpos1).mp (Int.floor_le (a / ((n + 1 : ℕ) : ℝ))); linarith
  have hralt : ra < ((n + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hpos1).mp (Int.lt_floor_add_one (a / ((n + 1 : ℕ) : ℝ))); linarith
  have hrb0 : 0 ≤ rb := by
    have := (le_div_iff₀ hpos1).mp (Int.floor_le (b / ((n + 1 : ℕ) : ℝ))); linarith
  by_cases hkeq : ka = kb
  · rw [hkeq]
    have hrlt : ra < rb := by dsimp only [ra, rb]; rw [hkeq]; linarith
    split_ifs <;> linarith
  · have hk1 : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast (show ka + 1 ≤ kb by omega)
    have hval_a : (if ra < 2 then ra / 2 else ra - 1) < (n : ℝ) := by
      split_ifs
      · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      · push_cast at hralt; linarith
    have hval_b : (0 : ℝ) ≤ (if rb < 2 then rb / 2 else rb - 1) := by split_ifs <;> linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith

private theorem boundaryParam_subdivInv {n : ℕ} [NeZero n] (hn : 2 ≤ n) (poly : Polygon ℂ n)
    (u : ℝ) :
    poly.boundaryParam (subdivInv n u) =
      (poly.insertVertex 0 (poly.edgePath ℝ 0 (1 / 2))).boundaryParam u := by
  set poly' := poly.insertVertex 0 (poly.edgePath ℝ 0 (1 / 2))
  set k : ℤ := ⌊u / ((n + 1 : ℕ) : ℝ)⌋
  set r : ℝ := u - (k : ℝ) * ((n + 1 : ℕ) : ℝ)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hpos).mp (Int.floor_le (u / ((n + 1 : ℕ) : ℝ))); linarith
  have hrlt : r < ((n + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (u / ((n + 1 : ℕ) : ℝ))); linarith
  have hu_eq : u = r + (k : ℝ) * ((n + 1 : ℕ) : ℝ) := by dsimp only [r]; ring
  conv_rhs =>
    rw [hu_eq, show poly'.boundaryParam (r + (k : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      poly'.boundaryParam r from by
        simpa [zsmul_eq_mul] using poly'.periodic_boundaryParam.int_mul k r]
  dsimp only [subdivInv]
  have hper_p : poly.boundaryParam ((k : ℝ) * (n : ℝ) + (if r < 2 then r / 2 else r - 1)) =
      poly.boundaryParam (if r < 2 then r / 2 else r - 1) := by
    rw [add_comm]
    simpa [zsmul_eq_mul] using poly.periodic_boundaryParam.int_mul k _
  rw [hper_p]
  by_cases hr1 : r < 1
  · rw [ite_eq_left_iff.mpr fun h => absurd (by linarith : r < 2) h]
    have h1 : r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h2 : r ∈ Icc (0 : ℝ) 1 := ⟨hr0, hr1.le⟩
    have hp1 := poly.boundaryParam_natCast_add 0 h1
    have hp2 := poly'.boundaryParam_natCast_add 0 h2
    simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hp1 hp2
    rw [hp1, hp2]
    dsimp only [poly']
    have h0 : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
    rw [h0, Polygon.edgePath_insertVertex_castSucc_self]
    rw [Polygon.edgePath, AffineMap.lineMap_lineMap_right]
    congr 1; ring
  · by_cases hr2 : r < 2
    · rw [ite_eq_left_iff.mpr fun h => absurd hr2 h]
      have h1 : r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h2 : r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hp1 := poly.boundaryParam_natCast_add 0 h1
      have hp2 := poly'.boundaryParam_natCast_add ⟨1, by omega⟩ h2
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one, add_sub_cancel] at hp1 hp2
      rw [hp1, hp2]
      dsimp only [poly']
      have hidx : (⟨1, by omega⟩ : Fin (n + 1)) = (0 : Fin n).succ := rfl
      rw [hidx, Polygon.edgePath_insertVertex_succ_self, Polygon.edgePath,
        AffineMap.lineMap_lineMap_left]
      congr 1; ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hr2]
      set j : ℕ := ⌊r - 1⌋₊
      have hj_ge1 : 1 ≤ j := Nat.le_floor (by push_cast; linarith)
      have hj_lt : j < n := by
        by_contra hge; push Not at hge
        have : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
        have := Nat.floor_le (by linarith : 0 ≤ r - 1)
        push_cast at hrlt; linarith
      set s : ℝ := (r - 1) - (j : ℝ)
      have hsI : s ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ r - 1)],
         by linarith [Nat.lt_floor_add_one (r - 1)]⟩
      have hp1 := poly.boundaryParam_natCast_add ⟨j, hj_lt⟩ hsI
      have hp2 := poly'.boundaryParam_natCast_add ⟨j + 1, by omega⟩ hsI
      have hsum1 : ((⟨j, hj_lt⟩ : Fin n) : ℕ) + s = r - 1 := by dsimp only [s]; ring
      have hsum2 : ((⟨j + 1, by omega⟩ : Fin (n + 1)) : ℕ) + s = r := by
        dsimp only [s]; push_cast; ring
      rw [hsum1] at hp1; rw [hsum2] at hp2
      rw [hp1, hp2]
      dsimp only [poly']
      have hne0 : (⟨j, hj_lt⟩ : Fin n) ≠ 0 := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      have hsucc :
          (⟨j + 1, by omega⟩ : Fin (n + 1)) = (0 : Fin n).succ.succAbove ⟨j, hj_lt⟩ := by
        apply Fin.ext
        have hle : (0 : Fin n).succ ≤ (⟨j, hj_lt⟩ : Fin n).castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_zero, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
      rw [hsucc, Polygon.edgePath_insertVertex_succAbove poly 0 _ hne0]

/-- Every polygon with `n ≥ 1` vertices admits a trivial contiguous guarding of size `n`
(one guard per vertex covering its outgoing edge). -/
private theorem exists_trivial_guarding {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    Nonempty (ContiguousGuarding poly n) := by
  refine ⟨{
    guards := fun e => {
      pos := poly e
      startParam := (e.val : ℝ)
      endParam := (e.val : ℝ) + 1
      param_le := by linarith
      span_le := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        linarith
      pos_mem := vertex_mem_polyRegion poly e
      covers := fun t ht => by
        rw [boundaryParam_eq_of_mem_Icc poly e ht]
        have hmem : poly e + (t - (e.val : ℝ)) • (poly (nextVertex e) - poly e) ∈
            poly.edgeSet ℝ e := by
          rw [Polygon.edgeSet_eq_image_edgePath]
          refine ⟨t - (e.val : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
          change (1 - (t - ↑e.val)) • poly e + (t - ↑e.val) • poly (nextVertex e) = _
          simp only [Complex.real_smul]; push_cast; ring
        exact (vertexCoversEdges_iff.mp (vertexCoversEdges_incident poly e)) e
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self e)) _ hmem
    }
    covers_boundary := fun x hx => by
      obtain ⟨e, hxe⟩ := Set.mem_iUnion.mp hx
      rw [Polygon.edgeSet_eq_image_edgePath] at hxe
      obtain ⟨s, hs, rfl⟩ := hxe
      refine ⟨e, ?_⟩
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
      refine ⟨(e.val : ℝ) + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      exact poly.boundaryParam_natCast_add e hs
  }⟩

/-- Subdividing edge `0` at its midpoint does not decrease `optGuardNumber`. -/
theorem optGuardNumber_le_insertVertex_midpoint {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (poly : Polygon ℂ n) :
    optGuardNumber poly ≤
      optGuardNumber (poly.insertVertex 0 (poly.edgePath ℝ 0 (1 / 2))) := by
  set poly' := poly.insertVertex 0 (poly.edgePath ℝ 0 (1 / 2))
  have hbdy_eq : poly'.boundary ℝ = poly.boundary ℝ :=
    Polygon.boundary_insertVertex_edgePath poly 0 (by norm_num)
  have hreg_eq : polyRegion poly' = polyRegion poly := by
    rw [polyRegion_eq, polyRegion_eq, hbdy_eq]
  have hsees_iff : ∀ p q, Sees poly' p q ↔ Sees poly p q := fun p q => by
    rw [sees_iff, sees_iff, hreg_eq]
  have hstrict := subdivInv_strictMono hn
  have hmap : ∀ {M : ℕ}, ContiguousGuarding poly' M → ContiguousGuarding poly M := by
    intro M Γ'
    let mapG : ContiguousGuard poly' → ContiguousGuard poly := fun g' => {
      pos := g'.pos
      startParam := subdivInv n g'.startParam
      endParam := subdivInv n g'.endParam
      param_le := hstrict.monotone g'.param_le
      span_le := by
        have hle : g'.endParam ≤ g'.startParam + ((n + 1 : ℕ) : ℝ) := by linarith [g'.span_le]
        have hm := hstrict.monotone hle
        rw [subdivInv_add_period (by omega)] at hm
        linarith
      pos_mem := hreg_eq ▸ g'.pos_mem
      covers := by
        intro t ht
        let k : ℤ := ⌊t / (n : ℝ)⌋
        let s : ℝ := t - (k : ℝ) * (n : ℝ)
        let u₀ : ℝ := (k : ℝ) * ((n + 1 : ℕ) : ℝ) + if s < 1 then 2 * s else s + 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hs0 : 0 ≤ s := by
          have := (le_div_iff₀ hn_pos).mp (Int.floor_le (t / (n : ℝ))); linarith
        have hslt : s < (n : ℝ) := by
          have := (div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one (t / (n : ℝ))); linarith
        have hr_b : 0 ≤ (if s < 1 then 2 * s else s + 1) ∧
            (if s < 1 then 2 * s else s + 1) < ((n + 1 : ℕ) : ℝ) := by
          split_ifs
          · constructor <;> [linarith; (push_cast; linarith)]
          · constructor <;> [linarith; (push_cast; linarith)]
        have hfloor_u0 : ⌊u₀ / ((n + 1 : ℕ) : ℝ)⌋ = k := by
          have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [Int.floor_eq_iff, le_div_iff₀ hpos1, div_lt_iff₀ hpos1]
          dsimp only [u₀]
          exact ⟨by linarith [hr_b.1], by linarith [hr_b.2]⟩
        have hinv_u0 : subdivInv n u₀ = t := by
          dsimp only [subdivInv]; rw [hfloor_u0]
          have hr_eq :
              u₀ - (k : ℝ) * ((n + 1 : ℕ) : ℝ) = if s < 1 then 2 * s else s + 1 := by
            dsimp only [u₀]; ring
          rw [hr_eq]
          split_ifs <;> linarith
        have hu_mem : u₀ ∈ Icc g'.startParam g'.endParam :=
          ⟨hstrict.le_iff_le.mp (hinv_u0.symm ▸ ht.1),
           hstrict.le_iff_le.mp (hinv_u0.symm ▸ ht.2)⟩
        rw [← hinv_u0, boundaryParam_subdivInv hn poly u₀]
        exact (hsees_iff _ _).mp (g'.covers u₀ hu_mem)
    }
    exact {
      guards := fun idx => mapG (Γ'.guards idx)
      covers_boundary := by
        intro x hx
        obtain ⟨idx, hidx⟩ := Γ'.covers_boundary x (hbdy_eq.symm ▸ hx)
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hidx
        obtain ⟨u, hu, rfl⟩ := hidx
        refine ⟨idx, ?_⟩
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
        refine ⟨subdivInv n u, ⟨hstrict.monotone hu.1, hstrict.monotone hu.2⟩,
          boundaryParam_subdivInv hn poly u⟩
    }
  rw [optGuardNumber_eq, optGuardNumber_eq]
  refine le_csInf ⟨n + 1, exists_trivial_guarding poly'⟩ ?_
  rintro M ⟨Γ'⟩
  exact Nat.sInf_le ⟨hmap Γ'⟩

/-- The `(4 * k + 3)`-gon lower-bound family obtained by subdividing edge `0` of
`lowerBoundEvenPoly k` at its midpoint (`main.tex:222`). -/
noncomputable def lowerBoundOddPoly (k : ℕ) : Polygon ℂ (4 * k + 3) :=
  (lowerBoundEvenPoly k).insertVertex 0 ((lowerBoundEvenPoly k).edgePath ℝ 0 (1 / 2))

theorem lowerBoundOddPoly_isSimple (k : ℕ) (hk : 1 ≤ k) :
    (lowerBoundOddPoly k).IsSimple ℝ :=
  (lowerBoundEvenPoly_isSimple k hk).insertVertex_edgePath 0 (by norm_num)

/-- **Theorem 1 odd lower bound (`main.tex:222`)**: For every `k ≥ 1`, `lowerBoundOddPoly k`
(`n = 4 * k + 3` vertices) satisfies `optGuardNumber (lowerBoundOddPoly k) = 2 * k`. -/
theorem lowerBoundOddPoly_optGuardNumber (k : ℕ) (hk : 1 ≤ k) :
    optGuardNumber (lowerBoundOddPoly k) = 2 * k := by
  have hs := lowerBoundOddPoly_isSimple k hk
  have hup : optGuardNumber (lowerBoundOddPoly k) ≤ 2 * k := by
    have h := (contiguous_guard_upper_bound hs (by omega)).2
    have hdiv : (4 * k + 3 - 2) / 2 = 2 * k := by omega
    rwa [hdiv] at h
  have hlo : 2 * k ≤ optGuardNumber (lowerBoundOddPoly k) := by
    rw [← lowerBoundEvenPoly_optGuardNumber k hk]
    exact optGuardNumber_le_insertVertex_midpoint (by omega) (lowerBoundEvenPoly k)
  exact le_antisymm hup hlo

/-! ### Trivial lower bound (`optGuardNumber ≥ 1`) and `n = 4, 5` witnesses -/

/-- Every polygon with `n ≥ 1` vertices requires at least `1` contiguous boundary guard. -/
theorem one_le_optGuardNumber {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    1 ≤ optGuardNumber poly := by
  rw [optGuardNumber_eq]
  refine le_csInf ⟨n, exists_trivial_guarding poly⟩ ?_
  rintro m ⟨Γ⟩
  by_contra hlt; push Not at hlt
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨i, _⟩ := Γ.covers_boundary (poly 0)
    (Set.mem_iUnion.mpr ⟨0, poly.apply_mem_edgeSet_self ℝ 0⟩)
  exact Fin.elim0 i

/-- Explicit simple `4`-gon (the unit square). -/
def lowerBoundFourPoly : Polygon ℂ 4 where
  vertices
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩ => ⟨1, 1⟩
  | ⟨3, _⟩ => ⟨0, 1⟩

theorem lowerBoundFourPoly_isSimple : lowerBoundFourPoly.IsSimple ℝ := by
  have hrot : ∀ i : Fin 4,
      finRotate 4 i = ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
    fun i => by fin_cases i <;> decide
  have hedge : ∀ (i : Fin 4) {x : ℂ}, x ∈ lowerBoundFourPoly.edgeSet ℝ i →
      match i with
      | ⟨0, _⟩ => x.re ∈ Icc 0 1 ∧ x.im = 0
      | ⟨1, _⟩ => x.re = 1 ∧ x.im ∈ Icc 0 1
      | ⟨2, _⟩ => x.re ∈ Icc 0 1 ∧ x.im = 1
      | ⟨3, _⟩ => x.re = 0 ∧ x.im ∈ Icc 0 1 := by
    intro i x hx
    rw [Polygon.edgeSet_eq_image_edgePath] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hl : lowerBoundFourPoly.edgePath ℝ i s =
        (1 - s) • lowerBoundFourPoly i + s • lowerBoundFourPoly (finRotate 4 i) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl, hrot i]
    fin_cases i <;>
      simp only [lowerBoundFourPoly, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
    · exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
    · exact ⟨by ring, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    · exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩
    · exact ⟨by ring, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  refine ⟨fun i => ?_, fun i j x hne hx₁ hx₂ => ?_⟩
  · rw [hrot i]; fin_cases i <;> intro h
    · have := congrArg Complex.re h; norm_num [lowerBoundFourPoly] at this
    · have := congrArg Complex.im h; norm_num [lowerBoundFourPoly] at this
    · have := congrArg Complex.re h; norm_num [lowerBoundFourPoly] at this
    · have := congrArg Complex.im h; norm_num [lowerBoundFourPoly] at this
  · have h1 := hedge i hx₁; have h2 := hedge j hx₂
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · left; exact ⟨by decide, Complex.ext h2.1 h1.2⟩
    · exfalso; linarith [h1.2, h2.2]
    · right; exact ⟨by decide, Complex.ext h2.1 h1.2⟩
    · right; exact ⟨by decide, Complex.ext h1.1 h2.2⟩
    · exact False.elim (hne rfl)
    · left; exact ⟨by decide, Complex.ext h1.1 h2.2⟩
    · exfalso; linarith [h1.1, h2.1]
    · exfalso; linarith [h1.2, h2.2]
    · right; exact ⟨by decide, Complex.ext h2.1 h1.2⟩
    · exact False.elim (hne rfl)
    · left; exact ⟨by decide, Complex.ext h2.1 h1.2⟩
    · left; exact ⟨by decide, Complex.ext h1.1 h2.2⟩
    · exfalso; linarith [h1.1, h2.1]
    · right; exact ⟨by decide, Complex.ext h1.1 h2.2⟩
    · exact False.elim (hne rfl)

/-- Explicit simple `5`-gon obtained by subdividing edge `0` of `lowerBoundFourPoly`. -/
noncomputable def lowerBoundFivePoly : Polygon ℂ 5 :=
  lowerBoundFourPoly.insertVertex 0 (lowerBoundFourPoly.edgePath ℝ 0 (1 / 2))

theorem lowerBoundFivePoly_isSimple : lowerBoundFivePoly.IsSimple ℝ :=
  lowerBoundFourPoly_isSimple.insertVertex_edgePath 0 (by norm_num)

theorem lowerBoundFourPoly_optGuardNumber : optGuardNumber lowerBoundFourPoly = 1 :=
  le_antisymm (contiguous_guard_upper_bound lowerBoundFourPoly_isSimple (by omega)).2
    (one_le_optGuardNumber lowerBoundFourPoly)

theorem lowerBoundFivePoly_optGuardNumber : optGuardNumber lowerBoundFivePoly = 1 :=
  le_antisymm (contiguous_guard_upper_bound lowerBoundFivePoly_isSimple (by omega)).2
    (one_le_optGuardNumber lowerBoundFivePoly)

/-- **Theorem 1 (`main.tex:192-196`, combined upper bound and tight lower bounds)**:
1. Every simple `n`-gon (`n ≥ 4`) can be guarded by at most `⌊(n - 2) / 2⌋` vertex guards.
2. The bound `⌊(n - 2) / 2⌋` is attained for `n = 4`, `n = 5`, every even `n = 4 * k + 2`
   (`k ≥ 1`), and every odd `n = 4 * k + 3` (`k ≥ 1`). -/
theorem contiguous_guard_tight_bounds :
    (∀ (n : ℕ) [NeZero n] (poly : Polygon ℂ n), poly.IsSimple ℝ → 4 ≤ n →
      optGuardNumber poly ≤ (n - 2) / 2) ∧
    (∃ poly : Polygon ℂ 4, poly.IsSimple ℝ ∧ optGuardNumber poly = (4 - 2) / 2) ∧
    (∃ poly : Polygon ℂ 5, poly.IsSimple ℝ ∧ optGuardNumber poly = (5 - 2) / 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ poly : Polygon ℂ (4 * k + 2),
      poly.IsSimple ℝ ∧ optGuardNumber poly = (4 * k + 2 - 2) / 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ poly : Polygon ℂ (4 * k + 3),
      poly.IsSimple ℝ ∧ optGuardNumber poly = (4 * k + 3 - 2) / 2) :=
  ⟨fun _ _ _ hs hn => (contiguous_guard_upper_bound hs hn).2,
   ⟨lowerBoundFourPoly, lowerBoundFourPoly_isSimple, lowerBoundFourPoly_optGuardNumber⟩,
   ⟨lowerBoundFivePoly, lowerBoundFivePoly_isSimple, lowerBoundFivePoly_optGuardNumber⟩,
   fun k hk => ⟨lowerBoundEvenPoly k, lowerBoundEvenPoly_isSimple k hk,
     by rw [lowerBoundEvenPoly_optGuardNumber k hk]; omega⟩,
   fun k hk => ⟨lowerBoundOddPoly k, lowerBoundOddPoly_isSimple k hk,
     by rw [lowerBoundOddPoly_optGuardNumber k hk]; omega⟩⟩

end Papers.arxiv_2412_15053
