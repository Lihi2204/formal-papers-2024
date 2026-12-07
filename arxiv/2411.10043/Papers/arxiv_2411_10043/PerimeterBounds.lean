module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Polygonal Arc-Length, Crossing Bounds, and Exact Grid Polygons (`arXiv:2411.10043`)

This module supplies the piecewise-linear arc-length calculus, elementary 1D intermediate-value
crossing helpers, exact integer-grid polygon simplicity / general-position / non-cocircularity
verifiers, and the exact Jordan interior and convex-hull characterization of strictly convex CCW
planar polygons used across our unconditional refutations of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`).

## Main definitions

- `polyCumLen`, `polyArcLen`: exact cumulative and interval piecewise-linear Euclidean arc length
  along `Polygon.boundaryParam`.
- `intPt`, `intPolygon`, `cross2DZ`, `incircleDetZ`: exact rational-grid coordinates and integer
  orientation / incircle determinants.
- `intGeneralPositionB`, `intNoFourCocircularB`, `intSegsDisjointB`, `intPolygonSimpleB`,
  `intPolygonConvexCCWB`: kernel-decidable integer verifiers for general position,
  non-cocircularity, polygon simplicity, and strict CCW convexity.

## Main results

- `abs_polygonPerimeter_sub_le`: `ε`-vertex perturbations shift `n`-gon perimeter by at most
  `2 * n * ε`.
- `dist_boundaryParam_le_polyArcLen`, `polyArcLen_add`, `polyArcLen_period`,
  `sum_dist_le_polygonPerimeter`: chord-vs-arc inequality and cyclic chain lower bound on
  `polygonPerimeter`.
- `exists_first_crossing`, `exists_last_crossing`, `exists_crossing_between`: 1D intermediate-value
  first/last crossing helpers along continuous paths.
- `generalPosition_of_intGeneralPositionB`, `noFourCocircular_of_intNoFourCocircularB`,
  `isSimple_of_intPolygonSimpleB`, `ccw_of_intPolygonConvexCCWB`: soundness theorems lifting
  integer-grid checks to `GeneralPosition`, `NoFourCocircular`, `Polygon.IsSimple ℝ`, and strict
  CCW convexity.
- `convexPolygon_relInterior_and_region`: exact half-plane characterization of `polygonRelInterior`,
  `polygonRegion`, and equality `polygonRegion P = convexHull ℝ (polygonVertices P.toPolygon)` for
  every strictly CCW convex simple polygon.
-/

public section

namespace Papers.arxiv_2411_10043

open Set
open scoped Topology

/-- Vertex perturbations of size at most `ε` change the perimeter of an `n`-gon by at most
`2 * n * ε`. -/
theorem abs_polygonPerimeter_sub_le {n : ℕ} {p q : Polygon ℂ n} {ε : ℝ}
    (h : ∀ i : Fin n, dist (q i) (p i) ≤ ε) :
    |polygonPerimeter q - polygonPerimeter p| ≤ 2 * (n : ℝ) * ε := by
  rw [polygonPerimeter_eq, polygonPerimeter_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin n, (dist (q i) (q (finRotate n i)) - dist (p i) (p (finRotate n i)))|
      ≤ ∑ i : Fin n, |dist (q i) (q (finRotate n i)) - dist (p i) (p (finRotate n i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 * ε) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : dist (q i) (q (finRotate n i)) ≤
            dist (q i) (p i) + dist (p i) (p (finRotate n i)) +
            dist (p (finRotate n i)) (q (finRotate n i)) := by
          calc
            dist (q i) (q (finRotate n i))
              ≤ dist (q i) (p (finRotate n i)) + dist (p (finRotate n i)) (q (finRotate n i)) :=
                dist_triangle _ _ _
            _ ≤ dist (q i) (p i) + dist (p i) (p (finRotate n i)) +
                dist (p (finRotate n i)) (q (finRotate n i)) := by
                linarith [dist_triangle (q i) (p i) (p (finRotate n i))]
        have h2 : dist (p i) (p (finRotate n i)) ≤
            dist (p i) (q i) + dist (q i) (q (finRotate n i)) +
            dist (q (finRotate n i)) (p (finRotate n i)) := by
          calc
            dist (p i) (p (finRotate n i))
              ≤ dist (p i) (q (finRotate n i)) + dist (q (finRotate n i)) (p (finRotate n i)) :=
                dist_triangle _ _ _
            _ ≤ dist (p i) (q i) + dist (q i) (q (finRotate n i)) +
                dist (q (finRotate n i)) (p (finRotate n i)) := by
                linarith [dist_triangle (p i) (q i) (q (finRotate n i))]
        rw [dist_comm (p (finRotate n i)) (q (finRotate n i))] at h1
        rw [dist_comm (p i) (q i)] at h2
        rw [abs_le]
        constructor <;> linarith [h i, h (finRotate n i)]
    _ = 2 * (n : ℝ) * ε := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Cumulative piecewise-linear arc length of `poly.boundaryParam` from parameter `0` to `t ≥ 0`,
defined by summing completed edges plus the fractional current edge. -/
noncomputable def polyCumLen {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range ⌊t⌋₊,
      dist (poly (Polygon.edgeIndexAt n (k : ℝ)))
        (poly (finRotate n (Polygon.edgeIndexAt n (k : ℝ))))) +
    Int.fract t *
      dist (poly (Polygon.edgeIndexAt n t)) (poly (finRotate n (Polygon.edgeIndexAt n t)))

/-- Piecewise-linear arc length of `poly.boundaryParam` over `[a, b]`. -/
noncomputable def polyArcLen {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) : ℝ :=
  polyCumLen poly b - polyCumLen poly a

/-- Exact edge-length helper for an integer step `k`. -/
private noncomputable def edgeLenAt {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (k : ℕ) : ℝ :=
  dist (poly (Polygon.edgeIndexAt n (k : ℝ)))
    (poly (finRotate n (Polygon.edgeIndexAt n (k : ℝ))))

private theorem edgeIndexAt_nat_eq {n : ℕ} [NeZero n] (k : ℕ) :
    Polygon.edgeIndexAt n (k : ℝ) = (ZMod.finEquiv n).symm (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkn : k < n
    · have := Polygon.edgeIndexAt_natCast (n := n) ⟨k, hkn⟩
      simp only [this]
      apply (ZMod.finEquiv n).injective
      rw [RingEquiv.apply_symm_apply]
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        apply ZMod.val_injective
        simp only [ZMod.finEquiv, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkn]
        rfl
    · have hge : n ≤ k := Nat.le_of_not_lt hkn
      have hpos : 0 < n := Nat.pos_of_neZero n
      have hlt : k - n < k := Nat.sub_lt (lt_of_lt_of_le hpos hge) hpos
      have hcast : (k : ℝ) = ((k - n : ℕ) : ℝ) + (n : ℝ) := by
        rw [Nat.cast_sub hge]; ring
      rw [hcast, Polygon.periodic_edgeIndexAt _, ih (k - n) hlt]
      apply (ZMod.finEquiv n).injective
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      have hsub : ((k - n : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) := Int.ofNat_sub hge
      rw [hsub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero]

private theorem edgeIndexAt_eq_of_floor {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    Polygon.edgeIndexAt n t = Polygon.edgeIndexAt n (⌊t⌋₊ : ℝ) := by
  have hfl : (⌊t⌋₊ : ℝ) = (⌊t⌋ : ℝ) := by rw [← Int.natCast_floor_eq_floor ht]; rfl
  have hfract : t = (⌊t⌋₊ : ℝ) + Int.fract t := by
    rw [hfl, Int.fract]; ring
  set k := ⌊t⌋₊
  have hk_mod : (k : ℝ) = ((k % n : ℕ) : ℝ) + ((k / n : ℕ) : ℝ) * (n : ℝ) := by
    have hdiv := Nat.div_add_mod k n
    have hcast : (k : ℝ) = ((n * (k / n) + k % n : ℕ) : ℝ) := by rw [hdiv]
    push_cast at hcast
    linarith
  have hper (m : ℕ) (x : ℝ) : Polygon.edgeIndexAt n (x + (m : ℝ) * (n : ℝ)) =
      Polygon.edgeIndexAt n x := by
    induction m with
    | zero => simp
    | succ m ih =>
      have : x + ((m + 1 : ℕ) : ℝ) * (n : ℝ) = (x + (m : ℝ) * (n : ℝ)) + (n : ℝ) := by
        push_cast; ring
      rw [this, Polygon.periodic_edgeIndexAt, ih]
  have hrem : k % n < n := Nat.mod_lt k (Nat.pos_of_neZero n)
  rw [hfract, hk_mod]
  have h1 : ((k % n : ℕ) : ℝ) + ((k / n : ℕ) : ℝ) * (n : ℝ) + Int.fract t =
      (((k % n : ℕ) : ℝ) + Int.fract t) + ((k / n : ℕ) : ℝ) * (n : ℝ) := by ring
  rw [h1, hper, hper]
  have hfr : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rw [Polygon.edgeIndexAt_natCast_add ⟨k % n, hrem⟩ hfr,
    Polygon.edgeIndexAt_natCast ⟨k % n, hrem⟩]

private theorem polyCumLen_on_unit {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    polyCumLen poly t =
      (∑ j ∈ Finset.range k, edgeLenAt poly j) + (t - (k : ℝ)) * edgeLenAt poly k := by
  by_cases htop : t = (k : ℝ) + 1
  · subst htop
    have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    unfold polyCumLen edgeLenAt
    rw [hcast, Nat.floor_natCast, Int.fract_natCast, Finset.sum_range_succ]
    simp
  · have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 htop
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
    have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, hlt⟩
    have hifl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using hlt⟩
    have hfr : Int.fract t = t - (k : ℝ) := by rw [Int.fract, hifl]; simp
    have hidx : Polygon.edgeIndexAt n t = Polygon.edgeIndexAt n (k : ℝ) := by
      rw [edgeIndexAt_eq_of_floor ht0, hfl]
    unfold polyCumLen edgeLenAt
    rw [hfl, hfr, hidx]

private theorem dist_boundaryParam_eq_polyArcLen_of_unit {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (k : ℕ) {a b : ℝ} (ha : a ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hb : b ∈ Icc (k : ℝ) ((k : ℝ) + 1))
    (hab : a ≤ b) :
    dist (poly.boundaryParam a) (poly.boundaryParam b) = polyArcLen poly a b := by
  unfold polyArcLen
  rw [polyCumLen_on_unit poly k ha, polyCumLen_on_unit poly k hb]
  have ha' : a ∈ Icc ((k : ℤ) : ℝ) ((k : ℤ) + 1) := by simpa using ha
  have hb' : b ∈ Icc ((k : ℤ) : ℝ) ((k : ℤ) + 1) := by simpa using hb
  rw [poly.boundaryParam_eq_edgePath (k : ℤ) ha', poly.boundaryParam_eq_edgePath (k : ℤ) hb']
  set i := (ZMod.finEquiv n).symm (k : ℤ)
  have hi : Polygon.edgeIndexAt n (k : ℝ) = i := edgeIndexAt_nat_eq k
  unfold edgeLenAt
  rw [hi]
  simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, dist_eq_norm, Int.cast_natCast]
  have hsub : ((1 - (a - (k : ℝ))) • poly i + (a - (k : ℝ)) • poly (finRotate n i)) -
      ((1 - (b - (k : ℝ))) • poly i + (b - (k : ℝ)) • poly (finRotate n i)) =
      (b - a) • (poly i - poly (finRotate n i)) := by
    module
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  ring

/-- `polyArcLen` is additive over intermediate parameters. -/
theorem polyArcLen_add {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b c : ℝ) :
    polyArcLen poly a b + polyArcLen poly b c = polyArcLen poly a c := by
  unfold polyArcLen
  ring

/-- Euclidean distance between two points on a polygon boundary is at most their piecewise-linear
arc length along `poly.boundaryParam` (for `0 ≤ a ≤ b`). -/
theorem dist_boundaryParam_le_polyArcLen {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) :
    dist (poly.boundaryParam a) (poly.boundaryParam b) ≤ polyArcLen poly a b := by
  have haux : ∀ m : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → ⌊b⌋₊ - ⌊a⌋₊ ≤ m →
      dist (poly.boundaryParam a) (poly.boundaryParam b) ≤ polyArcLen poly a b := by
    intro m
    induction m with
    | zero =>
      intro a b ha0 hab hm
      have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
      have hfl_eq : ⌊a⌋₊ = ⌊b⌋₊ := by omega
      set k := ⌊a⌋₊
      have ha_mem : a ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨Nat.floor_le ha0, le_of_lt (Nat.lt_floor_add_one a)⟩
      have hb_mem : b ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
        rw [hfl_eq]
        exact ⟨Nat.floor_le (le_trans ha0 hab), le_of_lt (Nat.lt_floor_add_one b)⟩
      exact le_of_eq (dist_boundaryParam_eq_polyArcLen_of_unit poly k ha_mem hb_mem hab)
    | succ m ih =>
      intro a b ha0 hab hm
      by_cases hfl : ⌊a⌋₊ = ⌊b⌋₊
      · exact ih a b ha0 hab (by omega)
      · have hfl_lt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne (Nat.floor_mono hab) hfl
        set mid : ℝ := ((⌊a⌋₊ + 1 : ℕ) : ℝ)
        have ha_le_mid : a ≤ mid := by
          dsimp [mid]; push_cast; exact le_of_lt (Nat.lt_floor_add_one a)
        have hmid_le_b : mid ≤ b := by
          have h1 : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ := hfl_lt
          have h2 : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := Nat.cast_le.mpr h1
          exact le_trans h2 (Nat.floor_le (le_trans ha0 hab))
        have h1 : dist (poly.boundaryParam a) (poly.boundaryParam mid) ≤ polyArcLen poly a mid := by
          have ha_mem : a ∈ Icc ((⌊a⌋₊ : ℝ)) ((⌊a⌋₊ : ℝ) + 1) :=
            ⟨Nat.floor_le ha0, le_of_lt (Nat.lt_floor_add_one a)⟩
          have hmid_mem : mid ∈ Icc ((⌊a⌋₊ : ℝ)) ((⌊a⌋₊ : ℝ) + 1) := by
            dsimp [mid]; push_cast; exact ⟨by linarith, le_rfl⟩
          exact le_of_eq (dist_boundaryParam_eq_polyArcLen_of_unit poly ⌊a⌋₊ ha_mem hmid_mem
            ha_le_mid)
        have h2 : dist (poly.boundaryParam mid) (poly.boundaryParam b) ≤ polyArcLen poly mid b := by
          have hfl_mid : ⌊mid⌋₊ = ⌊a⌋₊ + 1 := Nat.floor_natCast _
          exact ih mid b (Nat.cast_nonneg _) hmid_le_b (by omega)
        calc
          dist (poly.boundaryParam a) (poly.boundaryParam b)
            ≤ dist (poly.boundaryParam a) (poly.boundaryParam mid) +
              dist (poly.boundaryParam mid) (poly.boundaryParam b) := dist_triangle _ _ _
          _ ≤ polyArcLen poly a mid + polyArcLen poly mid b := add_le_add h1 h2
          _ = polyArcLen poly a b := polyArcLen_add poly a mid b
  exact haux (⌊b⌋₊ - ⌊a⌋₊) a b ha0 hab le_rfl

/-- `polyArcLen` is nonnegative for `0 ≤ a ≤ b`. -/
theorem polyArcLen_nonneg {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) : 0 ≤ polyArcLen poly a b :=
  le_trans dist_nonneg (dist_boundaryParam_le_polyArcLen poly ha0 hab)

/-- Over one full period `[t, t + n]` (for `0 ≤ t`), `polyArcLen` equals `polygonPerimeter`. -/
theorem polyArcLen_period {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {t : ℝ} (ht : 0 ≤ t) :
    polyArcLen poly t (t + (n : ℝ)) = polygonPerimeter poly := by
  have hfl : ⌊t + (n : ℝ)⌋₊ = ⌊t⌋₊ + n := by
    rw [Nat.floor_add_natCast ht]
  have hfr : Int.fract (t + (n : ℝ)) = Int.fract t := by
    have : t + (n : ℝ) = t + ((n : ℤ) : ℝ) := by simp
    rw [this, Int.fract_add_intCast]
  have hidx : Polygon.edgeIndexAt n (t + (n : ℝ)) = Polygon.edgeIndexAt n t :=
    Polygon.periodic_edgeIndexAt t
  unfold polyArcLen polyCumLen
  rw [hfl, hfr, hidx]
  have hsum : ∑ k ∈ Finset.range (⌊t⌋₊ + n),
      dist (poly (Polygon.edgeIndexAt n (k : ℝ)))
        (poly (finRotate n (Polygon.edgeIndexAt n (k : ℝ)))) =
      (∑ k ∈ Finset.range ⌊t⌋₊,
        dist (poly (Polygon.edgeIndexAt n (k : ℝ)))
          (poly (finRotate n (Polygon.edgeIndexAt n (k : ℝ))))) +
      ∑ j ∈ Finset.range n,
        dist (poly (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))
          (poly (finRotate n (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))) :=
    Finset.sum_range_add _ ⌊t⌋₊ n
  rw [hsum]
  have hperim : ∑ j ∈ Finset.range n,
      dist (poly (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))
        (poly (finRotate n (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))) =
      polygonPerimeter poly := by
    rw [polygonPerimeter_eq, ← Fin.sum_univ_eq_sum_range (fun j ↦
      dist (poly (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))
        (poly (finRotate n (Polygon.edgeIndexAt n ((⌊t⌋₊ + j : ℕ) : ℝ)))))]
    let e : Fin n ≃ Fin n :=
      (ZMod.finEquiv n).toEquiv.trans
        ((Equiv.addLeft (⌊t⌋₊ : ZMod n)).trans (ZMod.finEquiv n).toEquiv.symm)
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    have he : Polygon.edgeIndexAt n ((⌊t⌋₊ + (j : ℕ) : ℕ) : ℝ) = e j := by
      rw [edgeIndexAt_nat_eq]
      dsimp [e]
      congr 1
      have hj : (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
        cases n with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m =>
          apply ZMod.val_injective
          simp only [ZMod.finEquiv, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
          rfl
      rw [hj]
      push_cast
      rfl
    rw [he]
  linarith

/-- For any cyclic list of parameters `t₀ ≤ t₁ ≤ ... ≤ t_k ≤ t₀ + n` with `0 ≤ t₀`, the closed
polygonal chain connecting `poly.boundaryParam (t i)` has total length at most
`polygonPerimeter poly`. -/
theorem sum_dist_le_polygonPerimeter {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {k : ℕ} [NeZero k]
    {t : Fin k → ℝ} (ht0 : 0 ≤ t ⟨0, Nat.pos_of_neZero k⟩)
    (hmono : ∀ i : Fin k, (hi : (i : ℕ) + 1 < k) → t i ≤ t ⟨(i : ℕ) + 1, hi⟩)
    (hwrap : t ⟨k - 1, Nat.sub_lt (Nat.pos_of_neZero k) Nat.one_pos⟩ ≤
      t ⟨0, Nat.pos_of_neZero k⟩ + (n : ℝ)) :
    (∑ i : Fin k, dist (poly.boundaryParam (t i)) (poly.boundaryParam (t (finRotate k i)))) ≤
      polygonPerimeter poly := by
  have hkpos : 0 < k := Nat.pos_of_neZero k
  have ht_nonneg : ∀ i : Fin k, 0 ≤ t i := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact ht0
    | succ m ih =>
      exact le_trans (ih (Nat.lt_of_succ_lt hm)) (hmono ⟨m, Nat.lt_of_succ_lt hm⟩ hm)
  let s : ℕ → ℝ := fun m ↦ if h : m < k then t ⟨m, h⟩ else t ⟨0, hkpos⟩ + (n : ℝ)
  have hs_le : ∀ m < k, s m ≤ s (m + 1) := by
    intro m hm
    by_cases hm1 : m + 1 < k
    · simp only [s, hm, hm1, ↓reduceDIte]
      exact hmono ⟨m, hm⟩ hm1
    · have hmk : m = k - 1 := by omega
      simp only [s, hm, hm1, ↓reduceDIte]
      have hteq : t ⟨m, hm⟩ = t ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩ := by
        congr 1; exact Fin.ext hmk
      rw [hteq]
      exact hwrap
  have hs_nonneg : ∀ m ≤ k, 0 ≤ s m := by
    intro m hm
    by_cases hlt : m < k
    · simp only [s, hlt, ↓reduceDIte]
      exact ht_nonneg ⟨m, hlt⟩
    · simp only [s, hlt, ↓reduceDIte]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have htele : ∀ m ≤ k,
      (∑ j ∈ Finset.range m, dist (poly.boundaryParam (s j)) (poly.boundaryParam (s (j + 1)))) ≤
      polyArcLen poly (s 0) (s m) := by
    intro m hm
    induction m with
    | zero => simp [polyArcLen]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := dist_boundaryParam_le_polyArcLen poly (hs_nonneg m (Nat.le_of_succ_le hm))
        (hs_le m hm)
      linarith [polyArcLen_add poly (s 0) (s m) (s (m + 1))]
  have hfull := htele k le_rfl
  have hs0 : s 0 = t ⟨0, hkpos⟩ := by simp [s, hkpos]
  have hsk : s k = t ⟨0, hkpos⟩ + (n : ℝ) := by simp [s]
  rw [hs0, hsk, polyArcLen_period poly ht0] at hfull
  refine le_trans (le_of_eq ?_) hfull
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_lt : (i : ℕ) < k := i.isLt
  have hsi : s i = t i := by simp [s, hi_lt]
  by_cases hi1 : (i : ℕ) + 1 < k
  · have hrot : finRotate k i = ⟨(i : ℕ) + 1, hi1⟩ := by
      cases k with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ k' =>
        rw [Fin.ext_iff, finRotate_apply]
        have hlt' : (i : ℕ) < k' := by omega
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < k' + 1)]
    rw [hsi, hrot, show s ((i : ℕ) + 1) = t ⟨(i : ℕ) + 1, hi1⟩ by simp [s, hi1]]
  · have hlast : (i : ℕ) + 1 = k := by omega
    have hrot : finRotate k i = ⟨0, hkpos⟩ := by
      cases k with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ k' =>
        rw [Fin.ext_iff, finRotate_apply]
        have hval : (i : ℕ) = k' := by omega
        rw [Fin.val_add]
        simp [hval]
    have hsk' : s ((i : ℕ) + 1) = t ⟨0, hkpos⟩ + (n : ℝ) := by
      rw [hlast]; exact hsk
    rw [hsi, hrot, hsk', poly.periodic_boundaryParam]

/-! ### Elementary 1D crossing helpers along `Polygon.boundaryParam` -/

/-- If `f : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`) with `f a ≤ c ≤ f b`, there exists a
**first** crossing `t ∈ [a, b]` where `f t = c` and `f u < c` for all `u ∈ [a, t)`. -/
theorem exists_first_crossing {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ u ∈ Icc a t, f u ≤ c := by
  set S : Set ℝ := {t ∈ Icc a b | c ≤ f t}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Icc a b) := isClosed_Icc
    have h2 : IsClosed {t ∈ Icc a b | f t ∈ Ici c} :=
      hf.preimage_isClosed_of_isClosed h1 isClosed_Ici
    simpa [S] using h2
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
  have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨t, htS, htmin⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have hft_eq : f t = c := by
    by_cases hta : t = a
    · exact le_antisymm (hta ▸ ha) htS.2
    · apply le_antisymm _ htS.2
      by_contra hgt
      push Not at hgt
      have hat : a < t := lt_of_le_of_ne htS.1.1 (Ne.symm hta)
      have hcont_at : ContinuousWithinAt f (Icc a b) t := hf t htS.1
      have hnhds : {x | c < f x} ∈ 𝓝[Icc a b] t :=
        hcont_at (isOpen_Ioi.mem_nhds hgt)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδpos, hball⟩ := hnhds
      set u : ℝ := max a (t - δ / 2)
      have hu_lt : u < t := max_lt hat (by linarith)
      have hu_mem : u ∈ Icc a b := ⟨le_max_left _ _, le_trans (le_of_lt hu_lt) htS.1.2⟩
      have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
        have : t - δ / 2 ≤ u := le_max_right _ _
        linarith
      have hfu : c < f u := hball ⟨hu_ball, hu_mem⟩
      have huS : u ∈ S := ⟨hu_mem, le_of_lt hfu⟩
      exact not_le_of_gt hu_lt (htmin huS)
  refine ⟨t, htS.1, hft_eq, fun u hu ↦ ?_⟩
  by_cases hut : u = t
  · rw [hut, hft_eq]
  · have hult : u < t := lt_of_le_of_ne hu.2 hut
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt hult (htmin ⟨⟨hu.1, le_trans hu.2 htS.1.2⟩, le_of_lt hgt⟩)

/-- Symmetric **last** crossing: if `f : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`) with
`f a ≤ c ≤ f b`, there exists `t ∈ [a, b]` where `f t = c` and `c ≤ f u` for all `u ∈ [t, b]`. -/
theorem exists_last_crossing {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ u ∈ Icc t b, c ≤ f u := by
  let g : ℝ → ℝ := fun x ↦ -f (a + b - x)
  have hg : ContinuousOn g (Icc a b) := by
    have hmap : MapsTo (fun x : ℝ ↦ a + b - x) (Icc a b) (Icc a b) := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact (hf.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
  obtain ⟨s, hs, hgs, hle⟩ :=
    exists_first_crossing (c := -c) hab hg
      (by dsimp [g]; rw [add_sub_cancel_left]; linarith)
      (by dsimp [g]; rw [add_sub_cancel_right]; linarith)
  refine ⟨a + b - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, fun u hu ↦ ?_⟩
  · have : -f (a + b - s) = -c := hgs
    linarith
  · have hmem : a + b - u ∈ Icc a s := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hgu := hle (a + b - u) hmem
    simp only [g, sub_sub_cancel] at hgu
    linarith

/-- Any crossing of a threshold `c` by a continuous function `f : ℝ → ℝ` on `[a, b]` (whether
increasing or decreasing). -/
theorem exists_crossing_between {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hc : (f a ≤ c ∧ c ≤ f b) ∨ (f b ≤ c ∧ c ≤ f a)) :
    ∃ t ∈ Icc a b, f t = c := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc hab hf ⟨h1, h2⟩
  · exact intermediate_value_Icc' hab hf ⟨h1, h2⟩

/-! ### Exact integer-grid polygon and general-position verifiers -/

/-- Complex point represented by integer coordinates scaled by `1 / D`. -/
noncomputable def intPt (D : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) / (D : ℝ), (p.2 : ℝ) / (D : ℝ)⟩

/-- Real coordinate of `intPt`. -/
@[simp]
theorem intPt_re (D : ℕ) (p : ℤ × ℤ) : (intPt D p).re = (p.1 : ℝ) / (D : ℝ) := by
  rfl

/-- Imaginary coordinate of `intPt`. -/
@[simp]
theorem intPt_im (D : ℕ) (p : ℤ × ℤ) : (intPt D p).im = (p.2 : ℝ) / (D : ℝ) := by
  rfl

/-- Planar `n`-gon built from integer-grid vertices scaled by `1 / D`. -/
noncomputable def intPolygon (D : ℕ) {n : ℕ} (v : Fin n → ℤ × ℤ) : Polygon ℂ n :=
  ⟨fun i ↦ intPt D (v i)⟩

/-- Vertex lookup for `intPolygon`. -/
@[simp]
theorem intPolygon_apply (D : ℕ) {n : ℕ} (v : Fin n → ℤ × ℤ) (i : Fin n) :
    (intPolygon D v) i = intPt D (v i) := by
  rfl

/-- Exact integer 2D cross product `(b - a) × (c - a)` for kernel-decidable orientation tests. -/
@[expose]
def cross2DZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Scaling identity relating `cross2D` on `intPt D` to `cross2DZ`. -/
theorem cross2D_intPt {D : ℕ} (hD : (0 : ℝ) < D) (a b c : ℤ × ℤ) :
    cross2D (intPt D a) (intPt D b) (intPt D c) = (cross2DZ a b c : ℝ) / (D : ℝ) ^ 2 := by
  rw [cross2D_eq]
  simp only [intPt_re, intPt_im, cross2DZ]
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD
  push_cast
  field_simp [hDne]

/-- Exact integer 3×3 incircle determinant: vanishes whenever `a, b, c, d` are cocircular. -/
@[expose]
def incircleDetZ (a b c d : ℤ × ℤ) : ℤ :=
  let ax := a.1 - d.1
  let ay := a.2 - d.2
  let asq := (a.1 * a.1 + a.2 * a.2) - (d.1 * d.1 + d.2 * d.2)
  let bx := b.1 - d.1
  let by_ := b.2 - d.2
  let bsq := (b.1 * b.1 + b.2 * b.2) - (d.1 * d.1 + d.2 * d.2)
  let cx := c.1 - d.1
  let cy := c.2 - d.2
  let csq := (c.1 * c.1 + c.2 * c.2) - (d.1 * d.1 + d.2 * d.2)
  ax * (by_ * csq - bsq * cy) - ay * (bx * csq - bsq * cx) + asq * (bx * cy - by_ * cx)

/-- Nonzero `incircleDetZ` rules out cocircularity of `intPt D a, b, c, d`. -/
theorem not_cocircular_of_incircleDetZ_ne_zero {D : ℕ} (hD : (0 : ℝ) < D)
    {a b c d : ℤ × ℤ} (hdet : incircleDetZ a b c d ≠ 0) (center : ℂ) (r : ℝ) :
    ¬ (dist (intPt D a) center = r ∧ dist (intPt D b) center = r ∧
       dist (intPt D c) center = r ∧ dist (intPt D d) center = r) := by
  rintro ⟨ha, hb, hc, hd⟩
  have hsq : ∀ p : ℤ × ℤ, dist (intPt D p) center = r →
      (((p.1 : ℝ) - (D : ℝ) * center.re) ^ 2 + ((p.2 : ℝ) - (D : ℝ) * center.im) ^ 2) =
        ((D : ℝ) * r) ^ 2 := by
    intro p hp
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD
    have hnorm : ((p.1 : ℝ) / (D : ℝ) - center.re) ^ 2 +
        ((p.2 : ℝ) / (D : ℝ) - center.im) ^ 2 = r ^ 2 := by
      have h1 : ‖intPt D p - center‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hp]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      simp only [Complex.sub_re, Complex.sub_im, intPt_re, intPt_im] at h1
      linarith
    have h2 : ((D : ℝ) ^ 2) * (((p.1 : ℝ) / (D : ℝ) - center.re) ^ 2 +
        ((p.2 : ℝ) / (D : ℝ) - center.im) ^ 2) = ((D : ℝ) ^ 2) * (r ^ 2) :=
      congrArg (fun x ↦ (D : ℝ) ^ 2 * x) hnorm
    have h3 : ((p.1 : ℝ) - (D : ℝ) * center.re) ^ 2 + ((p.2 : ℝ) - (D : ℝ) * center.im) ^ 2 =
        ((D : ℝ) ^ 2) * (((p.1 : ℝ) / (D : ℝ) - center.re) ^ 2 +
          ((p.2 : ℝ) / (D : ℝ) - center.im) ^ 2) := by
      field_simp [hDne]
    linarith
  have ha' := hsq a ha
  have hb' := hsq b hb
  have hc' := hsq c hc
  have hd' := hsq d hd
  have hlin : ∀ p : ℤ × ℤ,
      (((p.1 : ℝ) - (D : ℝ) * center.re) ^ 2 + ((p.2 : ℝ) - (D : ℝ) * center.im) ^ 2) =
        ((D : ℝ) * r) ^ 2 →
      ((p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ)) -
        ((d.1 : ℝ) * (d.1 : ℝ) + (d.2 : ℝ) * (d.2 : ℝ)) =
      2 * ((D : ℝ) * center.re) * ((p.1 : ℝ) - (d.1 : ℝ)) +
      2 * ((D : ℝ) * center.im) * ((p.2 : ℝ) - (d.2 : ℝ)) := by
    intro p hp; linarith
  have hla := hlin a ha'
  have hlb := hlin b hb'
  have hlc := hlin c hc'
  have hdet0 : (incircleDetZ a b c d : ℝ) = 0 := by
    simp only [incircleDetZ]
    push_cast
    rw [hla, hlb, hlc]
    ring
  exact hdet (Int.cast_eq_zero.mp hdet0)

/-- Kernel-decidable checker for `GeneralPosition` on a finite integer-grid point array. -/
@[expose]
def intGeneralPositionB {n : ℕ} (v : Fin n → ℤ × ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    (List.finRange n).all fun j ↦
      if (i : ℕ) < (j : ℕ) then
        decide ((v i).1 ≠ (v j).1) && decide ((v i).2 ≠ (v j).2) &&
          (List.finRange n).all fun k ↦
            if (j : ℕ) < (k : ℕ) then decide (cross2DZ (v i) (v j) (v k) ≠ 0) else true
      else true

/-- Soundness of `intGeneralPositionB`: implies `GeneralPosition` on `Set.range (intPt D ∘ v)`. -/
theorem generalPosition_of_intGeneralPositionB {D n : ℕ} (hD : (0 : ℝ) < D)
    {v : Fin n → ℤ × ℤ} (hcheck : intGeneralPositionB v = true) :
    GeneralPosition (Set.range fun i : Fin n ↦ intPt D (v i)) := by
  have hpair : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      (v i).1 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2 := by
    intro i j hij
    have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simp only [hij, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.1
  have htri : ∀ i j k : Fin n, (i : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) →
      cross2DZ (v i) (v j) (v k) ≠ 0 := by
    intro i j k hij hjk
    have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simp only [hij, ↓reduceIte, Bool.and_eq_true] at hj
    have hk := List.all_eq_true.mp hj.2 k (List.mem_finRange k)
    simp only [hjk, ↓reduceIte, decide_eq_true_eq] at hk
    exact hk
  rw [generalPosition_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun h ↦ hij (congrArg (fun k ↦ intPt D (v k)) h)
    have hcoords : (v i).1 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hpair i j hlt
      · exact ⟨(hpair j i hgt).1.symm, (hpair j i hgt).2.symm⟩
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD
    constructor
    · intro hre
      simp only [intPt_re] at hre
      have : ((v i).1 : ℝ) = ((v j).1 : ℝ) := (div_left_inj₀ hDne).mp hre
      exact hcoords.1 (Int.cast_injective this)
    · intro him
      simp only [intPt_im] at him
      have : ((v i).2 : ℝ) = ((v j).2 : ℝ) := (div_left_inj₀ hDne).mp him
      exact hcoords.2 (Int.cast_injective this)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik hcol
    have hij' : i ≠ j := fun h ↦ hij (congrArg (fun t ↦ intPt D (v t)) h)
    have hjk' : j ≠ k := fun h ↦ hjk (congrArg (fun t ↦ intPt D (v t)) h)
    have hik' : i ≠ k := fun h ↦ hik (congrArg (fun t ↦ intPt D (v t)) h)
    have hzero : cross2D (intPt D (v i)) (intPt D (v j)) (intPt D (v k)) = 0 :=
      (cross2D_eq_zero_iff_collinear _ _ _).mpr hcol
    have hord : ∀ a b c : Fin n, (a : ℕ) < (b : ℕ) → (b : ℕ) < (c : ℕ) →
        cross2D (intPt D (v a)) (intPt D (v b)) (intPt D (v c)) ≠ 0 := by
      intro a b c hab hbc
      rw [cross2D_intPt hD]
      exact div_ne_zero (Int.cast_ne_zero.mpr (htri a b c hab hbc)) (pow_ne_zero 2 (ne_of_gt hD))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij') with h1 | h1 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk') with h2 | h2 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik') with h3 | h3
    · exact hord i j k h1 h2 hzero
    · omega
    · exact hord i k j h3 h2 (by rw [cross2D_eq] at hzero ⊢; linarith)
    · exact hord k i j h3 h1 (by rw [cross2D_eq] at hzero ⊢; linarith)
    · exact hord j i k h1 h3 (by rw [cross2D_eq] at hzero ⊢; linarith)
    · exact hord j k i h2 h3 (by rw [cross2D_eq] at hzero ⊢; linarith)
    · omega
    · exact hord k j i h2 h1 (by rw [cross2D_eq] at hzero ⊢; linarith)

/-- Kernel-decidable checker for `NoFourCocircular` on a finite integer-grid point array. -/
@[expose]
def intNoFourCocircularB {n : ℕ} (v : Fin n → ℤ × ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    (List.finRange n).all fun j ↦
      if (i : ℕ) < (j : ℕ) then
        (List.finRange n).all fun k ↦
          if (j : ℕ) < (k : ℕ) then
            (List.finRange n).all fun l ↦
              if (k : ℕ) < (l : ℕ) then
                decide (incircleDetZ (v i) (v j) (v k) (v l) ≠ 0)
              else true
          else true
      else true

/-- Soundness of `intNoFourCocircularB`: implies `NoFourCocircular` on the grid range. -/
theorem noFourCocircular_of_intNoFourCocircularB {D n : ℕ} (hD : (0 : ℝ) < D)
    {v : Fin n → ℤ × ℤ} (hcheck : intNoFourCocircularB v = true) :
    NoFourCocircular (Set.range fun i : Fin n ↦ intPt D (v i)) := by
  have h4 : ∀ i j k l : Fin n, (i : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) → (k : ℕ) < (l : ℕ) →
      incircleDetZ (v i) (v j) (v k) (v l) ≠ 0 := by
    intro i j k l hij hjk hkl
    have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at hj
    have hk := List.all_eq_true.mp hj k (List.mem_finRange k)
    simp only [hjk, ↓reduceIte] at hk
    have hl := List.all_eq_true.mp hk l (List.mem_finRange l)
    simp only [hkl, ↓reduceIte, decide_eq_true_eq] at hl
    exact hl
  rw [noFourCocircular_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hij hik hil hjk hjl hkl center r hc
  have hne : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l :=
    ⟨fun h ↦ hij (congrArg (fun t ↦ intPt D (v t)) h),
     fun h ↦ hik (congrArg (fun t ↦ intPt D (v t)) h),
     fun h ↦ hil (congrArg (fun t ↦ intPt D (v t)) h),
     fun h ↦ hjk (congrArg (fun t ↦ intPt D (v t)) h),
     fun h ↦ hjl (congrArg (fun t ↦ intPt D (v t)) h),
     fun h ↦ hkl (congrArg (fun t ↦ intPt D (v t)) h)⟩
  let S : Finset (Fin n) := {i, j, k, l}
  have hcard : S.card = 4 := by
    simp only [S, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
      hne.2.2.2.2.2, not_false_eq_true, and_self]
  let f := S.orderEmbOfFin hcard
  have hdist : ∀ t : Fin 4, dist (intPt D (v (f t))) center = r := by
    intro t
    have hmem : f t ∈ S := Finset.orderEmbOfFin_mem S hcard t
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h]
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  have h01 : (f 0 : ℕ) < (f 1 : ℕ) := f.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (f 1 : ℕ) < (f 2 : ℕ) := f.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : (f 2 : ℕ) < (f 3 : ℕ) := f.strictMono (by decide : (2 : Fin 4) < 3)
  exact not_cocircular_of_incircleDetZ_ne_zero hD (h4 (f 0) (f 1) (f 2) (f 3) h01 h12 h23)
    center r ⟨hdist 0, hdist 1, hdist 2, hdist 3⟩

/-- Sufficient kernel-decidable criterion for two closed integer-grid segments `[a, b]` and `[c, d]`
to be strictly disjoint. -/
@[expose]
def intSegsDisjointB (a b c d : ℤ × ℤ) : Bool :=
  decide (0 < cross2DZ a b c ∧ 0 < cross2DZ a b d) ||
  decide (cross2DZ a b c < 0 ∧ cross2DZ a b d < 0) ||
  decide (0 < cross2DZ c d a ∧ 0 < cross2DZ c d b) ||
  decide (cross2DZ c d a < 0 ∧ cross2DZ c d b < 0) ||
  decide (max a.1 b.1 < min c.1 d.1) ||
  decide (max c.1 d.1 < min a.1 b.1) ||
  decide (max a.2 b.2 < min c.2 d.2) ||
  decide (max c.2 d.2 < min a.2 b.2)

/-- `cross2D a b` vanishes on the entire affine segment `[a, b]`. -/
theorem cross2D_eq_zero_of_mem_affineSegment {a b x : ℂ} (hx : x ∈ affineSegment ℝ a b) :
    cross2D a b x = 0 := by
  obtain ⟨t, _, rfl⟩ := hx
  rw [cross2D_lineMap, cross2D_self_right, cross2D_self_mid]
  ring

private theorem pos_convex_comb {t c d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : 0 < c) (hd : 0 < d) : 0 < (1 - t) * c + t * d := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · nlinarith

/-- Soundness of `intSegsDisjointB`: closed segments `[intPt D a, intPt D b]` and
`[intPt D c, intPt D d]` are disjoint. -/
theorem disjoint_affineSegment_of_intSegsDisjointB {D : ℕ} (hD : (0 : ℝ) < D)
    {a b c d : ℤ × ℤ} (hcheck : intSegsDisjointB a b c d = true) :
    Disjoint (affineSegment ℝ (intPt D a) (intPt D b))
      (affineSegment ℝ (intPt D c) (intPt D d)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨s, hs, rfl⟩ := hx1
  obtain ⟨t, ht, hxt⟩ := hx2
  have hlin_ab : cross2D (intPt D a) (intPt D b) (AffineMap.lineMap (intPt D c) (intPt D d) t) =
      0 := by
    rw [hxt]
    exact cross2D_eq_zero_of_mem_affineSegment ⟨s, hs, rfl⟩
  have hlin_cd : cross2D (intPt D c) (intPt D d) (AffineMap.lineMap (intPt D a) (intPt D b) s) =
      0 := by
    rw [← hxt]
    exact cross2D_eq_zero_of_mem_affineSegment ⟨t, ht, rfl⟩
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  simp only [intSegsDisjointB, Bool.or_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · rw [cross2D_lineMap, cross2D_intPt hD, cross2D_intPt hD] at hlin_ab
    have hc : (0 : ℝ) < (cross2DZ a b c : ℝ) / (D : ℝ) ^ 2 :=
      div_pos (Int.cast_pos.mpr h.1) hD2
    have hd : (0 : ℝ) < (cross2DZ a b d : ℝ) / (D : ℝ) ^ 2 :=
      div_pos (Int.cast_pos.mpr h.2) hD2
    linarith [pos_convex_comb ht.1 ht.2 hc hd]
  · rw [cross2D_lineMap, cross2D_intPt hD, cross2D_intPt hD] at hlin_ab
    have hc : (0 : ℝ) < -((cross2DZ a b c : ℝ) / (D : ℝ) ^ 2) :=
      neg_pos.mpr (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.1) hD2)
    have hd : (0 : ℝ) < -((cross2DZ a b d : ℝ) / (D : ℝ) ^ 2) :=
      neg_pos.mpr (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2) hD2)
    linarith [pos_convex_comb ht.1 ht.2 hc hd]
  · rw [cross2D_lineMap, cross2D_intPt hD, cross2D_intPt hD] at hlin_cd
    have ha : (0 : ℝ) < (cross2DZ c d a : ℝ) / (D : ℝ) ^ 2 :=
      div_pos (Int.cast_pos.mpr h.1) hD2
    have hb : (0 : ℝ) < (cross2DZ c d b : ℝ) / (D : ℝ) ^ 2 :=
      div_pos (Int.cast_pos.mpr h.2) hD2
    linarith [pos_convex_comb hs.1 hs.2 ha hb]
  · rw [cross2D_lineMap, cross2D_intPt hD, cross2D_intPt hD] at hlin_cd
    have ha : (0 : ℝ) < -((cross2DZ c d a : ℝ) / (D : ℝ) ^ 2) :=
      neg_pos.mpr (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.1) hD2)
    have hb : (0 : ℝ) < -((cross2DZ c d b : ℝ) / (D : ℝ) ^ 2) :=
      neg_pos.mpr (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2) hD2)
    linarith [pos_convex_comb hs.1 hs.2 ha hb]
  · have hre := congrArg Complex.re hxt
    simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, intPt_re] at hre
    have h1 : (max a.1 b.1 : ℝ) < (min c.1 d.1 : ℝ) := by exact_mod_cast h
    have hle1 : (1 - s) * ((a.1 : ℝ) / D) + s * ((b.1 : ℝ) / D) ≤ (max a.1 b.1 : ℝ) / D := by
      have ha1 : (a.1 : ℝ) / D ≤ (max a.1 b.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.1 b.1) (le_of_lt hD)
      have hb1 : (b.1 : ℝ) / D ≤ (max a.1 b.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a.1 b.1) (le_of_lt hD)
      nlinarith [hs.1, hs.2]
    have hge1 : (min c.1 d.1 : ℝ) / D ≤ (1 - t) * ((c.1 : ℝ) / D) + t * ((d.1 : ℝ) / D) := by
      have hc1 : (min c.1 d.1 : ℝ) / D ≤ (c.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left c.1 d.1) (le_of_lt hD)
      have hd1 : (min c.1 d.1 : ℝ) / D ≤ (d.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right c.1 d.1) (le_of_lt hD)
      nlinarith [ht.1, ht.2]
    have hlt : (max a.1 b.1 : ℝ) / D < (min c.1 d.1 : ℝ) / D := div_lt_div_of_pos_right h1 hD
    linarith
  · have hre := congrArg Complex.re hxt
    simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, intPt_re] at hre
    have h1 : (max c.1 d.1 : ℝ) < (min a.1 b.1 : ℝ) := by exact_mod_cast h
    have hle1 : (1 - t) * ((c.1 : ℝ) / D) + t * ((d.1 : ℝ) / D) ≤ (max c.1 d.1 : ℝ) / D := by
      have hc1 : (c.1 : ℝ) / D ≤ (max c.1 d.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left c.1 d.1) (le_of_lt hD)
      have hd1 : (d.1 : ℝ) / D ≤ (max c.1 d.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right c.1 d.1) (le_of_lt hD)
      nlinarith [ht.1, ht.2]
    have hge1 : (min a.1 b.1 : ℝ) / D ≤ (1 - s) * ((a.1 : ℝ) / D) + s * ((b.1 : ℝ) / D) := by
      have ha1 : (min a.1 b.1 : ℝ) / D ≤ (a.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.1 b.1) (le_of_lt hD)
      have hb1 : (min a.1 b.1 : ℝ) / D ≤ (b.1 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right a.1 b.1) (le_of_lt hD)
      nlinarith [hs.1, hs.2]
    have hlt : (max c.1 d.1 : ℝ) / D < (min a.1 b.1 : ℝ) / D := div_lt_div_of_pos_right h1 hD
    linarith
  · have him := congrArg Complex.im hxt
    simp only [AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, intPt_im] at him
    have h1 : (max a.2 b.2 : ℝ) < (min c.2 d.2 : ℝ) := by exact_mod_cast h
    have hle1 : (1 - s) * ((a.2 : ℝ) / D) + s * ((b.2 : ℝ) / D) ≤ (max a.2 b.2 : ℝ) / D := by
      have ha1 : (a.2 : ℝ) / D ≤ (max a.2 b.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.2 b.2) (le_of_lt hD)
      have hb1 : (b.2 : ℝ) / D ≤ (max a.2 b.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a.2 b.2) (le_of_lt hD)
      nlinarith [hs.1, hs.2]
    have hge1 : (min c.2 d.2 : ℝ) / D ≤ (1 - t) * ((c.2 : ℝ) / D) + t * ((d.2 : ℝ) / D) := by
      have hc1 : (min c.2 d.2 : ℝ) / D ≤ (c.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left c.2 d.2) (le_of_lt hD)
      have hd1 : (min c.2 d.2 : ℝ) / D ≤ (d.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right c.2 d.2) (le_of_lt hD)
      nlinarith [ht.1, ht.2]
    have hlt : (max a.2 b.2 : ℝ) / D < (min c.2 d.2 : ℝ) / D := div_lt_div_of_pos_right h1 hD
    linarith
  · have him := congrArg Complex.im hxt
    simp only [AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, intPt_im] at him
    have h1 : (max c.2 d.2 : ℝ) < (min a.2 b.2 : ℝ) := by exact_mod_cast h
    have hle1 : (1 - t) * ((c.2 : ℝ) / D) + t * ((d.2 : ℝ) / D) ≤ (max c.2 d.2 : ℝ) / D := by
      have hc1 : (c.2 : ℝ) / D ≤ (max c.2 d.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left c.2 d.2) (le_of_lt hD)
      have hd1 : (d.2 : ℝ) / D ≤ (max c.2 d.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right c.2 d.2) (le_of_lt hD)
      nlinarith [ht.1, ht.2]
    have hge1 : (min a.2 b.2 : ℝ) / D ≤ (1 - s) * ((a.2 : ℝ) / D) + s * ((b.2 : ℝ) / D) := by
      have ha1 : (min a.2 b.2 : ℝ) / D ≤ (a.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.2 b.2) (le_of_lt hD)
      have hb1 : (min a.2 b.2 : ℝ) / D ≤ (b.2 : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right a.2 b.2) (le_of_lt hD)
      nlinarith [hs.1, hs.2]
    have hlt : (max c.2 d.2 : ℝ) / D < (min a.2 b.2 : ℝ) / D := div_lt_div_of_pos_right h1 hD
    linarith

/-- Kernel-decidable verifier that an integer-grid polygon is simple (`Polygon.IsSimple ℝ`). -/
@[expose]
def intPolygonSimpleB {n : ℕ} (v : Fin n → ℤ × ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    let i1 := finRotate n i
    decide (v i ≠ v i1) &&
    (List.finRange n).all fun j ↦
      if i == j then true
      else if j == i1 then decide (cross2DZ (v i) (v j) (v (finRotate n j)) ≠ 0)
      else if i == finRotate n j then decide (cross2DZ (v j) (v i) (v i1) ≠ 0)
      else intSegsDisjointB (v i) (v i1) (v j) (v (finRotate n j))

/-- Soundness of `intPolygonSimpleB`: proves `(intPolygon D v).IsSimple ℝ`. -/
theorem isSimple_of_intPolygonSimpleB {D n : ℕ} (hD : (0 : ℝ) < D)
    {v : Fin n → ℤ × ℤ} (hcheck : intPolygonSimpleB v = true) :
    (intPolygon D v).IsSimple ℝ := by
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD
  have hne_pt : ∀ a b : ℤ × ℤ, a ≠ b → intPt D a ≠ intPt D b := by
    intro a b hab heq
    apply hab
    apply Prod.ext
    · have hre := congrArg Complex.re heq
      simp only [intPt_re] at hre
      exact Int.cast_injective ((div_left_inj₀ hDne).mp hre)
    · have him := congrArg Complex.im heq
      simp only [intPt_im] at him
      exact Int.cast_injective ((div_left_inj₀ hDne).mp him)
  refine ⟨?_, ?_⟩
  · intro i
    have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hne_pt _ _ hi.1
  · intro i j x hij hxi hxj
    have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hi
    have hj := List.all_eq_true.mp hi.2 j (List.mem_finRange j)
    have hbij : (i == j) = false := beq_false_of_ne hij
    simp only [hbij, Bool.false_eq_true, ↓reduceIte] at hj
    by_cases hji1 : j = finRotate n i
    · left
      refine ⟨hji1, ?_⟩
      simp only [hji1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hj
      have h0 : cross2D (intPt D (v i)) (intPt D (v j)) x = 0 := by
        have hxi' : x ∈ affineSegment ℝ (intPt D (v i)) (intPt D (v j)) := by
          simpa [Polygon.edgeSet, hji1] using hxi
        exact cross2D_eq_zero_of_mem_affineSegment hxi'
      have hxj' : x ∈ affineSegment ℝ (intPt D (v j)) (intPt D (v (finRotate n j))) := hxj
      obtain ⟨t, ht, rfl⟩ := hxj'
      rw [cross2D_lineMap, cross2D_self_mid, mul_zero, zero_add] at h0
      have hne : cross2D (intPt D (v i)) (intPt D (v j)) (intPt D (v (finRotate n j))) ≠ 0 := by
        rw [cross2D_intPt hD]
        have hj' : cross2DZ (v i) (v j) (v (finRotate n j)) ≠ 0 := by rwa [← hji1] at hj
        exact div_ne_zero (Int.cast_ne_zero.mpr hj') (pow_ne_zero 2 hDne)
      have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right hne
      simp [ht0]
    · have hbji1 : (j == finRotate n i) = false := beq_false_of_ne hji1
      simp only [hbji1, Bool.false_eq_true, ↓reduceIte] at hj
      by_cases hij1 : i = finRotate n j
      · right
        refine ⟨hij1, ?_⟩
        simp only [hij1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hj
        have h0 : cross2D (intPt D (v j)) (intPt D (v i)) x = 0 := by
          have hxj' : x ∈ affineSegment ℝ (intPt D (v j)) (intPt D (v i)) := by
            simpa [Polygon.edgeSet, hij1] using hxj
          exact cross2D_eq_zero_of_mem_affineSegment hxj'
        have hxi' : x ∈ affineSegment ℝ (intPt D (v i)) (intPt D (v (finRotate n i))) := hxi
        obtain ⟨t, ht, rfl⟩ := hxi'
        rw [cross2D_lineMap, cross2D_self_mid, mul_zero, zero_add] at h0
        have hne : cross2D (intPt D (v j)) (intPt D (v i)) (intPt D (v (finRotate n i))) ≠ 0 := by
          rw [cross2D_intPt hD]
          have hj' : cross2DZ (v j) (v i) (v (finRotate n i)) ≠ 0 := by rwa [← hij1] at hj
          exact div_ne_zero (Int.cast_ne_zero.mpr hj') (pow_ne_zero 2 hDne)
        have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right hne
        simp [ht0]
      · have hbij1 : (i == finRotate n j) = false := beq_false_of_ne hij1
        simp only [hbij1, Bool.false_eq_true, ↓reduceIte] at hj
        exact absurd hxj (Set.disjoint_left.mp
          (disjoint_affineSegment_of_intSegsDisjointB hD hj) hxi)

/-- Kernel-decidable checker that an integer-grid polygon is strictly convex in CCW order. -/
@[expose]
def intPolygonConvexCCWB {n : ℕ} (v : Fin n → ℤ × ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    let i1 := finRotate n i
    (List.finRange n).all fun j ↦
      if j == i || j == i1 then true else decide (0 < cross2DZ (v i) (v i1) (v j))

/-- Soundness of `intPolygonConvexCCWB`: all non-incident vertices lie strictly to the left of
every directed edge. -/
theorem ccw_of_intPolygonConvexCCWB {D n : ℕ} (hD : (0 : ℝ) < D)
    {v : Fin n → ℤ × ℤ} (hcheck : intPolygonConvexCCWB v = true) :
    ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i →
      0 < cross2D (intPt D (v i)) (intPt D (v (finRotate n i))) (intPt D (v j)) := by
  intro i j hji hji1
  have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have h1 : (j == i) = false := beq_false_of_ne hji
  have h2 : (j == finRotate n i) = false := beq_false_of_ne hji1
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj
  rw [cross2D_intPt hD]
  exact div_pos (Int.cast_pos.mpr hj) (by positivity)

private theorem finRotate_val_eq {m : ℕ} (k : Fin m) :
    ((finRotate m k : Fin m) : ℕ) = (k.val + 1) % m := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    cases m' with
    | zero => simp
    | succ m'' =>
      rw [finRotate_apply, Fin.val_add, Fin.val_one]

private theorem finRotate_two_ne_self {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    finRotate m (finRotate m k) ≠ k := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [finRotate_val_eq, finRotate_val_eq] at hval
  have hk := k.isLt
  by_cases h1 : (k : ℕ) + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : (k : ℕ) + 2 < m
    · rw [Nat.mod_eq_of_lt (by omega : (k : ℕ) + 1 + 1 < m)] at hval
      omega
    · have heq2 : (k : ℕ) + 1 + 1 = m := by omega
      rw [heq2, Nat.mod_self] at hval
      omega
  · have heq1 : (k : ℕ) + 1 = m := by omega
    rw [heq1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    omega

/-! ### Exact Jordan interior and convex hull of a strictly CCW convex polygon -/

/-- Every strictly CCW convex planar simple polygon `P` has Jordan interior equal to the strict
intersection of its open left half-planes, closed region equal to the closed intersection of those
half-planes, and `polygonRegion P = convexHull ℝ (polygonVertices P.toPolygon)`. -/
theorem convexPolygon_relInterior_and_region (P : PlanarSimplePolygon)
    (h3 : 3 ≤ P.numVertices)
    (hccw : ∀ i j : Fin P.numVertices, j ≠ i → j ≠ finRotate P.numVertices i →
      0 < cross2D (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) (P.toPolygon j)) :
    polygonRelInterior P =
      {z : ℂ | ∀ i : Fin P.numVertices,
        0 < cross2D (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) z} ∧
    polygonRegion P =
      {z : ℂ | ∀ i : Fin P.numVertices,
        0 ≤ cross2D (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) z} ∧
    polygonRegion P = convexHull ℝ (polygonVertices P.toPolygon) := by
  set n := P.numVertices
  set U : Set ℂ :=
    {z : ℂ | ∀ i : Fin n, 0 < cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z}
  set K : Set ℂ :=
    {z : ℂ | ∀ i : Fin n, 0 ≤ cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z}
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : ∀ a b : ℂ, Continuous fun z : ℂ ↦ cross2D a b z := by
    intro a b
    have hfun : (fun z : ℂ ↦ cross2D a b z) =
        fun z ↦ (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) := by
      funext z; exact cross2D_eq a b z
    rw [hfun]
    fun_prop
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ i : Fin n,
        {z : ℂ | 0 < cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z} := by
      ext z; simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont _ _)
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ i : Fin n,
        {z : ℂ | 0 ≤ cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z} := by
      ext z; simp [K]
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hcont _ _)
  -- Centroid lies strictly in `U` and in `convexHull ℝ (polygonVertices P.toPolygon)`.
  set c : ℂ := ((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, P.toPolygon j
  have hcross_sum : ∀ (a b : ℂ) (f : Fin n → ℂ),
      cross2D a b (((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, f j) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, cross2D a b (f j) := by
    intro a b f
    have hre : (((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, f j).re =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (f j).re := by
      simp [Complex.real_smul]
    have him : (((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, f j).im =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (f j).im := by
      simp [Complex.real_smul]
    rw [cross2D_eq, hre, him]
    have hsum : ∑ j : Fin n, cross2D a b (f j) =
        (b.re - a.re) * ((∑ j : Fin n, (f j).im) - (n : ℝ) * a.im) -
        (b.im - a.im) * ((∑ j : Fin n, (f j).re) - (n : ℝ) * a.re) := by
      simp only [cross2D_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]
  have hc_mem_U : c ∈ U := by
    intro i
    rw [hcross_sum]
    refine mul_pos (inv_pos.mpr hn_pos) ?_
    have hex : ∃ j₀ : Fin n, j₀ ≠ i ∧ j₀ ≠ finRotate n i := by
      have hcard_lt :
          ({i, finRotate n i} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have hle : ({i, finRotate n i} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₀
      exact ⟨j₀, hj₀.1, hj₀.2⟩
    obtain ⟨j₀, hj01, hj02⟩ := hex
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, hccw i j₀ hj01 hj02⟩
    by_cases h1 : j = i
    · rw [h1, cross2D_self_right]
    · by_cases h2 : j = finRotate n i
      · rw [h2, cross2D_self_mid]
      · exact le_of_lt (hccw i j h1 h2)
  have hc_mem_hull : c ∈ convexHull ℝ (polygonVertices P.toPolygon) := by
    have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr (le_of_lt hn_pos)
    have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin n)), ((n : ℝ)⁻¹ : ℝ) = 1 := by
      simp [ne_of_gt hn_pos]
    have hmem : Finset.univ.centerMass (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun j ↦ P.toPolygon j) ∈
        convexHull ℝ (polygonVertices P.toPolygon) :=
      Finset.centerMass_mem_convexHull _ hw_nonneg (by rw [hw_sum]; norm_num)
        (fun j _ ↦ mem_polygonVertices_iff.mpr ⟨j, rfl⟩)
    simpa [c, Finset.centerMass, hw_sum, Finset.smul_sum] using hmem
  -- Boundary lemma: any point `w ∈ K` lying on the line of edge `i₀` lies on edge `i₀`!
  have hmem_edge : ∀ (w : ℂ) (i₀ : Fin n), w ∈ K →
      cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) w = 0 →
      w ∈ P.toPolygon.edgeSet ℝ i₀ := by
    intro w i₀ hw h0
    set a := P.toPolygon i₀
    set b := P.toPolygon (finRotate n i₀)
    have hab : a ≠ b := P.isSimple.hasNondegenerateEdges i₀
    have hden_pos : 0 < (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
      by_contra hle
      push Not at hle
      exact hab (Complex.ext (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])
        (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])).symm
    set s : ℝ := ((w.re - a.re) * (b.re - a.re) + (w.im - a.im) * (b.im - a.im)) /
        ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2)
    have hw_eq : w = AffineMap.lineMap a b s := by
      rw [cross2D_eq] at h0
      have hden_ne : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := ne_of_gt hden_pos
      rw [AffineMap.lineMap_apply_module]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, s]
        field_simp [hden_ne]
        linear_combination -(b.im - a.im) * h0
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, s]
        field_simp [hden_ne]
        linear_combination (b.re - a.re) * h0
    -- Show `0 ≤ s` via the predecessor edge `(finRotate n)⁻¹ i₀` and `s ≤ 1` via `finRotate n i₀`.
    set iPrev := (finRotate n).symm i₀
    have hiPrev_rot : finRotate n iPrev = i₀ := (finRotate n).apply_symm_apply i₀
    have hprev_ne1 : finRotate n i₀ ≠ iPrev := by
      intro heq
      exact finRotate_two_ne_self h3 iPrev (by rw [hiPrev_rot, heq])
    have hprev_ne2 : finRotate n i₀ ≠ finRotate n iPrev := by
      rw [hiPrev_rot]
      intro heq
      exact hab (congrArg P.toPolygon heq).symm
    have hpos_prev : 0 < cross2D (P.toPolygon iPrev) a b := by
      have h := hccw iPrev (finRotate n i₀) hprev_ne1 hprev_ne2
      rw [hiPrev_rot] at h
      exact h
    have hge_prev : 0 ≤ cross2D (P.toPolygon iPrev) a (AffineMap.lineMap a b s) := by
      have h := hw iPrev
      rw [hiPrev_rot, hw_eq] at h
      exact h
    rw [cross2D_lineMap, cross2D_self_mid, mul_zero, zero_add] at hge_prev
    have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left hge_prev hpos_prev
    set iNext := finRotate n i₀
    have hnext_ne1 : i₀ ≠ iNext := fun heq ↦ hab (congrArg P.toPolygon heq)
    have hnext_ne2 : i₀ ≠ finRotate n iNext := fun heq ↦ finRotate_two_ne_self h3 i₀ heq.symm
    have hpos_next : 0 < cross2D b (P.toPolygon (finRotate n iNext)) a :=
      hccw iNext i₀ hnext_ne1 hnext_ne2
    have hge_next : 0 ≤ cross2D b (P.toPolygon (finRotate n iNext)) (AffineMap.lineMap a b s) := by
      simpa [hw_eq] using hw iNext
    rw [cross2D_lineMap, cross2D_self_right, mul_zero, add_zero] at hge_next
    have hs1 : s ≤ 1 := by
      have : 0 ≤ 1 - s := nonneg_of_mul_nonneg_left hge_next hpos_next
      linarith
    exact ⟨s, ⟨hs0, hs1⟩, hw_eq.symm⟩
  -- Every `z ∈ K` belongs to `convexHull ℝ (polygonVertices P.toPolygon)`.
  have hK_sub_hull : K ⊆ convexHull ℝ (polygonVertices P.toPolygon) := by
    intro z hz
    by_cases hzc : z = c
    · exact hzc ▸ hc_mem_hull
    -- Along ray `c + t • (z - c)`, at least one edge half-plane decreases.
    have hex_neg : ∃ i : Fin n,
        cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z -
        cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c < 0 := by
      by_contra hnone
      push Not at hnone
      have hdiff_eq : ∀ i : Fin n,
          cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z -
          cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c =
            ((P.toPolygon (finRotate n i)).re - (P.toPolygon i).re) * (z.im - c.im) -
            ((P.toPolygon (finRotate n i)).im - (P.toPolygon i).im) * (z.re - c.re) := by
        intro i; rw [cross2D_eq, cross2D_eq]; ring
      have hsum_zero : ∑ i : Fin n,
          (cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z -
           cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c) = 0 := by
        simp_rw [hdiff_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hre0 : ∑ i : Fin n, ((P.toPolygon (finRotate n i)).re - (P.toPolygon i).re) = 0 := by
          rw [Finset.sum_sub_distrib,
            Equiv.sum_comp (finRotate n) (fun i ↦ (P.toPolygon i).re), sub_self]
        have him0 : ∑ i : Fin n, ((P.toPolygon (finRotate n i)).im - (P.toPolygon i).im) = 0 := by
          rw [Finset.sum_sub_distrib,
            Equiv.sum_comp (finRotate n) (fun i ↦ (P.toPolygon i).im), sub_self]
        rw [hre0, him0]; ring
      have hall_zero : ∀ i : Fin n,
          ((P.toPolygon (finRotate n i)).re - (P.toPolygon i).re) * (z.im - c.im) -
          ((P.toPolygon (finRotate n i)).im - (P.toPolygon i).im) * (z.re - c.re) = 0 := by
        intro i
        rw [← hdiff_eq i]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnone j)).mp hsum_zero i
          (Finset.mem_univ i)
      -- Use two consecutive edges `i = 0` and `i = 1`, which are linearly independent!
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := finRotate n i0
      let i2 : Fin n := finRotate n i1
      have hi2_ne0 : i2 ≠ i0 := finRotate_two_ne_self h3 i0
      have hi2_ne1 : i2 ≠ i1 := fun heq ↦
        P.isSimple.hasNondegenerateEdges i1 (congrArg P.toPolygon heq).symm
      have hdet_pos : 0 < cross2D (P.toPolygon i0) (P.toPolygon i1) (P.toPolygon i2) :=
        hccw i0 i2 hi2_ne0 hi2_ne1
      have h0eq := hall_zero i0
      have h1eq := hall_zero i1
      have hdet_eq : cross2D (P.toPolygon i0) (P.toPolygon i1) (P.toPolygon i2) =
          ((P.toPolygon i1).re - (P.toPolygon i0).re) *
            ((P.toPolygon i2).im - (P.toPolygon i1).im) -
          ((P.toPolygon i1).im - (P.toPolygon i0).im) *
            ((P.toPolygon i2).re - (P.toPolygon i1).re) := by
        rw [cross2D_eq]; ring
      have hre_zero : z.re - c.re = 0 := by
        have hprod : cross2D (P.toPolygon i0) (P.toPolygon i1) (P.toPolygon i2) *
            (z.re - c.re) = 0 := by
          rw [hdet_eq]
          linear_combination ((P.toPolygon i2).re - (P.toPolygon i1).re) * h0eq -
            ((P.toPolygon i1).re - (P.toPolygon i0).re) * h1eq
        exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hdet_pos)
      have him_zero : z.im - c.im = 0 := by
        have hprod : cross2D (P.toPolygon i0) (P.toPolygon i1) (P.toPolygon i2) *
            (z.im - c.im) = 0 := by
          rw [hdet_eq]
          linear_combination ((P.toPolygon i2).im - (P.toPolygon i1).im) * h0eq -
            ((P.toPolygon i1).im - (P.toPolygon i0).im) * h1eq
        exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hdet_pos)
      exact hzc (Complex.ext (sub_eq_zero.mp hre_zero) (sub_eq_zero.mp him_zero))
    -- Pick the minimum positive hitting time `t* ≥ 1` on the ray `AffineMap.lineMap c z t`.
    classical
    let negIdx : Finset (Fin n) := Finset.univ.filter fun i ↦
      cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z -
      cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c < 0
    have hneg_ne : negIdx.Nonempty := by
      obtain ⟨i, hi⟩ := hex_neg
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let ratio : Fin n → ℝ := fun i ↦
      cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c /
      (cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c -
       cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z)
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image negIdx ratio hneg_ne
    have hi₀_neg : cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) z -
        cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) c < 0 :=
      (Finset.mem_filter.mp hi₀_mem).2
    set t : ℝ := ratio i₀
    have ht_ge1 : 1 ≤ t := by
      dsimp [t, ratio]
      rw [one_le_div (by linarith)]
      linarith [hz i₀]
    set w : ℂ := AffineMap.lineMap c z t
    have hw_mem_K : w ∈ K := by
      intro i
      rw [cross2D_lineMap]
      by_cases hi_neg : cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z -
          cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c < 0
      · have hle : t ≤ ratio i := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg⟩)
        have hden : 0 < cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c -
            cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z := by linarith
        have hmul : t * (cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c -
            cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z) ≤
            cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) c :=
          (le_div_iff₀ hden).mp hle
        linarith
      · push Not at hi_neg
        have hcpos := hc_mem_U i
        nlinarith
    have hw_zero : cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) w = 0 := by
      rw [cross2D_lineMap]
      have hden : cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) c -
          cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) z ≠ 0 := by linarith
      dsimp [t, ratio]
      field_simp [hden]
      ring
    have hw_edge : w ∈ P.toPolygon.edgeSet ℝ i₀ := hmem_edge w i₀ hw_mem_K hw_zero
    have hw_hull : w ∈ convexHull ℝ (polygonVertices P.toPolygon) := by
      have hsub : P.toPolygon.edgeSet ℝ i₀ ⊆ convexHull ℝ (polygonVertices P.toPolygon) := by
        rw [Polygon.edgeSet, affineSegment_eq_segment]
        exact segment_subset_convexHull (mem_polygonVertices_iff.mpr ⟨i₀, rfl⟩)
          (mem_polygonVertices_iff.mpr ⟨finRotate n i₀, rfl⟩)
      exact hsub hw_edge
    -- Write `z` as convex combination `(1 - t⁻¹) • c + t⁻¹ • w`.
    have ht_pos : 0 < t := by linarith
    have hz_eq : z = (1 - t⁻¹) • c + t⁻¹ • w := by
      have hne : t ≠ 0 := ne_of_gt ht_pos
      dsimp [w]
      rw [AffineMap.lineMap_apply_module]
      apply Complex.ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; field_simp [hne]; ring)
    rw [hz_eq]
    exact (convex_convexHull ℝ (polygonVertices P.toPolygon)) hc_mem_hull hw_hull
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_ge1)) (inv_nonneg.mpr (le_of_lt ht_pos))
      (sub_add_cancel 1 t⁻¹)
  -- Identify `closure U = K`, `U = polygonRelInterior P`, and `K = polygonRegion P`.
  have hUK : U ⊆ K := fun _ hz i ↦ le_of_lt (hz i)
  have hclosure_U : closure U = K := by
    apply Subset.antisymm (closure_minimal hUK hK_closed)
    intro z hz
    have hz' : ∀ i : Fin n, 0 ≤ cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) z := hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (2 * (dist c z + 1)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨AffineMap.lineMap z c δ, ?_, ?_⟩
    · intro i
      rw [cross2D_lineMap]
      have h1 := hz' i
      have h2 := hc_mem_U i
      nlinarith
    · rw [AffineMap.lineMap_apply_module, dist_eq_norm]
      have hsub : z - ((1 - δ) • z + δ • c) = δ • (z - c) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hδpos), ← dist_eq_norm, dist_comm]
      have hle : δ ≤ ε / (2 * (dist c z + 1)) := min_le_right _ _
      have hden : 0 < dist c z + 1 := by positivity
      have hmul : δ * (dist c z + 1) ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (dist c z + 1))).mp hle
        linarith
      nlinarith
  have hU_bdd : Bornology.IsBounded U := by
    have hfin : (polygonVertices P.toPolygon).Finite := by
      have hEq : polygonVertices P.toPolygon = Set.range P.toPolygon := by
        ext x; exact mem_polygonVertices_iff
      rw [hEq]
      exact Set.finite_range _
    have hcomp : IsCompact (convexHull ℝ (polygonVertices P.toPolygon)) :=
      hfin.isCompact.convexHull (𝕜 := ℝ)
    exact hcomp.isBounded.subset (fun z hz ↦ hK_sub_hull (fun i ↦ le_of_lt (hz i)))
  have hU_disj : Disjoint U (P.toPolygon.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hzU hzB
    rw [Polygon.mem_boundary_iff] at hzB
    obtain ⟨i, t, ht, rfl⟩ := hzB
    have h0 : cross2D (P.toPolygon i) (P.toPolygon (finRotate n i))
        (P.toPolygon.edgePath ℝ i t) = 0 :=
      cross2D_eq_zero_of_mem_affineSegment ⟨t, ht, rfl⟩
    linarith [hzU i]
  have hU_front : frontier U ⊆ P.toPolygon.boundary ℝ := by
    intro w hw
    have hwK : w ∈ K := hclosure_U ▸ hw.1
    have hw_notU : w ∉ U := by
      have hnot := hw.2
      rwa [hU_open.interior_eq] at hnot
    simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at hw_notU
    obtain ⟨i₀, hi₀⟩ := hw_notU
    have h0 : cross2D (P.toPolygon i₀) (P.toPolygon (finRotate n i₀)) w = 0 :=
      le_antisymm hi₀ (hwK i₀)
    exact Set.mem_iUnion.mpr ⟨i₀, hmem_edge w i₀ hwK h0⟩
  have ⟨hU_eq, hcl_eq⟩ := eq_jordanInside_of_frontier_subset (isJordanCurve_boundary P)
    hU_open hU_bdd ⟨c, hc_mem_U⟩ hU_disj hU_front
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab i
    have hcomb : cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) (a • x + b • y) =
        a * cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) x +
        b * cross2D (P.toPolygon i) (P.toPolygon (finRotate n i)) y := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      simpa [AffineMap.lineMap_apply_module] using
        cross2D_lineMap (P.toPolygon i) (P.toPolygon (finRotate n i)) x y b
    rw [hcomb]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hV_sub_K : polygonVertices P.toPolygon ⊆ K := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hx
    intro i
    by_cases h1 : j = i
    · rw [h1, cross2D_self_right]
    · by_cases h2 : j = finRotate n i
      · rw [h2, cross2D_self_mid]
      · exact le_of_lt (hccw i j h1 h2)
  have hhull_eq_K : convexHull ℝ (polygonVertices P.toPolygon) = K :=
    Subset.antisymm (convexHull_min hV_sub_K hK_conv) hK_sub_hull
  refine ⟨?_, ?_, ?_⟩
  · rw [polygonRelInterior_eq, ← hU_eq]
  · rw [polygonRegion_eq, ← hcl_eq, hclosure_U]
  · rw [polygonRegion_eq, ← hcl_eq, hclosure_U, hhull_eq_K]

/-- Jordan-interior identification for a simple polygon `P` obtained by excising a closed set `D`
from a bounding simple polygon `B`. -/
theorem excisedPolygon_relInterior_and_region {P B : PlanarSimplePolygon} {D : Set ℂ}
    (hD_closed : IsClosed D)
    (hU_ne : (polygonRelInterior B \ D).Nonempty)
    (hU_disj : Disjoint (polygonRelInterior B \ D) (P.toPolygon.boundary ℝ))
    (hU_front : frontier (polygonRelInterior B \ D) ⊆ P.toPolygon.boundary ℝ) :
    polygonRelInterior P = polygonRelInterior B \ D ∧
    polygonRegion P = closure (polygonRelInterior B \ D) := by
  have hU_open : IsOpen (polygonRelInterior B \ D) :=
    (isOpen_relInterior B).sdiff hD_closed
  have hU_bdd : Bornology.IsBounded (polygonRelInterior B \ D) :=
    (isCompact_region B).isBounded.subset (sdiff_subset.trans (relInterior_subset_region B))
  have ⟨h1, h2⟩ := eq_jordanInside_of_frontier_subset (isJordanCurve_boundary P)
    hU_open hU_bdd hU_ne hU_disj hU_front
  exact ⟨by rw [polygonRelInterior_eq, ← h1], by rw [polygonRegion_eq, ← h2]⟩

end Papers.arxiv_2411_10043
