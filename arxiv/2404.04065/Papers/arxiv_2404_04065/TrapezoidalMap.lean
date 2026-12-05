module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trapezoidal Map Combinatorics for Non-Crossing Planar Segments

This module develops the trapezoidal decomposition `𝒯(S)` of any finite subset `S` of a family
of `M` non-vertical, interior-disjoint closed segments, rays, or lines in `ℝ²`, proving the
three structural properties needed for Seidel's randomized incremental point-location DAG:

1. Disjointness of open trapezoids from all segments in `S` and uniqueness of `trapKey`.
2. At most `4` defining segments per trapezoid (`exists_defining_subset`).
3. Cardinality bound `|𝒯(S)| ≤ 5|S| + 1` (`card_trapKeys_le`) and destroyed-vs-created bound
   `|𝒯(S) \ 𝒯(insert e S)| ≤ |𝒯(insert e S) \ 𝒯(S)| + 2` (`card_destroyed_le_created_add_two`).

## Main definitions

* `PlanarSeg`, `PlanarSeg.eval`, `PlanarSeg.inDom`, `PlanarSeg.inOpenDom`, `PlanarSeg.pointSet`
* `NonCrossing`, `TrapKey`, `trapRegion`, `trapClosure`, `segXCoords`, `IsGenericFor`
* `belowSeg`, `aboveSeg`, `leftBound`, `rightBound`, `trapKey`, `trapKeys`

## Main results

* `disjoint_trapRegion_pointSet`, `trapKey_eq_of_mem_trapRegion`
* `exists_defining_subset`, `card_trapKeys_le`
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Non-Vertical Planar Segments, Rays, and Lines -/

/-- A non-vertical closed line segment, ray, or line `y = a * x + b` over `x ∈ [lo, hi]`,
where `lo = none` represents `-∞` and `hi = none` represents `+∞`. -/
@[ext]
structure PlanarSeg where
  /-- Slope `a` of `y = a * x + b`. -/
  a : ℝ
  /-- Intercept `b` of `y = a * x + b`. -/
  b : ℝ
  /-- Optional finite left `x`-endpoint (`none` for `-∞`). -/
  lo : Option ℝ
  /-- Optional finite right `x`-endpoint (`none` for `+∞`). -/
  hi : Option ℝ
  /-- Non-degeneracy: when both endpoints are finite, `lo < hi`. -/
  lo_lt_hi : ∀ l r, lo = some l → hi = some r → l < r

/-- Evaluation `y = a * x + b` along the supporting line of `s`. -/
@[expose] def PlanarSeg.eval (s : PlanarSeg) (x : ℝ) : ℝ := s.a * x + s.b

/-- Explicit affine formula for `PlanarSeg.eval`. -/
theorem PlanarSeg.eval_eq (s : PlanarSeg) (x : ℝ) : s.eval x = s.a * x + s.b := rfl

/-- Closed `x`-domain of `s`. -/
@[expose] def PlanarSeg.inDom (s : PlanarSeg) (x : ℝ) : Prop :=
  (∀ l, s.lo = some l → l ≤ x) ∧ (∀ r, s.hi = some r → x ≤ r)

/-- Endpoint characterization of `PlanarSeg.inDom`. -/
theorem PlanarSeg.inDom_iff (s : PlanarSeg) (x : ℝ) :
    s.inDom x ↔ (∀ l, s.lo = some l → l ≤ x) ∧ (∀ r, s.hi = some r → x ≤ r) := Iff.rfl

/-- Open `x`-domain of `s`. -/
@[expose] def PlanarSeg.inOpenDom (s : PlanarSeg) (x : ℝ) : Prop :=
  (∀ l, s.lo = some l → l < x) ∧ (∀ r, s.hi = some r → x < r)

/-- The point set of `s` in `ℝ × ℝ`. -/
@[expose] def PlanarSeg.pointSet (s : PlanarSeg) : Set (ℝ × ℝ) :=
  { p | s.inDom p.1 ∧ p.2 = s.eval p.1 }

/-- A finite family of `PlanarSeg`s is `NonCrossing` if distinct segments can intersect only at
shared finite endpoints (never at an interior `x` of either segment). -/
@[expose] def NonCrossing {M : ℕ} (segs : Fin M → PlanarSeg) : Prop :=
  ∀ i j : Fin M, i ≠ j → ∀ x : ℝ,
    (segs i).inDom x → (segs j).inDom x → (segs i).eval x = (segs j).eval x →
      ((segs i).lo = some x ∨ (segs i).hi = some x) ∧
      ((segs j).lo = some x ∨ (segs j).hi = some x)

/-! ### Section 2: Trapezoidal Regions and Generic Points -/

/-- Canonical 4-tuple identifying an open trapezoid in `𝒯(S)`: left/right `x`-bounds and
bottom/top bounding segments. -/
@[ext]
structure TrapKey (M : ℕ) where
  /-- Left vertical boundary `x`-coordinate (`none` for `-∞`). -/
  leftX : Option ℝ
  /-- Right vertical boundary `x`-coordinate (`none` for `+∞`). -/
  rightX : Option ℝ
  /-- Bottom bounding segment (`none` for `-∞`). -/
  bot : Option (Fin M)
  /-- Top bounding segment (`none` for `+∞`). -/
  top : Option (Fin M)

/-- The open geometric region in `ℝ × ℝ` represented by a `TrapKey`. -/
@[expose] def trapRegion {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) : Set (ℝ × ℝ) :=
  { p | (∀ l, K.leftX = some l → l < p.1) ∧
        (∀ r, K.rightX = some r → p.1 < r) ∧
        (∀ b, K.bot = some b → (segs b).eval p.1 < p.2) ∧
        (∀ t, K.top = some t → p.2 < (segs t).eval p.1) }

/-- The closed geometric region in `ℝ × ℝ` represented by a `TrapKey`. -/
@[expose] def trapClosure {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) : Set (ℝ × ℝ) :=
  { p | (∀ l, K.leftX = some l → l ≤ p.1) ∧
        (∀ r, K.rightX = some r → p.1 ≤ r) ∧
        (∀ b, K.bot = some b → (segs b).eval p.1 ≤ p.2) ∧
        (∀ t, K.top = some t → p.2 ≤ (segs t).eval p.1) }

theorem trapRegion_subset_trapClosure {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) :
    trapRegion segs K ⊆ trapClosure segs K := by
  rintro p ⟨h1, h2, h3, h4⟩
  exact ⟨fun l hl ↦ (h1 l hl).le, fun r hr ↦ (h2 r hr).le,
    fun b hb ↦ (h3 b hb).le, fun t ht ↦ (h4 t ht).le⟩

theorem isOpen_trapRegion {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) :
    IsOpen (trapRegion segs K) := by
  have heq : trapRegion segs K =
      (({ p : ℝ × ℝ | ∀ l, K.leftX = some l → l < p.1 } ∩
        { p : ℝ × ℝ | ∀ r, K.rightX = some r → p.1 < r }) ∩
       ({ p : ℝ × ℝ | ∀ b, K.bot = some b → (segs b).eval p.1 < p.2 } ∩
        { p : ℝ × ℝ | ∀ t, K.top = some t → p.2 < (segs t).eval p.1 })) := by
    ext p; simp [trapRegion, and_assoc]
  rw [heq]
  have h1 : IsOpen { p : ℝ × ℝ | ∀ l, K.leftX = some l → l < p.1 } := by
    cases K.leftX with
    | none => simp [isOpen_univ]
    | some l => simpa using isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen { p : ℝ × ℝ | ∀ r, K.rightX = some r → p.1 < r } := by
    cases K.rightX with
    | none => simp [isOpen_univ]
    | some r => simpa using isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen { p : ℝ × ℝ | ∀ b, K.bot = some b → (segs b).eval p.1 < p.2 } := by
    cases K.bot with
    | none => simp [isOpen_univ]
    | some b =>
      have hc : Continuous (fun p : ℝ × ℝ ↦ (segs b).a * p.1 + (segs b).b) := by fun_prop
      simpa [PlanarSeg.eval] using isOpen_lt hc continuous_snd
  have h4 : IsOpen { p : ℝ × ℝ | ∀ t, K.top = some t → p.2 < (segs t).eval p.1 } := by
    cases K.top with
    | none => simp [isOpen_univ]
    | some t =>
      have hc : Continuous (fun p : ℝ × ℝ ↦ (segs t).a * p.1 + (segs t).b) := by fun_prop
      simpa [PlanarSeg.eval] using isOpen_lt continuous_snd hc
  exact (h1.inter h2).inter (h3.inter h4)

theorem isClosed_trapClosure {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) :
    IsClosed (trapClosure segs K) := by
  have heq : trapClosure segs K =
      (({ p : ℝ × ℝ | ∀ l, K.leftX = some l → l ≤ p.1 } ∩
        { p : ℝ × ℝ | ∀ r, K.rightX = some r → p.1 ≤ r }) ∩
       ({ p : ℝ × ℝ | ∀ b, K.bot = some b → (segs b).eval p.1 ≤ p.2 } ∩
        { p : ℝ × ℝ | ∀ t, K.top = some t → p.2 ≤ (segs t).eval p.1 })) := by
    ext p; simp [trapClosure, and_assoc]
  rw [heq]
  have h1 : IsClosed { p : ℝ × ℝ | ∀ l, K.leftX = some l → l ≤ p.1 } := by
    cases K.leftX with
    | none => simp [isClosed_univ]
    | some l => simpa using isClosed_le continuous_const continuous_fst
  have h2 : IsClosed { p : ℝ × ℝ | ∀ r, K.rightX = some r → p.1 ≤ r } := by
    cases K.rightX with
    | none => simp [isClosed_univ]
    | some r => simpa using isClosed_le continuous_fst continuous_const
  have h3 : IsClosed { p : ℝ × ℝ | ∀ b, K.bot = some b → (segs b).eval p.1 ≤ p.2 } := by
    cases K.bot with
    | none => simp [isClosed_univ]
    | some b =>
      have hc : Continuous (fun p : ℝ × ℝ ↦ (segs b).a * p.1 + (segs b).b) := by fun_prop
      simpa [PlanarSeg.eval] using isClosed_le hc continuous_snd
  have h4 : IsClosed { p : ℝ × ℝ | ∀ t, K.top = some t → p.2 ≤ (segs t).eval p.1 } := by
    cases K.top with
    | none => simp [isClosed_univ]
    | some t =>
      have hc : Continuous (fun p : ℝ × ℝ ↦ (segs t).a * p.1 + (segs t).b) := by fun_prop
      simpa [PlanarSeg.eval] using isClosed_le continuous_snd hc
  exact (h1.inter h2).inter (h3.inter h4)

private lemma convex_comb_lt {c d e u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (h1 : c < d) (h2 : c < e) : c < u * d + v * e := by
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv; subst huv; simpa using h2
  · have : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
    linarith [mul_lt_mul_of_pos_left h1 hu', mul_le_mul_of_nonneg_left h2.le hv]

private lemma eval_convex_comb (s : PlanarSeg) {x y u v : ℝ} (huv : u + v = 1) :
    s.eval (u * x + v * y) = u * s.eval x + v * s.eval y := by
  simp only [PlanarSeg.eval]
  have : s.b = (u + v) * s.b := by rw [huv, one_mul]
  linarith

theorem convex_trapRegion {M : ℕ} (segs : Fin M → PlanarSeg) (K : TrapKey M) :
    Convex ℝ (trapRegion segs K) := by
  intro p hp q hq u v hu hv huv
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  refine ⟨fun l hl ↦ convex_comb_lt hu hv huv (hp1 l hl) (hq1 l hl),
    fun r hr ↦ by
      have := convex_comb_lt hu hv huv (neg_lt_neg (hp2 r hr)) (neg_lt_neg (hq2 r hr))
      change u * p.1 + v * q.1 < r; linarith,
    fun b hb ↦ by
      change (segs b).eval (u * p.1 + v * q.1) < u * p.2 + v * q.2
      rw [eval_convex_comb _ huv]
      have := convex_comb_lt hu hv huv (sub_pos.mpr (hp3 b hb)) (sub_pos.mpr (hq3 b hb))
      linarith,
    fun t ht ↦ by
      change u * p.2 + v * q.2 < (segs t).eval (u * p.1 + v * q.1)
      rw [eval_convex_comb _ huv]
      have := convex_comb_lt hu hv huv (sub_pos.mpr (hp4 t ht)) (sub_pos.mpr (hq4 t ht))
      linarith⟩

/-- Finite endpoint `x`-coordinates of all segments in `S`. -/
@[expose] noncomputable def segXCoords {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) :
    Finset ℝ := by
  classical
  exact S.biUnion fun i ↦ (segs i).lo.toFinset ∪ (segs i).hi.toFinset

/-- A point `p ∈ ℝ²` is generic for `S` if its `x`-coordinate is not an endpoint `x`-coordinate
of any segment in `S` and `p` does not lie on any segment in `S`. -/
@[expose] def IsGenericFor {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : Prop :=
  p.1 ∉ segXCoords segs S ∧ ∀ i ∈ S, ¬ ((segs i).inDom p.1 ∧ p.2 = (segs i).eval p.1)

theorem IsGenericFor.mono {M : ℕ} {segs : Fin M → PlanarSeg} {S T : Finset (Fin M)}
    (hST : S ⊆ T) {p : ℝ × ℝ} (hp : IsGenericFor segs T p) : IsGenericFor segs S p :=
  ⟨fun hx ↦ hp.1 (Finset.biUnion_subset_biUnion_of_subset_left _ hST hx),
   fun i hi ↦ hp.2 i (hST hi)⟩

theorem mem_segXCoords_of_lo {M : ℕ} (segs : Fin M → PlanarSeg) {S : Finset (Fin M)}
    {i : Fin M} (hi : i ∈ S) {l : ℝ} (hl : (segs i).lo = some l) :
    l ∈ segXCoords segs S := by
  classical
  simp only [segXCoords, Finset.mem_biUnion, Finset.mem_union, Option.mem_toFinset]
  exact ⟨i, hi, Or.inl hl⟩

theorem mem_segXCoords_of_hi {M : ℕ} (segs : Fin M → PlanarSeg) {S : Finset (Fin M)}
    {i : Fin M} (hi : i ∈ S) {r : ℝ} (hr : (segs i).hi = some r) :
    r ∈ segXCoords segs S := by
  classical
  simp only [segXCoords, Finset.mem_biUnion, Finset.mem_union, Option.mem_toFinset]
  exact ⟨i, hi, Or.inr hr⟩

theorem eval_ne_of_nonCrossing_of_notMem_xCoords {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {i j : Fin M} (hi : i ∈ S) (_hj : j ∈ S)
    (hne : i ≠ j) {x : ℝ} (hx : x ∉ segXCoords segs S)
    (hdi : (segs i).inDom x) (hdj : (segs j).inDom x) :
    (segs i).eval x ≠ (segs j).eval x := by
  intro heq
  rcases (hnc i j hne x hdi hdj heq).1 with hlo | hhi
  · exact hx (mem_segXCoords_of_lo segs hi hlo)
  · exact hx (mem_segXCoords_of_hi segs hi hhi)

/-- The segment in `S` immediately below `p = (x, y)` (maximizing `eval x` below `y`). -/
noncomputable def belowSeg {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : Option (Fin M) := by
  classical
  let A := S.filter fun i ↦ (segs i).inDom p.1 ∧ (segs i).eval p.1 < p.2
  exact if hA : A.Nonempty then
    some (Classical.choose (Finset.exists_max_image A (fun i ↦ (segs i).eval p.1) hA))
  else none

/-- The segment in `S` immediately above `p = (x, y)` (minimizing `eval x` above `y`). -/
noncomputable def aboveSeg {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : Option (Fin M) := by
  classical
  let A := S.filter fun i ↦ (segs i).inDom p.1 ∧ p.2 < (segs i).eval p.1
  exact if hA : A.Nonempty then
    some (Classical.choose (Finset.exists_min_image A (fun i ↦ (segs i).eval p.1) hA))
  else none

theorem belowSeg_spec {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {p : ℝ × ℝ} {b : Fin M} (hb : belowSeg segs S p = some b) :
    b ∈ S ∧ (segs b).inDom p.1 ∧ (segs b).eval p.1 < p.2 ∧
      ∀ i ∈ S, (segs i).inDom p.1 → (segs i).eval p.1 < p.2 →
        (segs i).eval p.1 ≤ (segs b).eval p.1 := by
  classical
  simp only [belowSeg] at hb
  split_ifs at hb with hA
  injection hb with heq
  subst heq
  have hch := Classical.choose_spec
    (Finset.exists_max_image (S.filter fun i ↦ (segs i).inDom p.1 ∧ (segs i).eval p.1 < p.2)
      (fun i ↦ (segs i).eval p.1) hA)
  have hmem := Finset.mem_filter.mp hch.1
  exact ⟨hmem.1, hmem.2.1, hmem.2.2, fun i hi hd hlt ↦
    hch.2 i (Finset.mem_filter.mpr ⟨hi, hd, hlt⟩)⟩

theorem belowSeg_eq_none_iff {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {p : ℝ × ℝ} :
    belowSeg segs S p = none ↔ ∀ i ∈ S, (segs i).inDom p.1 → p.2 ≤ (segs i).eval p.1 := by
  classical
  simp only [belowSeg]
  split_ifs with hA
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := hA
    have h := Finset.mem_filter.mp hi
    exact ⟨i, h.1, h.2.1, not_le.mpr h.2.2⟩
  · simp only [true_iff]
    intro i hi hd
    by_contra hlt; push Not at hlt
    exact hA ⟨i, Finset.mem_filter.mpr ⟨hi, hd, hlt⟩⟩

theorem aboveSeg_spec {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {p : ℝ × ℝ} {t : Fin M} (ht : aboveSeg segs S p = some t) :
    t ∈ S ∧ (segs t).inDom p.1 ∧ p.2 < (segs t).eval p.1 ∧
      ∀ i ∈ S, (segs i).inDom p.1 → p.2 < (segs i).eval p.1 →
        (segs t).eval p.1 ≤ (segs i).eval p.1 := by
  classical
  simp only [aboveSeg] at ht
  split_ifs at ht with hA
  injection ht with heq
  subst heq
  have hch := Classical.choose_spec
    (Finset.exists_min_image (S.filter fun i ↦ (segs i).inDom p.1 ∧ p.2 < (segs i).eval p.1)
      (fun i ↦ (segs i).eval p.1) hA)
  have hmem := Finset.mem_filter.mp hch.1
  exact ⟨hmem.1, hmem.2.1, hmem.2.2, fun i hi hd hlt ↦
    hch.2 i (Finset.mem_filter.mpr ⟨hi, hd, hlt⟩)⟩

theorem aboveSeg_eq_none_iff {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {p : ℝ × ℝ} :
    aboveSeg segs S p = none ↔ ∀ i ∈ S, (segs i).inDom p.1 → (segs i).eval p.1 ≤ p.2 := by
  classical
  simp only [aboveSeg]
  split_ifs with hA
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := hA
    have h := Finset.mem_filter.mp hi
    exact ⟨i, h.1, h.2.1, not_le.mpr h.2.2⟩
  · simp only [true_iff]
    intro i hi hd
    by_contra hlt; push Not at hlt
    exact hA ⟨i, Finset.mem_filter.mpr ⟨hi, hd, hlt⟩⟩

/-- If `S ⊆ T`, `p` is generic for `S`, and `belowSeg segs T p = some ib` with `ib ∈ S`, then
`belowSeg segs S p = some ib`. -/
theorem belowSeg_eq_of_subset_mem {M : ℕ} {segs : Fin M → PlanarSeg} (hnc : NonCrossing segs)
    {S T : Finset (Fin M)} (hST : S ⊆ T) {p : ℝ × ℝ} (hpS : IsGenericFor segs S p) {ib : Fin M}
    (hbT : belowSeg segs T p = some ib) (hibS : ib ∈ S) : belowSeg segs S p = some ib := by
  cases hbS : belowSeg segs S p with
  | none =>
    linarith [belowSeg_eq_none_iff.mp hbS ib hibS (belowSeg_spec hbT).2.1,
      (belowSeg_spec hbT).2.2.1]
  | some b0 =>
    congr 1; by_contra hne
    have h1 := (belowSeg_spec hbT).2.2.2 b0 (hST (belowSeg_spec hbS).1)
      (belowSeg_spec hbS).2.1 (belowSeg_spec hbS).2.2.1
    have h2 := (belowSeg_spec hbS).2.2.2 ib hibS (belowSeg_spec hbT).2.1 (belowSeg_spec hbT).2.2.1
    exact eval_ne_of_nonCrossing_of_notMem_xCoords hnc (belowSeg_spec hbS).1 hibS hne hpS.1
      (belowSeg_spec hbS).2.1 (belowSeg_spec hbT).2.1 (le_antisymm h1 h2)

/-- Symmetric version of `belowSeg_eq_of_subset_mem` for `aboveSeg`. -/
theorem aboveSeg_eq_of_subset_mem {M : ℕ} {segs : Fin M → PlanarSeg} (hnc : NonCrossing segs)
    {S T : Finset (Fin M)} (hST : S ⊆ T) {p : ℝ × ℝ} (hpS : IsGenericFor segs S p) {it : Fin M}
    (htT : aboveSeg segs T p = some it) (hitS : it ∈ S) : aboveSeg segs S p = some it := by
  cases htS : aboveSeg segs S p with
  | none =>
    linarith [aboveSeg_eq_none_iff.mp htS it hitS (aboveSeg_spec htT).2.1,
      (aboveSeg_spec htT).2.2.1]
  | some t0 =>
    congr 1; by_contra hne
    have h1 := (aboveSeg_spec htT).2.2.2 t0 (hST (aboveSeg_spec htS).1)
      (aboveSeg_spec htS).2.1 (aboveSeg_spec htS).2.2.1
    have h2 := (aboveSeg_spec htS).2.2.2 it hitS (aboveSeg_spec htT).2.1 (aboveSeg_spec htT).2.2.1
    exact eval_ne_of_nonCrossing_of_notMem_xCoords hnc (aboveSeg_spec htS).1 hitS hne hpS.1
      (aboveSeg_spec htS).2.1 (aboveSeg_spec htT).2.1 (le_antisymm h2 h1)

/-- Predicate asserting that `x'` is a left vertical obstacle for the corridor `(b, t)` at `x`. -/
@[expose] def IsLeftObstacle {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (b t : Option (Fin M)) (x x' : ℝ) : Prop :=
  x' < x ∧ (
    (∃ ib, b = some ib ∧ (segs ib).lo = some x') ∨
    (∃ it, t = some it ∧ (segs it).lo = some x') ∨
    (∃ k ∈ S, ((segs k).lo = some x' ∨ (segs k).hi = some x') ∧
      (∀ ib, b = some ib → (segs ib).eval x' < (segs k).eval x') ∧
      (∀ it, t = some it → (segs k).eval x' < (segs it).eval x')))

/-- Predicate asserting that `x'` is a right vertical obstacle for the corridor `(b, t)` at `x`. -/
@[expose] def IsRightObstacle {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (b t : Option (Fin M)) (x x' : ℝ) : Prop :=
  x < x' ∧ (
    (∃ ib, b = some ib ∧ (segs ib).hi = some x') ∨
    (∃ it, t = some it ∧ (segs it).hi = some x') ∨
    (∃ k ∈ S, ((segs k).lo = some x' ∨ (segs k).hi = some x') ∧
      (∀ ib, b = some ib → (segs ib).eval x' < (segs k).eval x') ∧
      (∀ it, t = some it → (segs k).eval x' < (segs it).eval x')))

/-- Left vertical boundary of the trapezoid of `𝒯(S)` containing `p`. -/
noncomputable def leftBound {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : Option ℝ := by
  classical
  let b := belowSeg segs S p
  let t := aboveSeg segs S p
  let L := (segXCoords segs S).filter (IsLeftObstacle segs S b t p.1)
  exact if hL : L.Nonempty then some (L.max' hL) else none

/-- Right vertical boundary of the trapezoid of `𝒯(S)` containing `p`. -/
noncomputable def rightBound {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : Option ℝ := by
  classical
  let b := belowSeg segs S p
  let t := aboveSeg segs S p
  let R := (segXCoords segs S).filter (IsRightObstacle segs S b t p.1)
  exact if hR : R.Nonempty then some (R.min' hR) else none

/-- The trapezoid key `τ(S, p) ∈ TrapKey M` containing a generic point `p`. -/
@[expose] noncomputable def trapKey {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (p : ℝ × ℝ) : TrapKey M :=
  ⟨leftBound segs S p, rightBound segs S p, belowSeg segs S p, aboveSeg segs S p⟩

/-- Empty-subset specialization of `segXCoords`. -/
@[simp]
theorem segXCoords_empty {M : ℕ} (segs : Fin M → PlanarSeg) : segXCoords segs ∅ = ∅ := by
  simp [segXCoords]

/-- Left-bound projection of `trapKey`. -/
theorem trapKey_leftX {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) (p : ℝ × ℝ) :
    (trapKey segs S p).leftX = leftBound segs S p := rfl

/-- Right-bound projection of `trapKey`. -/
theorem trapKey_rightX {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) (p : ℝ × ℝ) :
    (trapKey segs S p).rightX = rightBound segs S p := rfl

/-- Bottom-segment projection of `trapKey`. -/
theorem trapKey_bot {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) (p : ℝ × ℝ) :
    (trapKey segs S p).bot = belowSeg segs S p := rfl

/-- Top-segment projection of `trapKey`. -/
theorem trapKey_top {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) (p : ℝ × ℝ) :
    (trapKey segs S p).top = aboveSeg segs S p := rfl

/-- Non-crossing order preservation on an interval where both segments are defined. -/
theorem eval_lt_of_nonCrossing_interval {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {i j : Fin M} (hne : i ≠ j) {x₁ x₂ : ℝ}
    (hi1 : (segs i).inDom x₁) (hi2 : (segs i).inDom x₂)
    (hj1 : (segs j).inDom x₁) (hj2 : (segs j).inDom x₂)
    (hlt : (segs i).eval x₁ < (segs j).eval x₁) :
    (segs i).eval x₂ ≤ (segs j).eval x₂ := by
  by_contra hgt; push Not at hgt
  let d1 : ℝ := (segs j).eval x₁ - (segs i).eval x₁
  let d2 : ℝ := (segs i).eval x₂ - (segs j).eval x₂
  have hd1 : 0 < d1 := sub_pos.mpr hlt
  have hd2 : 0 < d2 := sub_pos.mpr hgt
  let θ : ℝ := d1 / (d1 + d2)
  have hθ0 : 0 < θ := div_pos hd1 (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let xs : ℝ := (1 - θ) * x₁ + θ * x₂
  have hxs_between : (x₁ < xs ∧ xs < x₂) ∨ (x₂ < xs ∧ xs < x₁) := by
    rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · linarith
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  have hdom_conv : ∀ (s : PlanarSeg), s.inDom x₁ → s.inDom x₂ → s.inOpenDom xs := by
    intro s hs1 hs2
    refine ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · have := hs1.1 l hl; have := hs2.1 l hl
      rcases hxs_between with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have := hs1.2 r hr; have := hs2.2 r hr
      rcases hxs_between with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hi_open := hdom_conv (segs i) hi1 hi2
  have hj_open := hdom_conv (segs j) hj1 hj2
  have hi_dom : (segs i).inDom xs :=
    ⟨fun l hl ↦ (hi_open.1 l hl).le, fun r hr ↦ (hi_open.2 r hr).le⟩
  have hj_dom : (segs j).inDom xs :=
    ⟨fun l hl ↦ (hj_open.1 l hl).le, fun r hr ↦ (hj_open.2 r hr).le⟩
  have heq : (segs i).eval xs = (segs j).eval xs := by
    have hdiff : (segs j).eval xs - (segs i).eval xs = (1 - θ) * d1 - θ * d2 := by
      simp only [PlanarSeg.eval, xs, d1, d2]; ring
    have h0 : (1 - θ) * d1 - θ * d2 = 0 := by
      dsimp only [θ]; field_simp [show d1 + d2 ≠ 0 by linarith]; ring
    linarith
  rcases (hnc i j hne xs hi_dom hj_dom heq).1 with hlo | hhi
  · exact (hi_open.1 xs hlo).ne rfl
  · exact (hi_open.2 xs hhi).ne rfl

theorem leftBound_spec {M : ℕ} {segs : Fin M → PlanarSeg}
    {S : Finset (Fin M)} {p : ℝ × ℝ} {l : ℝ} (hl : leftBound segs S p = some l) :
    l ∈ segXCoords segs S ∧ l < p.1 ∧
      IsLeftObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1 l := by
  classical
  simp only [leftBound] at hl
  split_ifs at hl with hL
  injection hl with heq; subst heq
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hL)
  exact ⟨hmem.1, hmem.2.1, hmem.2⟩

theorem rightBound_spec {M : ℕ} {segs : Fin M → PlanarSeg}
    {S : Finset (Fin M)} {p : ℝ × ℝ} {r : ℝ} (hr : rightBound segs S p = some r) :
    r ∈ segXCoords segs S ∧ p.1 < r ∧
      IsRightObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1 r := by
  classical
  simp only [rightBound] at hr
  split_ifs at hr with hR
  injection hr with heq; subst heq
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hR)
  exact ⟨hmem.1, hmem.2.1, hmem.2⟩

theorem le_leftBound_of_obstacle {M : ℕ} {segs : Fin M → PlanarSeg}
    {S : Finset (Fin M)} {p : ℝ × ℝ} {x' : ℝ}
    (hx' : x' ∈ segXCoords segs S)
    (hob : IsLeftObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1 x') :
    ∃ l, leftBound segs S p = some l ∧ x' ≤ l := by
  classical
  have hmem : x' ∈ (segXCoords segs S).filter
      (IsLeftObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1) :=
    Finset.mem_filter.mpr ⟨hx', hob⟩
  have hne : ((segXCoords segs S).filter
      (IsLeftObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1)).Nonempty :=
    ⟨x', hmem⟩
  exact ⟨_, by simp only [leftBound, hne, ↓reduceDIte], Finset.le_max' _ x' hmem⟩

theorem rightBound_le_of_obstacle {M : ℕ} {segs : Fin M → PlanarSeg}
    {S : Finset (Fin M)} {p : ℝ × ℝ} {x' : ℝ}
    (hx' : x' ∈ segXCoords segs S)
    (hob : IsRightObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1 x') :
    ∃ r, rightBound segs S p = some r ∧ r ≤ x' := by
  classical
  have hmem : x' ∈ (segXCoords segs S).filter
      (IsRightObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1) :=
    Finset.mem_filter.mpr ⟨hx', hob⟩
  have hne : ((segXCoords segs S).filter
      (IsRightObstacle segs S (belowSeg segs S p) (aboveSeg segs S p) p.1)).Nonempty :=
    ⟨x', hmem⟩
  exact ⟨_, by simp only [rightBound, hne, ↓reduceDIte], Finset.min'_le _ x' hmem⟩

/-- Every generic point `p` lies in its own open trapezoid `trapRegion segs (trapKey segs S p)`. -/
theorem mem_trapRegion_self {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {p : ℝ × ℝ} : p ∈ trapRegion segs (trapKey segs S p) :=
  ⟨fun _ hl ↦ (leftBound_spec hl).2.1, fun _ hr ↦ (rightBound_spec hr).2.1,
   fun _ hb ↦ (belowSeg_spec hb).2.2.1, fun _ ht ↦ (aboveSeg_spec ht).2.2.1⟩

/-- Helper: at ANY `x'` strictly inside `(leftBound, rightBound)`, both `belowSeg` and `aboveSeg`
contain `x'` in their open domains and satisfy `below(x') < above(x')`. -/
theorem trapRegion_vertical_nonempty {M : ℕ} {segs : Fin M → PlanarSeg} (hnc : NonCrossing segs)
    {S : Finset (Fin M)} {p : ℝ × ℝ} (hp : IsGenericFor segs S p) {x' : ℝ}
    (hxl : ∀ l, leftBound segs S p = some l → l < x')
    (hxr : ∀ r, rightBound segs S p = some r → x' < r) :
    (∀ ib, belowSeg segs S p = some ib → (segs ib).inOpenDom x') ∧
    (∀ it, aboveSeg segs S p = some it → (segs it).inOpenDom x') ∧
    (∀ ib it, belowSeg segs S p = some ib → aboveSeg segs S p = some it →
      (segs ib).eval x' < (segs it).eval x') ∧
    ∃ y', (x', y') ∈ trapRegion segs (trapKey segs S p) := by
  have hb_dom : ∀ ib, belowSeg segs S p = some ib → (segs ib).inOpenDom x' := fun ib hb ↦ by
    obtain ⟨hbS, hbd, -, -⟩ := belowSeg_spec hb
    refine ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · have hlt : l < p.1 := lt_of_le_of_ne (hbd.1 l hl) fun heq ↦
        hp.1 (heq ▸ mem_segXCoords_of_lo segs hbS hl)
      obtain ⟨l0, hl0, hle⟩ := le_leftBound_of_obstacle (mem_segXCoords_of_lo segs hbS hl)
        ⟨hlt, Or.inl ⟨ib, hb, hl⟩⟩
      exact lt_of_le_of_lt hle (hxl l0 hl0)
    · have hlt : p.1 < r := lt_of_le_of_ne (hbd.2 r hr) fun heq ↦
        hp.1 (heq.symm ▸ mem_segXCoords_of_hi segs hbS hr)
      obtain ⟨r0, hr0, hle⟩ := rightBound_le_of_obstacle (mem_segXCoords_of_hi segs hbS hr)
        ⟨hlt, Or.inl ⟨ib, hb, hr⟩⟩
      exact lt_of_lt_of_le (hxr r0 hr0) hle
  have ht_dom : ∀ it, aboveSeg segs S p = some it → (segs it).inOpenDom x' := fun it ht ↦ by
    obtain ⟨htS, htd, -, -⟩ := aboveSeg_spec ht
    refine ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · have hlt : l < p.1 := lt_of_le_of_ne (htd.1 l hl) fun heq ↦
        hp.1 (heq ▸ mem_segXCoords_of_lo segs htS hl)
      obtain ⟨l0, hl0, hle⟩ := le_leftBound_of_obstacle (mem_segXCoords_of_lo segs htS hl)
        ⟨hlt, Or.inr (Or.inl ⟨it, ht, hl⟩)⟩
      exact lt_of_le_of_lt hle (hxl l0 hl0)
    · have hlt : p.1 < r := lt_of_le_of_ne (htd.2 r hr) fun heq ↦
        hp.1 (heq.symm ▸ mem_segXCoords_of_hi segs htS hr)
      obtain ⟨r0, hr0, hle⟩ := rightBound_le_of_obstacle (mem_segXCoords_of_hi segs htS hr)
        ⟨hlt, Or.inr (Or.inl ⟨it, ht, hr⟩)⟩
      exact lt_of_lt_of_le (hxr r0 hr0) hle
  have hbt : ∀ ib it, belowSeg segs S p = some ib → aboveSeg segs S p = some it →
      (segs ib).eval x' < (segs it).eval x' := fun ib it hb ht ↦ by
    have h1 := (belowSeg_spec hb).2.1; have h2 := (aboveSeg_spec ht).2.1
    have hbo := hb_dom ib hb; have hto := ht_dom it ht
    have hbi : (segs ib).inDom x' := ⟨fun l hl ↦ (hbo.1 l hl).le, fun r hr ↦ (hbo.2 r hr).le⟩
    have hti : (segs it).inDom x' := ⟨fun l hl ↦ (hto.1 l hl).le, fun r hr ↦ (hto.2 r hr).le⟩
    have hne : ib ≠ it := fun h ↦ by
      subst h; linarith [(belowSeg_spec hb).2.2.1, (aboveSeg_spec ht).2.2.1]
    have hle := eval_lt_of_nonCrossing_interval hnc hne h1 hbi h2 hti
      (lt_trans (belowSeg_spec hb).2.2.1 (aboveSeg_spec ht).2.2.1)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases (hnc ib it hne x' hbi hti heq).1 with hlo | hhi
    · exact (hbo.1 x' hlo).ne rfl
    · exact (hbo.2 x' hhi).ne rfl
  refine ⟨hb_dom, ht_dom, hbt, ?_⟩
  cases hb : belowSeg segs S p with
  | none =>
    cases ht : aboveSeg segs S p with
    | none => exact ⟨0, hxl, hxr, fun _ h ↦ by simp [trapKey, hb] at h,
        fun _ h ↦ by simp [trapKey, ht] at h⟩
    | some it => exact ⟨(segs it).eval x' - 1, hxl, hxr, fun _ h ↦ by simp [trapKey, hb] at h,
        fun t' ht' ↦ by simp only [trapKey, ht, Option.some.injEq] at ht'; subst ht'; linarith⟩
  | some ib =>
    cases ht : aboveSeg segs S p with
    | none => exact ⟨(segs ib).eval x' + 1, hxl, hxr,
        fun b' hb' ↦ by simp only [trapKey, hb, Option.some.injEq] at hb'; subst hb'; linarith,
        fun _ h ↦ by simp [trapKey, ht] at h⟩
    | some it =>
      have hlt := hbt ib it hb ht
      exact ⟨((segs ib).eval x' + (segs it).eval x') / 2, hxl, hxr,
        fun b' hb' ↦ by simp only [trapKey, hb, Option.some.injEq] at hb'; subst hb'; linarith,
        fun t' ht' ↦ by simp only [trapKey, ht, Option.some.injEq] at ht'; subst ht'; linarith⟩

/-- Continuity box to the right of a vertical boundary point `(xL, yL)` lying strictly between
`bot` and `top` of a trapezoid with `leftX = some xL`. -/
theorem trapRegion_right_of_vert_pt {M : ℕ} {segs : Fin M → PlanarSeg}
    {S : Finset (Fin M)} {p : ℝ × ℝ} {xL yL : ℝ}
    (hxl : leftBound segs S p = some xL)
    (hkb : ∀ ib, belowSeg segs S p = some ib → (segs ib).eval xL < yL)
    (hkt : ∀ it, aboveSeg segs S p = some it → yL < (segs it).eval xL) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo xL (xL + δ), ∀ y ∈ Set.Ioo (yL - δ) (yL + δ),
      (x, y) ∈ trapRegion segs (trapKey segs S p) := by
  have hxr : ∃ δr > 0, ∀ r, rightBound segs S p = some r → xL + δr < r := by
    cases hr : rightBound segs S p with
    | none => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | some r =>
      have h1 := (leftBound_spec hxl).2.1; have h2 := (rightBound_spec hr).2.1
      exact ⟨(r - xL) / 2, by linarith, fun r' hr' ↦ by injection hr' with h; subst h; linarith⟩
  have hb_g : ∃ δb > 0, ∀ ib, belowSeg segs S p = some ib →
      ∀ x ∈ Set.Ioo xL (xL + δb), (segs ib).eval x < yL - δb := by
    cases hb : belowSeg segs S p with
    | none => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | some ib =>
      let δb := (yL - (segs ib).eval xL) / (2 * (|(segs ib).a| + 2))
      refine ⟨δb, div_pos (sub_pos.mpr (hkb ib hb)) (by positivity), fun ib' hib' x hx ↦ ?_⟩
      injection hib' with h; subst h
      have hev : (segs ib).eval x = (segs ib).eval xL + (segs ib).a * (x - xL) := by
        simp [PlanarSeg.eval]; ring
      rw [hev]
      have hdx0 : 0 < x - xL := sub_pos.mpr hx.1
      have hdx : x - xL < δb := by linarith [hx.2]
      have h1 : (segs ib).a * (x - xL) ≤ |(segs ib).a| * δb :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hdx0.le)
          (mul_le_mul_of_nonneg_left hdx.le (abs_nonneg _))
      have h2 : |(segs ib).a| * δb + 2 * δb = (yL - (segs ib).eval xL) / 2 := by
        have hne : |(segs ib).a| + 2 ≠ 0 := by positivity
        dsimp only [δb]; field_simp [hne]
      linarith [hkb ib hb]
  have ht_g : ∃ δt > 0, ∀ it, aboveSeg segs S p = some it →
      ∀ x ∈ Set.Ioo xL (xL + δt), yL + δt < (segs it).eval x := by
    cases ht : aboveSeg segs S p with
    | none => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | some it =>
      let δt := ((segs it).eval xL - yL) / (2 * (|(segs it).a| + 2))
      refine ⟨δt, div_pos (sub_pos.mpr (hkt it ht)) (by positivity), fun it' hit' x hx ↦ ?_⟩
      injection hit' with h; subst h
      have hev : (segs it).eval x = (segs it).eval xL + (segs it).a * (x - xL) := by
        simp [PlanarSeg.eval]; ring
      rw [hev]
      have hdx0 : 0 < x - xL := sub_pos.mpr hx.1
      have hdx : x - xL < δt := by linarith [hx.2]
      have h1 : -(|(segs it).a| * δt) ≤ (segs it).a * (x - xL) := by
        have := neg_abs_le (segs it).a
        have := mul_le_mul_of_nonneg_left hdx.le (abs_nonneg (segs it).a)
        nlinarith
      have h2 : |(segs it).a| * δt + 2 * δt = ((segs it).eval xL - yL) / 2 := by
        have hne : |(segs it).a| + 2 ≠ 0 := by positivity
        dsimp only [δt]; field_simp [hne]
      linarith [hkt it ht]
  obtain ⟨δr, hδr, hrr⟩ := hxr
  obtain ⟨δb, hδb, hbb⟩ := hb_g
  obtain ⟨δt, hδt, htt⟩ := ht_g
  let δ := min δr (min δb δt)
  have hδr' : δ ≤ δr := min_le_left _ _
  have hδb' : δ ≤ δb := (min_le_right _ _).trans (min_le_left _ _)
  have hδt' : δ ≤ δt := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min hδr (lt_min hδb hδt), fun x hx y hy ↦ ?_⟩
  refine ⟨fun l hl ↦ by simp only [trapKey, hxl, Option.some.injEq] at hl; linarith [hx.1],
    fun r hr ↦ lt_of_le_of_lt (by linarith [hx.2]) (hrr r hr),
    fun ib hb ↦ by have := hbb ib hb x ⟨hx.1, by linarith [hx.2]⟩; linarith [hy.1],
    fun it ht ↦ by have := htt it ht x ⟨hx.1, by linarith [hx.2]⟩; linarith [hy.2]⟩

/-- Property A: No segment in `S` intersects an open trapezoid of `𝒯(S)`. -/
theorem disjoint_trapRegion_pointSet {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {p q : ℝ × ℝ}
    (hp : IsGenericFor segs S p) (hq : q ∈ trapRegion segs (trapKey segs S p))
    {k : Fin M} (hk : k ∈ S) : q ∉ (segs k).pointSet := by
  rintro ⟨hkdom, hqy⟩
  rcases hq with ⟨hql, hqr, hqb, hqt⟩
  have hbt := trapRegion_vertical_nonempty hnc hp hql hqr
  have hkb : ∀ b, belowSeg segs S p = some b → k ≠ b := fun b hb heq ↦ by
    subst heq; linarith [hqb k hb]
  have hkt : ∀ t, aboveSeg segs S p = some t → k ≠ t := fun t ht heq ↦ by
    subst heq; linarith [hqt k ht]
  have hbetween : ∀ x', (segs k).inDom x' →
      ((q.1 ≤ x' ∧ x' ≤ p.1) ∨ (p.1 ≤ x' ∧ x' ≤ q.1)) →
      (∀ ib, belowSeg segs S p = some ib → (segs ib).eval x' < (segs k).eval x') ∧
      (∀ it, aboveSeg segs S p = some it → (segs k).eval x' < (segs it).eval x') := by
    intro x' hkx' hmid
    have hxl' : ∀ l, leftBound segs S p = some l → l < x' := fun l hl ↦ by
      have hlp := (leftBound_spec hl).2.1; have hlq := hql l hl
      rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hxr' : ∀ r, rightBound segs S p = some r → x' < r := fun r hr ↦ by
      have hpr := (rightBound_spec hr).2.1; have hqr' := hqr r hr
      rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hbt' := trapRegion_vertical_nonempty hnc hp hxl' hxr'
    constructor
    · intro ib hb
      have hbd1 : (segs ib).inDom q.1 :=
        ⟨fun l hl ↦ ((hbt.1 ib hb).1 l hl).le, fun r hr ↦ ((hbt.1 ib hb).2 r hr).le⟩
      have hbd2 : (segs ib).inDom x' :=
        ⟨fun l hl ↦ ((hbt'.1 ib hb).1 l hl).le, fun r hr ↦ ((hbt'.1 ib hb).2 r hr).le⟩
      have hle := eval_lt_of_nonCrossing_interval hnc (hkb ib hb).symm hbd1 hbd2 hkdom hkx'
        (by rw [← hqy]; exact hqb ib hb)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases (hnc ib k (hkb ib hb).symm x' hbd2 hkx' heq).1 with hlo | hhi
      · exact ((hbt'.1 ib hb).1 x' hlo).ne rfl
      · exact ((hbt'.1 ib hb).2 x' hhi).ne rfl
    · intro it ht
      have htd1 : (segs it).inDom q.1 :=
        ⟨fun l hl ↦ ((hbt.2.1 it ht).1 l hl).le, fun r hr ↦ ((hbt.2.1 it ht).2 r hr).le⟩
      have htd2 : (segs it).inDom x' :=
        ⟨fun l hl ↦ ((hbt'.2.1 it ht).1 l hl).le, fun r hr ↦ ((hbt'.2.1 it ht).2 r hr).le⟩
      have hle := eval_lt_of_nonCrossing_interval hnc (hkt it ht) hkdom hkx' htd1 htd2
        (by rw [← hqy]; exact hqt it ht)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases (hnc k it (hkt it ht) x' hkx' htd2 heq).2 with hlo | hhi
      · exact ((hbt'.2.1 it ht).1 x' hlo).ne rfl
      · exact ((hbt'.2.1 it ht).2 x' hhi).ne rfl
  by_cases hkp : (segs k).inDom p.1
  · have hb_lt := (hbetween p.1 hkp (by rcases le_total q.1 p.1 with h | h <;> simp [h])).1
    have ht_lt := (hbetween p.1 hkp (by rcases le_total q.1 p.1 with h | h <;> simp [h])).2
    have hne_p : p.2 ≠ (segs k).eval p.1 := fun heq ↦ hp.2 k hk ⟨hkp, heq⟩
    rcases lt_or_gt_of_ne hne_p with hlt | hgt
    · cases ht : aboveSeg segs S p with
      | none => linarith [aboveSeg_eq_none_iff.mp ht k hk hkp]
      | some t => linarith [(aboveSeg_spec ht).2.2.2 k hk hkp hlt, ht_lt t ht]
    · cases hb : belowSeg segs S p with
      | none => linarith [belowSeg_eq_none_iff.mp hb k hk hkp]
      | some b => linarith [(belowSeg_spec hb).2.2.2 k hk hkp hgt, hb_lt b hb]
  · simp only [PlanarSeg.inDom, not_and_or, not_forall, not_le] at hkp
    rcases hkp with ⟨l, hl, hlp⟩ | ⟨r, hr, hpr⟩
    · have hlq : l ≤ q.1 := hkdom.1 l hl
      have hdom_l : (segs k).inDom l :=
        ⟨fun l' hl' ↦ by rw [hl] at hl'; injection hl' with h; exact h.symm.le,
         fun r' hr' ↦ ((segs k).lo_lt_hi l r' hl hr').le⟩
      have hbt_l := hbetween l hdom_l (Or.inr ⟨hlp.le, hlq⟩)
      obtain ⟨r0, hr0, hle⟩ := rightBound_le_of_obstacle (mem_segXCoords_of_lo segs hk hl)
        ⟨hlp, Or.inr (Or.inr ⟨k, hk, Or.inl hl, hbt_l.1, hbt_l.2⟩)⟩
      linarith [hqr r0 hr0]
    · have hqr' : q.1 ≤ r := hkdom.2 r hr
      have hdom_r : (segs k).inDom r :=
        ⟨fun l' hl' ↦ ((segs k).lo_lt_hi l' r hl' hr).le,
         fun r' hr' ↦ by rw [hr] at hr'; injection hr' with h; exact h.le⟩
      have hbt_r := hbetween r hdom_r (Or.inl ⟨hqr', hpr.le⟩)
      obtain ⟨l0, hl0, hle⟩ := le_leftBound_of_obstacle (mem_segXCoords_of_hi segs hk hr)
        ⟨hpr, Or.inr (Or.inr ⟨k, hk, Or.inr hr, hbt_r.1, hbt_r.2⟩)⟩
      linarith [hql l0 hl0]

/-- Two generic points in the same open trapezoid have the exact same `trapKey`. -/
theorem trapKey_eq_of_mem_trapRegion {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {p q : ℝ × ℝ}
    (hp : IsGenericFor segs S p) (hq : IsGenericFor segs S q)
    (hmem : q ∈ trapRegion segs (trapKey segs S p)) :
    trapKey segs S q = trapKey segs S p := by
  have hbt := trapRegion_vertical_nonempty hnc hp hmem.1 hmem.2.1
  have hbot : belowSeg segs S q = belowSeg segs S p := by
    cases hbp : belowSeg segs S p with
    | none =>
      rw [belowSeg_eq_none_iff]
      intro i hi hdi
      by_contra hlt; push Not at hlt
      have hq_in : (q.1, (segs i).eval q.1) ∈ trapRegion segs (trapKey segs S p) :=
        ⟨hmem.1, hmem.2.1, fun b hb ↦ by simp only [trapKey, hbp] at hb; simp at hb,
         fun t ht ↦ lt_trans hlt (hmem.2.2.2 t ht)⟩
      exact disjoint_trapRegion_pointSet hnc hp hq_in hi ⟨hdi, rfl⟩
    | some b =>
      have hbd : (segs b).inDom q.1 :=
        ⟨fun l hl ↦ ((hbt.1 b hbp).1 l hl).le, fun r hr ↦ ((hbt.1 b hbp).2 r hr).le⟩
      cases hbq : belowSeg segs S q with
      | none =>
        linarith [belowSeg_eq_none_iff.mp hbq b (belowSeg_spec hbp).1 hbd, hmem.2.2.1 b hbp]
      | some b' =>
        congr 1; by_contra hne
        have hb's := belowSeg_spec hbq
        have hle := hb's.2.2.2 b (belowSeg_spec hbp).1 hbd (hmem.2.2.1 b hbp)
        have hlt_b := lt_of_le_of_ne hle (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
          (belowSeg_spec hbp).1 hb's.1 (Ne.symm hne) hq.1 hbd hb's.2.1)
        have hq_in : (q.1, (segs b').eval q.1) ∈ trapRegion segs (trapKey segs S p) :=
          ⟨hmem.1, hmem.2.1,
           fun b0 hb0 ↦ by
             simp only [trapKey, hbp, Option.some.injEq] at hb0; subst hb0; exact hlt_b,
           fun t ht ↦ lt_trans hb's.2.2.1 (hmem.2.2.2 t ht)⟩
        exact disjoint_trapRegion_pointSet hnc hp hq_in hb's.1 ⟨hb's.2.1, rfl⟩
  have htop : aboveSeg segs S q = aboveSeg segs S p := by
    cases htp : aboveSeg segs S p with
    | none =>
      rw [aboveSeg_eq_none_iff]
      intro i hi hdi
      by_contra hlt; push Not at hlt
      have hq_in : (q.1, (segs i).eval q.1) ∈ trapRegion segs (trapKey segs S p) :=
        ⟨hmem.1, hmem.2.1, fun b hb ↦ lt_trans (hmem.2.2.1 b hb) hlt,
         fun t ht ↦ by simp only [trapKey, htp] at ht; simp at ht⟩
      exact disjoint_trapRegion_pointSet hnc hp hq_in hi ⟨hdi, rfl⟩
    | some t =>
      have htd : (segs t).inDom q.1 :=
        ⟨fun l hl ↦ ((hbt.2.1 t htp).1 l hl).le, fun r hr ↦ ((hbt.2.1 t htp).2 r hr).le⟩
      cases htq : aboveSeg segs S q with
      | none =>
        linarith [aboveSeg_eq_none_iff.mp htq t (aboveSeg_spec htp).1 htd, hmem.2.2.2 t htp]
      | some t' =>
        congr 1; by_contra hne
        have ht's := aboveSeg_spec htq
        have hle := ht's.2.2.2 t (aboveSeg_spec htp).1 htd (hmem.2.2.2 t htp)
        have hlt_t := lt_of_le_of_ne hle (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
          ht's.1 (aboveSeg_spec htp).1 hne hq.1 ht's.2.1 htd)
        have hq_in : (q.1, (segs t').eval q.1) ∈ trapRegion segs (trapKey segs S p) :=
          ⟨hmem.1, hmem.2.1, fun b hb ↦ lt_trans (hmem.2.2.1 b hb) ht's.2.2.1,
           fun t0 ht0 ↦ by
             simp only [trapKey, htp, Option.some.injEq] at ht0; subst ht0; exact hlt_t⟩
        exact disjoint_trapRegion_pointSet hnc hp hq_in ht's.1 ⟨ht's.2.1, rfl⟩
  have hno_obs : ∀ x', (∀ l, leftBound segs S p = some l → l < x') →
      (∀ r, rightBound segs S p = some r → x' < r) →
      ¬ ((∃ ib, belowSeg segs S p = some ib ∧ ((segs ib).lo = some x' ∨ (segs ib).hi = some x')) ∨
         (∃ it, aboveSeg segs S p = some it ∧ ((segs it).lo = some x' ∨ (segs it).hi = some x')) ∨
         (∃ k ∈ S, ((segs k).lo = some x' ∨ (segs k).hi = some x') ∧
           (∀ ib, belowSeg segs S p = some ib → (segs ib).eval x' < (segs k).eval x') ∧
           (∀ it, aboveSeg segs S p = some it → (segs k).eval x' < (segs it).eval x'))) := by
    intro x' hxl hxr hcase
    have hbt' := trapRegion_vertical_nonempty hnc hp hxl hxr
    rcases hcase with ⟨ib, hb, hlo | hhi⟩ | ⟨it, ht, hlo | hhi⟩ | ⟨k, hk, hend, hkb, hkt⟩
    · exact ((hbt'.1 ib hb).1 x' hlo).ne rfl
    · exact ((hbt'.1 ib hb).2 x' hhi).ne rfl
    · exact ((hbt'.2.1 it ht).1 x' hlo).ne rfl
    · exact ((hbt'.2.1 it ht).2 x' hhi).ne rfl
    · have hdk : (segs k).inDom x' := by
        rcases hend with hlo | hhi
        · exact ⟨fun l' hl' ↦ by rw [hlo] at hl'; injection hl' with h; exact h.symm.le,
            fun r' hr' ↦ ((segs k).lo_lt_hi x' r' hlo hr').le⟩
        · exact ⟨fun l' hl' ↦ ((segs k).lo_lt_hi l' x' hl' hhi).le,
            fun r' hr' ↦ by rw [hhi] at hr'; injection hr' with h; exact h.le⟩
      have hq_in : (x', (segs k).eval x') ∈ trapRegion segs (trapKey segs S p) :=
        ⟨hxl, hxr, hkb, hkt⟩
      exact disjoint_trapRegion_pointSet hnc hp hq_in hk ⟨hdk, rfl⟩
  have hleft : leftBound segs S q = leftBound segs S p := by
    cases hlp : leftBound segs S p with
    | none =>
      cases hlq : leftBound segs S q with
      | none => rfl
      | some lq =>
        exfalso
        obtain ⟨-, hlq_lt, -, hobs⟩ := leftBound_spec hlq
        rw [hbot, htop] at hobs
        have hxl : ∀ l, leftBound segs S p = some l → l < lq := fun _ hl ↦ by
          rw [hlp] at hl; simp at hl
        have hxr : ∀ r, rightBound segs S p = some r → lq < r := fun r hr ↦
          lt_trans hlq_lt (hmem.2.1 r hr)
        rcases hobs with ⟨ib, hb, hlo⟩ | ⟨it, ht, hlo⟩ | h3
        · exact hno_obs lq hxl hxr (Or.inl ⟨ib, hb, Or.inl hlo⟩)
        · exact hno_obs lq hxl hxr (Or.inr (Or.inl ⟨it, ht, Or.inl hlo⟩))
        · exact hno_obs lq hxl hxr (Or.inr (Or.inr h3))
    | some lp =>
      obtain ⟨hlp_in, -, hobs_p⟩ := leftBound_spec hlp
      have hobs_q : IsLeftObstacle segs S (belowSeg segs S q) (aboveSeg segs S q) q.1 lp := by
        rw [hbot, htop]; exact ⟨hmem.1 lp hlp, hobs_p.2⟩
      obtain ⟨lq, hlq, hle⟩ := le_leftBound_of_obstacle hlp_in hobs_q
      rw [hlq]; congr 1
      apply le_antisymm _ hle
      by_contra hgt; push Not at hgt
      obtain ⟨-, hlq_lt, -, hobs_lq⟩ := leftBound_spec hlq
      rw [hbot, htop] at hobs_lq
      have hxl : ∀ l, leftBound segs S p = some l → l < lq := fun _ hl ↦ by
        rw [hlp] at hl; injection hl with h; subst h; exact hgt
      have hxr : ∀ r, rightBound segs S p = some r → lq < r := fun r hr ↦
        lt_trans hlq_lt (hmem.2.1 r hr)
      rcases hobs_lq with ⟨ib, hb, hlo⟩ | ⟨it, ht, hlo⟩ | h3
      · exact hno_obs lq hxl hxr (Or.inl ⟨ib, hb, Or.inl hlo⟩)
      · exact hno_obs lq hxl hxr (Or.inr (Or.inl ⟨it, ht, Or.inl hlo⟩))
      · exact hno_obs lq hxl hxr (Or.inr (Or.inr h3))
  have hright : rightBound segs S q = rightBound segs S p := by
    cases hrp : rightBound segs S p with
    | none =>
      cases hrq : rightBound segs S q with
      | none => rfl
      | some rq =>
        exfalso
        obtain ⟨-, hrq_lt, -, hobs⟩ := rightBound_spec hrq
        rw [hbot, htop] at hobs
        have hxl : ∀ l, leftBound segs S p = some l → l < rq := fun l hl ↦
          lt_trans (hmem.1 l hl) hrq_lt
        have hxr : ∀ r, rightBound segs S p = some r → rq < r := fun _ hr ↦ by
          rw [hrp] at hr; simp at hr
        rcases hobs with ⟨ib, hb, hhi⟩ | ⟨it, ht, hhi⟩ | h3
        · exact hno_obs rq hxl hxr (Or.inl ⟨ib, hb, Or.inr hhi⟩)
        · exact hno_obs rq hxl hxr (Or.inr (Or.inl ⟨it, ht, Or.inr hhi⟩))
        · exact hno_obs rq hxl hxr (Or.inr (Or.inr h3))
    | some rp =>
      obtain ⟨hrp_in, -, hobs_p⟩ := rightBound_spec hrp
      have hobs_q : IsRightObstacle segs S (belowSeg segs S q) (aboveSeg segs S q) q.1 rp := by
        rw [hbot, htop]; exact ⟨hmem.2.1 rp hrp, hobs_p.2⟩
      obtain ⟨rq, hrq, hle⟩ := rightBound_le_of_obstacle hrp_in hobs_q
      rw [hrq]; congr 1
      apply le_antisymm hle
      by_contra hlt; push Not at hlt
      obtain ⟨-, hrq_lt, -, hobs_rq⟩ := rightBound_spec hrq
      rw [hbot, htop] at hobs_rq
      have hxl : ∀ l, leftBound segs S p = some l → l < rq := fun l hl ↦
        lt_trans (hmem.1 l hl) hrq_lt
      have hxr : ∀ r, rightBound segs S p = some r → rq < r := fun _ hr ↦ by
        rw [hrp] at hr; injection hr with h; subst h; exact hlt
      rcases hobs_rq with ⟨ib, hb, hhi⟩ | ⟨it, ht, hhi⟩ | h3
      · exact hno_obs rq hxl hxr (Or.inl ⟨ib, hb, Or.inr hhi⟩)
      · exact hno_obs rq hxl hxr (Or.inr (Or.inl ⟨it, ht, Or.inr hhi⟩))
      · exact hno_obs rq hxl hxr (Or.inr (Or.inr h3))
  exact TrapKey.ext hleft hright hbot htop

/-! ### Section 3: Defining Subsets (≤ 4), `trapKeys`, and Cardinality Bounds -/

/-- Property B: Every trapezoid `trapKey segs S p` is determined by at most `4` segments in `S`. -/
theorem exists_defining_subset {M : ℕ} {segs : Fin M → PlanarSeg} (hnc : NonCrossing segs)
    (S : Finset (Fin M)) (p : ℝ × ℝ) (hp : IsGenericFor segs S p) :
    ∃ D : Finset (Fin M), D ⊆ S ∧ D.card ≤ 4 ∧
      ∀ e ∈ S, e ∉ D → trapKey segs (S.erase e) p = trapKey segs S p := by
  classical
  let b := belowSeg segs S p
  let t := aboveSeg segs S p
  have hleft_wit : ∃ D_L : Finset (Fin M), D_L ⊆ S ∧ D_L.card ≤ 1 ∧
      ∀ l, leftBound segs S p = some l → ∀ e ∈ S, e ∉ D_L →
        l ∈ segXCoords segs (S.erase e) ∧ IsLeftObstacle segs (S.erase e) b t p.1 l := by
    cases hl : leftBound segs S p with
    | none => exact ⟨∅, Finset.empty_subset _, by simp, fun _ h ↦ by simp at h⟩
    | some l =>
      obtain ⟨-, hlp, hobs⟩ := leftBound_spec hl
      rcases hobs.2 with ⟨ib, hb, hlo⟩ | ⟨it, ht, hlo⟩ | ⟨k, hk, hend, hkb, hkt⟩
      · refine ⟨{ib}, Finset.singleton_subset_iff.mpr (belowSeg_spec hb).1, by simp, ?_⟩
        intro l' hl' e _ he; injection hl' with h; subst h
        have hib : ib ∈ S.erase e :=
          Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), (belowSeg_spec hb).1⟩
        exact ⟨mem_segXCoords_of_lo segs hib hlo, hlp, Or.inl ⟨ib, hb, hlo⟩⟩
      · refine ⟨{it}, Finset.singleton_subset_iff.mpr (aboveSeg_spec ht).1, by simp, ?_⟩
        intro l' hl' e _ he; injection hl' with h; subst h
        have hit : it ∈ S.erase e :=
          Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), (aboveSeg_spec ht).1⟩
        exact ⟨mem_segXCoords_of_lo segs hit hlo, hlp, Or.inr (Or.inl ⟨it, ht, hlo⟩)⟩
      · refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp, ?_⟩
        intro l' hl' e _ he; injection hl' with h; subst h
        have hk' : k ∈ S.erase e := Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), hk⟩
        have hx' : l ∈ segXCoords segs (S.erase e) := by
          rcases hend with hlo | hhi
          · exact mem_segXCoords_of_lo segs hk' hlo
          · exact mem_segXCoords_of_hi segs hk' hhi
        exact ⟨hx', hlp, Or.inr (Or.inr ⟨k, hk', hend, hkb, hkt⟩)⟩
  have hright_wit : ∃ D_R : Finset (Fin M), D_R ⊆ S ∧ D_R.card ≤ 1 ∧
      ∀ r, rightBound segs S p = some r → ∀ e ∈ S, e ∉ D_R →
        r ∈ segXCoords segs (S.erase e) ∧ IsRightObstacle segs (S.erase e) b t p.1 r := by
    cases hr : rightBound segs S p with
    | none => exact ⟨∅, Finset.empty_subset _, by simp, fun _ h ↦ by simp at h⟩
    | some r =>
      obtain ⟨-, hpr, hobs⟩ := rightBound_spec hr
      rcases hobs.2 with ⟨ib, hb, hhi⟩ | ⟨it, ht, hhi⟩ | ⟨k, hk, hend, hkb, hkt⟩
      · refine ⟨{ib}, Finset.singleton_subset_iff.mpr (belowSeg_spec hb).1, by simp, ?_⟩
        intro r' hr' e _ he; injection hr' with h; subst h
        have hib : ib ∈ S.erase e :=
          Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), (belowSeg_spec hb).1⟩
        exact ⟨mem_segXCoords_of_hi segs hib hhi, hpr, Or.inl ⟨ib, hb, hhi⟩⟩
      · refine ⟨{it}, Finset.singleton_subset_iff.mpr (aboveSeg_spec ht).1, by simp, ?_⟩
        intro r' hr' e _ he; injection hr' with h; subst h
        have hit : it ∈ S.erase e :=
          Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), (aboveSeg_spec ht).1⟩
        exact ⟨mem_segXCoords_of_hi segs hit hhi, hpr, Or.inr (Or.inl ⟨it, ht, hhi⟩)⟩
      · refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp, ?_⟩
        intro r' hr' e _ he; injection hr' with h; subst h
        have hk' : k ∈ S.erase e := Finset.mem_erase.mpr ⟨fun h ↦ he (by simp [h]), hk⟩
        have hx' : r ∈ segXCoords segs (S.erase e) := by
          rcases hend with hlo | hhi
          · exact mem_segXCoords_of_lo segs hk' hlo
          · exact mem_segXCoords_of_hi segs hk' hhi
        exact ⟨hx', hpr, Or.inr (Or.inr ⟨k, hk', hend, hkb, hkt⟩)⟩
  obtain ⟨D_L, hDL_sub, hDL_card, hDL_spec⟩ := hleft_wit
  obtain ⟨D_R, hDR_sub, hDR_card, hDR_spec⟩ := hright_wit
  let D_b : Finset (Fin M) := b.toFinset
  let D_t : Finset (Fin M) := t.toFinset
  let D : Finset (Fin M) := D_b ∪ D_t ∪ D_L ∪ D_R
  have hDb_sub : D_b ⊆ S := fun x hx ↦ (belowSeg_spec (Option.mem_toFinset.mp hx)).1
  have hDt_sub : D_t ⊆ S := fun x hx ↦ (aboveSeg_spec (Option.mem_toFinset.mp hx)).1
  have hDb_card : D_b.card ≤ 1 := by cases hb : b <;> simp [D_b, hb]
  have hDt_card : D_t.card ≤ 1 := by cases ht : t <;> simp [D_t, ht]
  refine ⟨D, Finset.union_subset (Finset.union_subset (Finset.union_subset hDb_sub hDt_sub)
      hDL_sub) hDR_sub, ?_, ?_⟩
  · have h1 := Finset.card_union_le (D_b ∪ D_t ∪ D_L) D_R
    have h2 := Finset.card_union_le (D_b ∪ D_t) D_L
    have h3 := Finset.card_union_le D_b D_t
    dsimp only [D]
    omega
  · intro e heS heD
    have he_b : e ∉ D_b := fun h ↦ heD (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ h)))
    have he_t : e ∉ D_t := fun h ↦ heD (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ h)))
    have he_L : e ∉ D_L := fun h ↦ heD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have he_R : e ∉ D_R := fun h ↦ heD (Finset.mem_union_right _ h)
    have hpE : IsGenericFor segs (S.erase e) p := hp.mono (Finset.erase_subset e S)
    have hbot_eq : belowSeg segs (S.erase e) p = b := by
      cases hb : b with
      | none =>
        rw [belowSeg_eq_none_iff]
        exact fun i hi hdi ↦ belowSeg_eq_none_iff.mp hb i (Finset.mem_of_mem_erase hi) hdi
      | some ib =>
        have hib : ib ∈ S.erase e := Finset.mem_erase.mpr
          ⟨fun h ↦ he_b (by simp [D_b, hb, h]), (belowSeg_spec hb).1⟩
        exact belowSeg_eq_of_subset_mem hnc (Finset.erase_subset e S) hpE hb hib
    have htop_eq : aboveSeg segs (S.erase e) p = t := by
      cases ht : t with
      | none =>
        rw [aboveSeg_eq_none_iff]
        exact fun i hi hdi ↦ aboveSeg_eq_none_iff.mp ht i (Finset.mem_of_mem_erase hi) hdi
      | some it =>
        have hit : it ∈ S.erase e := Finset.mem_erase.mpr
          ⟨fun h ↦ he_t (by simp [D_t, ht, h]), (aboveSeg_spec ht).1⟩
        exact aboveSeg_eq_of_subset_mem hnc (Finset.erase_subset e S) hpE ht hit
    have hx_sub : segXCoords segs (S.erase e) ⊆ segXCoords segs S :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset e S)
    have hleft_eq : leftBound segs (S.erase e) p = leftBound segs S p := by
      have hmono : ∀ x', IsLeftObstacle segs (S.erase e) b t p.1 x' →
          IsLeftObstacle segs S b t p.1 x' := fun x' ⟨h1, h2⟩ ↦
        ⟨h1, by rcases h2 with h | h | ⟨k, hk, hr⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨k, Finset.mem_of_mem_erase hk, hr⟩)⟩
      cases hl : leftBound segs S p with
      | none =>
        cases hl' : leftBound segs (S.erase e) p with
        | none => rfl
        | some l' =>
          exfalso
          obtain ⟨hmem', -, hobs'⟩ := leftBound_spec hl'
          rw [hbot_eq, htop_eq] at hobs'
          obtain ⟨l0, hl0, _⟩ := le_leftBound_of_obstacle (hx_sub hmem') (hmono l' hobs')
          rw [hl] at hl0; simp at hl0
      | some l =>
        obtain ⟨hlx, hlobs⟩ := hDL_spec l hl e heS he_L
        rw [← hbot_eq, ← htop_eq] at hlobs
        obtain ⟨l', hl', hle⟩ := le_leftBound_of_obstacle hlx hlobs
        rw [hl']; congr 1
        apply le_antisymm _ hle
        obtain ⟨hmem', -, hobs'⟩ := leftBound_spec hl'
        rw [hbot_eq, htop_eq] at hobs'
        obtain ⟨l0, hl0, hle'⟩ := le_leftBound_of_obstacle (hx_sub hmem') (hmono l' hobs')
        rw [hl] at hl0; injection hl0 with h; subst h; exact hle'
    have hright_eq : rightBound segs (S.erase e) p = rightBound segs S p := by
      have hmono : ∀ x', IsRightObstacle segs (S.erase e) b t p.1 x' →
          IsRightObstacle segs S b t p.1 x' := fun x' ⟨h1, h2⟩ ↦
        ⟨h1, by rcases h2 with h | h | ⟨k, hk, hr⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨k, Finset.mem_of_mem_erase hk, hr⟩)⟩
      cases hr : rightBound segs S p with
      | none =>
        cases hr' : rightBound segs (S.erase e) p with
        | none => rfl
        | some r' =>
          exfalso
          obtain ⟨hmem', -, hobs'⟩ := rightBound_spec hr'
          rw [hbot_eq, htop_eq] at hobs'
          obtain ⟨r0, hr0, _⟩ := rightBound_le_of_obstacle (hx_sub hmem') (hmono r' hobs')
          rw [hr] at hr0; simp at hr0
      | some r =>
        obtain ⟨hrx, hrobs⟩ := hDR_spec r hr e heS he_R
        rw [← hbot_eq, ← htop_eq] at hrobs
        obtain ⟨r', hr', hle⟩ := rightBound_le_of_obstacle hrx hrobs
        rw [hr']; congr 1
        apply le_antisymm hle
        obtain ⟨hmem', -, hobs'⟩ := rightBound_spec hr'
        rw [hbot_eq, htop_eq] at hobs'
        obtain ⟨r0, hr0, hle'⟩ := rightBound_le_of_obstacle (hx_sub hmem') (hmono r' hobs')
        rw [hr] at hr0; injection hr0 with h; subst h; exact hle'
    exact TrapKey.ext hleft_eq hright_eq hbot_eq htop_eq

/-- Set of all trapezoid keys of `𝒯(S)` realized by generic points of `S`. -/
noncomputable def trapKeys {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M)) :
    Finset (TrapKey M) := by
  classical
  let X : Finset (Option ℝ) := insert none ((segXCoords segs S).image some)
  let B : Finset (Option (Fin M)) := insert none (S.image some)
  let allKeys : Finset (TrapKey M) :=
    (X ×ˢ X ×ˢ B ×ˢ B).image fun ⟨l, r, b, t⟩ ↦ ⟨l, r, b, t⟩
  exact allKeys.filter fun K ↦ ∃ p, IsGenericFor segs S p ∧ trapKey segs S p = K

theorem mem_trapKeys_iff {M : ℕ} {segs : Fin M → PlanarSeg} {S : Finset (Fin M)}
    {K : TrapKey M} :
    K ∈ trapKeys segs S ↔ ∃ p, IsGenericFor segs S p ∧ trapKey segs S p = K := by
  classical
  simp only [trapKeys, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_insert, and_iff_right_iff_imp]
  rintro ⟨p, -, rfl⟩
  refine ⟨(leftBound segs S p, rightBound segs S p, belowSeg segs S p, aboveSeg segs S p),
    ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · cases hl : leftBound segs S p with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, (leftBound_spec hl).1, rfl⟩
  · cases hr : rightBound segs S p with
    | none => exact Or.inl rfl
    | some r => exact Or.inr ⟨r, (rightBound_spec hr).1, rfl⟩
  · cases hb : belowSeg segs S p with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b, (belowSeg_spec hb).1, rfl⟩
  · cases ht : aboveSeg segs S p with
    | none => exact Or.inl rfl
    | some t => exact Or.inr ⟨t, (aboveSeg_spec ht).1, rfl⟩

/-- Every nonempty open set in `ℝ × ℝ` contains a point generic for any finite `S`. -/
theorem exists_generic_in_open {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    {U : Set (ℝ × ℝ)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ p ∈ U, IsGenericFor segs S p := by
  classical
  obtain ⟨p₀, hp₀⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen p₀ hp₀
  have hx_inf : (Set.Ioo (p₀.1 - ε / 2) (p₀.1 + ε / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨x, hx_mem, hx_not⟩ := (hx_inf.sdiff (segXCoords segs S).finite_toSet).nonempty
  let badY : Finset ℝ := S.image fun i ↦ (segs i).eval x
  have hy_inf : (Set.Ioo (p₀.2 - ε / 2) (p₀.2 + ε / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨y, hy_mem, hy_not⟩ := (hy_inf.sdiff badY.finite_toSet).nonempty
  refine ⟨(x, y), hball ?_, hx_not, fun i hi ⟨_, heq⟩ ↦
    hy_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  · rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩

/-- Two trapezoid keys of `𝒯(S)` whose open regions overlap are equal. -/
theorem eq_of_trapRegion_inter_nonempty {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {K₁ K₂ : TrapKey M}
    (h1 : K₁ ∈ trapKeys segs S) (h2 : K₂ ∈ trapKeys segs S)
    (hne : (trapRegion segs K₁ ∩ trapRegion segs K₂).Nonempty) : K₁ = K₂ := by
  obtain ⟨p₁, hp₁, rfl⟩ := mem_trapKeys_iff.mp h1
  obtain ⟨p₂, hp₂, rfl⟩ := mem_trapKeys_iff.mp h2
  obtain ⟨q, ⟨hq1, hq2⟩, hqg⟩ := exists_generic_in_open segs S
    ((isOpen_trapRegion segs _).inter (isOpen_trapRegion segs _)) hne
  rw [← trapKey_eq_of_mem_trapRegion hnc hp₁ hqg hq1,
    ← trapKey_eq_of_mem_trapRegion hnc hp₂ hqg hq2]

/-- Property C: The trapezoidal map of `S` has at most `5 * |S| + 1` trapezoids. -/
theorem card_trapKeys_le {M : ℕ} {segs : Fin M → PlanarSeg} (hnc : NonCrossing segs)
    (S : Finset (Fin M)) : (trapKeys segs S).card ≤ 5 * S.card + 1 := by
  classical
  let Tag := Option (Fin M) ⊕ Fin M ⊕ Fin M ⊕ (Fin M × Bool)
  let t1 : Finset Tag := (insert none (S.image some)).image Sum.inl
  let t2 : Finset Tag := S.image (Sum.inr ∘ Sum.inl)
  let t3 : Finset Tag := S.image (Sum.inr ∘ Sum.inr ∘ Sum.inl)
  let t4 : Finset Tag := (S ×ˢ ({false, true} : Finset Bool)).image (Sum.inr ∘ Sum.inr ∘ Sum.inr)
  let target : Finset Tag := t1 ∪ t2 ∪ t3 ∪ t4
  have htarget_card : target.card ≤ 5 * S.card + 1 := by
    have h1 := Finset.card_union_le (t1 ∪ t2 ∪ t3) t4
    have h2 := Finset.card_union_le (t1 ∪ t2) t3
    have h3 := Finset.card_union_le t1 t2
    have hc1 : t1.card ≤ S.card + 1 := by
      calc t1.card ≤ (insert (none : Option (Fin M)) (S.image some)).card := Finset.card_image_le
        _ ≤ (S.image (some : Fin M → Option (Fin M))).card + 1 := Finset.card_insert_le _ _
        _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hc2 : t2.card ≤ S.card := Finset.card_image_le
    have hc3 : t3.card ≤ S.card := Finset.card_image_le
    have hc4 : t4.card ≤ 2 * S.card := by
      calc t4.card ≤ (S ×ˢ ({false, true} : Finset Bool)).card := Finset.card_image_le
        _ = 2 * S.card := by rw [Finset.card_product]; simp [mul_comm]
    dsimp only [target]
    omega
  have htag_exists : ∀ K ∈ trapKeys segs S, ∃ tag ∈ target,
      (match tag with
      | .inl b => K.leftX = none ∧ K.bot = b
      | .inr (.inl ib) => ∃ xL, K.leftX = some xL ∧ K.bot = some ib ∧ (segs ib).lo = some xL
      | .inr (.inr (.inl it)) =>
          ∃ xL, K.leftX = some xL ∧ K.top = some it ∧ (segs it).lo = some xL
      | .inr (.inr (.inr (k, isHi))) =>
          ∃ xL, K.leftX = some xL ∧
            (if isHi then (segs k).hi = some xL else (segs k).lo = some xL) ∧
            (∀ ib, K.bot = some ib → (segs ib).eval xL < (segs k).eval xL) ∧
            (∀ it, K.top = some it → (segs k).eval xL < (segs it).eval xL)) := by
    intro K hK
    obtain ⟨p, -, rfl⟩ := mem_trapKeys_iff.mp hK
    cases hl : leftBound segs S p with
    | none =>
      refine ⟨.inl (belowSeg segs S p), ?_, hl, rfl⟩
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨belowSeg segs S p, ?_, rfl⟩
      cases hb : belowSeg segs S p with
      | none => exact Finset.mem_insert_self _ _
      | some b => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, (belowSeg_spec hb).1,
        rfl⟩)
    | some xL =>
      obtain ⟨-, -, hobs⟩ := leftBound_spec hl
      rcases hobs.2 with ⟨ib, hb, hlo⟩ | ⟨it, ht, hlo⟩ | ⟨k, hk, hend, hkb, hkt⟩
      · refine ⟨.inr (.inl ib), ?_, xL, hl, hb, hlo⟩
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨ib, (belowSeg_spec hb).1, rfl⟩
      · refine ⟨.inr (.inr (.inl it)), ?_, xL, hl, ht, hlo⟩
        apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨it, (aboveSeg_spec ht).1, rfl⟩
      · rcases hend with hlo | hhi
        · refine ⟨.inr (.inr (.inr (k, false))), ?_, xL, hl, hlo, hkb, hkt⟩
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨(k, false), Finset.mem_product.mpr ⟨hk, by simp⟩, rfl⟩
        · refine ⟨.inr (.inr (.inr (k, true))), ?_, xL, hl, hhi, hkb, hkt⟩
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨(k, true), Finset.mem_product.mpr ⟨hk, by simp⟩, rfl⟩
  let tagOf (K : TrapKey M) : Tag :=
    if hK : K ∈ trapKeys segs S then Classical.choose (htag_exists K hK) else .inl none
  have hcard_le : (trapKeys segs S).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn tagOf (fun K hK ↦ ?_) ?_
    · have hK' : K ∈ trapKeys segs S := Finset.mem_coe.mp hK
      simp only [tagOf, hK', ↓reduceDIte]
      exact (Classical.choose_spec (htag_exists K hK')).1
    intro K₁ hK₁ K₂ hK₂ hteq
    have hK₁' : K₁ ∈ trapKeys segs S := Finset.mem_coe.mp hK₁
    have hK₂' : K₂ ∈ trapKeys segs S := Finset.mem_coe.mp hK₂
    simp only [tagOf, hK₁', hK₂', ↓reduceDIte] at hteq
    have hs1 := (Classical.choose_spec (htag_exists K₁ hK₁')).2
    have hs2 := (Classical.choose_spec (htag_exists K₂ hK₂')).2
    rw [hteq] at hs1
    obtain ⟨p₁, hp₁, rfl⟩ := mem_trapKeys_iff.mp hK₁'
    obtain ⟨p₂, hp₂, rfl⟩ := mem_trapKeys_iff.mp hK₂'
    apply eq_of_trapRegion_inter_nonempty hnc hK₁' hK₂'
    cases ht : Classical.choose (htag_exists (trapKey segs S p₂) hK₂') with
    | inl b =>
      rw [ht] at hs1 hs2
      let x₀ : ℝ := min p₁.1 p₂.1 - 1
      have hxr1 : ∀ r, rightBound segs S p₁ = some r → x₀ < r := fun r hr ↦
        lt_trans (by dsimp only [x₀]; linarith [min_le_left p₁.1 p₂.1]) (rightBound_spec hr).2.1
      have hxr2 : ∀ r, rightBound segs S p₂ = some r → x₀ < r := fun r hr ↦
        lt_trans (by dsimp only [x₀]; linarith [min_le_right p₁.1 p₂.1]) (rightBound_spec hr).2.1
      obtain ⟨y₁, hy₁⟩ := (trapRegion_vertical_nonempty hnc hp₁
        (fun _ hl ↦ by simp only [trapKey] at hs1; rw [hs1.1] at hl; simp at hl) hxr1).2.2.2
      obtain ⟨y₂, hy₂⟩ := (trapRegion_vertical_nonempty hnc hp₂
        (fun _ hl ↦ by simp only [trapKey] at hs2; rw [hs2.1] at hl; simp at hl) hxr2).2.2.2
      refine ⟨(x₀, min y₁ y₂), ⟨hy₁.1, hy₁.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩,
        ⟨hy₂.1, hy₂.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩⟩
      · exact lt_min (hy₁.2.2.1 b' hb') (hy₂.2.2.1 b' (hs2.2.trans (hs1.2.symm.trans hb')))
      · exact lt_of_le_of_lt (min_le_left _ _) (hy₁.2.2.2 t' ht')
      · exact lt_min (hy₁.2.2.1 b' (hs1.2.trans (hs2.2.symm.trans hb'))) (hy₂.2.2.1 b' hb')
      · exact lt_of_le_of_lt (min_le_right _ _) (hy₂.2.2.2 t' ht')
    | inr tag1 =>
      cases tag1 with
      | inl ib =>
        rw [ht] at hs1 hs2
        obtain ⟨xL1, hxl1, hb1, hlo1⟩ := hs1
        obtain ⟨xL2, hxl2, hb2, hlo2⟩ := hs2
        simp only [trapKey] at hxl1 hxl2
        rw [hlo1] at hlo2; injection hlo2 with hx; subst hx
        let x₀ : ℝ := (xL1 + min p₁.1 p₂.1) / 2
        have hx0_gt : xL1 < x₀ := by
          dsimp only [x₀]; linarith [lt_min (leftBound_spec hxl1).2.1 (leftBound_spec hxl2).2.1]
        have hxr1 : ∀ r, rightBound segs S p₁ = some r → x₀ < r := fun r hr ↦
          lt_trans (by dsimp only [x₀]; linarith [(leftBound_spec hxl1).2.1, min_le_left p₁.1 p₂.1])
            (rightBound_spec hr).2.1
        have hxr2 : ∀ r, rightBound segs S p₂ = some r → x₀ < r := fun r hr ↦
          lt_trans
            (by dsimp only [x₀]; linarith [(leftBound_spec hxl2).2.1, min_le_right p₁.1 p₂.1])
            (rightBound_spec hr).2.1
        obtain ⟨y₁, hy₁⟩ := (trapRegion_vertical_nonempty hnc hp₁
          (fun l hl ↦ by rw [hxl1] at hl; injection hl with h; subst h; exact hx0_gt) hxr1).2.2.2
        obtain ⟨y₂, hy₂⟩ := (trapRegion_vertical_nonempty hnc hp₂
          (fun l hl ↦ by rw [hxl2] at hl; injection hl with h; subst h; exact hx0_gt) hxr2).2.2.2
        refine ⟨(x₀, min y₁ y₂), ⟨hy₁.1, hy₁.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩,
          ⟨hy₂.1, hy₂.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩⟩
        · exact lt_min (hy₁.2.2.1 b' hb') (hy₂.2.2.1 b' (hb2.trans (hb1.symm.trans hb')))
        · exact lt_of_le_of_lt (min_le_left _ _) (hy₁.2.2.2 t' ht')
        · exact lt_min (hy₁.2.2.1 b' (hb1.trans (hb2.symm.trans hb'))) (hy₂.2.2.1 b' hb')
        · exact lt_of_le_of_lt (min_le_right _ _) (hy₂.2.2.2 t' ht')
      | inr tag2 =>
        cases tag2 with
        | inl it =>
          rw [ht] at hs1 hs2
          obtain ⟨xL1, hxl1, ht1, hlo1⟩ := hs1
          obtain ⟨xL2, hxl2, ht2, hlo2⟩ := hs2
          simp only [trapKey] at hxl1 hxl2
          rw [hlo1] at hlo2; injection hlo2 with hx; subst hx
          let x₀ : ℝ := (xL1 + min p₁.1 p₂.1) / 2
          have hx0_gt : xL1 < x₀ := by
            dsimp only [x₀]; linarith [lt_min (leftBound_spec hxl1).2.1 (leftBound_spec hxl2).2.1]
          have hxr1 : ∀ r, rightBound segs S p₁ = some r → x₀ < r := fun r hr ↦
            lt_trans
              (by dsimp only [x₀]; linarith [(leftBound_spec hxl1).2.1, min_le_left p₁.1 p₂.1])
              (rightBound_spec hr).2.1
          have hxr2 : ∀ r, rightBound segs S p₂ = some r → x₀ < r := fun r hr ↦
            lt_trans
              (by dsimp only [x₀]; linarith [(leftBound_spec hxl2).2.1, min_le_right p₁.1 p₂.1])
              (rightBound_spec hr).2.1
          obtain ⟨y₁, hy₁⟩ := (trapRegion_vertical_nonempty hnc hp₁
            (fun l hl ↦ by rw [hxl1] at hl; injection hl with h; subst h; exact hx0_gt) hxr1).2.2.2
          obtain ⟨y₂, hy₂⟩ := (trapRegion_vertical_nonempty hnc hp₂
            (fun l hl ↦ by rw [hxl2] at hl; injection hl with h; subst h; exact hx0_gt) hxr2).2.2.2
          refine ⟨(x₀, max y₁ y₂), ⟨hy₁.1, hy₁.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩,
            ⟨hy₂.1, hy₂.2.1, fun b' hb' ↦ ?_, fun t' ht' ↦ ?_⟩⟩
          · exact lt_of_lt_of_le (hy₁.2.2.1 b' hb') (le_max_left _ _)
          · exact max_lt (hy₁.2.2.2 t' ht') (hy₂.2.2.2 t' (ht2.trans (ht1.symm.trans ht')))
          · exact lt_of_lt_of_le (hy₂.2.2.1 b' hb') (le_max_right _ _)
          · exact max_lt (hy₁.2.2.2 t' (ht1.trans (ht2.symm.trans ht'))) (hy₂.2.2.2 t' ht')
        | inr pkh =>
          rcases pkh with ⟨k, isHi⟩
          rw [ht] at hs1 hs2
          obtain ⟨xL1, hxl1, hend1, hkb1, hkt1⟩ := hs1
          obtain ⟨xL2, hxl2, hend2, hkb2, hkt2⟩ := hs2
          have hx_eq : xL1 = xL2 := by
            cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hend1 hend2 <;>
              (rw [hend1] at hend2; injection hend2)
          subst hx_eq
          obtain ⟨δ₁, hδ₁, h1⟩ := trapRegion_right_of_vert_pt hxl1 hkb1 hkt1
          obtain ⟨δ₂, hδ₂, h2⟩ := trapRegion_right_of_vert_pt hxl2 hkb2 hkt2
          let δ := min δ₁ δ₂
          have hδ : 0 < δ := lt_min hδ₁ hδ₂
          exact ⟨(xL1 + δ / 2, (segs k).eval xL1),
            h1 _ ⟨by linarith, by linarith [min_le_left δ₁ δ₂]⟩ _
              ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩,
            h2 _ ⟨by linarith, by linarith [min_le_right δ₁ δ₂]⟩ _
              ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩⟩
  exact hcard_le.trans htarget_card

end Papers.arxiv_2404_04065
